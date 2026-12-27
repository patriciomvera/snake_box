import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s2195390 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 62129856913489) (lf 548869) (lf 548869)) (node (lf 774711505958748292) (lf 3457383) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 139101174472861) (lf 128657491050586) (lf 139101174472861) (lf 139101174472861)) (lf 12617996333166656798742)) (node (node (lf 1695889) (lf 1153060608667254972) (lf 1695889) (lf 1695889)) (node (lf 129204361715875) (lf 14362001413) (lf 129204361715875) (lf 129204361715875)) (lf 141300197630113) (lf 999920078253867210)) (node (node (lf 118208171532435) (lf 3178761) (lf 118208171532435) (lf 118208171532435)) (node (lf 106114751783081) (lf 12885426193) (lf 106114751783081) (lf 106114751783081)) (lf 99135754527527676485877768) (lf 106390194929471084095537184)) (node (node (lf 14832345243) (lf 3391803) (lf 14832345243) (lf 14832345243)) (node (lf 66524279021593) (lf 12214648886) (lf 66524279021593) (lf 66524279021593)) (lf 5302214727) (lf 1071986469458493610))) (node (node (node (lf 172037) (lf 132507057856689) (lf 172037) (lf 172037)) (node (lf 100617059360931) (lf 3482023) (lf 100617059360931) (lf 100617059360931)) (node (lf 69823216705591) (lf 16912449636) (lf 69823216705591) (lf 69823216705591)) (lf 48934106603593)) (node (node (lf 1204243) (lf 140203706269886) (lf 1204243) (lf 1204243)) (node (lf 11879686315) (lf 16912449541) (lf 11879686315) (lf 11879686315)) (lf 14161600707) (lf 105181121517887267174711324)) (node (node (lf 84628054252200188107210760) (lf 3424531) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12550856883) (lf 15704662122) (lf 12550856883) (lf 12550856883)) (lf 8560262142083443753096) (lf 1612349146650951718)) (node (node (lf 6375858207) (lf 3342661) (lf 6375858207) (lf 6375858207)) (node (lf 16711622809) (lf 136351925076026) (lf 16711622809) (lf 16711622809)) (lf 1712209) (lf 110016824868412175078228012))) (node (node (node (lf 1122313) (lf 1024121) (lf 1122313) (lf 1122313)) (node (lf 92919941079177) (lf 3441021) (lf 92919941079177) (lf 92919941079177)) (node (lf 140200551866551) (lf 139654889193596) (lf 140200551866551) (lf 140200551866551)) (lf 66526426767385)) (node (node (lf 10182728842672787832836) (lf 70926889394241) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 3154468903) (lf 13422362631) (lf 3154468903) (lf 3154468903)) (lf 954873085387358340) (lf 53332690001999)) (node (node (lf 50031738724379) (lf 3490077) (lf 50031738724379) (lf 50031738724379)) (node (lf 103366442500244) (lf 119856968712216) (lf 103366442500244) (lf 103366442500244)) (lf 129207314800843) (lf 66527500738601)) (node (node (lf 53330676293663) (lf 3391829) (lf 53330676293663) (lf 53330676293663)) (node (lf 105016045559979) (lf 117661166649416) (lf 105016045559979) (lf 105016045559979)) (lf 1080978823225868432) (lf 69826572574827))) (node (node (node (lf 1286289) (lf 136904768684216) (lf 1286289) (lf 1286289)) (node (lf 8560118009301034123400) (lf 1089553) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 35737953509409) (lf 52233044189211)) (node (node (lf 30238650343447) (lf 1157564759124345024) (lf 30238650343447) (lf 30238650343447)) (node (lf 1450033) (lf 16107044871) (lf 1450033) (lf 1450033)) (lf 118211393167559) (lf 140202699612367)) (node (node (lf 981871590655615122) (lf 3309867) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 105015642742935) (lf 11275075624) (lf 105015642742935) (lf 105015642742935)) (lf 14027432139) (lf 59930564976683)) (node (node (lf 12013838499) (lf 3342687) (lf 12013838499) (lf 12013838499)) (node (lf 68723839311931) (lf 131955623329876) (lf 68723839311931) (lf 68723839311931)) (lf 119311307530389) (lf 140203907735787)))) (node (node (node (node (lf 1204357) (lf 111225898279995991999184976) (lf 1204357) (lf 1204357)) (node (lf 30239724216359) (lf 3391851) (lf 30239724216359) (lf 30239724216359)) (node (lf 1564735) (lf 139652607492186) (lf 1564735) (lf 1564735)) (lf 122610110881943)) (node (node (lf 1433759) (lf 1720445434923434046) (lf 1433759) (lf 1433759)) (node (lf 1053937981860438178) (lf 786437) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 9445602264933595480224) (lf 999919527894007962)) (node (node (lf 7895918115861830975622) (lf 3178765) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 132503030833321) (lf 14227767313) (lf 132503030833321) (lf 132503030833321)) (lf 110514274869385) (lf 15772442819)) (node (node (lf 12684861589) (lf 3277117) (lf 12684861589) (lf 12684861589)) (node (lf 12416639129) (lf 138550679928886) (lf 12416639129) (lf 12416639129)) (lf 7449862223) (lf 62129722712165))) (node (node (node (lf 1220741) (lf 141303419314353) (lf 1220741) (lf 1220741)) (node (lf 819750800901554310) (lf 3375481) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 69823216672799) (lf 16643981414) (lf 69823216672799) (lf 69823216672799)) (lf 66526963769431)) (node (node (lf 10134659219) (lf 70927023841345) (lf 10134659219) (lf 10134659219)) (node (lf 11879686309) (lf 1105937) (lf 11879686309) (lf 11879686309)) (lf 8338874188302428700867) (lf 139103053766861)) (node (node (lf 119307280507029) (lf 3162391) (lf 119307280507029) (lf 119307280507029)) (node (lf 12550824083) (lf 16644186232) (lf 12550824083) (lf 12550824083)) (lf 58829979607107) (lf 57731273498697)) (node (node (lf 12819112095) (lf 3375433) (lf 12819112095) (lf 12819112095)) (node (lf 136901614182553) (lf 116561118134336) (lf 136901614182553) (lf 136901614182553)) (lf 62127843418185) (lf 132507057873069))) (node (node (node (lf 79791760605864921497911300) (lf 1024085) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 128104447402121) (lf 3383707) (lf 128104447402121) (lf 128104447402121)) (lf 140200551833759) (lf 136903762043081)) (node (node (lf 117108257235091) (lf 70926084087873) (lf 117108257235091) (lf 117108257235091)) (node (lf 91277957943850287122169894) (lf 14362001415) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 43435608825923) (lf 69825498701855)) (node (node (lf 10404224882845128286226) (lf 3277089) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1499191) (lf 128653061865496) (lf 1499191) (lf 1499191)) (lf 1053962173398221003) (lf 62129453998121)) (node (node (lf 87045020344130017658339344) (lf 3424599) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 103916399583387) (lf 13422608456) (lf 103916399583387) (lf 103916399583387)) (lf 14295916691) (lf 62129856897103))) (node (node (node (lf 1417349) (lf 8658067565) (lf 1417349) (lf 1417349)) (node (lf 58827831877675) (lf 11274616837) (lf 58827831877675) (lf 58827831877675)) (lf 96718788228421268288241696) (lf 1558297154291458074)) (node (node (lf 47830836371475) (lf 3187075) (lf 47830836371475) (lf 47830836371475)) (node (lf 62126769446959) (lf 16912449543) (lf 62126769446959) (lf 62126769446959)) (lf 963883583378350214) (lf 1144036915530088654)) (node (node (lf 1286173) (lf 3178801) (lf 1286173) (lf 1286173)) (node (lf 855785096552431766) (lf 131952670539816) (lf 855785096552431766) (lf 855785096552431766)) (lf 14027432133) (lf 1630363545428901930)) (node (node (lf 15235080355) (lf 3473761) (lf 15235080355) (lf 15235080355)) (node (lf 106115557187757) (lf 119861129461846) (lf 106115557187757) (lf 106115557187757)) (lf 121510599237781) (lf 140203907735727)))) (node (node (node (node (lf 1335431) (lf 111225898279994892218925104) (lf 1335431) (lf 1335431)) (node (lf 56628003266595) (lf 3539307) (lf 56628003266595) (lf 56628003266595)) (node (lf 69823350956091) (lf 16107044960) (lf 69823350956091) (lf 69823350956091)) (lf 122609976533143)) (node (node (lf 139273) (lf 1720444884026638398) (lf 139273) (lf 139273)) (node (lf 3288703019) (lf 835589) (lf 3288703019) (lf 3288703019)) (lf 5033730115) (lf 68725987057755)) (node (node (lf 1253401) (lf 3293453) (lf 1253401) (lf 1253401)) (node (lf 8855234388183685070992) (lf 14630469649) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 128107132035269) (lf 59930162274341)) (node (node (lf 1302559) (lf 3408193) (lf 1302559) (lf 1302559)) (node (lf 101717107875993) (lf 116560715481146) (lf 101717107875993) (lf 101717107875993)) (lf 16040730831) (lf 68726792478821))) (node (node (node (lf 73735) (lf 8892402629997261095088) (lf 73735) (lf 73735)) (node (lf 31338833174537) (lf 3473785) (lf 31338833174537) (lf 31338833174537)) (node (lf 140200686117051) (lf 136355146301546) (lf 140200686117051) (lf 140200686117051)) (lf 66526426882073)) (node (node (lf 10403111059) (lf 70927023743073) (lf 10403111059) (lf 10403111059)) (node (lf 15906218149) (lf 11274616839) (lf 15906218149) (lf 15906218149)) (lf 55530505183301) (lf 995415378645057692)) (node (node (lf 6789122479188201341064) (lf 3424537) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12685041829) (lf 17046839422) (lf 12685041829) (lf 12685041829)) (lf 12175328519692063694914) (lf 62129454243881)) (node (node (lf 14966579355) (lf 3490121) (lf 14966579355) (lf 14966579355)) (node (lf 34638710399003) (lf 12885721152) (lf 34638710399003) (lf 34638710399003)) (lf 101553901283135817486237712) (lf 139104396091565))) (node (node (node (lf 7379454313395251101828) (lf 13872528070709319761976) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 101716705222793) (lf 3506559) (lf 101716705222793) (lf 101716705222793)) (lf 9371810785588751483038) (lf 119311307448473)) (node (node (lf 10537345173) (lf 141304358969585) (lf 10537345173) (lf 10537345173)) (node (lf 16040468655) (lf 786439) (lf 16040468655) (lf 16040468655)) (lf 56630151028807) (lf 69825364451359)) (node (node (lf 102814874558611) (lf 3375401) (lf 102814874558611) (lf 102814874558611)) (node (lf 1396149973103861782) (lf 139648178307096) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 5436448843) (lf 132506789159081)) (node (node (lf 725166411895472272) (lf 3359067) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 855787295844221098) (lf 138551887888456) (lf 855787295844221098) (lf 855787295844221098)) (lf 14698569923) (lf 69826438324327))) (node (node (node (lf 1679533) (lf 141304224653533) (lf 1679533) (lf 1679533)) (node (lf 10994736874783114616866) (lf 12482723845) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 106115691421881) (lf 122610379350227)) (node (node (lf 84023517546408279781031942) (lf 3252619) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 62126769446953) (lf 10200743953) (lf 62126769446953) (lf 62126769446953)) (lf 48933166964805) (lf 1144036915261587614)) (node (node (lf 6241394717) (lf 3359031) (lf 6241394717) (lf 6241394717)) (node (lf 35737953558553) (lf 102266795671606) (lf 35737953558553) (lf 35737953558553)) (lf 15906480325) (lf 130307900334283)) (node (node (lf 1351717) (lf 3375461) (lf 1351717) (lf 1351717)) (node (lf 12685107357) (lf 128657222615126) (lf 12685107357) (lf 12685107357)) (lf 990910679573217428) (lf 1144046262788374702)))) (node (node (node (node (lf 1597603) (lf 141303419363561) (lf 1597603) (lf 1597603)) (node (lf 88859811120685952352403462) (lf 3375473) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 69823350956079) (lf 835684) (lf 69823350956079) (lf 69823350956079)) (lf 999917878962077846)) (node (node (lf 1187977) (lf 140203773386943) (lf 1187977) (lf 1187977)) (node (lf 4094042157) (lf 16107044869) (lf 4094042157) (lf 4094042157)) (lf 13624713411) (lf 68725987057749)) (node (node (lf 84626873552489231146975240) (lf 3244303) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1499315) (lf 819217) (lf 1499315) (lf 1499315)) (lf 7969930299079227113608) (lf 1612349146718330950)) (node (node (lf 6375612447) (lf 3522881) (lf 6375612447) (lf 6375612447)) (node (lf 12953526425) (lf 12483067962) (lf 12953526425) (lf 12953526425)) (lf 14966972615) (lf 62129722662989))) (node (node (node (lf 1122439) (lf 1859795) (lf 1122439) (lf 1122439)) (node (lf 89464347790445215167578120) (lf 3219847) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 140200686117039) (lf 138554572243056) (lf 140200686117039) (lf 140200686117039)) (lf 48933972287513)) (node (node (lf 14161240211) (lf 70926889590881) (lf 14161240211) (lf 14161240211)) (node (lf 3288719403) (lf 12482723847) (lf 3288719403) (lf 3288719403)) (lf 117111478853827) (lf 53332690034775)) (node (node (lf 7969822190145161576584) (lf 3162395) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12685090965) (lf 105563317338136) (lf 12685090965) (lf 12685090965)) (lf 129206375243971) (lf 66528037642341)) (node (node (lf 8191210140627843104918) (lf 3342667) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1414164371881811994) (lf 136352327729216) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 132505178579145) (lf 1135037413930401964))) (node (node (node (lf 630789) (lf 136904835801273) (lf 630789) (lf 630789)) (node (lf 6789194545579406164104) (lf 1089543) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 35738356162593) (lf 1117012018962432152)) (node (node (lf 7822122132367603810436) (lf 141304224751809) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12819226791) (lf 835591) (lf 12819226791) (lf 12819226791)) (lf 98530627489893313900199942) (lf 105785658223678075989245982)) (node (node (lf 120407194820755) (lf 3506473) (lf 120407194820755) (lf 120407194820755)) (node (lf 105015777091763) (lf 109962437656616) (lf 105015777091763) (lf 105015777091763)) (lf 6241787981) (lf 131957033337000)) (node (node (lf 1335331) (lf 3178845) (lf 1335331) (lf 1335331)) (node (lf 855786745484361882) (lf 14227865684) (lf 855786745484361882) (lf 855786745484361882)) (lf 51132995510293) (lf 69826438324271))) (node (node (node (lf 647185) (lf 140754468831452) (lf 647185) (lf 647185)) (node (lf 102815948431523) (lf 13422362629) (lf 102815948431523) (lf 102815948431523)) (lf 141300197744825) (lf 121510733373595)) (node (node (lf 100615985504407) (lf 3482023) (lf 100615985504407) (lf 100615985504407)) (node (lf 91882494649641645356941328) (lf 12214255633) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 57729259986953) (lf 70925010313297)) (node (node (lf 85837127663781805736280084) (lf 3506487) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 66524279136281) (lf 117659958689846) (lf 66524279136281) (lf 66524279136281)) (lf 5436465227) (lf 131407411962027)) (node (node (lf 95119098552483) (lf 3539301) (lf 95119098552483) (lf 95119098552483)) (node (lf 12953559213) (lf 139652339056726) (lf 12953559213) (lf 12953559213)) (lf 1761367) (lf 1974385))))) (node (node (node (node (node (lf 286739) (lf 62129856716849) (lf 286739) (lf 286739)) (node (lf 1368103) (lf 3506535) (lf 1368103) (lf 1368103)) (node (lf 16980091053) (lf 131956025983066) (lf 16980091053) (lf 16980091053)) (lf 1540282755446259734)) (node (node (lf 1302663) (lf 2089087) (lf 1302663) (lf 1302663)) (node (lf 129205167055019) (lf 14362386518) (lf 129205167055019) (lf 129205167055019)) (lf 7121298999747529801888) (lf 999920078253867162)) (node (node (lf 118209782145171) (lf 3211529) (lf 118209782145171) (lf 118209782145171)) (node (lf 132503030849705) (lf 12886089792) (lf 132503030849705) (lf 132503030849705)) (lf 99135754527527676485861384) (lf 106390194929471084095471648)) (node (node (lf 10805813397) (lf 3440955) (lf 10805813397) (lf 10805813397)) (node (lf 11511308765289750265880) (lf 128655075131446) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 6375989323) (lf 1062978719843958954))) (node (node (node (lf 303109) (lf 141303419347153) (lf 303109) (lf 303109)) (node (lf 783718705347707014) (lf 3506545) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 69823216705583) (lf 17046683748) (lf 69823216705583) (lf 69823216705583)) (lf 66526426882133)) (node (node (lf 1543675923) (lf 2105473) (lf 1543675923) (lf 1543675923)) (node (lf 11611234469) (lf 16912523388) (lf 11611234469) (lf 11611234469)) (lf 15235342531) (lf 121510733455565)) (node (node (lf 84628054252200188107194376) (lf 3490067) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12282388643) (lf 16107044881) (lf 12282388643) (lf 12282388643)) (lf 1663051) (lf 1908841)) (node (node (lf 86441664369572614550798358) (lf 3211591) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 106115288604825) (lf 138550948364346) (lf 106115288604825) (lf 106115288604825)) (lf 53331750412361) (lf 110016824881924623227781164))) (node (node (node (lf 40134926082057) (lf 991333) (lf 40134926082057) (lf 40134926082057)) (node (lf 128104447402149) (lf 3473789) (lf 128104447402149) (lf 128104447402149)) (lf 140200551866543) (lf 119311441764553)) (node (node (lf 10182981046450943836164) (lf 70926621089889) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 4228243495) (lf 13422878792) (lf 4228243495) (lf 4228243495)) (lf 954875284410613892) (lf 69825498701911)) (node (node (lf 50029859659795) (lf 3359007) (lf 50029859659795) (lf 50029859659795)) (node (lf 101167016476820) (lf 10201333784) (lf 101167016476820) (lf 101167016476820)) (lf 129207314768067) (lf 57731139051561)) (node (node (lf 53328528777241) (lf 3424597) (lf 53328528777241) (lf 53328528777241)) (node (lf 105016045559963) (lf 119860189937736) (lf 105016045559963) (lf 105016045559963)) (lf 14430150867) (lf 62129856929871))) (node (node (node (lf 1417361) (lf 1153058409375531192) (lf 1417361) (lf 1417361)) (node (lf 8560118009301034107016) (lf 1187973) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 70922862469153) (lf 51133398212635)) (node (node (lf 47830836387863) (lf 1157564758855909568) (lf 47830836387863) (lf 47830836387863)) (node (lf 62125695688749) (lf 16107233392) (lf 62125695688749) (lf 62125695688749)) (lf 118211393151171) (lf 140202699612319)) (node (node (lf 981886983952629915) (lf 3326251) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 855785096552530086) (lf 11275108392) (lf 855785096552530086) (lf 855785096552530086)) (lf 13758980293) (lf 61030076604459)) (node (node (lf 15235063971) (lf 3375457) (lf 15235063971) (lf 15235063971)) (node (lf 11658900734477227884572) (lf 136353669906516) (lf 11658900734477227884572) (lf 11658900734477227884572)) (lf 121510330785941) (lf 132507192090831)))) (node (node (node (node (lf 1335429) (lf 111225898279995991999184944) (lf 1335429) (lf 1335429)) (node (lf 56628003282983) (lf 3441003) (lf 56628003282983) (lf 56628003282983)) (node (lf 35738356244535) (lf 819296) (lf 35738356244535) (lf 35738356244535)) (lf 119311441649815)) (node (node (lf 1695903) (lf 1720445434923302974) (lf 1695903) (lf 1695903)) (node (lf 1053944579064430763) (lf 1089632) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 9445602264933327044768) (lf 1810525)) (node (node (lf 7896026202252887867526) (lf 3195149) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 132504104607917) (lf 14228267092) (lf 132504104607917) (lf 132504104607917)) (lf 128107668906183) (lf 15772442787)) (node (node (lf 14832345237) (lf 3309885) (lf 14832345237) (lf 14832345237)) (node (lf 16711622839) (lf 139650191573046) (lf 16711622839) (lf 16711622839)) (lf 14027448523) (lf 68727060930667))) (node (node (node (lf 1351813) (lf 141303419117745) (lf 1351813) (lf 1351813)) (node (lf 1384489) (lf 3408249) (lf 1384489) (lf 1384489)) (node (lf 106115691405495) (lf 16912449638) (lf 106115691405495) (lf 106115691405495)) (lf 53332287348761)) (node (node (lf 10403094675) (lf 70927023808625) (lf 10403094675) (lf 10403094675)) (node (lf 12685025453) (lf 1187975) (lf 12685025453) (lf 12685025453)) (lf 1613893) (lf 139103053766813)) (node (node (lf 101715631349909) (lf 3227927) (lf 101715631349909) (lf 101715631349909)) (node (lf 12685090995) (lf 16912449553) (lf 12685090995) (lf 12685090995)) (lf 12175256455500821782594) (lf 57731273498665)) (node (node (lf 14966595743) (lf 3408201) (lf 14966595743) (lf 14966595743)) (node (lf 9150449853405433495704) (lf 117660629778496) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 62128917192781) (lf 139104127639757))) (node (node (node (lf 110512261243017) (lf 827477) (lf 110512261243017) (lf 110512261243017)) (node (lf 97318121808009) (lf 3408255) (lf 97318121808009) (lf 97318121808009)) (lf 7084410014100092207262) (lf 119311441666201)) (node (node (lf 10537312403) (lf 141304359002361) (lf 10537312403) (lf 10537312403)) (node (lf 11879702699) (lf 14362402902) (lf 11879702699) (lf 11879702699)) (lf 47833655337027) (lf 69825364451415)) (node (node (lf 10404368998033204142098) (lf 3227941) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 31339772698647) (lf 131951596797976) (lf 31339772698647) (lf 31339772698647)) (lf 1053962173263995074) (lf 66527500509225)) (node (node (lf 106113677910173) (lf 3473751) (lf 106113677910173) (lf 106113677910173)) (node (lf 105015911276699) (lf 128656283091016) (lf 105015911276699) (lf 105015911276699)) (lf 14698602707) (lf 62129856897071))) (node (node (node (lf 1679493) (lf 8389501021) (lf 1679493) (lf 1679493)) (node (lf 58827831894059) (lf 11275378728) (lf 58827831894059) (lf 58827831894059)) (lf 96718788228421268288176160) (lf 12765570287955624935450)) (node (node (lf 47832446984211) (lf 3195139) (lf 47832446984211) (lf 47832446984211)) (node (lf 35737416605737) (lf 16912539772) (lf 35737416605737) (lf 35737416605737)) (lf 963883583311200390) (lf 1004422578034032798)) (node (node (lf 4093878299) (lf 3211569) (lf 4093878299) (lf 4093878299)) (node (lf 855784546461073558) (lf 136350717116456) (lf 855784546461073558) (lf 855784546461073558)) (lf 14832771277) (lf 131407546245347)) (node (node (lf 12013887651) (lf 3490145) (lf 12013887651) (lf 12013887651)) (node (lf 106115557187741) (lf 14362083414) (lf 106115557187741) (lf 106115557187741)) (lf 119311307415701) (lf 140203773485263)))) (node (node (node (node (lf 1597575) (lf 132507192107241) (lf 1597575) (lf 1597575)) (node (lf 56628540137507) (lf 3342701) (lf 56628540137507) (lf 56628540137507)) (node (lf 35738356211759) (lf 16643981408) (lf 35738356211759) (lf 35738356211759)) (lf 999917878962176198)) (node (node (lf 270353) (lf 141304358887647) (lf 270353) (lf 270353)) (node (lf 4094009387) (lf 1089638) (lf 4094009387) (lf 4094009387)) (lf 5033746499) (lf 53332555816989)) (node (node (lf 31338296188951) (lf 3326221) (lf 31338296188951) (lf 31338296188951)) (node (lf 8855301943827497320592) (lf 14630920282) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 128107668906181) (lf 6778560549)) (node (node (lf 2214846491) (lf 3440961) (lf 2214846491) (lf 2214846491)) (node (lf 136901614297257) (lf 117660227125306) (lf 136901614297257) (lf 136901614297257)) (lf 13893198023) (lf 59930565189709))) (node (node (node (lf 188423) (lf 9445818464107209818288) (lf 188423) (lf 188423)) (node (lf 57727112241161) (lf 3506553) (lf 57727112241161) (lf 57727112241161)) (node (lf 106115691372719) (lf 138554169589866) (lf 106115691372719) (lf 106115691372719)) (lf 53332287332425)) (node (node (lf 12013723795) (lf 70927023743041) (lf 12013723795) (lf 12013723795)) (node (lf 15906349229) (lf 11275395112) (lf 15906349229) (lf 15906349229)) (lf 55531042054213) (lf 1135028616763637916)) (node (node (lf 7969714099905612644488) (lf 3473689) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12685041813) (lf 92369177608216) (lf 12685041813) (lf 12685041813)) (lf 120410416455883) (lf 66527500755017)) (node (node (lf 12819095703) (lf 3162443) (lf 12819095703) (lf 12819095703)) (node (lf 33539064422427) (lf 12885737536) (lf 33539064422427) (lf 33539064422427)) (lf 114912858317001) (lf 1135039063399416012))) (node (node (node (lf 237585) (lf 141303956185305) (lf 237585) (lf 237585)) (node (lf 128105521225897) (lf 3539327) (lf 128105521225897) (lf 128105521225897)) (lf 9371810785588483047582) (lf 136903762026649)) (node (node (lf 117108525703317) (lf 141304358969537) (lf 117108525703317) (lf 117108525703317)) (node (lf 11745452199) (lf 1106016) (lf 11745452199) (lf 11745452199)) (lf 56630687899719) (lf 69825364418639)) (node (node (lf 120407060603027) (lf 3408169) (lf 120407060603027) (lf 120407060603027)) (node (lf 1396146674501730326) (lf 100066832859176) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 5167996997) (lf 136904835670185)) (node (node (lf 864779649745649808) (lf 3391835) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 855787295844221082) (lf 139651399532616) (lf 855787295844221082) (lf 855787295844221082)) (lf 14698569875) (lf 61030076833871))) (node (node (node (lf 918828892453732484) (lf 141304224653501) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 96218878664867) (lf 12483338298) (lf 96218878664867) (lf 96218878664867)) (lf 106115691421873) (lf 122610379350219)) (node (node (lf 87421443301523) (lf 3350935) (lf 87421443301523) (lf 87421443301523)) (node (lf 91880723694654925561987088) (lf 10201735192) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 40136939708425) (lf 53332689952801)) (node (node (lf 4093878293) (lf 3408183) (lf 4093878293) (lf 4093878293)) (node (lf 66524816023607) (lf 105565330604086) (lf 66524816023607) (lf 66524816023607)) (lf 15906611405) (lf 130307900334251)) (node (node (lf 55528088969251) (lf 3391845) (lf 55528088969251) (lf 55528088969251)) (node (lf 16980091067) (lf 131955757547606) (lf 16980091067) (lf 16980091067)) (lf 972894631594852500) (lf 1080995317913600174)))) (node (node (node (node (lf 873787397950718084) (lf 132507192074417) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 96218610196643) (lf 3408241) (lf 96218610196643) (lf 96218610196643)) (node (lf 69823350956063) (lf 15704342628) (lf 69823350956063) (lf 69823350956063)) (lf 999917328870719638)) (node (node (lf 1319057) (lf 140754603065566) (lf 1319057) (lf 1319057)) (node (lf 7315267629) (lf 16107217008) (lf 7315267629) (lf 7315267629)) (lf 14161584323) (lf 53332555767837)) (node (node (lf 84628054144109948558278664) (lf 3260687) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1532083) (lf 1187940) (lf 1532083) (lf 1532083)) (lf 8560226109437932765320) (lf 1612349146718330918)) (node (node (lf 4228112411) (lf 3547567) (lf 4228112411) (lf 4228112411)) (node (lf 16711688377) (lf 12483084346) (lf 16711688377) (lf 16711688377)) (lf 16040714439) (lf 62129722662957))) (node (node (node (lf 1237127) (lf 1859763) (lf 1237127) (lf 1237127)) (node (lf 89464347826474012186542088) (lf 3375485) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 140200686117023) (lf 139654083887216) (lf 140200686117023) (lf 140200686117023)) (lf 66526963769417)) (node (node (lf 7748434236364146507923) (lf 70926889590849) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3288719399) (lf 12483354682) (lf 3288719399) (lf 3288719399)) (lf 117111747289283) (lf 53332690034767)) (node (node (lf 7969822190145161560200) (lf 3195163) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12416491669) (lf 109961363914776) (lf 12416491669) (lf 12416491669)) (lf 129207314784459) (lf 62129454227529)) (node (node (lf 1318945) (lf 3178833) (lf 1318945) (lf 1318945)) (node (lf 11584834534455803985946) (lf 138551351017536) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 941365585509941392) (lf 1135039063399170220))) (node (node (node (lf 368669) (lf 140754200363224) (lf 368669) (lf 368669)) (node (lf 8560118009301034123428) (lf 1106053) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 35738222010417) (lf 1117012018828214424)) (node (node (lf 1237015) (lf 141304224686273) (lf 1237015) (lf 1237015)) (node (lf 16040452263) (lf 1106022) (lf 16040452263) (lf 16040452263)) (lf 98531217785703672605851654) (lf 122610245099727)) (node (node (lf 120409073901723) (lf 3522857) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015777091735) (lf 116559507521576) (lf 105015777091735) (lf 105015777091735)) (lf 7315529805) (lf 136355079848104)) (node (node (lf 2886000675) (lf 3342685) (lf 2886000675) (lf 2886000675)) (node (lf 1548349) (lf 14227898452) (lf 1548349) (lf 1548349)) (lf 12544200349672429617172) (lf 69826438291535))) (node (node (node (lf 9961593105864873607174) (lf 140754468831420) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129204227498147) (lf 13422862408) (lf 129204227498147) (lf 129204227498147)) (lf 141300197744801) (lf 122610245066955)) (node (node (lf 118208171548823) (lf 3514795) (lf 118208171548823) (lf 118208171548823)) (node (lf 97318524526761) (lf 12215001142) (lf 97318524526761) (lf 97318524526761)) (lf 99135754527527676485877828) (lf 70925010214945)) (node (node (lf 10805813403) (lf 3522871) (lf 10805813403) (lf 10805813403)) (node (lf 35737953443865) (lf 119858981978166) (lf 35737953443865) (lf 35737953443865)) (lf 5436465223) (lf 129207851638955)) (node (node (lf 11342749859) (lf 3359079) (lf 11342749859) (lf 11342749859)) (node (lf 12953559197) (lf 14630518874) (lf 12953559197) (lf 12953559197)) (lf 1540282755513507910) (lf 70926084202605))))) (node (node (node (node (node (lf 548899) (lf 62129722695729) (lf 548899) (lf 548899)) (node (lf 30239321546787) (lf 3539303) (lf 30239321546787) (lf 30239321546787)) (node (lf 16980091037) (lf 136354072559706) (lf 16980091037) (lf 16980091037)) (lf 122610110882003)) (node (node (lf 1433735) (lf 69826438225983) (lf 1433735) (lf 1433735)) (node (lf 129205167022243) (lf 14630469637) (lf 129205167022243) (lf 129205167022243)) (lf 9445602264933595545776) (lf 999920078253801626)) (node (node (lf 118209782210711) (lf 3227913) (lf 118209782210711) (lf 118209782210711)) (node (lf 132504104607919) (lf 13422362641) (lf 132504104607919) (lf 132504104607919)) (lf 114912455614661) (lf 106390194929471083827036192)) (node (node (lf 12684894365) (lf 3506491) (lf 12684894365) (lf 12684894365)) (node (lf 12953526455) (lf 131953610063926) (lf 12953526455) (lf 12953526455)) (lf 7449731147) (lf 1071985919098699946))) (node (node (node (lf 565253) (lf 141303419347121) (lf 565253) (lf 565253)) (node (lf 819747502366670982) (lf 3539313) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 69823216705567) (lf 15704342630) (lf 69823216705567) (lf 69823216705567)) (lf 48934106603545)) (node (node (lf 1812127763) (lf 70927023841393) (lf 1812127763) (lf 1812127763)) (node (lf 12684992683) (lf 17046683653) (lf 12684992683) (lf 12684992683)) (lf 14161633475) (lf 139103053766869)) (node (node (lf 88520954929301) (lf 3178773) (lf 88520954929301) (lf 88520954929301)) (node (lf 12282388627) (lf 16107315312) (lf 12282388627) (lf 12282388627)) (lf 58829979623499) (lf 62129454243941)) (node (node (lf 10805829787) (lf 3227975) (lf 10805829787) (lf 10805829787)) (node (lf 136902151184553) (lf 139650460008506) (lf 136902151184553) (lf 136902151184553)) (lf 62128917192783) (lf 139104396091627))) (node (node (node (lf 79790579942186610048679940) (lf 991317) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 128104984289447) (lf 3539325) (lf 128104984289447) (lf 128104984289447)) (lf 140200551866527) (lf 136903762043093)) (node (node (lf 10182981046451145187332) (lf 70926621089857) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 7449468967) (lf 14227767303) (lf 7449468967) (lf 7449468967)) (lf 954875284611965060) (lf 53332690001951)) (node (node (lf 50031738740763) (lf 3440927) (lf 50031738740763) (lf 50031738740763)) (node (lf 103366039732372) (lf 10201366552) (lf 103366039732372) (lf 103366039732372)) (lf 981897982156300482) (lf 66528037642313)) (node (node (lf 53330676293661) (lf 3359063) (lf 53330676293661) (lf 53330676293661)) (node (lf 103916399648939) (lf 13422559304) (lf 103916399648939) (lf 103916399648939)) (lf 14698586323) (lf 62129856929839))) (node (node (node (lf 1679505) (lf 1153058409375531192) (lf 1679505) (lf 1679505)) (node (lf 1400875) (lf 10200743941) (lf 1400875) (lf 1400875)) (lf 96716463925156082222497824) (lf 52232909840411)) (node (node (lf 47832447000599) (lf 1157563659344281792) (lf 47832447000599) (lf 47832447000599)) (node (lf 35737416622121) (lf 16643981319) (lf 35737416622121) (lf 35737416622121)) (lf 927851487757353094) (lf 140202699579599)) (node (node (lf 981886983818403986) (lf 3457325) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 855785096552530070) (lf 11275124776) (lf 855785096552530070) (lf 855785096552530070)) (lf 14832738507) (lf 1630363545496281162)) (node (node (lf 11476983971) (lf 3408225) (lf 11476983971) (lf 11476983971)) (node (lf 11658900736126696652828) (lf 138552693194836) (lf 11658900736126696652828) (lf 11658900736126696652828)) (lf 117112149942421) (lf 132507192090799)))) (node (node (node (node (lf 1597573) (lf 111225898279995991998988336) (lf 1597573) (lf 1597573)) (node (lf 56628540153895) (lf 3457387) (lf 56628540153895) (lf 56628540153895)) (node (lf 35738356244527) (lf 835680) (lf 35738356244527) (lf 35738356244527)) (lf 122609976631447)) (node (node (lf 1695919) (lf 14093889002892771967038) (lf 1695919) (lf 1695919)) (node (lf 1053944579064422562) (lf 819205) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 9445602263833815416992) (lf 53332555817045)) (node (node (lf 7896026205551489900678) (lf 3244301) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 132504104607913) (lf 14362001425) (lf 132504104607913) (lf 132504104607913)) (lf 119310502125705) (lf 128658095751330)) (node (node (lf 14832607389) (lf 3350935) (lf 14832607389) (lf 14832607389)) (node (lf 106115288719529) (lf 105565599039546) (lf 106115288719529) (lf 106115288719529)) (lf 14027448519) (lf 62129722712141))) (node (node (node (lf 1613957) (lf 9445818464107210014928) (lf 1613957) (lf 1613957)) (node (lf 26940786663461) (lf 3424633) (lf 26940786663461) (lf 26940786663461)) (node (lf 106115691405487) (lf 17046683750) (lf 106115691405487) (lf 106115691405487)) (lf 66526426882121)) (node (node (lf 12013707411) (lf 70927023808609) (lf 12013707411) (lf 12013707411)) (node (lf 15906250925) (lf 10200743943) (lf 15906250925) (lf 15906250925)) (lf 55530236715075) (lf 139103053717709)) (node (node (lf 119307817394325) (lf 3375385) (lf 119307817394325) (lf 119307817394325)) (node (lf 12416606373) (lf 16912621692) (lf 12416606373) (lf 12416606373)) (lf 12175328513094859710530) (lf 66528037642343)) (node (node (lf 10671579287) (lf 3424585) (lf 10671579287) (lf 10671579287)) (node (lf 1531963) (lf 119859653066816) (lf 1531963) (lf 1531963)) (lf 62128917192777) (lf 139104127639725))) (node (node (node (lf 6198790635083801870468) (lf 2039929) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128104984289445) (lf 3441023) (lf 128104984289445) (lf 128104984289445)) (lf 9371810785588751548590) (lf 136903762043033)) (node (node (lf 117108525670547) (lf 141304359002353) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879702695) (lf 14630469639) (lf 11879702695) (lf 11879702695)) (lf 56629748359235) (lf 52232909938719)) (node (node (lf 102815008792731) (lf 3162407) (lf 102815008792731) (lf 102815008792731)) (node (lf 34638307581975) (lf 136349643374616) (lf 34638307581975) (lf 34638307581975)) (lf 1053962173398212802) (lf 136905372803273)) (node (node (lf 106113677910169) (lf 3490135) (lf 106113677910169) (lf 106113677910169)) (node (lf 105015911211163) (lf 131954818023496) (lf 105015911211163) (lf 105015911211163)) (lf 14430134467) (lf 69826572574799))) (node (node (node (lf 1417373) (lf 8389500989) (lf 1417373) (lf 1417373)) (node (lf 58827831861283) (lf 12214255621) (lf 58827831861283) (lf 58827831861283)) (lf 96718788228421268019740704) (lf 1558296054712582170)) (node (node (lf 47832447049751) (lf 3219847) (lf 47832447049751) (lf 47832447049751)) (node (lf 62125695672361) (lf 17046683655) (lf 62125695672361) (lf 62125695672361)) (lf 1646665) (lf 1144036915530088606)) (node (node (lf 6241361947) (lf 3244337) (lf 6241361947) (lf 6241361947)) (node (lf 1515577) (lf 138549740404776) (lf 1515577) (lf 1515577)) (lf 15906513101) (lf 131407546245323)) (node (node (lf 15235113123) (lf 3514795) (lf 15235113123) (lf 15235113123)) (node (lf 139101174472891) (lf 14362116182) (lf 139101174472891) (lf 139101174472891)) (lf 121510330671253) (lf 140203773485231)))) (node (node (node (node (lf 1335443) (lf 141303419363565) (lf 1335443) (lf 1335443)) (node (lf 56628540203047) (lf 3285391) (lf 56628540203047) (lf 56628540203047)) (node (lf 35738356211743) (lf 16912449632) (lf 35738356211743) (lf 35738356211743)) (lf 999917878962176150)) (node (node (lf 401425) (lf 141304358887615) (lf 401425) (lf 401425)) (node (lf 7315234859) (lf 15704342533) (lf 7315234859) (lf 7315234859)) (lf 1450199766641705027) (lf 68725718605909)) (node (node (lf 48930482233367) (lf 3162383) (lf 48930482233367) (lf 48930482233367)) (node (lf 8855301943827497287824) (lf 786449) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 128106595131529) (lf 13134568226422339960868)) (node (node (lf 2214846487) (lf 3473729) (lf 2214846487) (lf 2214846487)) (node (lf 136901614297241) (lf 119859250413626) (lf 136901614297241) (lf 136901614297241)) (lf 14966972619) (lf 59930565189677))) (node (node (node (lf 319495) (lf 9445818464106941382832) (lf 319495) (lf 319495)) (node (lf 57727649128457) (lf 3539321) (lf 57727649128457) (lf 57727649128457)) (node (lf 106115691372703) (lf 139653681234026) (lf 106115691372703) (lf 106115691372703)) (lf 66526963769429)) (node (node (lf 14161207443) (lf 70927023611969) (lf 14161207443) (lf 14161207443)) (node (lf 8707709976289488486564) (lf 12214255623) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 97926090784102505085681668) (lf 1135028616360984732)) (node (node (lf 7969822190145161576596) (lf 3490073) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12013838485) (lf 100065759117336) (lf 12013838485) (lf 12013838485)) (lf 129206509478091) (lf 66527500754985)) (node (node (lf 14966579351) (lf 3195211) (lf 14966579351) (lf 14966579351)) (node (lf 11584834534455803985946) (lf 128655746220096) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 132505178595533) (lf 1135039063399415980))) (node (node (node (lf 368657) (lf 141303956185273) (lf 368657) (lf 368657)) (node (lf 128104984289417) (lf 57349) (lf 128104984289417) (lf 128104984289417)) (lf 9371806279240076607646) (lf 136903761928345)) (node (node (lf 14295441557) (lf 141304358904001) (lf 14295441557) (lf 14295441557)) (node (lf 12819226795) (lf 819207) (lf 12819226795) (lf 12819226795)) (lf 56630687883331) (lf 69825364418591)) (node (node (lf 120409073885339) (lf 3424553) (lf 120409073885339) (lf 120409073885339)) (node (lf 11437260579666835849238) (lf 102265856147496) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 6241755211) (lf 136355549880520)) (node (node (lf 864779649745617040) (lf 3440987) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 855787295844155546) (lf 117661971955796) (lf 855787295844155546) (lf 855787295844155546)) (lf 8043744303020015894674) (lf 61030076833839))) (node (node (node (lf 253969) (lf 141304224522429) (lf 253969) (lf 253969)) (node (lf 102816082665643) (lf 12885426181) (lf 102816082665643) (lf 102816082665643)) (lf 141300197744829) (lf 122610379350171)) (node (node (lf 100615582834835) (lf 3416479) (lf 100615582834835) (lf 100615582834835)) (node (lf 91882494582086001678942224) (lf 11274616849) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 48933703852103) (lf 70925010329633)) (node (node (lf 6241361941) (lf 3424567) (lf 6241361941) (lf 6241361941)) (node (lf 31339772715033) (lf 109963377180726) (lf 31339772715033) (lf 31339772715033)) (lf 8707854109071898132676) (lf 130307900137643)) (node (node (lf 55528357437477) (lf 3424613) (lf 55528357437477) (lf 55528357437477)) (node (lf 139100906021037) (lf 136353804124246) (lf 139100906021037) (lf 139100906021037)) (lf 990909030104334484) (lf 1144046262788145326)))) (node (node (node (node (lf 1089541) (lf 141303419347177) (lf 1089541) (lf 1089541)) (node (lf 100616656707747) (lf 3441009) (lf 100616656707747) (lf 100616656707747)) (node (lf 34638576148527) (lf 16107044964) (lf 34638576148527) (lf 34638576148527)) (lf 1777753)) (node (node (lf 1450129) (lf 140754603065534) (lf 1450129) (lf 1450129)) (node (lf 7315365933) (lf 16643981317) (lf 7315365933) (lf 7315365933)) (lf 15235326147) (lf 68725987057741)) (node (node (lf 84628054252200188107210772) (lf 3293455) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1466531) (lf 835601) (lf 1466531) (lf 1466531)) (lf 8560262138234951729288) (lf 1612345848116068390)) (node (node (lf 4228112407) (lf 3424579) (lf 4228112407) (lf 4228112407)) (node (lf 12416524441) (lf 128655343566906) (lf 12416524441) (lf 12416524441)) (lf 16040845519) (lf 68727060930637))) (node (node (node (lf 1368199) (lf 1728691) (lf 1368199) (lf 1368199)) (node (lf 89464347826477860678582280) (lf 3391869) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 105015911309487) (lf 138555109113976) (lf 105015911309487) (lf 105015911309487)) (lf 53332287234073)) (node (node (lf 1220629) (lf 70926889525345) (lf 1220629) (lf 1220629)) (node (lf 4228259887) (lf 12885426183) (lf 4228259887) (lf 4228259887)) (lf 117111747322053) (lf 69825498701915)) (node (node (lf 1269787) (lf 3244315) (lf 1269787) (lf 1269787)) (node (lf 12684927125) (lf 116558433779736) (lf 12684927125) (lf 12684927125)) (lf 120410416439491) (lf 62129454227497)) (node (node (lf 35736342749209) (lf 3211601) (lf 35736342749209) (lf 35736342749209)) (node (lf 1414163272302936090) (lf 139650862661696) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 1080978823360118928) (lf 1957999))) (node (node (node (lf 630829) (lf 140754200363192) (lf 630829) (lf 630829)) (node (lf 8560081976655523119240) (lf 139269) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 70922862567481) (lf 1794139)) (node (node (lf 30238247673875) (lf 141303956250817) (lf 30238247673875) (lf 30238247673875)) (node (lf 16040583343) (lf 15704342535) (lf 16040583343) (lf 16040583343)) (lf 113812943986883) (lf 140202699612375)) (node (node (lf 120409073868947) (lf 3162411) (lf 120409073868947) (lf 120409073868947)) (node (lf 101717107859607) (lf 117659019165736) (lf 101717107859607) (lf 101717107859607)) (lf 7315497029) (lf 1925227)) (node (node (lf 11208532131) (lf 3277151) (lf 11208532131) (lf 11208532131)) (node (lf 35738222026797) (lf 14227914836) (lf 35738222026797) (lf 35738222026797)) (lf 121510599237843) (lf 69826438291503))) (node (node (node (lf 1302673) (lf 140754468700348) (lf 1302673) (lf 1302673)) (node (lf 129205167038635) (lf 14227767301) (lf 129205167038635) (lf 129205167038635)) (lf 141300197728441) (lf 122610245066907)) (node (node (lf 118209782161559) (lf 3547567) (lf 118209782161559) (lf 118209782161559)) (node (lf 106114751783085) (lf 12482723857) (lf 106114751783085) (lf 106114751783085)) (lf 99135164195684672269221896) (lf 106390194929471084095537232)) (node (node (lf 10537361557) (lf 3178809) (lf 10537361557) (lf 10537361557)) (node (lf 66524816023593) (lf 12214599734) (lf 66524816023593) (lf 66524816023593)) (lf 6376005711) (lf 1071986469458690250)) (node (node (lf 11611185315) (lf 3408231) (lf 11611185315) (lf 11611185315)) (node (lf 16980123837) (lf 14630551642) (lf 16980123837) (lf 16980123837)) (lf 1540282755513507862) (lf 62129856946257))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 62129454063665) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 56627600613411) (lf 3359083) (lf 56627600613411) (lf 56627600613411)) (node (lf 9298023808194401632412) (lf 138553095848026) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 119311441748119)) (node (node (lf 1695879) (lf 1720445434923434078) (lf 1695879) (lf 1695879)) (node (lf 837765199746654370) (lf 14630821978) (lf 837765199746654370) (lf 837765199746654370)) (lf 9445602264933595545760) (lf 990912328639266970)) (node (node (lf 6715326495144419672198) (lf 3326217) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 106114751766697) (lf 13422960712) (lf 106114751766697) (lf 106114751766697)) (lf 128106595147973) (lf 106390194929469984315408416)) (node (node (lf 14832378013) (lf 3522875) (lf 14832378013) (lf 14832378013)) (node (lf 12416639145) (lf 136351656640566) (lf 12416639145) (lf 12416639145)) (lf 7449731143) (lf 1941613))) (node (node (node (lf 1122437) (lf 141303419314385) (lf 1122437) (lf 1122437)) (node (lf 819750800968704134) (lf 3252619) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 69823216672815) (lf 16107044966) (lf 69823216672815) (lf 69823216672815)) (lf 53332287348809)) (node (node (lf 1234000593027235859) (lf 70927023841377) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 15906218155) (lf 17046741118) (lf 15906218155) (lf 15906218155)) (lf 15235375299) (lf 121510733455517)) (node (node (lf 84122774184073) (lf 3227925) (lf 84122774184073) (lf 84122774184073)) (node (lf 12550824099) (lf 16643981329) (lf 12550824099) (lf 12550824099)) (lf 58829979639883) (lf 66527500755045)) (node (node (lf 10805829783) (lf 3342663) (lf 10805829783) (lf 10805829783)) (node (lf 136902151184537) (lf 109964048269376) (lf 136902151184537) (lf 136902151184537)) (lf 53331750395977) (lf 132507057873101))) (node (node (node (lf 79791760533807327459983364) (lf 1024101) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 128105521160359) (lf 3359103) (lf 128105521160359) (lf 128105521160359)) (lf 140200551833775) (lf 119311441764505)) (node (node (lf 10268876947) (lf 70926620958785) (lf 10268876947) (lf 10268876947)) (node (lf 7449600047) (lf 14228185172) (lf 7449600047) (lf 7449600047)) (lf 1630279) (lf 69825498701903)) (node (node (lf 50031738707987) (lf 3522847) (lf 50031738707987) (lf 50031738707987)) (node (lf 103366442385556) (lf 10201382936) (lf 103366442385556) (lf 103366442385556)) (lf 1053955576194228418) (lf 66528037642281)) (node (node (lf 53330676293657) (lf 3408215) (lf 53330676293657) (lf 53330676293657)) (node (lf 103916399648923) (lf 13422592072) (lf 103916399648923) (lf 103916399648923)) (lf 14295916739) (lf 69826572574823))) (node (node (node (lf 1286277) (lf 2072701) (lf 1286277) (lf 1286277)) (node (lf 32438613270563) (lf 10201636888) (lf 32438613270563) (lf 32438613270563)) (lf 96718788228421268288241712) (lf 1558297154291458122)) (node (node (lf 30238650327059) (lf 3162371) (lf 30238650327059) (lf 30238650327059)) (node (lf 62125695688745) (lf 16644104312) (lf 62125695688745) (lf 62125695688745)) (lf 963880284776317062) (lf 140202699579551)) (node (node (lf 981886983952621714) (lf 3522863) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 828762948696850582) (lf 128654135607336) (lf 828762948696850582) (lf 828762948696850582)) (lf 15906480331) (lf 1630363545496281130)) (node (node (lf 12013854883) (lf 3440993) (lf 12013854883) (lf 12013854883)) (node (lf 12953559227) (lf 139652204838996) (lf 12953559227) (lf 12953559227)) (lf 121510599237829) (lf 140203907735759)))) (node (node (node (node (lf 1204359) (lf 111225898279995991730552880) (lf 1204359) (lf 1204359)) (node (lf 30239724199971) (lf 3506539) (lf 30239724199971) (lf 30239724199971)) (node (lf 35738356244511) (lf 15704342624) (lf 35738356244511) (lf 35738356244511)) (lf 118211661586583)) (node (node (lf 927837191354318982) (lf 14093889002892771967038) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1417261) (lf 1089636) (lf 1417261) (lf 1417261)) (lf 1597507) (lf 53332555817037)) (node (node (lf 7896026205551422750854) (lf 3260685) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 7084346957107568115856) (lf 14362484822) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 128106595147913) (lf 7315693605)) (node (node (lf 8117414157133615939732) (lf 3375425) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 136902151184567) (lf 109963645616186) (lf 136902151184567) (lf 136902151184567)) (lf 14966989007) (lf 62129722712109))) (node (node (node (lf 1105927) (lf 9445818464107210014896) (lf 1105927) (lf 1105927)) (node (lf 26940786663433) (lf 3449251) (lf 26940786663433) (lf 26940786663433)) (node (lf 106115691405471) (lf 131957099724906) (lf 106115691405471) (lf 106115691405471)) (lf 48934106505241)) (node (node (lf 14161191059) (lf 70927023808577) (lf 14161191059) (lf 14161191059)) (node (lf 12684992677) (lf 10201653272) (lf 12684992677) (lf 12684992677)) (lf 46734412161093) (lf 139103053717661)) (node (node (lf 119307280490633) (lf 3408153) (lf 119307280490633) (lf 119307280490633)) (node (lf 12416606357) (lf 17046683665) (lf 12416606357) (lf 12416606357)) (lf 12175328519692063703115) (lf 62129454243913)) (node (node (lf 12819095707) (lf 3457353) (lf 12819095707) (lf 12819095707)) (node (lf 34638710399019) (lf 12885688384) (lf 34638710399019) (lf 34638710399019)) (lf 101553310987325458780586000) (lf 139104396091597))) (node (node (node (lf 7379382255801213173892) (lf 8121032793) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128104447385737) (lf 3473791) (lf 128104447385737) (lf 128104447385737)) (lf 9371810785588751548574) (lf 136903762026697)) (node (node (lf 14295408787) (lf 141304359002305) (lf 14295408787) (lf 14295408787)) (node (lf 12819243183) (lf 14630838362) (lf 12819243183) (lf 12819243183)) (lf 47834058006599) (lf 69825364451407)) (node (node (lf 120407194837147) (lf 3227943) (lf 120407194837147) (lf 120407194837147)) (node (lf 1396149973103861798) (lf 138548666662936) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 1679437) (lf 136905372803241)) (node (node (lf 106113677893785) (lf 3539287) (lf 106113677893785) (lf 106113677893785)) (node (lf 102816351084699) (lf 136352864600136) (lf 102816351084699) (lf 102816351084699)) (lf 14430134419) (lf 69826572574767))) (node (node (node (lf 1679517) (lf 14020102025498287898684) (lf 1679517) (lf 1679517)) (node (lf 10994520702001000833058) (lf 12214902838) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 96718788228420168508112928) (lf 1558297154224209946)) (node (node (lf 84022336846697872777953286) (lf 3227907) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 62126769446957) (lf 17046757502) (lf 62126769446957) (lf 62126769446957)) (lf 44535120453701) (lf 1144036915530023070)) (node (node (lf 4093911069) (lf 3309873) (lf 4093911069) (lf 4093911069)) (node (lf 35737953558569) (lf 139649252048936) (lf 35737953558569) (lf 35737953558569)) (lf 14832738501) (lf 131407546245291)) (node (node (lf 8338730055520019054755) (lf 3539297) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12685107373) (lf 14362132566) (lf 12685107373) (lf 12685107373)) (lf 990910679573217476) (lf 1144046262788374734)))) (node (node (node (node (lf 1597587) (lf 132507192107217) (lf 1597587) (lf 1597587)) (node (lf 88858040197222780681601030) (lf 3342703) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 69823350956087) (lf 17046683744) (lf 69823350956087) (lf 69823350956087)) (lf 972895731106496662)) (node (node (lf 663569) (lf 141304358756543) (lf 663569) (lf 663569)) (node (lf 3288703013) (lf 15704563818) (lf 3288703013) (lf 3288703013)) (lf 13356277955) (lf 53332555767885)) (node (node (lf 48932092846103) (lf 3211535) (lf 48932092846103) (lf 48932092846103)) (node (lf 8855301943827363070096) (lf 1187936) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 8560262142083443769540) (lf 61029808136231)) (node (node (lf 4228128799) (lf 3506497) (lf 4228128799) (lf 4228128799)) (node (lf 12953526441) (lf 12483035194) (lf 12953526441) (lf 12953526441)) (lf 16040714443) (lf 68727060930661))) (node (node (node (lf 581639) (lf 9445818463007429755056) (lf 581639) (lf 581639)) (node (lf 89464347826477860678582308) (lf 3187075) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 140200686117047) (lf 136355548954736) (lf 140200686117047) (lf 140200686117047)) (lf 53332287332377)) (node (node (lf 12013756563) (lf 70926889590897) (lf 12013756563) (lf 12013756563)) (node (lf 1433647) (lf 12214919222) (lf 1433647) (lf 1433647)) (lf 112713432342723) (lf 1826911)) (node (node (lf 7969822186296669536392) (lf 3522841) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12685090981) (lf 102264782405656) (lf 12685090981) (lf 12685090981)) (lf 120410282221763) (lf 57731273269289)) (node (node (lf 14966841503) (lf 3293515) (lf 14966841503) (lf 14966841503)) (node (lf 1414164371881812010) (lf 131954281152576) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 132505178595529) (lf 1080994218401956012))) (node (node (node (lf 630801) (lf 141303956054201) (lf 630801) (lf 630801)) (node (lf 128105521160329) (lf 1105925) (lf 128105521160329) (lf 128105521160329)) (lf 1581121) (lf 977398781112287384)) (node (node (lf 14295474325) (lf 141304224751857) (lf 14295474325) (lf 14295474325)) (node (lf 16040452267) (lf 1106020) (lf 16040452267) (lf 16040452267)) (lf 56630687948871) (lf 105784551419033653416149022)) (node (node (lf 102815008776339) (lf 3457321) (lf 102815008776339) (lf 102815008776339)) (node (lf 1396149973036613654) (lf 105564391079976) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 7315497035) (lf 136355549880488)) (node (node (lf 864779649611399312) (lf 3490139) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 846779546229620890) (lf 119860995244116) (lf 846779546229620890) (lf 846779546229620890)) (lf 1744981) (lf 69826438324303))) (node (node (node (lf 385041) (lf 139104127525053) (lf 385041) (lf 385041)) (node (lf 129204361732267) (lf 12885991488) (lf 129204361732267) (lf 129204361732267)) (lf 106115691389105) (lf 121510733439179)) (node (node (lf 118207768879251) (lf 3449251) (lf 118207768879251) (lf 118207768879251)) (node (lf 91882494649641645491191824) (lf 11275477032) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 44535120453641) (lf 53332555800657)) (node (node (lf 6241624093) (lf 3473719) (lf 6241624093) (lf 6241624093)) (node (lf 66524279136297) (lf 116560447045686) (lf 66524279136297) (lf 66524279136297)) (lf 1695823) (lf 131407411962059)) (node (node (lf 10773096719422698307588) (lf 3506533) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 139100906021021) (lf 138552827412566) (lf 139100906021021) (lf 139100906021021)) (lf 990910679573102740) (lf 1144045712696787118)))) (node (node (node (node (lf 73733) (lf 132507057856721) (lf 73733) (lf 73733)) (node (lf 100617059377319) (lf 3457393) (lf 100617059377319) (lf 100617059377319)) (node (lf 34638576148511) (lf 16643981412) (lf 34638576148511) (lf 34638576148511)) (lf 53332287348821)) (node (node (lf 1712273) (lf 140754602934462) (lf 1712273) (lf 1712273)) (node (lf 90673421238059478307651620) (lf 16644087928) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 13624729795) (lf 68725987057693)) (node (node (lf 84628054252196339615170568) (lf 3326223) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1466515) (lf 1187942) (lf 1466515) (lf 1466515)) (lf 8560262142083443769480) (lf 13208364209916567142438)) (node (node (lf 6375596055) (lf 3178821) (lf 6375596055) (lf 6375596055)) (node (lf 16711622825) (lf 131953878499386) (lf 16711622825) (lf 16711622825)) (lf 8781650092566125297862) (lf 68727060930605))) (node (node (node (lf 1630343) (lf 15168323762) (lf 1630343) (lf 1630343)) (node (lf 89464347826477860678565896) (lf 3416479) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 105015911309471) (lf 139654620758136) (lf 105015911309471) (lf 105015911309471)) (lf 66526963769369)) (node (node (lf 46731190542357) (lf 70926889525313) (lf 46731190542357) (lf 46731190542357)) (node (lf 7449485359) (lf 12886007872) (lf 7449485359) (lf 7449485359)) (lf 918844288368394372) (lf 53332690034719)) (node (node (lf 50029859676187) (lf 3277083) (lf 50029859676187) (lf 50029859676187)) (node (lf 103366442500260) (lf 117657945423896) (lf 103366442500260) (lf 103366442500260)) (lf 129206509461699) (lf 66527500738633)) (node (node (lf 53328528793625) (lf 3375445) (lf 53328528793625) (lf 53328528793625)) (node (lf 1414164371814563866) (lf 116561655005256) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 1080978823360086160) (lf 62129856929895))) (node (node (node (lf 9887797121271134814212) (lf 140754200232120) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8560118005452542083208) (lf 1187845) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 35738221944865) (lf 52233044189259)) (node (node (lf 47830433718291) (lf 1157564759124410560) (lf 47830433718291) (lf 47830433718291)) (node (lf 8781505959783715651750) (lf 15704580202) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 118210990497987) (lf 122610245099679)) (node (node (lf 837756402579759250) (lf 3260715) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 105015642841239) (lf 119858042454056) (lf 105015642841239) (lf 105015642841239)) (lf 7315628109) (lf 61030211084363)) (node (node (lf 11476967587) (lf 3318163) (lf 11476967587) (lf 11476967587)) (node (lf 35738222026781) (lf 128657088397396) (lf 35738222026781) (lf 35738222026781)) (lf 119311307530437) (lf 110621361574202983892762670))) (node (node (node (lf 1433745) (lf 139104060407996) (lf 1433745) (lf 1433745)) (node (lf 102816082649251) (lf 14228168788) (lf 102816082649251) (lf 102816082649251)) (lf 141300197695649) (lf 122610245001371)) (node (node (lf 100615985488019) (lf 3383707) (lf 100615985488019) (lf 100615985488019)) (node (lf 132503030849709) (lf 12483436602) (lf 132503030849709) (lf 132503030849709)) (lf 99135754527523827993837576) (lf 106389051217826615441096736)) (node (node (lf 12684861595) (lf 3359035) (lf 12684861595) (lf 12684861595)) (node (lf 66524816023577) (lf 12214632502) (lf 66524816023577) (lf 66524816023577)) (lf 7449747535) (lf 1071986469458690218)) (node (node (lf 11611218085) (lf 3424615) (lf 11611218085) (lf 11611218085)) (node (lf 139101174472877) (lf 14630568026) (lf 139101174472877) (lf 139101174472877)) (lf 1540279456911376406) (lf 62129856946225))))))
set_option maxRecDepth 524288 in
private def p2195390 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x2a4453c8a9909a636fe3e387189b7b1c8c1018753152229e46ddc4d30e3936e61b681111a8326a418c8ccf1a7e3524219885d0e46350466cca9114ae009400f801d044600540ee833f06860fec06c864f19b135063918025003e1d4c6a04d079a0e22226aeca7511b235726dbc7c70e4a1c6a6dac4d30bf536ce2158d4a9b63009400f8ccf0716080c42e87231a8a35026d7c32108820f4a6d6c6c3111536ae3158a889b53102469f4da7910e369667f89e29a272274689889e9b470b640474da193861c1c6cfc8f713cd35ee6bd8d3e9b3b22b436387050aff15fc4434d458046007c39187531a89366e1cd885e9ae3009400f87231ae2140c2d68a989b0b19246c24d998c8a351a4f9ca3f13e535ce3d880729ad32a441068a691ae60e94430493593da24d2690c021003e048c690892c9acf35a454e88a31ace23445508a99151218f431b85a514f229f46698cbf098e1adc36e8a91150a1f2434887030e42365e66489e29b2b35a454e861d0046007c42d8a890e4618f453c874d0ea62a6453488c91a8708ec17889571a8611b26c9c74d10b5364627284970bdd363e3e887209b1b2a2431b8a7d197e1adc4458d8b949a23dc4ba834e9b1325c46c3ca49131d360e30e8d829b0b35cc42d4d8390b635cc6c0ca791aff18f45444d7d91ee28b249cca37127135ee30e88970c2a170c53e8d798c6e2a226bbca2d145e264a6bac98f0d6e35426b8c74f1ae22a426b9ca910ea635c61068a689adf23d450487689adb29a46b5c7531a0935a631f8a889acf232c544863f1539359644585891111358e20b834e9ac30c6c1e949178d7a01ec0a58917127728e449d4d5f86420fb41e94d5d9ab62a826a0cd4114f1356e4238a8c9ab31d3c54c4d57871e236442e801d07fa0c64667833f091a077412182a9040135561fe887c9aa717ec2c388869aa323fc523888a9a9f0ff41c284869a9b0fcc1e94d4b86420d926a4c38b10bd351e53e884b1519351611d8a689a8723e44ca4d4189fe134c5484d3f86320e2c1b24d3d91f2255a69dc6db0a821a2268bc4bb0bdd338e3568878947b28fc51e47fd909229f237ac023003e0d3c4b888ff12a21bd45348ce304751bd61a7897711f228044b888ff13e226a40128023003e345c38d8ce114ea0e9437a87530e9e29e45468a990a061ff438a4d358c8a2182699cd331a6934e61c78a57003a0c646678d2305b2088c00a81dd067e0d0c1fd847501b234de322885e9a6b06ec52b8a89038e29d41c788d3086e0d941b4848b06460b341114d33872606ec54481c714ea234c21b83690916091442e4ce38e461cc439b8a9914f2192442d88dd19c534c62e186169a5f1c8c3988737153229e44688d2d8c92216a695c43118d134a64568d278d7a222a692c6b70c29348e18c838506c9348647f8971069d347e186848c9a3b080c68dc0db1a1d34661d2830d04c1345e3918ce114ea0e9442e886111ba192454c872f14f1345636e889e9a271b9c3f4808e9a230ffc0394d0f86320e1c1b34d0d91b2217a685c4c70c2d342651f89c08deb009400f886110ba192446988dd151229e45528a990b5a1f1c28186f51a0f33fc4d44d05873e2182681c8ab0f8e21444448d01945233fe5248a4699fb28b467dca2f143933e636e861a99ef134438c4cf58406333a4a7ca27129d33ce46c8cf1871e2172677c39b10b925fe47f897e99db297c52b838f06d210d4219808e99d7233c43c4ce989fe339e47d89b099af335c54e4ce589ae17ec2c4871899c729d4670c1c71511337e4e48a2f149933761cd88dd10b91bd644488910dea2a2266dca271349336653c84d309fd335e4218a8c99ab1f444444cd38b86190c30b4cd187fa1232667c31907160d9a666c8cf19970ff443d495f927e28544af4cc9949227ea663c56f00e5331606a83a111b221d435786ad06820d1c039883d063e0c740ff85f3003612e402881370276069c0e94cc3819e17c2660c3f900e5329e2b28ca6997f170c3228614997b0ae41374cbb936628dc4cf4cb38b3632ca65cc2850f0932de3c48766996b1e443b24a079492281a659c2dd011d32c6468889a995f159c1538072995b159c3434cab846e32a64fd8a4912a1329e2b38878994b20f41e38682994709d41ea4ca1888a110c0474c9f8fce233444d4c9d81da03ac6324c9b869e1c6c64cc977192f28845004c95888a1b9c4504c9387a606dc3414c9182ba1a0a647c4c70b3d32360728350991708341a74c898ee620fa643c6a900e532161fb8c6c99071dfc3c282b30ace01ca640c8cb113d31fe48b890b80be23b6476890a98fb1efc6064c7b8f7e1c6a473c8e7000d31e638485430f0531de003805f11ce28dc4844c75869e31ce5148c71949225c2637c9fb0e3131b63d687ab00e531ae2a086e10d0131a618d83e707a5319e210888898cb084c10a8c63800e01ec4758a39122d318648b807a98bf127424c877c98bb17342e7801a98b721c42fa4c59819e17ca62bc83d0b8e172406a801b18ab07ec1a14c5381aa17ca628cb73189f0df45a94c4d989a2fac31d8bc0989b18a43168bc498970db419f4c49988e307c6148725186d311e6238c190e5a3072623c7270e72309a31acbed0c52302a311cc470c462f543148bd88c4718d43118bea988f2f8c5fa861f18253116421884517b5310e0af800900e5) (ReplayFast.packedGroup 6 0x23c40e38d5c91e3228c010801f024624b447f8a4711e229d44698aa51b5236b2478c01f0042048c49888f7132624b447f8a471a7e228c20484691b5a2a94465844115420f8453847fd92a208ea11cc15d0d110456540800101b6045408982391b321be61b6885e847308e43228649151229f453c87fd14ea0dc437c8da914d91ff645180250042236446e87fc8df308e4544864514fa192453c88f1154a1be454848f19146009401088cb11a21ff65508a990d3216b437dcda10bb51be645184fd1532235c6b644fd804a007c2d6872f0f8e341c281423991460094010823914ea236446988dd15122a845528a9909fa29f434c85db138223d44f287010d6e1af447844fd847229d41b68025003e170c65f86170d6e2184263872309fa29e42d684ff0e0a367c4d644fd82221d4c53483751a7229b211cca5f14ae00741b8837b14da29a469f8ccf043e087462e86170c2a16640db808e822b2a0400080db004a008400f8115047219143248a8914fa29e427e84090df229d40e386f50246345455246f98df2270447a86fb1af11be601280210ff91bd62048d7a89fb192453c864514fa2a2427e8aa50dea29d4012802119521be42ed89c111ea1bec6998a6c8df733bc4d58953004a008c00f87231ae208ec2818a690b5a356227eca890c8a29f43248a790dea29d40128021003e13f465486f90df6176c4e088f51356140c3918cee89fb2a243228a7d0c9229e437a8a75004a008400f8ca90df2176c4df89c111fe23d452389ab11161adc37986bd09fa2a1426385cb0c3532a60128021003e048c49788f513821ff62ed86f98d161a646aa8aa08deb0094010801f038e1ff409188b5125e24cc55288f511f227044d785db0d1a1be454284fd0b961b746b34239822a08e46cd8a7484730454540800101b60094010801f047229f437a840919522a9454481c70246345649788f51382176c3468d15150932a60008a81022a1bd420b89a59a9229b237ac85f07160e7c5368a691522083437a8d208ffb0094010801f038e048c497893111ea23dc4e089930bb611a4345869907b621f455042398042007c11c88f9126632a211cc85b0e46170c30b84c7004a007c4ab89af09fe29e46a48d451b0a29b208aca810002036c0128021003e228c08a87fd0c8a192442b8a8914fa29e44d28a7511b2234c46e8aa1154a08e454c49a588120094010801f038e048c49788f51382176c34c8aa111962a94208841714e2352c53647fd9502000406d8d7f14ea236455087fd11ba2a644698aa51512228c52b8025003e170c65f86170d6e131c2cc89a514f216b427e89ad11ee279c37e868b1b2135fe4518a810002036c0128021003e35fc55288cb15122a840e38123125e24c447a88f71382279c6c08cbf14fa1a642ed4d818d6e1b743808691150935fe08a840901b635ee20b8d799a7e29b2676c7db110d04564518a810002036c0128021003e33b453a88d911a623745448aa1154a2a6408a86450c9229f453c82398d3216b42ed89c111ea26ac4f284fd0dfa131c35b86bd1b8a186a08ac0250042007c08a8a790b5a08e453e86990bb6270447a89ab13ca13f437e84c70d6e186211cc5ad004a007c2e18cbf0c2e1adc26384fd1aa226a208ac7fd197e334c35b85991116291c52688ff11ee25444ba8239022a29b2676c8a31502000406d80250042007c67686450c922a2453e8a79038e048c4978931126623d447b88f91382279c4d785db0d321a345508a8511ae172c54c85ad0e0a13f435b8d67898e186a676c8a300020094010801f19da2a944688a891532071c0918931126623dc47c8993135e11b41788a691a0a35ac3918a790b5a140a676ca810002036c6768a7d1146359c5444d6d90922a826b4c38b10c1359e0128021003e071c091892d125e23fc47a8a471382176c3468a850b9618546a1c6b7111533b6540800101b633b465f4d2f892e1392676c6b71146008400f888b148e23fc4968ca999c2048a000cdab0001295652a8a348003000466b4a558476256e47e895a80032a0408b861d01b6000453a8a551b3529763e3872094ab187445188d311ba35fc6bc8aa5153229e453e89a599a6138465f8a91098e1adc3e38887148e293447f88f712a227fc11c8a6d1ad21c7c6a2873110c20e945344239871e33b443082031a8904566b4834e800300045368115047125565178954847318746a44115800229b45408117022a036c6d4823891e3371430a4239847235ec552434d836e0b6422842398632333c1c5861d10c21c8c10188a314ae008c00f801d1b0229a411d895112aa23fc47b8a471326222c23486b707b6185419f81dd18b90006540861d01b6297c52b800111e210241a68417154a227c44e8a910dce1b94544808f0c7a18dc3f48a7914fa2a6466984c710b608e43a98a6891e3045c08a8d831b2900060708a81022e045430e80db14ba000452a8d43069a105c2098aa51ace234403d8a9115122a6448c863d11e229e44d284d91ada08e6011801f1a5e0bc411c8ca90e39350e451861d1b1a2a944688a9115122a6431e8a791ada008c00f8d2f041a350a6c6ca911b0229a4451820d1b19360630e8d6b1b0137162e58a849b871ebc6b94dbd86da009400f837b14d2333c42e8a910e461d4c53c8ce99b7a134c6748a029b83217439187530e9e)) (q (ReplayFast.packedGroup 6 0x5400b870c9c83128c24e851a9b3f210c58d4a2d9b3e28b271fc2f1047938f61d0813a9c771bd45144e39961638de4258b1a9c6b01f403080b902c138ce07285fc9c6301f455580b5021138be47f89c50bf938b642f847100fe01f41f98d49089538ae04f809d0fc21e944194e29873e0e6c57b8b031192389e178880a9c4b078c41f4e238f82221a710c5d302bd338645a8ce09c3f1a943404e1d87260d9a4abc95715e637943298df29c370f6c43f495792ae3812709c39f10b9255e4ab8e131086212c5948b0b119617a443e4e198e46382c58f4e1392ae384c43e85e91bc9385e0e389a49c2b228c4434e1392ae019403180611c2638443db887f0bd21ac2709c8a316422cc44ab81110c3a020403f806500c601845318b1710862ca446b88d9164a1edc58187c110fe071c34585e901b2005400b80af063e02ac144854707ae1a2457f86b70e0236946e04e1191ae37ca707c5470d11349e2088d269c1b233443d495792ae37ca6f6c8cd10f1255e4ab8dec9b9b1c3441f4957962e044470285f9017a01f4555806110962c2c19e8339019e0fcc1fe85e902be04244ab8b029333294c23488fd91fa26624abc1c710962c2c3278b070e2618746e68af712ae1adc35c8db91625373604e809900ca018c1318dcd10a61edc43c49578e86010c1bd8123125a24cc47f88f9138a255c2fe823b01ca080c6678afa9c17134c704c7d10e31381e36188869c0b211c5964e0387160c6419f4e01962e23246ffc5ad101137f646485ad102137ee3248b070e522c7a6fcc7d10e3537de1c2848c9beb0e0442847138e2637ce4218b289ba7374c27f4df181ca37be20583509bcf1a2c6e9c4ab0be931ce106871c935f31cc1a847139ba62bdc0f887131bce26bc6f6cb0f1bd719146f2c84b161526be30e884b1616193c3298b07162e2bcc3a18043108e2cb46f580bd0bd237b419f83fd16060dec0e38123126623e44d78de509fd37b60328063066621fc43e88d70f6d37ae1a3834307fa0fcc18c8b0315fe2bec1bd81c7081603941a881211bd325c4524892c9bcf212c6f38b0b0c8a2c3a6f3c3a115e60e6c581838b15f60db430e80e510962c2c3278b07162e010c0e38121125a23fc4e285ff1bcb134c58f4de386ce20fc0f482229bc3232c43c4cfb99f624c26e9cdd3163d23ae51c88ea9bbf071c2374ddd838a31fe63f807a9bb703942ff4dd981ca0d4a6e9cb211ba62c943df872503e2187404e80991086212c3898b2916160e7c327864504b22c1c5878b170406134c2d6871b12a613ea6ebc4d30b5a37564048a1918df29246374dd383e237326e8c7690ece155c2954dcf838210542364dcd813a02644218b290e9e0e7c13149099212017a474c6b70d7a23a26e5c727163d23a63408b1291cf23a44734dc99b6a2c7a69dc5cb1a75371e134826d0cd2199c6e2c141028e14a42928c769b8322cc208888c936728dc4d94dbd8932158c261435d83ba0d741a14db98b8a1a0a671c8db1b6234443d78ce29b6321f443d86af1b8536ae05981069a2310046884da9871a0d8a6d0c7f91891366665385449b2b226c44f843b196536462b784c29b1b36345b48b590e5e2d926c6cd8d0e921cdc6134d8d979a1cc45e44d85807600fc30d8aca9b072f4c3a18c229b032c944588b309aff29ec39b8a929af70ffc3d887af190e01cc6bcc40110f90ffe43c887b07fe321a6b9c043024535c65fc864517cd35b66b38bc90e862d926b3c7290e562d62643c6ab190d357621b889e9ab70ff41a04d318c8e34c26acc1870ae635ca6abc5ed0a41352e10d825e9a8f08741b34d45907a0d926a0ca21135d34e62108dac952b2a543c88a8c9a6721f443d8341031631b2690c3a110b9347e10183669a2b23fc4e285fa89fb13f454e4d078fc232c2670c6c319b3105c44544fd8002299427e8a5f0ca6351a662c6c31b5a32a666f85fa98af28bc4e44a5f8742217a27ecca90002299406d88a319b2297c329865514fa29e454488491542235c46588d915322a9427e8a7494bf351c0008a650742036c52f8a57003a035409b8ce100a2315c5468cc50be133a61d0886099b3000453283a101b6187466c8a7d01aa04dc6708a790c4e2a22670c3a110c2035452f8a57003a145454685f7198b211c6628aa099b3187c54446f59492271227eca910dea13f266bc2f1047d32a6540800114ca356c5508d470742193442f8a5f14ae007406a85c3198a17c24f0c2030e3d27063d889bf880621ea4acc405080625622bfc4d30e3115f62be857e936317b41a249ab872e347a4acc7af00e5247e180848291e70c6c1f3833e8003000466b48f193c2045603d88f3123d000606d811501ca29b4478836d000225646de8a751b7223fc5238111151234fc21b8aa5086a102418c8a5f1b5a229c55083fd1aae0d040c181d0934b16b4382495992b234fc5488a890812228c6ad8aa111ae232c54c8aa509fa29e43278d4692b30db44308a571a7e333c18c82d912b229a41bd8a7508ea0cfc0ee822292b31c8c012801f1ad629e46748a9092a727ec52489a891e304540728a6d01b6000447889a512a629d41c7885d0e46007c08880231a46333c18c8d41086e10cc10188ff154a27ec6e08a690476256447d89b119b1254e6708021003e048c49988f912ae26bc6d848f58d7219a2478ca8914da) (ReplayFast.packedGroup 6 0x27d2030c0611d1e1a9471c4ee9949a24c651789309dcf3adc5274ee591b23342771c8d310bd3b8646e8d9a9cdf1dec34449ad945e26b24bdc99b12f539b63bd83d89ccf02dc0af40619636379458d80611be5397664b89ca9c8f027c04c8aab0102147c29084b909d538a668088869b03027c04e87bd0fa220cc3d28b20948f0fcc22540619d1e2c5c6c083590d1601845238b31113e216c44d8e2910263972714cb251c5223247234e299136227c3de8e290f0e3976716887a9c532c7c592885b0e46217c72e8e67145e28747144e6793fe352472f8afa9cbb2c943918b070eb216b41d283a910122c0c5798a1f038e18f451089e90e0d392e76a89949913371c3b34a479d1e2c5c58986bd110601846c0868b19122c947338b1f1cde2c0c45a8887149a291c5178a4913fe278c7258e5d15f63b8442f4e4b813e027403f80811cda392c41b4e5d8e461d3c72e4ee1872a216c579874d038e2c1c31e87009cdf01846688e8e9ccf027c04e87bd10661e9458f87d1164132266448e4799a22c0a644c8b116261af464483db1a922bec20b8cd9148e29244c7885f06da11a423381c705e22bcc1d48af699131fe458986bd1636018c032887b0f0e1edc7238409082e10447378afb15fe38d41908c8907a1391e458809f01322c7c39287c71aae222c2638a4f1442287c404880b0b5a0bc458389eb95ee1d4c28f40619d1e2c5c58d8d8116260d6445188751196235c46c8b31164a2c0c35e89eb161e170c0308613098e2c7c6abc7251b7e394444549eb9dc23a3c58b8b1311962cc435e88d91606235c59288751146360404f809b01321a2c4f58e67149a292c5238a2f147e29244e489d3131e19a409e8e6f1cae2c1c72384c70c0617ec06d862b15e604e409988551aad391e451809f0136026428c851f0bda1d4c57b82f108da215409d8e469caf189c72b4e6796261af473349eb8d7a27aa770ce8f162e2c4c4658b310d7a236458188d7164a21d44518d8106b21a2c1b68ee1161e3b8c7728b070c4e16b437e89eb93ca27ac51f89ed13a629443348dad027a39ba772c36d013e026c04c85190a3e17b43a9813b15ee0dec5794ee39636131c58f87250f8e23dc6df4ee18b86018430988610e46131c58986bd1116293451789ff1db93b7e6be88509dbb36fc58f4edb8c822142737c409082e10447374e3b9c762142030c40900fa018420b841115f62bfc19083d302c238d405886149db31f0476bce951c453b565108a1e9da71cbc2bf4ed18e5e3b3e3138ecd89a616b427d4ecb9d023a5c2fd4ec9863e20fa763c5c30c253b1620888889d871f1c2698ec19952221a75fc0e506e238cc20b8ebd9c8a0d42668c09d01360e6c6684eb5802a00642ea4e1986a232741a74919923201ea6c0cb1300c2019435886b3162e18741ac868b1b3e2ca43278645160e2c3c35c8eb51b02235c598861d013e027458f84d30bf6272c4e68a2113da28045288ebd1cda20cc3d28e1916413af646b8b31013e027404d807f01021ef43fb888711221e9445a8409106e2c0c6e4c8590915360635c8b251b0216b437e89e7145e27246e44eb58c8a2c3c3278b070c3a232c75a889a9d77134c75cc5fb13963ade5108a010e313ad63de8b1f09a617ec4e58a2114021c643948b1a9d671d2c4284eb1863220fa757cda50e013ab60e388c70e023aae51688509d53233c6ae4ea793da27aa752c07d1556035406781069d470c6c41f4ea186360f4274fc4b90ea938be06d8e2f13c53a1604d80990742194c7424e9d838e38cc74dce970e013a661c7848a9d2f1bd44f143599d1e0d6471c808100fa1a943754e9590123a4e5238e9194922862742c0d502750d661ac8e851d1f2cb4746c84716353a2e42d8861071e2382744c09b013203f4743c39502713a1671c808100fa1a943774e838f7e1c62740c8c30b5a18ec37e4d0b81b6342a47fc40911390d661ac8b2500c2019436e86b31c722c5c6cf8b291196191442f885b06da1c8c58d839f14be0e2c6cd8af715e62bec58181c7119223fc58f48fb91f627aa47fc2f1041a25c447f8951131e286411b846d0e1e102473f880a92e325c44fd834f0e36102473fc7bd113939d6067834486b3018403286dd0d6638e404f809d119a0d6470688371cea39f66cf8b289cf703f46984e758b8619143a68e7510bd0d6658d83591be539e606a83aa9c8f071c579435980c2019436e86b3119a38ac71c85c30c8a216c4098e4706b139d60328a6306560ce441f85f3093a12fa1acc85b163e1d3c57b874d0e46217c1b6807f00fa2aac44e840906b22bec225820d1cea185c52f831b020e39de721883e9ceb2c7c263871d11f3280447c8977069d0d660408aab06b60d6430b883f09461392723c0650dba018435988cd013e027404d8e47106621dc2468d9f07362ca2723c6dd00c2019435988cd013a026c44c8e469ce71de41ec4e718c9a297a737caff15f60c841e94e6d813e027441a8871106139ae3fb88309cd31f1c44348f793fe23dc52688869ccf39244434e658fea1df2731c64910c139860e387009cbf1c8c3a98e5d95ee396e106871a9cb318cc72bc5ad0df9395645984171b163362729ca4d12eb28bc4ba4e51949a393e51789fe9c9b10844484e4b8f4a1fda724c7c7163d391e1fe848891f737f447d8a229c8b27344f689789c87))) (q (q (ReplayFast.packedGroup 6 0x3af42b981ff00e534ce18d8d329f133a4c4444f879ec62f941f68d5909193e1620488889f0715042cf4f819b4a1c12506ca2114193dfe67f88869efb012c09d4f7b8eea1a1a7bcca2b141328fc5044f7797b61c945ee417b82f6121a7bac1b107a5356643d8d5910f93dce3d387a900e53dc613e83d0922b245403d4f6f854e0a227b6c2c7058a0d3a488c05f13be24427b5c6cb0bf53da63488bd69ecf3d8c5f24f65905e15b441a4f63908e2f6a7b0c8a50b5a3a547034f5f8e0a287e50f8a2113d13d766a0850091d723ac0034f5b8d6e186a476c2f300be23b44b54f59857a0aec1a74f5787da21ea7aac7531ea719544324f518ea621727a7c78917bd3cf679e8bda9e9b1684263851e83cf079c0f283d09e973a4c4054f498096195409c4f478d161c027a2c0e516793d0e66f8e329e8319544304f3f85460f4279ec843108e2f8c46c8be49e77084c38d48638ea619244314f398fa2221a79bc28507a13cd626f86129e671b744504f318b9620fa795c4c71e553cbe0d2817b03a13cb678f8be29e57168428c4f298e9e21724e4ca2f139217f2748c80913f73a444fd4e638ea6398a4ffca4d0f8e1c944ff4f258ea62182791c53f09513c7e4218bda9e3728f450d4f1987b20f440bf8c828f6b01ec48a89008f671ecc03887b49cef02e473b4f158f8e2f724ffca2f13fe1c6a789c73d1c4d3c3e21083b89e1b319c4448ef988222dca75ec06f00da1eda706c5c50d4a21f46dc8deb8d020acc0bf8ca700e5361e0728ebd1a25113e0d981b7197d11362278089089927161b881c71c6611a46c389c49b0b1b544454d459d2a319a689c0e50c5e17fa668cee7111132864ff8a2f149a222262ec11f023a071c5b080431789291e16b828894031abc356807292e31b04382857b0bf511f623e847506c525461ca80fd12e204e4287895110bd25c60c181d3035606a46a2861492a3185c30c883d06ca0d9c44b834c903f06dc22848178b5a1efc397878b101113be1a1833f03120362231c56d0b750a2e4688cd1051600ec01e8083010a296c66784ef0ffa36c423147fd87fa291a277c28b15b600ec01e8ccf156e23447938ab3041a364c5618737113a1ef438d8a01144225dc27788131c1a0ff41f98abf15761bfe1b784f188160d3a277c8d10516216c32284639bd62b1a145cf1519a223446898f1511a2364c668828b0fd20b3c786874f05160b3c3f488d119a2226c78a8d931e1a207c41986b7088e10e415b8ca1081236143fe84631526370c2028db11e39118e4688cd11b263c546c2840919420a2c15b87e9059e10e4223889b0d6e3c343fe881f1066118c5378dc3080a36c478d446391a233446c98f151b0a1024650828b056e1fa41678439088e226c35b8f0d0ffa207c419846314d63c646e184051b61118e145843911a2118c1b6836f06ea217c3268b3888c7083414582cf0fd22344668889b1e2a364c786881f10661c8c35b84470872022420485f9069e25c44bb8a49144227c44f1895114021c744258ef910ee13bc5d48a7f08c513be3228f1288c71e1c6e1818d098e1c8c6c9887d1b621a2c0c58bbf17b2118c38a81f1068e0d1442c83a1107a36ac30b446389e213bc27986ff0dfa118c11e47fd8e46207c5478bfd17622dfc5468ad5163230645cc8b631066370c1b7820d0f4a25640b4834f183621f44b989770d1628fc510898113a628043348dc70cce1c6c0a283b70b0a14941ee8c7e8517334478a8ca1081223446c9808f0dce10ec22481b311361ef440b8f0f0b9a139430c864d1e4a3c9c145872317622dfc60c8b451e462d8a145c8d11e4e089c41e88391e2a334404786e71a0e364c42e836d1e3e1ec45478b7f18322f1c5a28b630516317410680430e6e07bc4b881f114921ff2792c8d11e4a3c9e3a78e129e4b3c54668808f0dce06cc4688d931e1e173427286190c9a226c3de8cbf089210ec2048d6d10962ea45ee8b77167a2d6c791c37b041a326a78fce0d106e100c1874f0f91a21b9c44d87bd036632fc224843b1e2a10246c986150c36193426384e5094620fc78f8e0d06562174391874f1e462ec45a28b6306f63c3a791cf1d1e323c8c4258ba916ee0dec47c4f23966a2ce4790c36f11f13c7e3de881310ba0db41cf8f0f1ada3c6478d88f91e3b212c5ee4f1b90962dda78cc84b16b53c3e5bf8c19178e2d8c39b88f9841a23e438c4d859e2a334446885f90dba172c44f889b1a0e36143f4808f035e06cc34186890c361aa47874da3807a368a78bc7e90886227278ac6e5193d3c4e2e18db11e2300a401685f29b2719246c94f0f893e151a6f5c84b15ad205e40b8dea9e1b20bc41a87af0b7538b62e186450be1207e40f8deb8b76378e2b5887899a3234404e809f00c237b458d8f0d1bd6226c44e88350e9e018443e807f00fa2aac6688e2d0896216430486050632378a6f5c8d1102637ac42d4f0d91a20184785c3f310f93c2622486e7113d3c1e573808e9e0b06cc30d4f0382fe1a1a48aca3712293c0624c85469dff30143278bc29df700a40c48dc292b32a3c4ac4ef99bda21f477c8efb0b8610146e18efd805200b42fa4efb9506256277cca7f12b13bde450889b1deb10c44724ef388820daa778cee516053bbe465889a9ddb234442d4e478e9a391a775c2f11021270e51789c29c730c8441f49f5945e) (ReplayFast.packedGroup 6 0x31827ffc3b10cd13fee7fd8ffd17f61b2c5f54ffd8d7a1b0c5f44ffb982e2fe435c8c089ff309dc3c04ff78be6125c30b4ff58dca1b9c0094ff38b1e166428f4ff19faa128c30b4fef96ae1cf45db4f19850a3c627f6c5ab0b4a31fa7f5c0d707f60d027f4c0e50c013f9e7f38b5307022cd27f3c37906ee2cca7f2cb830f222dfa7f1c1ab03a13f867b9877c9fbf02342ca8fdd8f0a2aac1434fdb8e823ab27ecc5990b2a12a27ebc083010e1baa7eac03f0076185a7e9cb4b168e205c59d4fd1836a04327e7c58f0b7d3f363178e329f97071c3814fc98b3213aa7ddcef91f753f1e208842116e53be64458fb91df13f1661a879118453f0e7dc8b851c462e0a7e0c7bf0ec93efe0d8815e9f7b255c58d4fbb971a33645b84dbf9b7e30bc3c88c1c9f7310844454fb78b5a010c2804c7396de30b46398b8a9f6b16743778fb381121fd27d8c59d0fea3ebe04486f09f5b00ac01483429f571c2c376c31d107d1ba6376808b0dd13ea604380830de13e9e40c881d0ef93e962e38709107d3e8e0da81089f4339141a94f9f9f3e3e8431d864116853e865e2863f16753e7e6098b4d0c7a2f3a7cec4bd0a312b8e25c851895af2b8c56b4f9b836a043a63ecc7d181d3e6639e8747183d3e5e18e883f03c60cfa7cac341068e0c741004051813201427c9cf8b16a60dc45994f8b86f60dbc59a4dbf8f161e5c60d4d5f981618fc5a24d0398161a445fe4ae395c62fac3188b4295df2bac35985ee95d717cc0c585ee95870c7c2e4883e86b30d643518ac295cf040c1b24ae38c5218fc59f413581aa04d256fca150c5228e256dc99b0d222852565c49909762b2a55fc015063e2afa56bcc1317ea18ac5a64ad380de057a567c02b00520d1a565c77d15561eea563c72516c92b0e33986a7155601ca55fc0cf15770d0c1a082af04012ade2e285430a7619cc25f85ee9567102c1b78466955f150c2544aab8efa0a9c3c24aa9838e0dec2374aa388160dbc106834f1b12119a543c62b1c6529ae3818a1f1021296e3968d0294af229c7034a498e4a36fa00dca9b003528e65418a38946f29fc51b4a2f94ee28ba513ca6f144d28865518a20942b2a2c50a49ed953e27b24efcaa713bd275e54b89d693a729ec4e949d194ce27424e6ca93139926de54789b6936b29ac4da499d94e626724cdca87133528fe2158d5e811f298c047498d94c626324c3ca61130d00e60138038805f29640174981803a2602048c2cb1f1501460138050809b009c026404f804e013a023c091008d011604880448093024402440478062011a022c031008901260188048811f296c04740138026023a008c011011d003e007808e80372b8c00d4a399596006a51bcac7003528be55f801a944f2adc00d4a2195d6006a50acad3003527b6573801a93bf2bbc00d49d795be006a4e9cac300352746557801a939b2b6c00d49b795ae006a4dacab30035267655d801a93372b3c00d498d9556006a4c3caa900350216042801a8107020c00d403f807e006a01ec03d003500e601c801a805f00bc00d498194ae006a043c087003500ee01d801a80bf263402f4963931a258a483c98d120d01ee4ef807a92cf277c4db490f942a243a477ca1511dd001e51380069297289c4a5492b944e24aa493ca27124d2416513890492cb28e44da495d946e25724a6ca37129924a651b8928892b28bc24a40a7945e029a4a3ca3f13a5251651f8980923b292448e494394922742164c99b0591068e4cd81a29283266c4c34937933624da0bcc9ed02f1244e4f68912924727b44eb492193da273214fca21053d12564ce84948593259c164429f92ca0a7a0d1c947034524764a181a2923725140d14179928205e2053c921014d244e49180a680f7247403d490f923601ea02fc91300bd2436486805e91df243c02f400791de001a65cc70b197132760198c9c98cb00d46324d598136356273bc0b71ced365601f8d949af7236c6bd4817917a205a723c64f1c8d0d76191835c9eab0ea47aa4f4987523d226a6c31b1a990bde04a82f685eb025417a42f9812a0be20e4c0930391030e01080c285e7025417941f7804607da078c03301e103be01980ee842f00d410b4219806a086226cc03709b1136e01b84da896b009425a45af812e16ba023c01f008d011600f8044818b008406245b1812e16c2024c01f0091030601080c09eaf23647ab4f91873623ca7c5c09d1f15118e04f84629d1319347444d2f807e34ba715c8cd1c5536460168d909b5700ec6d545bf813e16fa275c03f09d5139e01f84e689d300fc27444e5807e1392260c02d0981014601c80508b83027c2e045bb813e16ea2dec09f0b79036601480d886230274188430f813a0c3a18ac09d06290c5e04e831683ab026c0ea404d807201320ebc09b03ad013e01c804e997b0a4465e41d181360742659c03f1965041e01d8106821300ec084410d80760432085c03b0215089e01e8226821f00ec0874313813a0c4a0e9c09b03a5089601e8224845300f41144223807a088a261c02d098512fe01684be898b00b4262420180560802797c09b1e5d3c062b18f009b7b00b46de4f8f83f607fc1444f8d8c6238ca7c5c2a106253e1e02581389a6734cc7964f3d8a821e0a699cb0b14fe0e94699830d11ba3e1a699cf671e7a0e945858a7f07da34cc43d887d11e6)) (q (ReplayFast.packedGroup 6 0x102c1b8917d0d6e461451c9181151546160728351230725e44908e32a303071c35b800d0016002436e86450c920a2c4cd8a7f14f6006c34688c920da45fe8828468a2fb29bc56783fd14ee29cc20583db1196217442f883d001a002c0048eef113e0b742258a8b011606cc4788a390c9245ee272861a91e3071c77787bd06e21c8c006800b001203941a8897712ea325c4c9846911922a6c3a688f1139945ce465885f0052009c00491730c9a3e6c09891798356074a8bbc3a122de101435286a900c201cc8baca7f10962a3a8b9ceef113e0b7422581b3035204c28b8c8b50d863eea8b7cacf10fa0184643516d9192395a8b5c3a122d303541a0516780de01b43dc51658bfe458e72e871ca2c3254c2804d13841a039426987370086344c4e589cf1a7a24dc4bd823d024211641aa515f89421634275515d89aa135c631515b880610140394cc790f621e42018405198d456670686a510fa21e41fa83f70ae201ca8abc1550d0d455624b84eaa2a70f4c15283d8a2a30f84805426f8582076c137514f9ac20f5c16a8f6e882b0bc43a3880e85870d441618415122945364598dc11d263c4a8a5c38b199e0d8c054843f021145261c5838915ad451e22083d0896b154c25a5145962e00440078a14a28717e438e820306c60d9c8a0c449021144fe1c58362a27b27ec405513b873223ca89cc1ad020d0b0e1a882c306a533067f58cc09fbb20ec7ee5137897a4402676c011002600ea367c6cf19d944d6014802d0bed44ce30b85991a5d44c6320862f17e944be3658bec9d830c2c41947cd8f9a133c760512d8e722d8a895c507092e12fa478c57f14f51b5e47886d6a253393c2bf5127910e388c3e38c24a24b315c7195123937616ba890ced51011447e04b8095101d4476211911b8f9e222288cc37b218943b62d6863d20da1a74382869f21d9445e15f82c50479386e3458e1aa22b0dec0e3846ca227172c3259054a2231e6c405510f840e1c6a886c4992217158c25f5109882242fa883c9051219441647e89eea20743cc27d455d8b56157440444cb899617ea880c5c30c8617ba87fc6470be143f62e286a50be143ee2b18686a1f3170c2e28ffa9dcf1f6c2688ee719d943de176879f101543d604b8feca1e71bd44d4505f9522417a878c64d10c13a1e07e864d1d0d250e4a189e2a1df104444550ed837e31fa875c58d0b7943a67df86869293252434050e78ba60c9441f50dd8d264372872c5a90f1a2022871c32321c31c2c41f50df841a303286ec1410cd1436e33485550cdd43664a3866ea1af010c27f494983621a1a0e4c1c9121e252286ac7050ab21c02869c0db023d43461dc90cf928a2642866c20d1851405e01b8031202e2b02865c49f0b261392864c0450a01431e64b871ea0531f3c8144425884a108c63050c588224302861c5610b7543061f090bf838e11a27b4c6991ed142f62e185f2a177061c09d50b9802226d285bc01113d9413e75387008d3b1a7482750b5814617f2810d021186142ce2d18704a1630e3c42f50af8c8a194c59f40218042007c000811ea15b02942fe50ab8b96193482a4d538da6354a854c5870bf5429e3698ca919d915f6363857c88031a9443c887d0b8a10046f550a58d8617f2851cc0d21431f44607509f98221f04607509d83ca0a1a692c97314960d4444580db1a49426e8468c6d07fd42665de840b1715425e326901aa12b0afc1628236a12735f44c1457d8afa1bf2744cafb15e63a24587495f976e1f1c5d942718296257c1385091983a1f0460d508f976a1f045db508d8d5635e283ac3a720e9422e324852085cf202c40482e71fd94226385827b0efd421e0728b32a10b004c007803ca107010c28150818fa230aa83dc7990b562022200c4011a22329c2b8868720f617d24edc05f13b61a826f5c87d10f237ac341507f98da21ea83ec5951e013c0e83b83b89c1b1a9443e88790566171477e8e0d1e0606240398ca70d0e41ee0558fbe9e070acc2e286a51dfa17c42fa864f0ae212fc03984991e0541e63e08c66a0ef250452950758c9a217a839cc0d0f8e3042838c697209d41be72c8b4aa0db16b431e86fca0d71adc06d8cbea0d329dc5818bb510f621f43578c6ca0cf017c5094ed98f1216b476c50658b5a1f0440450638e5630a2830c64510b5417e58e8ad918fd417639a8c18a0b71d2c5e350598086071c09050578b86191c82ac0fd0c29414e105820718c54146347904f8b4e1bf2826c2f108cd412e07e8364a0930bc45545047841a37e2822cc2f0b5a2f2a821cea70df941064c189d51b8e0eda81fc7c71b4e396281ec18d0d6140ee74b8e56a07340e45ec8621178940e630f8627177d40de66f8886a06b23f45295033874e2192818c42106a140be5258886a05b2f2c53d8b07202540ae1788dfca0530b9c407502798361f4460c5025884a108c63f502390760d92810c7d11851407e54f8b29202630c214fc1f507ba0bac134829ea03b194c80dc39510bd40660a38c76a013194c80450178b5a140280ac09701261c12809d0070d5e1ab463690119a2221ea807c65510bd40366058bed0d722ff2589cb130026003c008899aa0170bc45515009874e217a644c943140e322249dc93b02910a7e3ca829ea00f21e443e840118d940161918222a00707244778948a0031ae4606493b9276) (ReplayFast.packedGroup 6 0xb430e919d14c229648d9864914fe2a2c53d88b5038e010c88489931322263c4988975128a33fc0908123069e10a41dc8d651116037405f8209122d023e00680090016023c51c91b313c1023e04786c31515023e8cd8a77115229bc20b800d0012002c00e802900560d0c1d089d1068a0f6c8ce8cd914a623f47884069805a0074014802b0686215c8cd8a7714de01a4006800b001208d4204840b133a227478b889f011e1f8414481b107b108d60068009001608d451c91b30516468211aca8b001a002400589cd14de0074014802b06860e7c4da820d233a0e844e880e506aa25d44c98979126a0d141ed802d0c3a466c53b81c708ca11a409088c1046a28848c286b71dde1ef48d34a67803a00a401588f187e60d12016d19b14ee29bc00e8029001a002c004802b11e2102c4ce834507e6288401689e091e346748cd8a77001a002c0048a6711e228844608a8a91e30034004800b003a00a4015919d14ce0d0c8758a9f074227441a283db233629dc5378a8b116a23245538a9b05163bb454188f10d6e4612875d19d14ce466c53b88c71515299e8cd8a77003a00a4006800b001200ac5338975132643ac54f8343068a0e841ed89d11e2311a4549c1c71515299e537800d001600241a8834f239e27b4537801d00520034005800900560d0c7888a67073a2a4a788ca6f001a002c00480e5108a28e47888a36a39f29bc8e7834e8bb3176438351cf803a00a4006800b001200ac1a1839f1525473617891cb8b5a203a85ec6472179472614183d8a38f441c02251c585a61dfa8e1c2dd08a54706141844307b144d66bb84689dfb1f04444406b834e043a033ca8b001a002c0048efd15b500b6033802d005201ac2f991350b8a1aca8dfc8dd0e9a21928dec7d7122910a62148351033e222a8ddc42901c20d428dcc6a5236f17142fa51b58d7a222c3348409027a0f4a4c4c8ef131146ce3228f118b863c428d8ca7308421b0c8c24efd801a002c00486991dfa171451b4471868611c41a251af892214aa8d6c97b06a546163159184a35736d44e640ed81da17f28d4c61b0c8613928d0c9e11441466e00680090016466c8d08a20a34f08348ce8c9aa34b10c48d1c3ed07a1468600e80290056467e1fe8344a33b00741b68faca3370074014802b10822a7c1cd8342a3330f9c1e8519785a20c426cac8cf1b29465635c8e56a32711b40b78466a323192c30a43c5878a0a1a8bec2e91eda202a3e6d17d13d91b4e36987cca3171ae48b64a93952626d28c0c84313d945f64208a20a2ef21144f65175944e1044190899c9dfb003400580090d161a6477e8a36803b00340058009003a27b4875c843151d2a4e1068a929cb306dc0d883d4811f1fa43f3808e803b00748c09174988703ec0e94acf8752217a54bc2f1046d298e1788ab293c3212453f476d89a63a0a00ec83d005a00a400e85f322e90cae09d8137034e074a00ec01d22e9009e6da8e971cb1007630e832b003a2a9c5418a8b0012002c00691911442298c013868b0d4a193c4cd8a7b139a134c6da89c71396315c4a38c9713ce2934333852313c222c454d876d114621723b6c83b001a002c00487231d7238243de876c93c320ec006800b0012395c4438a9b0f7a1f443b6c9d70f4a1df2195ca83003a2a9c5458009001600348c88a2114c620f48ba8f110ca6187419589d088bb1474875852086570c641cd8a6f1d7e29da00ec31b0012002c00691911442232c22e889d0f7a2a0c013801d1516298c41e806700d6273419586e3036a1ac4788864f0c3a194c53d89d11b6a273c4bd876d14de45f4072836d073e0d4c10689b48edb187453d8db51396325c269876d10ba0da439189e08edb29ec269861d001a002c0048393136a35fc75c432b95060034004800b004e4644510801d1196117444e859d1516298c37586a514fe187c18c8a73119601a4006800b001229bc195917722de2b3c4e8836d14ee102c8c2445d9506009c004800b001a4644510801d11962a2c5318069081206dc8c9845d011e1bac22386a514de0cac53f917722de187c4e8836d230911760db808d0632112a00ec31b14e6232c44f919314ee3bbc16e84091516298c345883d14c22964033800d001600740358009139a1db44cd86b11e22193c30e865314f627442698db5038e315c4f3916d0e022a6c3f087e7152e023c820844908ba361c5374a63907a003400580090d6e1b0c35c8aa71336232c777889f05ba1db422283cb2316023a3b6ceef1196227c16e883d14c601a4033806b0eda11240478c432317165c344476d9196227c8c98eef05ba462c41e844b0656022c0d7887b0fe61db43445193886210dc1958acea323211c547518b91a2462a8c7c431231b234c44f518b907a00340358cb11a0e227c3f487e70a8e023c0d78688804f20f4006800b00123bf453f8027109228828b9c79700352b3e1cd8ace804f009c46c8d54804f0c648b98aa715062a2c41e8efd14fe187c53786c314ee3afc53388b500ce00a4013800d0016002418d83a11f7629345288c571d4e17f406d81310376462c380868d1335462e41e81d3034a45e434151898b2a1a1a8b9c319119621f418d832b87fa019c006800b00120cac8b9917d13a1461e18d899ca30320f43228f10a2fb232c5398a6f001a002c0048acf10be0f6c1fe861d14ee)))) (q (q (q (ReplayFast.packedGroup 6 0x41fc4eb89b70f0e0214043864f10b61d4c4e687f3136a1efc77789df224e04b4527800b145d1cb6004802f131a26dc43888771b62006c50a86a513361a2c39d872d14721ae4652888d919204b4517472d801220f401d803f0c363f5469886b70c3a27b44618e81145a45da017c009107a00ec01f8aa7003622343458a151aea27b4461872d15be45dc5198ea7005e28e430d8cd30d6e3a044e9402f801235d44f68aa700361cb44468a1511862b7c8bb8a331d4e28a437a8cff010e1ab42de86a513362634500828f0d1600ec01f8039005e261c4c085f90d723f5c5338e810e021bf44e981bb032a45bc80889d1038e070c7198a2f1fda289c1908ea9133a44744ef50118ca204ca6bac88d142a1ab4553801b131a40445178d31119235d451c4d31801220f46984d75801222343578083131a1ab480881d3145e28540438aa70b7a1a944cd868b003600ec01f80390d7235d44e9916f0c9e147c3a989b505e204cc4e881c70c560dec38089ef11fa11bc88a83db22ea21ec46589dea023002446c90109aeb2234352899b142a1ae43458aa7003632963138e5713ce315c8d5488d80122a9c00d883d007600fc43c887f11460ff45178ca51336413c46589df1aea285421491750c361af44468a39149a315c87489d30c4e46aa874c83d0c9e43a28e2c5630a890f1615283c4a3670aac189472d8e5a2732874c3330be13296004808310fe329441e898d066617d48d9915b080a158c87451b3801220f41fa83c707ee1a1c2b18072a34f0b8412e4d75801220f4041808711c61bc4698c6451fa92a9e0048083007600fc043898d19c628bc50a91a710f221fc6f688a311ae0f6c4ef89ed22ea2a9c65286f11a6227441bf81c71aea11a2652c83d0d0632948d8c17f02bd2a9e004898d19c628bc4ef917515be28544cd86bd111629346be9177154e26da8bac41722e9469e4db8009131a28042018db111ae46028bbc851108228840968319145e0dcc5134adf80122b7a8b7c18b0d6217b42f48518a2870a8c143412d825a2364827412d825a45bc1fe8d5510f6366415685730f6d04b61fe887d00120ff48d3848d131a450c83f916f010621ec2b987b705620d1c0e8812d01aa366c8bb8a36a34f0e6c827514380120ff44c6806d234212341cd89ed228635528d0c3fd030e21f28b7c3fd11b645bc3d8887aa33b212c4db516f91b60ff443e800922de0e6c4f6898d2285466e0c381d0a30b06040b051439402450a8b7c98d11b60ff48b7830d061621ec0048dc31f2a062c43e516f8012236c1fe8d590919450e4228a369b333664827cf1113d93666004898d18da10144db8d99119621f435790949f5b0d041a2839f04013666004803b007a333c513898d18da10143d2801b0f561eb43c38083010a00e44ef8fad08a628bc18988b3082e36648278341067e05f41008d4d04c226743918753142a27344e987c70b5a3512827c009080a006c4db803f0072021c1d0839f13a226d410082f10e7a0d1406b818b098621f442b8a150b7a146488a89d3132a3b546fe4d9980121e1c3d2801b0f5a26346368fad145e277c01d803d199e289c20289b7010a021c41e831b209e267419783a1073e27444da914310fa321c50a899b1b321af47ee87bd2299450e004887110ae28547ea85f1147228dc875c6c30c3e3afa827c009107a00ec3d287ad010a115c189898d18da10144db8083007e00e4043904f10e243ac06b9094a1d7002401e89b700723e5413088530be242564258a36a09f20f4202887d22de217442f86af030e062c37781311f2a186c3a986569f5b00242028083007a00ec0428f1113da333c1cd88d910fa061c0c5848706820c6c22a4f11908626da56fc61d15be20f47ea4d7f870e080268fc6c30df931de10590950e3507ce0fa81f318ed2a9e39389cc953f039408e4a9b817e0d92549c74f10c92a3e0d681088d9b1b2c71142eb8d7217ea00ec0e3003900a60a2840f0345007636685fc801b0bac0fa823680173b54789400980120034005801d151e00a41c59180951704141b54a8384460b6c8e24a7f81b6347a53dc20304bd29de36585fc94e71b2c4454a6f919a227a533c6b90bf9298664b914294b3234c42e49e191b2217200ec01d1f5925b634089178b3a1df246ac7eb0dc222820ccc1970332222a2ecc3610c351196167831288531f1c4e642359142206444f40bf85b2088a047c4d322c901a651e899080cf235421b889c805300a4547402d98e2322a014c00d0016002401491808057253c4b64029805a18748ce919b14ee29bc00e8029001a002c004802b06860d141cf83a110ae0f6c4da89d100d2006c178808f0812102c20b899d154e2a2c53381c71192288444f846f00ce1adc8278996811f0034005800900d2006c00e802900560d0c1d089d1073e26d41a283db005a18748ce919b14ee023c51c91b30c9229fc5458a7b1afe071c46480430b5a11a44c98997126226b475381230bb2140a047d19b14ee00340058009003a00a40158343073e26d4034801b05e20e844e8834507b6467453780e506a225d44c98a9308c901a6006800900160074014802b06860e844e88345233a29bc0348aa7011e28841f980bf150646c454540bf803a00a401583450012002c006808f14420fcc5398a6f233629dc20b8343074227441cf89b507b6) (ReplayFast.packedGroup 6 0x1b0c20b88b5038e35444f187049d4b018403291d70b86191471684bf092e3a9430b52238c9e35aa910c6c30c5632347228fe8a43f44a4526521d98e2323290dc5c32433018c71c52178d9636d290ac01502bd484e0ce85fca00f0ba4803500586ca40141b4521189a634544d4520f81b634fa906cccf08a542a62e8883e8dab038c36a85fc8b1316248544d538dea33fc6a94c918ba63242905c41b0345335e021837b19ad48263e08ec4a40f105c64652038a861a0276ec2f108dd39f61a180a909dd39ae0df87009c6f128c2724dcb894613aa3ffc7870ffe21fc1ed846680c7018c73e4d9f86d6091c1b24b2182ba0f5a530c83b071a0d924f5cdcb16511ee64de85b080c7018c58d409f91fa4122031c06300c201946f287b91f7a1c2c384809e91d3325c5278a568f7320e43278ef10be9018e41c80611c6e2c2c2f7849d0be2018c385809f819e2632031cb1b163e367c59080631662232c702406380c62c943df8b1b0f121c94032883900c238dc58585ef093a12fc6cf8a61013e026447488471c462cb45268a4f11b2393c76a8b031dba3c4c26389ea80c7019441c80611c6e2c2c2f7849d097e1d346cf88d111ae17c404f809d00fe018c04080cf131a1c2c3dc8e6aa3f31bbc30a4e8f838e3aba746c49d098523a641c807f00fa020403286b723f22c3c58b86130c2a1af447484a31626151c341870b0162263272fc72f1bfd23a641c88e89c9305743434d9f9b3e2cc442f885b00c229847478b251c923a3459688790f0e397a747cb1b10b6018441c80650e9a3a3a6cfc85b00c220e40328d9f164a1d3458d8e8f9de2480a6cfcd9f1d1d3bc624e84be9cbf2c6c58f87f907360e7c1c58b0315ee1d6457d8f1313f6397a6cfc7f910be018403f807d00c6019443e88790f6e1dac44e838b0ff9298653088a31d1a2cb46cf8b2900c221e43d28b25162e23247784a6191463a34596806110f2018c0328a610f6d481639791d894c3228c7468b2d1b3e2ca4030887910722984409885b1f7a38dc585864f240217d2530ce8d165a367c5948b1b1146018443c8839013e027441a874d14c24804901c5ef1bc9480624e888c94c3367c5948e8d165a4804598828b161e2c7c04e809f114620d43a68b0709a61c8c44d86b7113a390c58d806110fa20ec03f807d0c3a216442585fb1616272c7428a610ff948067468b2d1b3e2ca458b88b51de147fe05a80b3107d026e04d809900fa47f2213c4270f9e223a8fec13b027202a408751fb8812222a8fcc6c3162d47de06a85f0a3eb147c8aa8520a3e710ac8f9817d18d147ce1c28340a3e31d3c8f7c39310b947b61f98ea0a3d71e243b251e99156221a885cc5f2215479e5b88ba5208e2e7254dca9b06cd433e00b80d89567102c55990cf076d47961428782a3bf0d0c19f818923bd478e18d833f23c30fbc1f88072a3bf0acc0394a17822a285a8eec3270652289a88dc2bd2235476e1cf83a10099248e4918a50a3b318bc75d51d78b8619142f751d58ae6063403951d3863645a249dc66f0cce066c0b6893aa3a321f443c83f7195d473e396840510f946ae3c685250ec9072e46e91ab090e072c03951ab91ba46261858484a30f1b9c8c0c43b113d45de57d8011001e004c5135175836a041a8afc31d063e34c28adc8891aca066415f8c60a2b32eec5d184f11711009601280230e29453606780d702c143a62e291891b71426e05a8fa293a32bcc0088013001e274234dc1c50d361c02842c83d06c60d9c83fc1b30211413e290915f0a39404e44f8fa306d5380633d834f06a208340728b4695470bc44648aa28cf7322c5f7460584062c7c3a98b070e9e2c94391806300ca1eec3028e011de1181603088530e9e018c03287b70f7621f41218b1b10b23bbc44e807f00fa018c1f987fd043a0c6414383430c0a1c244c680cf1bc918163c2883f094a02bc2f0867b0c0a1752700c7870f7a1c6c7278a1d1c0140461a180af09dd401e1778c7e998f01fc03e80810b8a17ec35c8b12801300246634ff180124562660c00919813fb6004915a99db00246764fe1801241fa7ebc009202537ae0048dea9fab002484d43ff80120ffa7d4c0092109100600484009ee700248034f1980123c62042c0090109370e0048fa89b6300247f0435980120d62041c009010500ee004803a810f0024043403d801200f26bdc0091fa900fe004803e9aeb00247f84d5980123562500c009140134460048f7289df00242774ce3801236c2657c0091b8532960048ce2990f00246884c85801235ea641c009190d31b60048cae80e700240394adf8012320a396c00918d910a60048c84805f06340c083d4801726dc214800b0c9e4602005c9cd085218744db800b13a600bc43e88a31e2227b4698865311ae23644658a3913a2285400d8a2f13be134c2d681c70d8629246cb8704805f20f4005802f0e5a22362b884be885300244db800b005e1e1c41e803f007226342f78571097e32946e18c6d0036223443e8adf0a3e4604004883d1faa28e446c88cb0ea628bc4ef8a15136a10a4361914d230d329641e800b01ae17c256fc009005e021c41185bc954f1efc75d499b8d96221a446c2b3107a1edc25e872d866617d2005c9b72302002450a802f10e2263443b8db100361a9401d803f0e5a274c6698fd7111a266c51c86b90d5e)) (q (ReplayFast.packedGroup 6 0x1e04385927185aa0a1a937c0610d521aac7f68fe0a39f01848e78878a4db2e344578ba09fab018446c8fd4a4d7280c49086270d8636d2934c6c31d85499e10687370e392a4e1d288dd15254996269862f0eda397672e8600a4c7005c0845247835a491a930c15507ad497e27086128b5316a425884faa4bb1f9c44d525b8202020a128c06104a2013292cc42106ad03ce07980829b53087c6d45257838243d292ac2650ecd494e3e89226a4a303948b2524f8aca151a926c61f0d721bf2925c1b30895492634486810302057a923c0b102bd450e030889f2286226a922c371081640ca921c7290e4a2f32920c061001e33b27b4c7190e561c945b446959ed22f6434a8bfaa47f080c170825a8b17162c2b085bca47b36f43448681030215bc35a523b843e0d8a91ccf49009648de0e98183026d48d61c983d903ca088a918c1b5221148be2239218a4371b943f5889aa4331fb444e52078c3e1c9426984b30b5a440c6da51e585ba1fca8b8c0610022004c0078a20a2bb13ac8a5c51d0a3e15a42615147859e09828a1c1b3196544e60258262a233012c130510985b638160308e049a2718bc6894fdb88ae45c2756c37d1fb52c5e1b8920695cf18fc75649c591622c5a3ffc32515cd1fc6030817d00e51fbe3f7808d0fe11fee3fd87fe83e718ac4e24023804607ca689c36f1a25431601b915c9fb718fc7ed5053806a414a860c7bf240942ce190914aa13b22d488c5071916a4422832c8c1218940ce46090c08393024c0e44acb893a2b2a7fbc5c71fed3ab61bf8eac94c722fc5314415918a10527efc63320e13ef62ce8fde9aeb20e46ba476d8e5e1db27d4c70b23c912d624884b49dcb0c848a343c585a642720f5c1eb07893a160ef91429c8f02c489c4e3180c200440078013139938ae0308011001e004c5174a8f81622a3a6d1c0611b4538160088fa89be72f9462090a517ed37961f6887c9bbb0e1421b83629ba710841a74d6782062a6a67ec0bd06812c6e263871c80c3018458d4cf9926225540908a7f047511862308704998f07046ee4b3191b221e2596c5c3107d2ca635e86910df92c9667e8850963f12942a24b178d86388a587c32108820d8a585c6271b692c1e3008b0399be36b257fc31901fa0e241b34afb863213bc73e801515352bde3a4906494c70f845314af381aa0e741a14a17a35a28124fbc8d310b527c646e90329313234c80449578caa1d62431c62914cd1ed60ef82008e270fcc43f43e393120f8a302c7b50089026632885f0810303541a2407d8b9633e2032c21d06c5018e1ce865101aa3df2030c06115e6210c7428b2880c302645988b17163e01f44f889f70dea339c04088471096210c5968b0b1652018443e8dfb1606018c5928e2b0516391c7938b0f160e019457b8d670c56134c0218957142e374a040c099166238144658df280fb01f4702407f8862227203ecde50c0a2c9404c8b3100c238ac466887d10c601f4389806580ca210c59489eb0672217a03ecb1f0c0a2c946f28863160e1ca404c8b31119a018443c87871c562c5c03f807d01021c5442184ab1652331c14585c5161e2c4c37586b919621ef48ec486390c6193c6f9486390c602645988eed1be5218e3a68df28c0b181470247fd8ea61482302c099166201844218b291bf62c0c031cb171192071c04c8b3100c2232c43c887d1dca0f6c3c38b1f0e4a1fe403f807d07e62bfc0318afb0ffa102c44e84690f7a264c4ca89751daa32347898809161e2bdc2d6839f10c62c1a031c0991662044403183190716352441f885d1c62333c30287591536193c6c0c0151b013b96465811100c60db442e885f07fa2c0c1bd837115ee2bec3028ccf063220fc718c6071c6137ee4678d549b0307742774cc78bde3ef42fa4a17962e170c6638b0e8fbf285c3ef40999be6026458188471dca2cb24f5c5f70be2171c25f498da16241d408347439ca2223a04ccdf301322c7c6c08e048e231d0c021837b038e0bc42d6870513ce27a44aa89ad1daa08fc84187111bf90a7614d829d08dd157e2af855b0e0d240e36390b28d33240c0234099931a27ac04c8b17131a37ec58786c3116a2c7c39587250e522bdc5928b071c8e2c2c30f8d6b1e4e195446b8af3165a071c34c8eaf14ad37ee4f58723071637ec4304e8984020cfa4c6cdf31d12104457f84091bca026490d898c9c6b1af4443498d81320c84031883f064201f42e285c90b8e38d44c683d903ca0d8c1b5839502113a2604c8b17116a01f458f884316523a2458786c3111e2934727857f0e362c1c101884b1d0a2c2c327838b199e35ac55f81089d13210c5948b1f01320d2458b88b50bf23a240e3922f149a29447278ea70e36080c918921908ae220c03f807d08a248ce18c913ea4632c5c03f807d0102172c2e18b1316161af431b868d0e0148be58b88b5111148b62e58e38a14b187c852522b86c638460ee820081332bec04c8af71c22489c58f52298f362422913c36f0e56083438d8a0512f6358a912c9c914993a164258e85161536063e38b2511ae3602708cb1f1c0a1f1c5928e111b013e263e08f891e25027645a86bd19b1026604c8df281371e9443c409981362c943a7809d013201fc1cf8ea584c609840fd8228813737cc6f28afb162e488c58385ad1d4a2c3c313922515e6194c1d4809aa44b) (ReplayFast.packedGroup 6 0x28e2078cbab118e2faa051c0a301e14d061ef90f4a67f240402453258c7e1d1c992867aa67b062c06c4ced8fd21f9c676533ba482111c88488a0a673098412f82a906254cde3f588a0a66b0c641c3923aa667210c5e3533189de4cbe06c806d040129561c0804314aa2142996c2a906214cae2238362a653239444d53279fea173430d53259aee2142991c44111410c0e3f2830310614c866d38702a63f15cc46c931f091212140c383a700e60a9c79783d4a63f15cc1568073030200bc1e982cb064e0c443d28288a63b0e942428487060e061c039531b8f021df40f68286a37b1f648de53198876227298bcf17113a1f9c920531581a20d02989c08d011601cc0b0854126220c543d982b4a62320a440e82b4a61f0fec1fc8072a61b38b48eb81890ae201ca984d3090d054c2e2e28db926131a040aa853b00e54c1e41c878515560f12982c5d10ba627324abcd2112ae297a981c6451d8d3dc61fa8f70a6031d4c327839310c14bfe1c3831923bd4bf697e8b3906e62cd297ec37f06f22dca97dcb4906fe2ed297ccbf5169a301461b8bb917422e1c609840b0d7223240f952f599c64bbc7ff52f18c9e1d347764fff90f621e43568fec8cf7232497c45dd8b8617149718bf50b92171c51c883d1072220c2ee8409082210845d58b79071e0d8c7fd820303ca08745ae8bef0cf63ffc47b8bf10efe1ef4940d281110d23de3e888f71bf13ffe3958bec8cf7170c2ee842116f2102441e841117564b8c5fa838f06c62fbc10185c511063fec5f58be9161a2b2454087870cf62fc43e88887149a292c72789471412363c86e87650ece16042928269204919ee2e185c90b8e28e42ee842116f2102441e841117564b8c5fa838f06c607740f285c511063fec5f488390cf62fdc4f0c8d91fad19ee3c38beb08422de42088bab0d2219ec4438a4b147a251c7ff886e8cf70e3c3de87850ace477a2eec5c325d6170c4f08bab110617149718bf5107a4bd433d861d0bba178432790af17d63fec5e081c71116294475387050b5a2fcc1a088d725e119ee97a85c313c22eac44185c51ff6222c5268a5313ea23f42e192e317ea217c46b8bf310c21c8c2e485c7147217145f4883d107219ec59f916b01aa3fb443a8873068617dc0f881df0956158c5f687830e2a1e245f8467b90be2fac46b8bf3107a044433d8b79210a08745ae92f985e2445233dc3710cf641c45ae83db25ef07ec19f52f58b8627845d592e317ea17145f4836d07160e7c5bc8b5d0cf62faa979c87d25e321e4977c7af1fd919ee04e8a4d12ea19ea4f0c5c317d6170c4f092eba5d22fda4f0c5c30b8a2fa435e888b149e3b54526897525d64b8c5fa88d9194a3f5c5f98bf10f8227841c783a525db2de433d8b5c93c3170c6528bf325c62fd446c89e110be1c8c2ee864f25d94bae44185c30b8a4b8c5fa836d17d63fec4458cff14324bac5fb88d9194a27847eb885f17e61c8c5f885dd0c9e1f04976c87917821e1c6ff52eb8b864ba64238beca5cf102c1db428185020042972c83d03fa100c1a252e38b864b864218beca5bf0f5c96ec1af02c14b6e41e80d706894b663f988a087d70fac1f48072a5af21fc96ac3f725a70fd403952d18a4a31fa967c08b1f654b362b387baa5970cfc73c8344a5932fcc3df8beea58f10ac1b152c582c201cc0d783f5258709e41e8505d8fc61f940074099819202620e5c1cb20ba2d8a0e5c7270e822d92030c0610395475603091d4a3b701848ed51df80c2477a8f1c06123c5474603091d09b2b01846ca400980c200227f8c0611fe133060308cc09fdb01847f64ced80c233b27f0c0611fc13f5e0308fd69bd701846f54e0d80c238321ffc06107fd100603084009ee701847b94f1980c23c626d8c0611b6100460308010801f0184007401380c2004a7fac0611fe925460308950940301845004d1180c234424acc06112b13bee0308efa99c701846714caf80c232ba652c0611949321e0308c86990b01846424c8380c2320a636c06118d90136030804c809f01840274cb380c232ca039c06100e52b7e0308ade8e5b0184396442980c210a2960c3d707a246160d79184a57f301c5398c40a57b1e943c052bb80c21a9c3518072a5731ae46da52b7907a171c2e4834303f600ea95ac0d5030a061c8b4883d0be14ace1bf863110a14ac60308fed10f64abe1588344a16f018400990b69e0f018437086e31e0d4ab644e910906d54aae41c85710ae617d2954cc3b082e2eda953c6111fa1437e86f8b7ca54b105c1a84cd18f8e1cbc66852a39d0632641a852a18b9e041a8f0c06123c14a7e157929d831a101a94dc2b305620d1a94cc0d107323e5294bc0610e5a1dfa94ac0610ba201cc64185370d0142e6030801321714a4e78d8808a523165c2e5868900fa1a04947c181248d22de94788b711723042947cc13117a30da946d28b0c2a170c2e780d8a51702a40834f75836e3dd22d1c4d10b461402944d1030bfd4a1646482f1222a2d3c1d0873d08ce0f6c5958ae9154208349428ba323a64a1e4258be4a50b23246e7846723260d3c1ee89771daa325c38e871b0b0e1f2c87a8c6110221e644855283911e4a06728871a8e871f1c3a18db6a4ff1a8c343527d916649ee20b888ea4f32fb435c8ae6a4ef1e0c3be82d7050d49d60308011001e004c4ce52738efa))) (q (q (ReplayFast.packedGroup 6 0x50a4a0993a1270950a61239413287250a4008543d97a230cc6158bf718722d3c5c4943b81ca4992a1cc1b7035e36e2a1bc2f1176150d6219835b2867238442f543199aa50be81a909ca85b211c62054219b7e50846105429a85250ae3859414a8530224a0985c5003200549c2815f281e01bca13d405097d509622184450021504e9d69412a84722949e0542198661e2461c541f90fe0f0c343541d96c6306460d8b7f19aa506e7289046a8332f7c5bb8ba917b62f845ee8b5b0f82489aa0bc88b11124f743e393dea82b0b7416a877ea827091c00c84c31b7a500c037801502be1a14a0986870b961bc2a09c01502be1a1444b88792765502633d8b34a80706dc0d786849c4b11242238010848f091c71294032812144c25e808b011a115422885c50be2504619193f101ae07f4039540f82fa057aa06c597106531366268bcf17ea189c609540b99fe3352a04c08b048e389400c8015097e01bc0af90e89b772fe46168dbb17a5501e6208c3311ee30aaa01ce250b8a091c04580150dc21a04874853302be05f4a0194058a2617c2a01c019097d50067f6887ea1bf437c5b05329886e4ca29ffc5cb0c254ff65ef88f717b94fee643887ea7e34c3c9f6c385067d44ee28985070c253896123808d0116006400a84c31b7a1304037851302be389422a8451227642c446c93b2a277091c046808b1b7a005400c84c300de057c7128451274621fc23a88789c4b1b843424247a2761714123832700324fb43a684bf00e2158c2b48e2527e1428e8518e4f27f3211c70553f7a7ce31029f8c5c50d02167487483c3064e3e449f850a3949a222c44888a721454fc63a7808d061e20cc42a833e9c17306c5f68c191c162f1a9f6d13b21d24e861e1887f273b4e749cfc841273d11de23c847710654b5e1cc9168a277091c00c913b0e9a130289dc247064e023400c8723098636f4260806f00e215a47d4875127e220e49d092d70b3a19f489d81df0e260f5c1f393eca2771674193808d002a44ec35b8327078207bc101822708560c3c41988a327ea311461888f718514b5e96b93a2a7431b843f393a0a7e31a1c34083c30dc24fc29facc3f27e7210c61153f1864e0054712913aa7db0c3c46f8832a7b730a44228bdca2770234045833f068a036489d838908a5091e1938247275a43a41e18155079a4fb43a984bd27b601ca9f7c20d11ed4fb63ac93eb873e4bda9eacbd127aa30e29f4c39f067d4f9e4238c22a7cb211c60e53db83fa4f6a9f1cc4117ee1b0c60a53e1908e4ede9db8beca7bf30343618beea7bb30ec5f986c318214f6e04682b51f220c529e4d3c917f14f666168bb3181a2fbc5b28c25168e27149ebd0350cf54f566208bf71866305461593d3a4d61db29e8cbf31876309c61793cb279f1f4475c53cd9876309c47b8c2e9fa73f4c5a453cb984e134c5e653c997a630ec61a8c2d21822d429d6d3ad0e264ec29e3c87f27654f0e9e18c3b114e30429e1c8a527854f1660b8be70c3e2fe29e1c8bd182d4f0661d88a9176d4efe5fa86c31825091e12390e9078605541e68755097a01cc3ab81f9056a094c8f153bd8c6a307a123c24727464eee43f887907da238a9dcc84718154ede3618c0aa7474eb49d153b5867e0d141ce80d8a6274b845fa42478dc24b5c1238431064e00549da90e90b8a0f341e181550d0220fc299859703c63bc444d875326254ed637092d727674eb49d8d28718414ebe45f88bd175d4eb642393ab90922f6a9d4d3a927562cf43158bd8a757187c3128b42a7532fac5ea8637167d4e9e60e93a590962f8296bcef50a664b5a77ac685078621fa123c6e1048e0f0c34290e91b79091e3708ef50eae091c37085c50d02165c44d48b7916e30e461e88c318294e8e9cf8c3c848f07ec1938dbd247a1a1441c83cd067e091c0f753a18d02171426184c10ad2141c2cf539f908630829cecc1f2737211c61e539987ee01ca9cbd171272b211c4db53938ae61df29c8c31b0efe1e9c6889261a3c249829c7c1b3035a0f629c6c1ad0162043a9c5c6a71c59480e2e89202883b107420f8c60a71328244fe419f837e1c040cf81208fab082c3ea871aa69f00449a75387860210cc24548f1863623c29c2c5c521d23c0434353838fc61f9492053818112022c3f9537f8ade4c3a9bec6b90c5217ea9bdc83b06854de62e781010c352c963a2837d05e22c929bbd2e326eb191c8fb53738c8e4dbc06a85f10ade28047f6937183fe0d1a8e3c1c5038e471a9b7c0d52179495e92b846c964b231431d8b251bf940660a09018a09b23141be904ca6db233497a536b83620c841ec8f75054a0a2292fc64324bd4da6223844900254d9e10f8368a6cb17d409485eea6c707b47b7536186460874545535f8026138c9934a8b88922a2a9a8c1c7182d4d369a69350a6bb041421a836aa6b73a9c382535988560f4a9abc2cf106505d65de861d16de308c39186b7165e2a945a8884d17a6010c9a98edb146228cc51a829f126a3a9c47e8c170dde196c0e3903315ce19742eb812321aa05d44ed535590962f9a9a9cbbd118e305a9a8c1b70b3a0b749a7c00f0026277a9a6c59d036e0b74008534b8206173c30d5349886a368c18c8385086649041b35347977a231461d482d906a20b4156830e9297252c48653458a8649da92ad25507a14d0e009800f0022) (ReplayFast.packedGroup 6 0x131400b85d10a261f349d98689036e330c79690fb0de202342288455269b236485850fb8c2e20fc1af8dab089a3bd646c90749987225c46fcfed10f51f360c081af02bd091e8f0834482eb330c77a85c502ea21fc1fa83f7078643ec0394175a72e3bd4a1c8cc3294e51b4a4b8175048e1c8c3e684b928a11f36a1c94970d6e1714204910d28ee1ef42ce934d0026274c3e68e3111222934727857f11be4d0a9cbcef52872330ca53946d292e05d4123889711321b8462f8879272d51b66618175048e0b7416a941528da51dc41d815d0a7652a68f083d6a94f3bd4a1c8cc302ea091c9018c911b7202144db8087078621fc42391709deb3bd466154a18e9a1fd2a3bc77d0f0220e41e68686a8db0b7462f80848f9b003c3e6504d8b9651da6bbcd772099442e0d780830ba61a0a661c175048e5284a1c8cc3221621fc43c94a508ea225c228510b9986091c0ba94a128721714a52946d002e003c874859d281e5014885546d9986091c0ba94a1287251b42e294a70a2612e4a3b8dc2a94f4434343815f00de01b4a4fcef124ed51b6661824702ea5284a1c85c518d651b2885d10b293e12faa52c5c50d021a0c886940f2809330e12381752942171416e949d18be442c04285131985528e5bf8379168952866de9403293a2b4ca2986811f7a1674746949f80e249ca569cdbd15a6004c34384c3107201c493b549d85ba3fe493949df944e28844ef89d7003626d44e688a52896526e7288cd4a93300ec6675497801e1654724c5d31c9152569878e75863e39d2660c319070a330419f548197962d9c6128bf129022d22a49cc33171230ac8238b6ca923186c309864d1c8d479e5cd91e716a9521ea438be6a91f2e6c3e38b9ea91b503c342548b982230346078b7d28962d82a44d30f0689508e1dc8ba0a7834f04a1188bf1779521e5e9862117f152165f38bbf17c22f545ee84d319a12a9e61a8bd318762fe45538c2ca903134c86b547f863239f41b3547b987e30c45e78bf518523354269946f9ca23822010c02114c942fe5d58ba717661db45db50a382660d6c09d4ee990922f9a598cbb519aa2eca23bc08d089505d61238b310b8a50e40ba938502ba0f0c1e5887f08ee1a04774842d0862428ca378dc2a1471b6c8514ee9966217140ba8247270a057423b8681078621fc1e594391dd242fc229808528df127441f54558fa22242a0fc5c5107d42fe221945521453ba62208ee8a147004c9cb4ee98b8a4e7441f849d1b86237e3228d7a88ef3c0424c808682eb2cc4a1c85c508121c8c23b887f270a21e41ed940f02fe228c23a90fd02be491c30e851310a602dc88686810d6e225c228844d011a0b6437886471a1e0d9c1b68175111629345298d7d11fa21445dc8c13217e2d320bacba5186a05d461f4477966250e4123941f11be11dc774845528de50e47748455011a1bc49ce947f1c593ba677486b728721024391947b2902144c9ea90a327cd520e18c8342a90350e42e285f128ff503c9c2547b88661714a3f94769dd350e42e2939d071e51ec2898ee8a8f71714a3d85f11e02126488680870ea60c940548a9aa8f71714342940f0be151d61c28aba88ef237ca0f8b31287211dc22a808d05ba0b3ca13883311ba4e7223bc8df283e2cc4a1c947528f617aca3f86f10b3a163c23b939d0e9e2374419830b08e63e52a3fc4330db61914a3ec00f22e2210485b547ba73a51e646e90b0a8ef1b6c009800f1af551d62e2939d0e9a3ba6886868091bf507c5989439048e1144226946f11be3ba2a33c0cf01093ba604688e10de23ba43aa87590c8a0e4c42f4ee98a0e12e466981030109237e5989439283e1144a3782cf05ba023422684090d6e1714a1386f128ce20cc45188df1c5a1d343a780bd1a5e185c06d80fd28e630cc5dd8c4118562db460a8b4f17a233541bd863d1dd23172a39c84728e32e645d88c2316c6302c5a2942fa85e43baa37cb310b8a02347808680a10342046195467a84e20cc42988dea83f2cc41239385035e507c35b86e11132225c36e942728ce51b6009946b801e4e5aa33c1af281e0b3c223883328ce12e425d875513d6194ca1ed46928794ebe9d78bb711823042a34d3e5108e2f1c5bf8c1b18322fb4a1d8b44a8cf39dc04254659732518e4218ba0a8c30e741a054278a2215a42dd541f96624e140d7940f0b8a1a042b18499284d2cc65988ef59b7a4ecc77a8879112e091ca3085d1283d51866de84c10a2651842e585d31b855186343815d28bf35ec6e1545d8c662faaa28d3951441512e1068c7a966336f4a01824728a24ecca25845116623cb2a2dc8ad1821516618c8d5aa8af30ec60b88c3187d512e6de940328aa2b4ca258684a8ab1b8434094538ba2174c0434ad38026003c56984c2a8a336f412394450d0e4ecc0448e77289f46c443f4f2d9e5a51364258845183d512e44b8878a81f02aca07544998722eec4648c14a88f2dfc5f68c8d168951162e885d301094f0e9e18c41187222c460a54418c2e1bc2a15c089011a50d430486f0a85314442b484c4a82701bc0388406a743141c24b84c0848f091ca099439002250aca148247282650e40089385078617140aa8327059e0b5416e94412741510e6208c3911662eeaa20c019287e51049f58759097a01cc0fe82b4a8831d344198569097d50fe42a8f96a743)) (q (ReplayFast.packedGroup 6 0x4daa81cba3185630cc5c487d118cd540634094eb1b7953fe5cc8411176153f688684bf0ade1a02a7dcba308222eeaa7cc7d11d8953de5ce8411176953d69ce8ded29e71a946c854f1801e057aa75c681294a53960458f00a9531c340f6801103d21fa444e882905bd51ae4218c3c9f07102c5d84f3d998622247288f3c9987330c3e387c118493cf64448a4f1daa203c6138bcd0afe2fca661cc270fa230ba1afc39b068105d61af8175047312742e88ea282eb3e0c0ba856f19863a7c1af912b098612fc2e286a52576144413e8f3d29be20ec38582390cf252a211cc78105ba52842ce8239010d3cf6221844511763cf4a3554298b8a4c0ca7286169f0705d42b7835f098617142f692bb0636091c0fe8dcc9d3f1d3425f4d3385aa0b3c15a4cc386be3e0c66194eb1d3e34ca661c49d093217443c1941518be0f3434481b7198534ce0ba942929d63e0c24b84990ba20d7ca1c939d19060fd43ab94f129e6513469954f391c621eaa78c44300261b842cf889510f553be22186e1002553ae0ba94b11f06127424c835f02ea4e7464194eb29db09f43c154eba73a0d7c0ba856f098a1d44a148f83093a125c24c85d128723214a7585d10e4653b471c8452a9db102421e9357114652ac60f8c3f18622dac6148b8724a62ee2a55d4ab27e553ae221844500261b843f3859ea9d31d4425f54e797e21b0c60754e58db64902a70c453287306dca1c54af90761c2ca5748b99172305461e88c717753e0e0ba94b129c122ee37087eb1f0522e645c8bb91182304a45cc8b911762ebaa71c6dd27fd091e18d8246a9c336440ba54dfa82a09f4a6ec77f0f0615043fa54db83664902a6ccb830f162e12a6bc6730efa53562ce87f4a9a7295c5c954d19b1219eaa67c8d31b35533619f834729970c7c06c546d8ba251b2a64c83f1f560c7c041546d802e150ca3654c5a98a531c60888b3175d531e45888b5176d531660b8c3b11922ef2a61cc37298322c460954bf915e22ac5db5443863a0c7c6bd53c1a782510aa5bcbdf296e2f9aa5ec2cf04b152ee1a2833f07120362a5bccd517b952ce0c5818d068951de0459476a92b0e1ca4154759726039459b543598662f445fb8c2b0eda30e29f8c2dd11354c9618c93f0a3fb0c641a2515f982630dc4648bb8a1472f845ec88c91751277e1bf932488ab0e24a41435f82ea0d7c22a81b70ce652744ef8c5f1987167400949df86be05d422a8673293a06dc66192bb1e7a277c2b790a30de211446e1859d0f023a14a4a50a38d4a06dc370946a998715bc6c88e8d00323ef4009445593be0d7c0ba856f2256330c28985150a22428c2e286a70bda1a9495d84b922be52dca1a94b108aa022c04481b3035e52848448083063e02ea22ac44d2576171422a82dd211251d41d3900908f647f2a53c847173150d6a5d939d0ea650d416e94a108a23cf42a094a7071e02fc344924706cd50d67c19089286a4d242285435a82a52740429435296552ee0458089272e1fd48444f3d84f600443858f3ca96f1a943a6939ca8eb52dc22a53a1863251d29cbc1b3035e020c19280baa2bf05d41af8cc3214612e495d86a50bda144428a851313be15bc8959397087610e48af87eb27414e5e95d86a50b8a4e5ca58875329760b7422581af0d123eac3bb8ac3010552ee95d86a70b8a422444d885529762afc04154bb83a6112c09d94b7a82a5274042810d296720ec33c80baa95f02ec04153978892111c8af87eb1c4a51aa8afcf83211251aa851cdbd1b22005c2e8946c998715bca5784c493bf0d7c0ba856f2256277c0db86730db6527400992410986334c25f49df8b9605d42b7912b13be144c30949df8b9615bc262910d0d4e179c9cb435f82ea15bc66185c50bda179c85189df036e52cc1af86f1011a114422a838f216211d48af84b9294e0d028afcef11d610d7ea5989df036e05d48518cc325761a942f385ed0b8a15bc89586db0c2e49041af942b089a52dc25c915f073652e69878340a96f1d641d2941f83fe4c3c1a3435f93be1b6c0db81750ade44ac66185c50bce52cc30b924105ba509c85192bb0e9a3b04778941f06be11329abc2dd26ad277e851817519864aec35285e70bda15bc2048723296652dc25c874d0ea652e41cd930f157e0d1c1a081fd0632277aa5cd4ad089952de0ba856f198652be2e2910d295e12faa5ad4b5182a22d45dd54b59152229c5d754b382ea330ca58c6a5273952be00b946c9d83237476054ad91c23522a55c843283951de0468454a72f18649238688a14705d466186a52576179c2f686a70b8a15bc34590a3036e225c44c86dd0dc2509c9ce9397288f004c9d0c00f22e24e560089394a72f217c20482d5059e111c21c883303a64e5c25c839f0eb14e5ea10836d097e14543a993970e1a390c0f1810f056a04cc1ed8aa3275e21bc520884712ea511a551cba3182a2e245dd8c2b18722a8c5b65397907e2b0c18e8084a147330c2e281752146005c24c946ca147330c2e2943902ea1a942f385ed0d4e15bc25f85150a0e4ffc9d09477273a428c469889b0b2e4e5a851c44b03a6428ca53883f0e1a390c0f48109199d529e1918325010d51dea1c8f01001e51b63e68688a873022c0d78f010d114e860ba8cc30d4e171404680891e024e5e34490fb9cee057a661c1750ade36f49d08d911d1a) (q (ReplayFast.packedGroup 6 0x1714a9085f09f6742249d984bd03e61d4c1cd930f157e3ecc2f692bb068e07f4a2850898a2207cc9d993c30ea6144c4708d492b0a56642e29581211254a2acccc2b184230e45b68bbb1712565e3e39226aa534f0cac295292b034f0c470895728e554a69ef9581294d3ece28993b30b8a17c47d9958ea1131adc89d4fb3a76612f428985c50be2035c03980cf0a0e14447d990891f5654a2844cdc31f624222ac2d5851881524e52694931c9e479c4239594aa7b1d34a9d95890efa49dc3c185d32942022ca9e559596fe1084a0e5593a7962fcaac8cba5185a30ec5b78bbd20162e2aac7c5c52a424e14780958d8116503aac5c42124430dd49105589aa7625b47325585974a30b461d8b6f177a45445c545118a2207cc4658e0d1b2221e2288c17503e64eccac28513299e1442ac2c5c5221a12fca7e806f0ade49fc37186e12a423efca7885f11cee1fb4429889c8a2305d40f993b30a2217143a68e9f11a208d4886806f24fe227437186e10fd253c2288c5c50a22443425f875900de15bca09839f2aea54841a04511a892171428987530a222e8c6108c15185630e45b68bbb2b0a17b4abe8b890dfe561e205836f12ea264c94255858b8a43342f88fab019e2882288c7530b8a529c28885ed2afa5604ac1c847183156069f288472aff2d8c5d8915116fd55f618c838b290628be41f88bb83c62aea288c7530a22141c28985c5219a17c445d8fab019e2b4c4da8085010628bc4e6801b1a7e45448bb543b971e2e6c5cf8b93166e2dc4a1d8b9caaf72ecc2058b80aaf32e64a2ec84b172151269d79448a07340e45e0945d17a955de1a2833f07420362abac83d0d0e25247334ce585e208341b7840b0dfe25dc4bc89751a7a325c4908993047a373c88a804719ca1c6c48087cb122955ce6098bcf187e31345fa93bf1b5a337c6da55478dfe551c4bb46ff841a1bfaa71d4e31e66166c2724ecd98562fdc61c8c151d9a2f42ab8d0ef2a07257c4435493a9263944a8154f9981a2e5ca7c8baeaadf2e746198c0f176a2d9c84e8b48a2630c648258afa8c5b18b48988631178155b65c78411174d55ae4459567aace53daab4ce0524820da2ab3c7d12ac5534e3c5880a9f873f0ca698b9c9dbf3b7c5265565816200ea84cd099174951ee5d0947b08222ee2ab1cb9b08222ecaaafc1b52abd558620b8b8ca77f4efc61f555f835a1a12aaed537110d534e7118b9e9c0f381c7628ba329a62e5a4b6c54112d90bf613b82fd0569245e2a08916aab71044aaccb972aaf1b0c5c9555586320e1c19f5553a2120da2aa8c6830d0e1b8478051038b5a134c8818b0aaa9f30342bf8bc4aa9b2fbc7198b46876b2e5c5d78b7d08160ed214dc80f05362022aa5cb5d17e63b745d555498112022c96c417b82fe05eaaa3cc9724cd55165c98b791756102c976554396ea36d45c0553397ba2f545ec8b0b177d543e6078c7b1819513680a8b1492972e845b58c29186e2ee48a88b8683ef252c0fb5437976e102c5c250fbaa862dda78fd43716c507ce0f98ceb8b8a3cb20f9d39d29e607cc4a4808b1e0214eca0048198e162b4a0f9d0fb273a53cc40c81750eaa144c28a850703e654bc43f4ad3815200ea0f9d4f3098636f403786810d0e5484733815f248e1adca9980150dc21b7456987ed2a1e21e443f8ceb11460f6c0e981331e3e2e846098bf5170e2ee45a6840b03e53c7ea268f1eaa87102c5d4551387562aea87dd39d29e6540440c87550a26544c2618dbd00de43ec343554190862e1aa9fc397068554f60af82810b3a1a12a9dc77d05ae1e0aa9ccb9918ce2dfaa9bd5350f8e2e147dc8b9eaa6b2e6c7dc8b80aa6736442618dbd00de01c43438949248e3efc00a86171f621bc43c0808d050d54763f68ff89f671a042a085f1294a3ecca8e553182b2020aa84d08900e553ae0ff833ea9d3211c5bf544186021212866d4eb270a54442f8505da9d64e142f886e3281d20660ba90cd273a53cc6f69441103253a43a8806f0ac61304a7e86872a42252443f8ca50d6e04f47df80b101360f6c82e950911461e0413293f528ca0eee7e38ef920ee0eeaa20c8390b8a026c6de8fa6903343343ad85070a264e74a798ded013621fc40c94412a5f12f47f6552d971a105c5b85441a9e6130c6de806f00e21a04343894926363efc058808d288154ae24484850732466aa94c617015235eaa93c70b05021dfaa92c70b04f61e0aa8dc14f02b2546c0394e07977a2eac7038baeaa47185c41f81030e1600eaa90c6812a221a1aa8fc3c506d5547634194a50fe202aca8dd0890105543e6de8ad30f021a1c169950ba48e0daaa7acbf7185636d45e853db88162e22866c1750e4653d4a85883d0b8a172c6c884c3098236f40378751273a321443c88a3219a1a149fa951b040652ac9ed8c4516d608345c354ab907a0dac1b1838921354336923951d27ea546ca558b6b219a2e1aa55d50f295554761b5820327ea546e6228c31182630a45fa86c311ed54665f88c0f29ee36b2a8bc36506c600ec1109240aa1b10845bb550ba73a53cca80950d0a26544c2618dbd2a15545681a9070aa274e1487e95118362503aa87c84329fd54369ce94f32a02443425f950b8d0e01bc73b8fbeaa131d6c1c3949504860da2a83ce51112118b659f862d167554165d18421171101ae09d8abf00d6) (ReplayFast.packedGroup 6 0x38f4338856f225612fc30b801719c956969f28c38a83f0fac1ea4ce58eb2339442a941f11c13396ae4885e826b513c672813511960022961c84b183939762bf84d31cb904d69d98e3d19ca05ec95d85ed0d4e179ca2786e30dc205d433a86730d6e572c28880170972004c3ac951d073e07fca4a8ee31f3645e409a943c99cb38f4a27817b0cea19c435b856f02ea1c8cae68c830d561a949618faf0032127426284ed0a2614543a994d71a9a0a341ff9179062a00247f68855107e0ad419a831902764ea4a9f95a52a5230ec5978aed17f22ef45b78ba519ca2e2a1ffc8d907fd5736ae693b2aba7122442a8482ab9b05ec95d92c3097238f43918fb12b9a57469ea95cf908e56b460c52c382f619d40ba92c2ab9b05ec3398c5f0f0209f40f952c383e60f1c8a983291b8538f6a27817b0ce215bc0ba874d0e9e3a7c2628051002e179c35385ed2b9a4b0c36f8ff72afa3b8408391791c79573646895c0a58705eca27856f0e9a131435292bb0bda179c74f80170e9e19d433881750e464b0cae5957d1f363b84a4955cb8636454a961c17b289e15bc3a684c50d4a4aec2f685e70e9e01447788e9f0ce619c435b868b02ea1c8c62f8c79122e3e9c3de881b04fa0a9415186f1036a06ac09984892afa0d1c1b693f71c0f381c5268a5112ea393c75395452ad64b0cae1d3b9182955ae5c78b5917922dd437f8ba6a587189c2bf870125862ecaa2dc8ab28b551a64618bb6a89f28bc7964ca387ea328a517d4b102f50f1e193827907b105ee51780170ba2126424e83c702f61a028cbc65323ed254e0af940f236201b47d643c790fe1a1c4a4883f078e46c20bdc17b145e126424e896d289e174400b81750472570cab58952a0bb234c24491971139254eaa88fbf00de1b7437186e10d6e12ac39184c520ba1874329885310b23e8c44e910912a60da4a3455c3847205ec5178499093a25b4a2793b3093a12642e880170972570aae4cacf0726041aae3c2232465571636d86df002550a63229428ab871adc3439521219a3efc9c58653107e4f5418c9468ab7f302c45e8c1ca17f42fc5da55bd908e2f1a165c3d1059612120bdd44f2b7a4ecc0ba8a2f002e174424c944f093a25b411c817b0e9e1c8cadf86530c8a214c7d194932b831b84371889d0fd2004aa49d3f71a7e524aadfca2f0ba2126424e896d047243320bdc8dd2766422442c868702f63efaadec8d710f156eea5a8c41182e23045de55b9908e2ec2a9ecbc717b618e45a24239847228baa43c8870fa2521aa27ca2f0932174400b953d273a1a1c4a4944e9bb32ddc6ec8b3caad712e49d94f839f062e62a5fd56b110d4d1e9a38c3f186e22cc5dc5347a97e4d1a9a9d353187e2ee445a8c12a6a74d4c45788ad175d4b4e43f84bb25a556de8f083d0ab6b222ca438e23295156ce5c38417177156c65d88cd916fd3146628837306ee2d5aad7c58f0b3a20caa43cbb519b22e0a4b6c5d1129225b4a9d8012954f521c55355ad97da2f1c6118e0b24d6302aad5cc25186a2f2c5f88c0f198656a6935857eab4f234478b55a5981e305c86f88f6ab470f3c3c155a191a21f8444e4e6d907619fc7364f37864e3cda79fc3271e7d086e10d82deab3f330c443559d8d021a0c2b1815500e5566e5c18417176956161fa887e9e97388c3e08f4aaa7f30b4613948127b149a66168b6f17a62fe45c58bbd1a262d42766cbcb185e49a460749539d9a254ca1a54a9a5522e12a40cbb3082e2e029d6ca090ecd4b0e0e38b469dbb30bc5da8edd16cd3cfe14283d8945f07cc0ba831b275a28bc2b785ed2576478479f8246945f4eb42e281f306361c4ca9f8a2f0a2617ac42c910d068620fc72481e328a128be9d685c50be2033c8fb81f32a7e1c4c18d81752586443425f94fd24fe52a451794811b8528be36d84e5145e391c30b5481aa7e12ac0f993ad0e2617148fb81750be24b0ca7e86b7221a52a47d495850e9e033c3918fb31a7e4fdc75181e31f2252d4a0e94f32902211c5b68c2b27de2e22a40cbcb181e2d2431e8bcb184a4844a40541d96fe2ec420b941cab0b1d641cf81fb11e650caa54c6b70b8a25242f880cf23ee1c4c18d94e30dc220fc51794510e263ea4a54943ca587033c06b831b097a478403992c328a1560618d83e725ad557e5d88791176954fe0f9953d8e264e729d6cd91275a07caa79cbef16ba2eac5f8925316f14dee5ee8b5b17522f7c9298b76a26316b42699288945f34fc1c5955f2a2d22ee3be953b0fe907ce0f98a2f29e621e4429887f1fda158c45d85c52a4243f245dca2f29e607cc43f84051fda158caba840307b621e446c88d710aa228c28881750e4613043a991312a7a20fca9088bb26f554f63a995910e4620e4a9e9529a832212c9fed4ff283944c6aba8d3f227e036c92382031c221a1434391310d6e3ec498393cd2a32330c9fe9127149a315c727871b2a1e42945f75519a6aa308a7d9d55f021128be0f993b3145e3eca7d7c08d1f5d28be3a6910d1d3e01bc2b795750e9e1714a8c839b211217ac5178342aa3315bc038910d282642242f588591f29524ea5a94931c0e54647dd87d127bd3ece0f993b302ea3ecca944287850e1e02a94d10d097e01bc2b795750eb20e7ca9490890bd6214c329953f049a122c7f18f2f0d0954a6037856f2aea504c1a085eb2113)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x586ca3d92470c3558beb15939d0b721d44391962f0d6e210c60c9027178e306c79c8a4d1c9e35f4705857f188a1a946528c0b176218ec428837f26ee2d12b17d62b273a58a442190272c5a2e6462285c5194a36e45d894ff1bd604f4762881d149621fc4a283db077158b68e8881d0e2558ae9ce87a5001258a443c88272bff57fca0056298d4a3cb2032c32300c9589e10f8e04ac4b0e745a643098f520c22b11c3ef03fe0c6c19f534580321c249a25621808a140ab0fc53b1f5158760c58072ac1b498429d8782a4c30c6c930807286130fbc184827d03fe0ad22dcc5b9103a4e743d887af19061d6e7f6887c8b7316e45b58c290eb600249ce960d18621f44b0e8ba12c3e221c52988fd1e5a17143528ca510fe17bc5dc83db0ca2304c5a6837b20e1587e79686a522024efab0ed39d1e5a586e3528712abfb26f4afe5613841a285ab06d39d00121d6cb0696131e591ad62e5815d06521ad469d83d90dbe0a0c0074f198e160c9c78c561986521ad2b0bc7db09ae1c62b0ad03521dd57f663085b103821c0a2dcd5fd0b721e949ce45b98eb657f479685b9273a584e3529400a6174aec98551dd8e12150c8ee5405a57617149bd80d72809580e18d91e12c0516e63d3853b0b7212f43518574ac23024c04a846ca173003c85c560f8af61c62b06c7a50a7616e43548574ac1716e42ba5399ac063dc49cc5609937616c2b01c3d307a20554b0151138d6e2ebc5b98b390d86444c5d5560781b60472a8bc3850632138426f93490ffe545a557c709155d581610587dd0e35580e13e8072ac0300dc01a871cabff14ec2ba47b585461ed2afec75b273e3cb44218c850d4a4bd48138b631762302c40e837d001221fc38995d507b62e645a295151d8957ee5b18e5b16fd57e606d8120abef040c26f803eabeb33fcacf55f3984e37e461755f186fa0dfc59955ef8fa22ed2af6cb9b0fa22e72af5c0cf236d57a65158a312bcf282476a87652bcb30bc60790451011578e6518808abc3394472d55df973e319c5c255dd8b8a17baaedca0d149d5766a5f8ec529f21b0c5d555d781be4312aeac65118a5574607a803aab9b18743118c5315ad5376068834698a7171462950c99506573411094dc8a17186c28586149d93241486449cda60a3b244e6537b8b8a035c9bd55cd83ca2a0a890c5ad2241572e445888729521f1ca4055c199862222adbc3e9054e0f429acc32126b156cead98c3eab5f4aec6dc5529841a0d52a4bd4971921539e370925ca9772f442698bf6a92716d4419547387ea320aa27c43f087a004290fd21f110d354667f8d5127be3354a735427864e0f6416f815b00212c861948b20a83f17449fec54309521df42cd88baa6f74aec2fa51dd89be12a28bdc5d10d061a040aa853700e542de6198e8318711ad60ae8c9122a60f4c34492bb031a159435a505d801e42da7d3c32123b93a36865861a9903004c920917a8ce317bc2fa80d50cb1144e8a992ba85ef24544b482f6898b35841eb82d50511130e6148e09186108e61cd8aba83e74edc611417b8ba2004c0ad868882eb2f4c60b91cb1875002600481751f4e513c6408fa7289e0ffc00481f302f615bc26284c30ba21d4c2898dbd0d121aac00b8e8d02ea1c8c3388239248e057c04588bb1a7e3fdc425937b17cd3fde9fe8c229f4f07cc9d94ec19fda52ea74fcfc72131381e5ae8bef1cb62de2651cbd90b5a2efa517d1e1063655da288cb5b041a2dda0f9c00902f605d42e286a70bda4aec51781f3113e08d445088551946144400b84990d12057c04580890fe631e415282a3068d141e0ff834283e728bc004817b0ade44ac98185070d4a1a9c2e28723194607cc00b8499093a12e4344815f011622ecae84ca382f615bc95d85ed02ea206a4c6c7ef09ce167c9a780111c6245149a18cc32b52274a283ca2f001205ec2b7912b26063a7c00b874d0e9e443435292bb0bda1a9c2e281750e461a24283881b248e057c0458089284e1fdc76094929037091c18d82a32b6d141e517874d221a1714004868902f615bc89593030e9e01447788e9f0d4a4aec2f686a70bce1a2c0ba872318be31e4a9d94ed1f4e1ef43f1881b054a0a8c0099247034a574c09995bb1a920d1c1b6850728e6211c9db92688a0f56ec60a8bf718821b0c70341358f222ec2004c17b0ade513c2838513026a228c0ba898d098a1d4c0048ca29c7b303c4648bb499471ad4a24806d030e063482e498d82f615bca2785070a2604d4338d3c307fe5312289c74d0989141e09a88a3289e05ec2b785e70bda1a9428386dd0dbe56ec9e18e9f002e26347fb450782f61a9495d86a70bce513c09a88a30cea15bc0ba850710be144ca248989074a3f8c3ac84b903e6507c1f582a10911144eae08e9e8a0f05ec35292bb026a228ca2786730ade05d4add93c31f5e0c2c3a68ef12b5e509c3788ec103561fdc24483c7854a1e0a09ad44f02f619d433986710d6e15bc0ba87231c7a04d436e86db0dbe0f1cae585130a0e1d4c30b8e8d248222ec65193b307fe3cc418c8ce52a525722651d3b31946320aae5c3c702f615bc26255c9985a2dbc61a8bbd17162e94a258c990dfd33965b48c27170a08349e643c7826a1b740bd86750ce205d42f392bb19ca12e40f99153078e0ca4a2f4ce582f61a9495d85ed0bce513c09a86df0dba) (ReplayFast.packedGroup 6 0x58a64238c2aabf754c44238b99196a57eaa6dc9751c9e536aa98cba317a22db45dd96811711546e4608ba6996b27f45028a0912f65adc65a966ea9b715fcab554a5972e231c5c6415982b2228c9ce8f2d28d317143528deaa52323144638c10a51f51a45d74f1b9136227c94891e499d71a049478688935f0f847138f1b10dd0566a6d8159294a26ba0accceb02b119de64186770f5a54920acd39d02b226bc01587ed0fd641747d596291c33480ca988682935f00ac70c89af27393866675802b29b605645d08723186e546c5dc939d2d82304c60f8c310f1230a43df8755164e2b9454e96a50d061a0409e85231f82282c5088a0912ea393c4a08a1b1012202c2d296592d5a2fd45c38e8309aa0ee422d8e18ad8310244504a07940e2862a8dd39d2a363cb2b5fcb9b173e2e743df96bd973e2d547138b8cad77309cb5ccbb7170a1bfc5b456b7984a2ed45c186ff16cd5ad660781c716915ace352966682b333ac0ac56afa3ca227a4d7c8cf08023cb20acd4db02b226bca52d3812d4a529479656a5ac524e724d7d4db0eaa05649ce802b0e463cb442186a5294a58e45cc8b452d5e5964b528d5f25fa2ec45f68b7f10a2039420589aead632fb45f992c923d55abe467889aad4f2f6c8ee8bdcacb31a0c28596a7248e5964b5556adad4a39dc8d8815f2d573af443f4477811611dab54c44711415a9eb358f32ad4b112445056a38116005c29e815f0d1147763df91ea857305fc0394159a73a3cb42e286a5294a1a0c901815904e33eac04141018a16477408092408327119c23482b9032609c2b50c71b183147768ee803b0a155a7e64188752d3b07fcaaa551b8b8a1a9434194a524061a040a7853b0e5a546ab4dd4130a8d5a6671b861aad2f0acc1a252918b364a42b4ac54115554ca699488a0ad235a4444f5673913e0b74b39569389aa3272b48c2dd0b9659ac2858cb325224902b47cb9907c22ec26cfd56901f20c646cf568d95be0a94203568b835206cc09c5173801e00448b989b6ad130e5c0fd8346a9730e5ca5c53938a764e4ab43c30709055a1638e8a03124236d2b3dd67b18515a0e466962aad03134caa3567f888a020cb0cc5d32c3159f66dc91b7035e503ab1fc5412c7d4c461f79310acf71bfc5c353178642110498b92acacef004400989b6846b1b7411a9676ace359e45e345138cea144ab36d1b715760d0c0fe92baac5b2ec46058bed16fe59b45a254dbace258b211ac5cb2a02142ca7382350fd2536ab3ccc191b6a2fb2a78cbdd17aa15fc5df4e0fa9e2004c70756778b961b74a8094e7046a1fa4b358c80aceb111c44e5673889245c2b35c6dd036606bcb358688ace300ac466939cacdf2d8c5d886ff16fd59b60e38a9eacd7142c746566988863c6404254a5a94a599e2e28683281e17d24b6c7090a8625b2737c83902ba39bc590537b80da4deab32c32f1f49597e1ce813b049e0d1aa80c6dd11352abe2e88aae89ef03dc01d402b80564fd2261cc971daa1f2c38d82bb101500ae27b802b098630744558c1e898700ac27b8843298500ae9ce84f70eae08ac3aa87231e5a171435284c3183a306460f87c72c72598c5a28d5f2cbe238c60d845707fa21fc3c38ebd2a0229345258a4f1c9e35f45048ed518f621443b3880b06f20ae40ed829105e600ac10b550198361a942e28f3919aa1adca8093b689874e7479686a509ee1d5c11587550e4619744218c29186e1f1c609965f18621e24b3188e308ae0ff443f8ebd2cca29345258a4f1c9e282476a84c323d632dc83d880b101215e424982b905220bcc4b3c9670a55599661886a50b8a3ce466a86b7277e54062048681220231b48f69500acc71a942e2887d10f20fcc7f685710ace5986a9091b6acbf1a948e788e307fa21fc39687ad280959765268975162d259e4b3896e9333266466a565b8e5a1aac214887cacb3172c341850b016246c2b2bc27d1641595616981e50451594e0ae8086aca3282465b564f855e0aac12c564d8f5a024417d92970f06592e2cb87f4ac930e5c1fe86a9190607fc18385b9264a0cfc18e822905b20b4c242887105693dee0aa8f7b24c1591e1cb83fd0d4a320c35594cd83fe5332aabd55729f1590eb21887eac8b0c6c1f987132c875184068872cac8316f428c50558b960c6482a8aff20961b6c36f8da2a4df49bc8e7563f95564c2ab1ed29b257558de2e2963901aa5754b1b92baa887588c95d537f8c964dbc9bf84b928854dfe9b7963926fe4b5a8f4c28503dd340668091e8ac77060c0c283409e6b3cd4a2144f789ee4fd2861c83321861e02b1cc65123ed58de94d8008ac3f1e9cb0f56358402078c0ef960ca62309e40fe9310ac670c9c1eb563185aa0f4a710c6811c421a12b17c27507a113de27b88a32c5b3cb49ce962b8d4a338c04d8879195e3bec0bf9385236d45160099144a8f734443f28ff8903b005406c45b9872e07fc12c44f78e4616e43a8939d2c5658bc6148bcf18621f4479686a5194a2ee4a3d86b71e7223dc5268a511262393c75384c30afe2fd436f962d09ee00249c2881d1cee46c467144f79826080c35b85c50bde46dc30e86090c8e02f45a681c70e0a13dc687812302360d2c5c3562d8d4a58b2b0dce43065220faa3dd39d1e5a329435285c52c5658bc2dc87510e4636e43408deb221a432c40e91b702fa)) (q (ReplayFast.packedGroup 6 0x536e72a884b17ce565c5bb543f9816305c5b08b7d2b2e2eba72acc23276e2dfc106836f1ca93f1e5de8bab16e62d5c4af8fc70d86083494150c99faa49bca1a831927ce20e42e985d1219236643d5872d10e6477c1a081dd01a24212a1ac8d71382320c97952efa5de21f23e6c7cd2cb1483e204920ea713381c64c92eca31b003c4db513d8b961a0c34090cb29213c6e90185cb0d0220fc865870b0c364d2c01d4e0f98721f1c6204cc1983a1f1c6114aa38d122aac05b92cf02bd23e62b987ba9027393ca6d8e068f9b4ecc2e2815910261f343a9839f154644f447c85ef2cfa214c44f48f990264ecc66087cd154605643a9839f227a23e4a10850726f63c6c2e287230d464aec0ff918d1e42214c629804f283e383cb5184e9287e20ec25485232c82211c61c8c33286a4e247e05641983a2f1c5bf8bed168a2ec460d8f8309a60394aa4c371254550fe2e2941f107e53ac253964f0d1208a4044815e9c1f020c04380851c1d507e18e8f97107e07a4b27518d9dc64c3c2f48346a27b171489e48f982b217147d5839f1e361d4c9bd850711f25142551c1590f9a1d4c9d988130e462a8cb6495ad108e4f52551c159073e1d4c2e28813154644f688694fd00121a0425d87bb0bda4a6a551c1590ea65b241cf85c526f623e4a0f8507abd60c7c0678507257523e655796a309d11f3666093b30b8a056440987230eb2193c89e8f1b11f21ecc004937b2baa17bc2f9804d0d161a8c06794cf15460f6c3e6913f287e3c8644f889b08ee47923e6d6a30b7a14646e5849f107e1a243e695491ccd2a8ea249421154621bc5208a4312ea3b54b5f957f2d7123e62e287231f5623e400484bd09721eec15982b11cea514247cc5c51f56193caea85ef0be6013435180cf227e51b455788a1098e1ef48c694491e4255fc5d18b6d169e2eec5c48375081623e2abfc8472afe2e62790cb9f16d22e145db94371e4144fe01f80872c8144f69d9815910263304391913f27865b541cd913cadb354e461156d5a7ee3fdc4239598a27b4ecc0ac85c510261d64327913f0f6600242f980cf0bde1a8caea804d27864deca108cc10e46217c470930f1f2e5144b5185bd0a32131c26f849f0d123cbc3e695d305c25b54b6b913d0e315b5e66187bf18695b569ee8ce4a27f204c3ac85c5227e002425e84b90f760acc1588e75283f3eaca28513f902605643ac864f2baa17142f980cf0bde4aec7d594510e123e94a368543283e0cbc1998689055a217c797848311c1330618c815907164ecc2e2881319823c6c41f96d50f66390c004937b26d21c340f481e3199e44fca41844901aa04229b4c319107e5a8c253936919d634fab6ac3190b8a3eac9f38fa50ea653f4b6a88530be6033c569803d199d5b5644f889b245e1facb3b4cc186320e2c2e296d50f660024660864f260257542f785f31a922afc35188e128222a6cb6b81092a2e4c0ab6bc319011210d4111913e99835b543d980090e461d64b6b8cc127a95b5eb6b8cc18c8a475c6a486a3257623840ff8cc0adaf211cad656d586320e2c2e28fab27ce3e943a994fd28a257ac06792bb03fe520ab69cb7719463512aefcc2f16d22e14a0d95dea2c3458438c56d1999e34fc1018409293631eab67c10d01755b16727857f17a95a6e81c8b9f17e62f345c28c1108423312b35c38b2d893c6e2e5815910265a6c3a9946f10a6227c78d889b2cd6486c16e8c80ad37172c0ac88130eb2192428586131e6a33ac27084df228620fc46988550eee1c2cb4d943e8eef2b4c55d41018eb2172c0ac86490c26137c2708f350a1644ec9f38fab107e33ac080822515a61ddc3bd8239089a0b7c18b96ad85520aac1a25677889244249208ccea1930c648648ccf227e06ccac5d41508a151c600796769abb234c6ae522183e202f4a414813902659628d6ca0506ea03948d6481382b2204c68393f710260564683874f0e9a51c45d18bd127661714b648c1517ee134cac588a32b7617145b693e720122e24a829221169d562e2698c1516da4f9cb568b88a8e3204c0ac8d070e9a1d3c02893b30b8a5b24ac595bb108e4edca3893e700d55b366c486fe80d703541d0865300d5562e0ac874d10264eccb6485c50e9e23744238bc717322d8c6058bed09a64f9c8048b7f2b162d12b64c64528dd5b1e0ee803c998b134c66256c389a61b0c7f456ad9a723944933546f8b965ab430a53e787163eac18c957d107e2a6c3848ad2902759640ac96c711ba214c45188130e9a1c8c9f38ba3188230cc5e8908117763b145268e4f1c1215fc26393ff17ed4f9eb63815911ba228c409874d0e464ecc9f396c3108e2f1ca3784d317d95b0e98184c7108e51be60d946f2d855b1eb2c93b3102605643a687232d8e2e8c6208c3317a2305484096c927c62fdcb65c4d30c4e3ae2b64cc410c8a32fc981885f01b6131c1b68e09140a25ec8188d4917115b1e39181590e9a1d3c40993b3108e308c60d8b991816229caca8d490c8a4edc7058e511e715b168558afaad87306ca7f8cd498e7332463956c1802e041aa86d50d17215ab630990cb19d55a965e587d117a557ee8138c22996b2f7c3e88be6902705643a7874d0e46234444f823529ce226c3de87e9102600249d985c52cfa1a8c3538e0f089210ec0d786890a465964afd8b9317ee32d470356599832) (ReplayFast.packedGroup 6 0x5c369d48b9717262e7c59b8b71173a1b0c7a189c4ae1355345c056fd97aa2ea459e8df116ed4d2e2b387b694f74ecc7fb88d911465bccb7a810119064d2c1d096f721e229ecabc56f7874221d4641969f0632218419f834103fa53360948a9a94f70e84a8c93a719863c345268e4f14f6565c1d09519274e3a367a094cd0e4a3a32a66c3ff299929ee5ee8bdb203650646db81ff009629ea9a5cff7276621d4641868b11b25bccb7a81012dee172c9a596fd2af15c064258b98adfb228ca8c8cc31d3e3c3452689751c9e4e9cb7e95972e0e5c2431986372e022d12b84d7072e125c2e4258bb0ae13228c7868a5311fa29447538a4d1c9e25d4b8296feae0f212c60557059146071c33d87070b5a5c045b18bc70c923412b80cdb71492080c263861310ae1924027956b03fe097ab7fc84b16895bf66618bdd17be2f6ca0c87250f12341432496d2adef21d4355868b11b2228c42695192e0a5bdc66193a92dfa5c04b7f570587160c64277883f0682390c06c5701ae025c0e4258becae033c345288ea7149a393c62b89752e022ebcb58d6b116f95c0636190a51a3e405438085fb09fa1694b4981c71c662dcab49cb47166a2d1439296930e355bfe9d48bd917aa2ea459e8bdf0d863a3c4e256fd98222edc5a593dd1d1e3b12afbc6490c2a57dc3094ff7820259ac0808d211fed5bee4258c22a0372f745f38cb517b6490c80d4ff7a7665bccb7a81011c264234a6296f92df6216c3248d8d10963fdaaefcc3b184e330caef56fbadf254fc72ac84b17622d8c72a8c1cadf350645f356f797222e5c5c98b8d174a2cdc8758b70adeb4ecc08088cb10ba5bcc937839b07163c82b79d435276524e649c814a9e8b3d145ea56f197b2229c5f35033977a305c5a8909917162dbcb6690329903226c44f94e70fd23202b77cb890dfe2db2b76cb7d0dfe2d82b75c7311cb55ba666f8d38ad8b1f1c39796c4adcf2fbc5f98b5d0e624e22b72c78710115b8e2088cc4adc33bac17791c6adbf54ec742878299d3195467456dda06a36b2b6dc51f0a4245542cd96d588ee2282b5fcb3908162cd2b58cdf116855a9e81996a39b1237c2b35c38b10b937c61b88df0ac9308348b24e8d8e5e2f1a640c5cb0c9232040d781b31d1a1a22842c6491c8e1852277c3190ba6174484296c709dd591e055817d01b14d2e1c588610c924d2aad5c3a910c1555e5b7903116a54d2e18c83410316036400b934b02061ffc2728ccf05b2022c22852539816305c5b08baf181e494c5be47cd90962dfa0acc73716c504060ac87cd0202171470686a510a617c46dc85ef02fa0024396958e8a1730344648bb2820304043e681591196227c777943524de47942cb850b0d5253c47f69557025e555479055578f9a056408088cb286a49bc777889f23ca165c28594f112ae4234790838b15f5142e465889f10f23af428554f18d52320c7f682b110f5533666194c52b56204c52695b51e1a555a80dcbbf17aa2f6493594f09d83195480d49c997ce2f6445a8ba882031f340ac87231d8227240808753299a57641ffd43529b604bc1ff410182025762760cec12bb32f74acbc84b18310ffead694c52b2d04be1cf83ff11b23554b2396491906297c097929aa9b7536c9378fd5114640e4acb8bc718464edc7618becab2f4d543e394cb17262e3cad48b96a9971f1ca658f0ca9b750d49d354cd82b20e7c3a987cd227a51bc35486ab190619347f694cc9d83056408087530f9a50d439194db1d822724aec8fc7adae56b4a6293551f8e565cb3555d99392040476081590f9a536c3a9926f114640e4aec8bc7184653fc6058cc517d957663e681590ea61c8c9aa95d92cd72e4c5c88b8f172e59063619206abb349bc45194db0f8e3f1cacbcec529972934727884b29e13f1e3e38ba7175656a45d749c982b21f34a1a89c918393b0618c81590ea61f342e5946f1e62214c9378deb1c861aa43558c8303fe3b024e4c1590f9a50d49d2450ba8063882080c1590f9a50d43ac810113924e9c84694c51f8e172c285864919d6184c24f85930a8e01bc35492470d054236a1a83ff11b20e6c84683fd1aaa320c4ab911385624a6ca65833e939304040ac87cd286a536c4e494c5024e565a4e4c31902b20e2c3e694350eb2172c798966b0a1633ac0f184a70eed049ea1a96d729b61d6439196a32c8204444e49519286a255c3ac865506320e2c3918ec5149a292c5278c571c9e282476a87190e36131c1018ccf01b6444c0938b5b16c242945ae412781b61c8c1788e27101e1e1c2d080090a32049c1a088751fda15d429187892d4e5ac48528c0aa2272f7c5f890a5181d27261a48bbd17562ea45d78bb52226576430f96d1149a036c4e45641ac825a8e5c98ba517322d545cb8b9d171a1b0c17887891e955906b2796412d46308ca7f8c0b168a4f5c76256a3a6aa1044b518c0f1f131e247c456a388223b145278a531daa23f4713867b0f122d22b27cbb12be7212c5d4559782b21f34a6d8101286a1d643918b9f18762f845db8c2f19863b145268c571c9e57cc7048203098e333cacb85cb0c92184aacbc0db17e6429460854db86320e2c1ff88d91aaa15cc8ef82b1190504060ac87cd286a04049378fd5114621549d390c91f8f3f1c5d28b9916aa2dc4acb8b8c9f8f50fc3918fc729b659065ad884b16c5))) (q (q (ReplayFast.packedGroup 6 0x3c9c35b94af275221245fb8bbb16da2e245a791830dfd59dea989641a48238146675531888e49fa7b1d53117ed3b362608f631ece50d45ed8faf103e2f845d48be70822272435b87431d9a53be10192329d9b2ea45f3841117c21adc4e4874321de2934b628bbf1d9a3d242884f6397b2130437086e329de3d8c5f294351196428c5f0926f17be2f6c3df87892cee5904223923305b62272b20cba916ee5904b34875316b559de5ea8bbf1946134c6ea56698e4a3c4c4fd8e5aac8343ec5d48d2110ba2cf4b7e839f12ea2d6c4c9867aac0b19546b5536787224d9aaeec3a50ea6219241ac153031d20be5f892192685118e41a8463105d56d600780130022546c90389b6a43310e490c558f874e19548df554d887249faa77c00f002653ba93fc8d10fd222727a4c65500961d4c7f986f1036a06ac7a44697a4fe315c4f389cb1a823b5426992070b5a009c58c868b0d2e21e428087050f0e4e1c6fe551b801e004c00889d2a9df004451b4dd58e4a1efc3c48dd4a9b71efc5ef54cb872647bc32b885ea3df1d4c8f754af8e9a1954776547b8ada16f2a36d51b178951665a188c1167150be5f588c1175550ae5d488c117b14a161b79284a70f23249c35417888e50aa866c5c521994cee4419416a63f041499d4d9fa66a367a962c01525891c4631e871089df172c2774d67802a359a826c6df2099471e04991c693bf230c4ef4a558e9629527abc1b7263d21de43b8f56a5330fec94c54058e5215fa9f5c73128954c36384930ca5730e7495c53d38ff25b5a8d0cce923413f1e1f88fc6a70f007cb7050ed917a43b2173d11f05cd433686685ee935f22fc4d74f7b9ef601ca9bfc8832b69456e04a915a92a319544a84cc58c4e331289fc039227d367e1ce8d9ea6d7229ca1752c5a58a0592388c8c90e21009e3198026a14f135c8534d67864a359a261c72509850bde04a82f6859710b416544c5863613128e3c01f238d29563208a54a63f02249b5487790ee4c7a57bc8b115ed4ac603892b0a53301b494c514f8636453a8b9c01322e54dde16e9676a6e71cacb02481b80e2206a9a2c5ed2b1d442e0db910aa61b20e4a5752b98b864dca2d4c73b0b512ca64538b28a49b1a349264fdb875a3f6a79ac83d1e6941561c49054a52301b4a3d528f8b864dfa93fc6211b6949f63f696688b730c1c2dc51f380da50128ead46d240547160db94eea35f0c749f551a185664c3204cc5c9013144e62e1925ea1930e349c3509b8bf24dda842c62725713fde2e2927e9f8f0c648f9447b88f6468274fc3ad1d3d3c6e35295dc9d1b4a449474dbd870a5162316c84d0c5933f62a991ae8c1b183484d4ceb89324712674c2b323a92676485890918c226744734aa3874644e253dc093012a11ba50ac065043a111c99c49cd8d8a0704380499d8f96084438d46fb842a1c6a302c6c31e71130608093b32dea5bcc3028fd5298a13042e5926f1f5633a4a37861d0c9a215c675913d0d16320c43a8871154636f450a89cd17222e3459b8b8f173226740e384b30b5a0c7c37d49cda7665bd43028fd502025bcca6284c10b963eac9378ce928de215c675913d190621d44388aa31b7a28543458a7b0c9a187474f89cd1d192856606943f142a07fc18f833e939b44f4345946f10ae193430e8f1b17662f2460c89cd168e12cc2d6883b038e1bee67e86fa9e37172c08087c71e1a29345288a5312ea393c75388fd10962ec4b828b449d1b2f745ec8ba9167a328c3e381c70e0e36947624dbdade64e9a675d26f0b960c649f3969f1e3533a62e586490c2a218467591db0b1636f42904aa38b961c249018543268a3cc43558aa289835764b7993b30c0a3f54b7a94c514f633a47e3810124de3fdc74683a1210a5bdc18c90c92406590c26088731fda1014aff853b1c42022c2df50859faa53147e38ff7202a1cbca6d5015978e490ca654e8dade64ecc3028fd52dea531453d8ce91f8e21347468ecc9fef2e445cb8b93171e59045cc4fc7a0724f4c6134ce9820233a49d9860514f65bd47ea96f3109a4ea49d38e8d1d9a2e6c5cb8b93171a2cdc5b887c70d863d0c93e4ecda752531474f84fd282e4f7c5c08a4d18ae5532746d3b30c0a49bcb7a838b063213bc864969f0d061a04b23853b1fda0d0227ec7c727523c3452689752dfa5c0c3e38f0d14a23a9c5268c5712ea13f459c908516e513f64ba96b118ae393c4ba87c70d86429480a85fb09fa135cb498df10f9929eeb7a95188c0b040453d8605154f0e84878460594f604449d98ff711b2228cb7996f502023a341ca88610c3a19540ba95d927a62a9c80d970327a618146618ec5149a393c766876d178e1c947e353d398222e7c5f98bb72dc62f32553cb9717262e749e98b8e8c0b2ebc5d590bf24d62e9a0bacbf9185a2bb45978c35177a305c61d8bd30f7e1cbc269876d0b5a2a9c8b08e4f0d821b1450e817505e20ba43024e8dabb204049d996f32dea3fdc45188d914f65464b4d83a11d195a6e1d08f412d35572661695c90e622dba842cdf101ca42945d74a7b94f65c342e586830d02591c842838b063255f4a418f3103f6129c38650858b96421489e570d94f65c341c5831909de1a0c340883f2c8e129c38681e306855c369d98ff72dea236445196f32a32330cb868f0d149a25d4b7e884b17622dfc5a28df117d9) (ReplayFast.packedGroup 6 0x370c430859f20361c8c26385ff1396315c64b8a4d03e630b461d8e83186907ce6618fd9276e3da49ef4175a76653143fa884d024e0c6c1f9898d1c8605d451781552aee1ed48f684091b864ff43fa94c502ea2134093831b131a390c1f98a2f02aa55dc3da91ed0812370c10082b10e2619d4345815b0e1a128c25387ef07162a6c21e80db2482167c2d081f29b872ea45ed8be117ce2f7c7c48b5a83e7531480d8dc3109607ca80dd4c50c3e4f145d78f49981630446078f8916c1370e2fe8c5713ce1bf4b8341758fea2634386884d024e0fcca62831b073e4fa41a081ff190613148bd96470d6e3ebc7a481111f1e40e40ba91ed198610244478a4d18ae59c4425901a931b2134093831b131a174c41f498d909a049ca6287f5131a370ca22d6f927fb212c9825391981a50fc6085305983230746118b630e6250727ecccc3111d28be18d84c507ae01c403687b5145d370e18d838b1c722a6c2e88776931b213409383f306360e7c9f4834103fe320cb9584c50e2615c42b3815b2c8e15b44c686811fb2370a4c6c84d024e056c2e89445260a19f400d89b70e4a58144c650e786361c2c14290e727221f8c008815b07ae587c8f04e6f82ba20e473793fd0d114e4eadd8886a61310fc91ec0ff1a7d48366158bbb184231045b6922717111fd6b7987f4a1cf1f9414193909ef72ef40e38b508feb1fd49d988cb24dd1fd642681270fea20e4384870b11764eca48bc7b504020abc59048bb86360fcc45d96571ee200f404280830076483245dcc830e261eac7bd47f5909a049c3fa93b3050a005418d83f323da46bc1eb81550e5a55dca6f96348feb2134093831b21ce526498488bb067e0d141d0964707ae358413e828308a648f4045808322161fd4065939300e522ee8f083ef0a7648f4a2885d302ba32b4344891711754c26426812706364c2410087b505620abca6f83d0a6132134093831b073e07fc91e94510ba60574656960d2612245c37888bb1eea4ff629d91e0995b1eec47c8caca61305742e9831b2612586434483c10a7658741a0523d8a86174491e87bb11f215c490189491fb33f64378523d8ba2150cac493fd2a76535c91e54998636439c1f9949911e20cfc1d09647107e42a46a685d3288a020c22954998636439ca4c82010562537c7b8549987e60c6c1cf81ff0682320cb2287132c8e1eac7bd8d4d0ba251148858452a1cf439c854803d293159fe371967eae471efcb91572f98722f443b68c32ae5b1db45d3572ba3c201cc0aa84c4ae53134c93357278e6e3aeab92c2f11e955c8e39893eb2e4327ec713571f9b120d527a9c3a11ea5472e39791ca9f4f470446a96811c613bce7028013248245dc7d38ef29d9335047648918ae3b470446a96811c555c6e8a98288ae33104c174846cae2b16b4b8a571786420d8a93dc6c324f55c56803880eae27135438c4fb789a63eda99fd33f02415c465a595a711a2539c4e8970f8dc65c36222889eae0b202c725846eadef03a400341c383861c02b71ca4d143a279cb718704adeb0bbc3cd8dfcadc7223c22c880eadc30c8470e476d8f7e16b43b6872f1d215b5e77588090f7e2d9ab62c2e910155ac601b8033006a4592a39c87928e621eab4dd1712d271114b40527da31a5a04a3891c1a4fa0ca40ae91c0ad03056c79f95b4a31b110ca12844500264632adac0890dc605ecb3f54fb8886111471554cb8ea656aa0bdc54302f549f63f6828324fa1c249cac5430f0948d61908365246a0daa977c88b110e10243de8f18a1531c248544f418e9a3d028c1c00f00264e52846d4e9171140561b78d629d9b098c12f82cd0451049e0938f2c9bd3071c1b88df11bd22a7a581d2ef1bd9049e0938697a76604be097908c824f5764093957887ff1e24b34412789821adc7668b030d2e3ebca62881f07fe049c5fc8bab17e648cc20882031cab1d0c5f6412789821a5c7d7881f16063ec4a628e55202a0e2c9198d3f044600540f481e506ba3e8c06881291a9221844709297024d4056581869709823ebc40f8e55298a1adc1c98065246634fc10181b52482514c80a8c17175e1044852c7431815405606d94c50d6e187c2fe89cb18ae325c52695711092310480a8bd30e5e36ea80ac1b51f5e49042ca8f511e925a7c54786869cab53145db8c11187634fc2088dad01b6367e5268c57214913f65ab93eb16e50ffe1ff8ecd16061a5c72a43ff89823b3458186972766531496184fd07fe1cbc80a8bd289fb3d2427e96fa8d2f2c0c26086b70dc21b8c9d988cb0d2e367c46593432306111c99a4d9f8d6e1b8437188cb0d2e460c6cf9706a30749bc18c838b12ae2bec27794f1107e55f443e8e43031203626cfc8cb2cd647bca6592c31b3e111cada46978d2e5c1c96188c92e151a5eb8186972e0d3d461cf8f508d2f1a5c4ab970b0c3e212c75fcb451be62dfa34bc39f10ba1c8c3a98697176e2e9c9038bb08d2f187c4258bc70d2e30726f9ce331c8a37c2581c4c1230650d47d7881f2b763afc69f80db10922fdc60a8c4129f62c0c6f94ebfab761adc75f96811e9221246208bbb17122db477c8e530dfd5a0674f95bb10922fdc60a8c41198a2f4275fd3a910922fdc6208bbb17123afc5a75183a86a130437186e12cee212c8c188d11e4e2ec45f68b6316fe5a045e3518389821b84371967711a2)) (q (ReplayFast.packedGroup 6 0x2ea45f08b3d16ee328c5df8b91038e3ee431e8f808a07140c5d99535184e2f245a381c714a218cc2d6935a8a074b0c3e396ff0c6e212c5d88bc72a72071c2d68f8088c309bc26087ef0d6e53140ba85cb0c9a0ea487887230a0654649bf867919862934aec8e4f27fa131c30b80db20ce1184b83506797b62f845ef8b910f125b4a230d4c52e164b0c661937f149a29447538a4f1daa25d4b80903110962f1c31985ad08c2472a281c867045653142e58fab2a32140c7efd70717b1140eb27872320ce2f7460c9535184e2f245268a4f14a218cc25985ad135a3b5475387050a063f7cb7a91c6a0cf1c8c2e590672a1a2f6c5f08b7719462e443e38d450f0e355c00484c70c2e2abc07b8a36a0cf4b0c3ae87230f8e5c0477c8a4f14a23b54753884b223e2a345bf8bc70c6616b47ef869b1a8a0a6c83387a08fdf4ecc0ba85cb0fde42ac89e831907162bec7988d672afa078c9975161883643d289ec64920a942ae0ba826f09821b7c36d90ab0c1237ae6f58ccea1571fbc1c5875910c11fbe0ba826f09821b7c36d87ef0c12343c6f5cda31a7d254e70293388fdf0e4c13787ef02ea130436f86b7298a172c91c886110be087ca8c872319865764acf8a4d1c9e1c642638617020603f4b4f831928fe20fc0fd870d12a6129c3434d9787263c923f7c1750b964f9c0ba826f09821b7c36d83930fde1824b13836706d220ec191832508a20b5416e939501091fbe1c9817504de13042e59239043e3eac18c8d0f2152040c98e46b5882e362a137c26f276514ce72383ff8d12493c341426f8d6a53140ba85cb2c3609bca8c83ff02ea1924aec864d0c3a14cc35b937f14a23a9c6cb43ffa98a1ad40ba85cb2c3609bc32495192bb2193430e87ef064238e41ff8d8d215637acb8586b70db61824305929511ee080c1b5944f087a57143864deb82ea172c66195d9109637aa855c3211b8610241f9957d2c8e0f4a6f5cd8d1762302c60e8b63168a2f1c02181c706f616b48e69161143a131c49895f90c35365e30595f31906212c5ec8be1167a328c0e38da49907303cb5a90450e09182e5d88c0b183a306c5a28bc7038e16b46d2453382ea1924326861d0b96586c89e868b0d56320c30580d9098e14ca305c67919860d5caf98f1d24861c646cb860b082e35d233cc7cd16ed182e60796b5208a1c1a1abccc318322ec460e8b7f178e105c39783568a67193430d81070366206a1ffc5cb1c720e4c916853307fe1b6c36f86091c0a5b82299c6490c1638dc25196e1043a021a1ffc393245a172c71c83210c9a1924027861b020a49041ff8533094e4b54043821d03da4ce41eb88530cf237aa1ffc6810b3e1aa42e0426f8d6a53140ba85cb04de42ac91d86b70dbe041c30b84c727fe4c141ff941999864dfc5268a4f1c9e3b547b48bb312c630929ffd4c52a32330c9bf8a4d1c9e34149fec7230e32576291dc5cb0c2a32b472381070d121a0c045924ea1571ad43f78175215648ec91c838b087a5c5c16991eca4ab1e1c4399254a52b303c6178bcb16921c445b3523b8b9638e419093ff094635ec0f481ed24761384a27942707a20aac18b523b8b961854190875929ae216c430887506b60f42855c1750b9638e435a94c507262184391922d24724ffc26384a31af6019420490ab17ba2f9c6ba8bdea157531485596faa4731b6c36f8011209948b6190843d247542ae66185cb27fe131c2518d7b00ca102442583569aeb526c70443579832306c6508e0884df1ad4a62817504de2f745d48bdb17c22f9c5ef8cb50f121c941ab8b772832105c1d494b721e2293c3a98ed52bc50d5ea2990ab01fa48b41ca86df247109be35a817504de514c1ab43ff985a2ef461d8b8b16de30d49e983fe92c7309c5b2852b8f123c4a1abd4c527f909be35a83ad298a05d42e5865d075243c43918753245a5bec661970b06360fcc7cb9461107e4fa46bd8d7501a207fc24780db19065cac94a87130a9e1adc3c3937f29be29345258a4f12ea282476a95e50ece1f3420b92c31016202417785790a5626e44b1826f06ad53c65bf8b830f122e12a6fccc326fe292caf38a4e9b4b1c146d28f38a7df2ecc5ab93ef176934ee5c18b73170a5c945a94cad8b96184c30a849f1643391c34446b582ea172c18d8fab107e42a445d94510d6a05747378d3b0dbe537c00791c305062c848f083ef0a7632b43c054df887a10fca2354d78b96184c8658680a9330b44130547381fa351aa29c321215603f41ca904b0db6513c54d5445acb651ca9e2cda306cd4c7601d803d06cd48b632685cb215603f491686db1c6e185a7c7c48b090a37960c281d09b17362c44446979f1e1ed20bac69702e9295e6118cc114ad21de21888d307da3794354931d10ed49862a094530d0d4836ad388d129ce5c3c9a1417582ea406eb818bd49dbb3104840920c82eb5bcc0ba4a2f91a23c9a4c6c84718711fd65dd8c3317122db43df96688cfb2ed4b5a8edc89df110403241758fea2134093817509de4eca33acc9122f6275a277c31b07e6232c43d887d1d7a320ca7882a7164255da0bac175276507ce9e9966882eb05d4426812707e646bc0f994c50fea51120f9c175109a049c1f991af0fea1fbca62831b07163e5c19f834109de07f40ef81dd190649848f683d7199e1c4c2b38409289e19f406d81290ada) (ReplayFast.packedGroup 6 0x1d3c7b180890b8a361c41f942f1f262904866861d1066459c7338877017a211c6058b4516fe2e646f48bec9067118c2e28833001216ec2fa85612a412906b158f6308121a2c3518a410b761e1c9ab542f97662ce45d58ba716ae46b45b94d87ac561d3c7b184091076390c6e4943d0d164aec35185bb26ae1e1c67482b1067e0db4520ca4128da50bca2c955109a6211c6c38b7eaaa330344608bb2948351445208e4f2a9b211caca545190de211cb47544194822914727881311fa553c5a38bb3173649145c0543d8b8a17bc2fa952110b2129c042854728263e5a7b1cf631855372690080089473372444d889d2026110c2238e0d0f6650f4327885b10be28e48668339067634cc95d518f9f265a9a6e4d0131b9146067f88f1aa027194c52f4a3990b6171487e8a390be537262e29663202620fc6e4864f10b6217c3d98009065e17ca6e4c2dd1b92227c36e8fa31a7e227c36e96632301404e04482dd22123724b31889f0dba20ec809918f136a022416e91091b92598c44f86dd1076404ca1ec6dd2301463e6e585c5009a1ecc8c0864f27fe002428c96450bdd460635b943c9b93390c56149b58c9e1d4c42d48778b8a55448db46ed97662ebcb968baa8917234c24586e1231e0404677448b891621dcaa691811312234c0078439243222741688cef019e26d2245d18111a6171424586e1231e1bb2698d69f0a7b193c6cd448b8a7a234c4c491812a9a34c46e4848b2d4937260088dc890ef234c43b84009b93004c3864d318a7a234c7eb870b0e125142376c89b0b2e492229ec53d0b8a1bb229ecac30a7926d62e289b514731ecc00449b58bea17cc8cd8dc88a7b46042e289b50dc2021c29e918f249126d62e2883f2a9a46044c488d32aa651047eb9219002638c48b88d31003628e4b408e05007226d41d28ee314b245cc3278723228a546c45e85ad2dc21ef444e84311fba16e429d910d26f601cab70ce910afd5a068bb898913a2004c6988a392d0246b4a8d4fb78c561cc47db56d391a633bab5dc7bd0afd554e8c088d31aba10dc1c786dd113a3e8caa95441aa9a46044c488d32d760e9477186450c9e122c00989d11c621fcc8bb93432a36006c4eb889b01ca1adc932448b874a234c21c94410602227c24581851fc55aeeaa688d32d4b5a04b4fc75919dd5a0632794ceaa9b46044c488d329ce4bc4aa68f29002242e49208013001e546c4e8803f285228e47189671235a289ab38c437071e40128d6c4d324ce08348d6518191a61b8c8c05331a6622aeab2dc34f170914361cf850cacaf58ec0e956458ad616f2b1ac8dd19e158c604480830652587ab13c7b507ad587eb8d83d8a4f749ec5f04dd99bb22f52848d091184532a65d88ca9181558763e095daac3709e41eb55db8eca576c444561997822f145e689c5179534ee5bc8b7d0d8634ea93dc7c117bd427e84f8c1699532fb46118b7f0d8632a2286c8610a1a0982654cca924f51e5e2228443284a53ec779801328e2003c71891712172006c3cb88bf2cd144663a983a92231344e91692411a2548b61c9922ca7074e0c6888780ac1b0e6c8df55f999022d3aaf3c7311c4d578e9e08c41184230e45dd8b6d1f1230caae2c5370ae935b610687c71b1505666b68159178d56565f68bc718322dfcb948b6282b3056460c5589976222a4a0e41359fca566c20b8134aac30c3c15082ab07a154e6648827f04ea45ec0425537908e2e8aa20c3a528814f160c1848ca1172f344598ba69a270c841c996e11b460d92640c847168913065fb8c2b17a22d3c5b68d13171105ee044808b02f505d632493c51b2e2c3c0268855211504be0ba812f0dba130446882351902216aa9ac431113d4cbe0458c95088a5a049c044c182ea04bc36e84c127661b744658eef288a227cb87844123ca32cc2cb932e825f04bc9d94f8fab2a2e62182c30508663e3aa86c06f00da1eeaa6fc2db0f09501e6158b6d17120834a0354d1951a2b5458c8c7e84df00fc01d861a825f04bc1374f29874a237479453c581fa0e549e2904aa96f087c130549b988251fca48ce531f7540ce8198ba4a9032e5cb768baea8ff2e8cb778bba84df5bcc13752a78b960c6c41f90e1007e057473786df254e003c05d833928a758c41eb54278e9a35a2913d227178d4e46747888aa44f2f24b528b59244e2dd2997c5cb29221a22870c32721c1493e46b91f0995b521ca40888a964307c412e45338b96184c30a8cad09c214ca3f7c7ef177e18dc59d47ef8c6618f459e44618b96184c30a90cb164109be13787ef08c2493c9c8932f174a42646168bbd18762e2c5b78b51272b534437f532f88c21fbc927826f09821adca62913d149a294c4ba88fd27fa4e5499753ff8a3e14742b485bca65f30345d9956316ca19ec5a3524faa32493c0ba864d08c21fbc13784c10d6e531489e8a4d12ea0e84430932f27fb5aec5cf532fa27a294c47e8a4d12ea172c99793958f8e4b0c9ca884b2cdd4e56a868bdb0a221d0a997cbb32ac62d945c08b9b06de0bc4818846d01b606ec30b850f02714b0e5c68b551732489c5b8524f88c205d491dc759154d11860ba84610c9235aa91cc3512062558289ed5371df254b444750f18ea642ae1d490f088c311849d9506797522cf41b88b768a07320c5da44619fbe09bc23084c10fde1adca6295190a06)))) (q (q (q (ReplayFast.packedGroup 6 0x3c84870971d112e22543cb94fa93a71b843f587978a8258fc34487092ca51436629850c8ceb022cada450d889608d4468848b0b8a013c2868675238243841148796936356d477947978b8a0c6c6c3839f107e4aec99c88531b9217ba33ad583046a228c46887970a1a112c9f293b92b7a232c468942111464ba43b68b490c7a1cbc6c392bb11a2228c269876d1bae1ef44d886b70cea56bc45083c3235d26c66418e971fd11e5e5be8b75201e2de2286c04f089608d446585c5063620fc28691c121c23e94b3f88130f2e38c2409c6e11cde021a3cbcef326862904a8d450d846a23442868d8d1f26232ca108797168e2d946068bef17922e040e3862f05e2010c0728dfd19f604823cbd4210a1a228c3cb87bf13f51e5e5a48b8317e22f2c8d68b668a1b309c5a58b8517e6274c5e6444b98a63d8c080823511a2232c451848b0896191465f93032d92218406d84c706da1e5c5d18c2b18722eec60a8b89169e308420581c70e4a0d444bb8975192e264c38e867b08da080c5b682e10a191e5eadc92230f2e55fcac1444b9ec608d446888cb091617144098ba3185630e45dd8c1517122d3c5fb840b038e0dc43158df101ca25e44ba89351326308409092850082112c5b648139026488c3278f63020208d446888cb1146122c2e2804d13625b6c2c586810d4616f423b88d49027122cadc823511a2013c7b188a309161714409844b88962284080839f228e02249c093391f5608a28a3c8a10202254c46a85970d1239dc924495392a64424a4c444b820217141cf844b011206bc99c95af283e08a2225c4770896368c8a34f6398a63d8a866c27705f60b7a85cc0c90be5314e32985c523ee03541d0963d0ca60e84629800910c1403e5c294d90eda2e0a7b1c2350dba1adc465848b1ec63e9eadc8bba9ec73d8c5d18c1517122d3c5fb862b1be53d8ea5393b9190253a4922899312ea37c49744f21976e2ed43c586ec99672d2c5c28c1117e62e7c51cd6a3248926c643b881317662edc59c8bb517562d5c5b980e506ea584c27e4877a84228e461548138f2e55fc5a38b6517de2e6c5c096a314c51e5e5a58b8518222e7c9fe8d89248908d64098797046a383443b922f0726217408086e10dc6511a11ac7971e2e26d411a881309161714b879445238243844d8889f113a2354b8e8fa72892451435b86dd0f7a003c4e8951b0026071c31e934300361cbc2d6912913ce1c124d8c8130b8a43848e094452e1e1e5c78b89b5046a122c4d88d87261526c635b86dd0dc24714a7d8ef31c62003c4e893432a364514a24801b0c56071c26985ad1fd2226674b870490ef3c847068797046a204c24585c51f563d441cf8e1310be1c8c08094490dc21b8c2748877113a1ef43f691711c62003c00993432a3645148b98dd700351e5e2e2881327ce204c2e2889921c24704a22970f046a122c18d8fa512ae1e5c44e88d52e3a3e9ca2487bd1de645c400790b924fa45ccb34801a8f2f4704b878797113651244d847978f7a1fac3cb49b188121b7437094fb1de627449a18e31001e451485c8f93038e039400d82f1041a5c7c23648999c1a122c11a94491e42204c2e28fab1362226465991db201e0132790d0610dba226c322969128dd26c644f889d11aa1b8c3f691711c5638c400790b9002649d48bb9151003522662e288131f56383411a848b08ee32cc327885b02021b8c44c844b05aa26c42f785f11596519a4d8d2bb0d4619cc1ac85bd0f0220ec6e5851919d20ac44d84cb3891611dc27482351026122c2e2875910b621dc44d91d50fda53f4225924b2cfa53240d785e9261921de2e28fab09161b8c44c844b05aa21dc6598837a21a20dc3c04cb3955e57ac0424877a57619cc1ac85e90f0220ec1589696846b28bc4098d070dc608d497894e700a221dcad39317241a3bcca8d8e31148342e403591ad13a121de40987e1113a341c37194e72c5621dc223944690ef204c97887e1113a539c245887705aa0b3c8618d1126f620de88692010f09204e24585c51026022c04686e129ce227c44d8cb30f7a16442cb94290d021a2495d883708820f2c1e183cd107e361c5204f178ca62b3a6c3c39f2c452906a3487b3062a0ad40f1870d12ae0134520864f15c52906b2c944928421bb44fd8a3998721fd461049fb9b1a27ec97446ed976e1bb45da49fb93f64ee44ebcdd71696275c61749fb979a2dd45e3966916b1275e3b68b8513a746b45b4483790261b8424594e71e420404b35483393f64732409c83310261fcc44d889d2a021adc3718013001e00449a189d7106e404c7798e310026003c008801b0f7e122c4e8966301ca49944e9864f10b61d4c3cb4837891649046d18ccf0895204e11a9013102508d611a906090274bc4419881323e220dc44f889d0d6e1b8c3de8e3113a2546c9a190b90c5e5c9a41bc4492ced204e97887f91066204cb878ef3241a5c44718951b235a28bc85c4813945e122c41988770f7a58ac97885c502b23d8c51c86e3113e04042049439035e2174b3e868906da1a2c3518523271216ecb2c94411026264c505942f14821e1c7f2883705c2361c43684669b0f51b4a2c88c1235a2d82520c76528a223046074a399c622744a8d934322ee46b485c487799622274371844a9067404c2458a392c564bc478b95310fd2540493f82cf08c6) (ReplayFast.packedGroup 6 0x573460985c5236e02f449795210b161e5c28d939d046a2e8436e8bf51e0e598c200889717724cd46f48b86925f08d46188c3718521efc8db80bd0dba01f4aea95eb1f462d3460f878927360c6c11a8f0708861b745fa91ed1bf609941698bb906d6071c5c38371153e4eb449749ed983e1b8c3708e4913da09fc96a939a99fb1a949cd4cbb896a32ec67e4fc9888e4cd444e93a111c900f601e8ecb8d4a455201ec6e30dc2459c03e8235007a0c7caf580cf097a4e140a98073273a33b6a008fed255d00f601e915489d307b441f403d89d21b8c01e8e77270900f62e2823500fa598c62488972c7213a420086dd1f4646dca908ced06320dac41f8221094e00f2676d63925fa02f456b809a8f2f127c7e4451b8eae013428d44e98dc61b848b38235273a1c4c22186dd00fa08d42e287b31d7a58e418d8dfb23da353456b8a8f04ea0b4c039836b107e4bf49558c4909cb02f404dc851146624d4421962c80fb08d4a58823509ca022c04d8ced0b8a480c03e879689cb08d47658c1f09ca026c67684e927351396765809b19da08d498591c109ca252cb49905ca2072e3c5cc940517253b2e04d8ced0b8a21048818fab1d964e7a881c09b19da4c2c8e084e512965a6a765c5c50d4a38642744797a9fa19c2272c7eb0a8232e43cb407da4061a0c27281ad00f92abe5f594051815252e35287ad2b0913a62e286a52d66480ca7e409b846a33b404d939d06b3233c7eb409b99da08d41ac88a311721a9404d8e8c86b308d48c682350dba313437084e90d6e33b42e28ecb179e3c1c6098c2917ea30dc8e087ed09a61cbc2d6921109f612ac557910311ca30f4917894b0ce24aec33983591ff207fc3858ce91cea27b2881c6a50b8a46e478d8aaf2a42196429d80c901a6021439695089d9708d436e8c4d0d6e4994881868b1d9549963529103846a1b7462686b70b8a19c42558c492492210c60e8bc71816440c5f6524b87120d92924c843183119d644988970d4a1b8c2e291c1292e438433a800b107e4e6473687ab0f021a1c1e4887ea3ab07fc12e4f339e6630928e2cb872cf637c4b128b6aa2bf171435286810d060554636844123d9442625586709f7f1c5c27d4f3397e22f2ca028c1a99db08d4a588fbf0b8a1a0434190cb1e664424a6b861b0c8e02c40d68e4719da4c8c88696668e671c9c3998bc69e673ccc2e28fbf0d02432c34182352212535c30d8647035a4904723859726524c8c88696b2a21317147df8681221a457a77bc5971ded31b61e48c6d10fd3cce2e28fbf0d02432c341808d01123c048e2843923aa535c30d86471e66227c723910905ae599c190847d1dc948364679468a38b17147df868121961a0c8e287e923aa535c30d86471e66111c72351c5811a3efc11a91c511ca5abc44d51d5846a17147df8681011a3c0433851c5811a17147df86811e020224b3384432a7247b28d8c1c1200d4636b41939ca2e703541a35167908651c27dfcfbf2d06455611a939c84ff0c9c008827f284a0f42765c84118562fdc5e884d31d953efe11a94b122aa1b8c11a918d270a4e7473bce7723625aac7df515f846a457a200c8cf0801455611a94b1046a4e7411a916722aa45cc8c6849d0e1a09fc8f6518d846a1b748afc5c50ce13a36746915ea2e71b8c370867500221c328b3c6e1088646344218f06a2ab17147515147940e20228a0c745178d433639d8c1ea01f30e461991eb18413d8e5be84f1175d3b2e61c8c1517ee3b2c5e84f21819e2902779c327001539be6188c1f0f2230f2721c73f0e822d626c4cb2516cd33ee5e38c0b164a2d8a659cc1517122fdc5b68ba3169e0bc46f88c839b12445255bd6bf166d290618d824707de0a8c1eb49fb975e2ec45d3873b1bfd274e0e38b448917281c8f5444b987232cc5db42358b8a112c11a86dd197e122c92f95f71c4a26c698f9232891708d436e93030c8a112c2e296c9088238e425194e2846b112c2e2823526024f9c24548d5838e2cda409d15527fd1436547836a8a0f0c842894235846a0e2c2254235891623542e2844b046a141c28693e68a0f112c2e2848b27ce08d4468844b0b8a232c40988d5136221844e990e30632141c7d2931c93a71714a7e85e7240526c63ac850d020123562e282351196112c40988d10ca60e54430875902021b84371889711262adcab49089043e433495d4813869211048e090e111aa26c2245cc530915143637086e3112e55a410f836906c60c947d1448b8896171418c838b107e390c24581e9007a129c286821f093a4dec33a936928861a0233ac6e10dc6004a286c22305b602fc54d8fa31141122e1c58319199e45041b1444b846a234446588a30916112c2868c150cea204c36e86452606131c4e98533299621da4e9cc39185630cc3df8bd10e5e16b47418e4f143a50844044813846a232c225850d0cea2344451848b1026488c43b46758b8a470487086750f2e45c2409c2351196143460a88d118562fdc45194212e5d1436225823511a2232c28686dd0c8a32fc997881313a6314c29949d38a1a1b743228c5308c1204e2e291c121c21e5c920450d89161434adc47978b8a274a286c2351196112c468850d0f2e1714870831b107e3e94409884724f91e5ea1092232b4a560c45194e9108e306cb918b628a1b112c11a88d11196228c24585c50a1a)) (q (ReplayFast.packedGroup 6 0x49f618f94b8a4eb4994130848306c208a2932c08d01120c041308da30905497e1d1804b1efa147c28e81cf0ad2495e987937100e5338e114808d0112338a7f8c03b021e37a60fd821d04bd338e2758017021d0b96172840d222932ae9bd80d700de3fc47f688570681328e1cd8fea98db035c1d08653256a04ea362c36f041a32ac72d46c197f23fec01344f987fa236443d44f397162ef45a88371038e03942fc8b2f15da2a94a1a8c3b298a31b46718ba51be237a46f9897312f225d405e86c10d8a27cc49a89211d4e264c09085ff2e3219ec234891918c22dbc1ed8173120a0e7c6518049068e157c27c84f303e21c546114ce3a86a30ec5a881c707e604bc352966310fe338c906839f10ae2dbc87e867b017a264c498811ca41b0c6c1a091e301ae0ac40394ce3825e0fcc352887f0b8a50d42fc85670ae21eac34085ef0d6e193c9e44c6da86a102484c831b23da35341f9812f02aa1a942e2966318da21fc340872d054e3ebc3db86970ae20cfc42b85ee902b338c40a887e9e0f224c44a81b89b731a945ca86bd172d05c60b8939c997732ec7834171a362259c6dc81711de7210c5bf4db98b8a1a9434094691b72497c30e8f1b21fa44342b184b9268a567405593fb1de60ac4adb847923c505c60b88843183505c6906896728d2497c62485c50d4a1a04421817124ae4edc88091391e01495e3e085c50d4a1a04291910d1e36210c9db8bc70c8e2d141fe83791db621fc3c395e882e31f042e285d70cba388c5268a4f14a235f476a8ea71086214488f8a8d1816495c0b88bc6a4bf00f4471520d807a4fca4b3c03d12ce4834a618c3ea41b00f44b389dba8b6515a0cbd3d3185906560cb819506a105c631d85ad1d02202438281710f1a1e3c4ed4967a41a497c618803d187e1adc5c384570cba304c61b87c1183e388c5258a09196e47ac5278ed5149a393c3c48c4918523d2c83d8809098629249f5829105e616942498966a4bf4e7479691b10d4a171462486b7007a49944218c1b16fe388c5268c571afa497c84d8d5f168a0de4428525f98322dfc92f95aca4cb00f49fa525f8c6a2fb4719924aa4af2dfc1bc924bac722d12906d39d1e5a00f44719662a3830dc45a651b1908630728d3c7ed2d514646b899052a31b110444f516796ae0e0459c515f8fd259d2034c3e114c601a44374cb397464f6c6595155a96655da8a3cbdf17c22f6c33f8bbf0e76451c8f551419c9619ea419c8331cb50ffe0ad83fea25b2ecc5e491cd16c9439610191a708d9433607d9190a0bb52046064fef8e322f727e8cb7d1b320d427e4c7cb0df53e668c992569f0f0bbc3c7880a940f1e243e2826b1c4e281c65b4f1186323c427b1c0e9014d3c4607c924a9def1e3c176880a9d973e0c5bf4e19838e2cea3a0cddf186e1d0460e4ddf9f3244b45b547398e7230dc60e873f17991ce639c90cd179d36665cb8b7d08162eba39cc739228103b636280ec989f0dcc6274cfda1ca5c52651d611200e242c1ee84668e670f7448546e38e662f2439f8c18807b00f409786e2906b3fbc5d846e3807a3cb2370c5ad099e37f48d887048dbb3d8c5cb467f99462f82244c1b3114104ae244812b090919ce67e86888a0b0a2477242358a0a20c201ec235231a00f20afc2d307a10266223822105bd01f6223822106460daa01ec03d00fa08d40af84bd013236649ce80150b8a1a9470c8834813301f40af84bd007a08d42e286dd0dc21b8c6cc8015063e033c00787ed106a3f2433980991fa202ec33f815300e63fe415982b11ce919ce95d8673116e3fe241ac0cf00fa1a941ac94011fda02640ea88350e59366603e815f097a12e401e8235273a171435294011f563662635d66f18311d063a08b68929730746058b4516c63c7c5548bb0925f2e5c59b8ddf171922de67492ae82bf3b2c0af46758e3230aa272d47104e3210c82e415f89ca00f42e28c6b24061a04341853b26f657ac039815f0cea09c4b334675807a08d40ad894b28f9057e04491c102bd13968aa803d0b8a1a948dc84e52a4214ec9bd872d2801139633a9444807b08d401e88a32cc622da01ec23500fa3bdc01e84e5097a4e749a285c50d4a1a0c34094e5125d3bde11a8ef727393c1e6198c391f8230aa77bc4e5007a1714352868318965aca67ec593093e0ffa625d381035e22822a3c3a31f0d139601e823509ca307c2a3939b00fa12f48f082351826171418d86a5241a1c4c34096392b3a2ee415382b123be3c045a6915f19da0f441b6925f170e02f42048bf515ae27b490e892c8a8f08d4272803d273a08d403e95d5169a304c18d85c50d4a48341f98713220246e48af868117724d2c1538bf52b9a02f45c3837113da0f4449684092439139601e807d09ca12e425e8c4b0a8e4aec2f68a41048e05740fe8f108a8f01f425e84b9046a17143408ef70a8d312e03e84e5097a478425c831b007a08d42e286a5241a1c4c34096392b3a0ac42a3915f19da312c92f80bd15ae312404d4a9f888658ba272d39f046a00f4624807d2baa1a9490691012372457c97e95cd09c927b60e38371153d10065a38b3528962cca01ec235007a307c67e840120fa01f425e84b9046a00f4371938513da4d149ce892fa8023af43db8e6719d9100611a803d183e33f42004797837e43d2200c07d2baa00f411a8b4d0dba) (ReplayFast.packedGroup 6 0x2fa2a1cc1b324655096b2e8ce0a83f31049f1965d19b12c0e345803d11a22c0c34a4eaf969e2eec5c48be51882301c0e386370d7a3abc04e53fb8636235c8e883f310f632bca5981812c4d4f6e3468e9ca78f0f5c1e881af23854ed620483d12133426474f952ca75b2e344548ba29fcb3f945c44fc59f8a31029c4c88911221b2c9c453a597fa301c3c88c00a7472ff49d0c84b17ad4e6e5bd841717594e6659f8beb1cc22eaa9c4cbf711522eaa9b4ce9f069d4d5e1f0886ea65f177c2f59396a6531d3c6824d2fa26634bc045928aa63f31047078886830b06140d281d2a56b2df435e8b7aa0d7263c67f899312ea3eec8359238a2bb170c30b8613036a4572146c645051a3412942d2292515497e5cf8b9914922e6a8a5cf0d2a5a2222146d2b905193ed634591d686af330c1ab914b110e22247da8baf0d7a2eb28a5ca4d149e393c76a8719184e30345e48c250b5a1e244044fb5882e52a4acd8b7b16ea53c45be86bd0b5a3d2c22c93209b730c9cb0d4d57894620fa146d27d10aa1d4c39188d91196228c8a586450b86013c92f91d71e361a2c500887510e2361ca0f81ff29d6555441d8db9197e185c35b85991f6a131c86586ef0efa022414682b505c2355c9428c3b177a305c6118bd3186a071c2d6878914d54a1666192b49aaf2d445a38b4516962cdc74f8d569b73497c8eb8a010c8a1d4c93e885510ea53ac41d81ff2aaa170c027941f1b0e3c6c575872311b2232c451914b01b636ac04481b504524c0c12c84c72c9a36e45a88b47166e2d2474f8d749b731a2c9428cc3256a36e47868a4d1c9e1c645ff86bd18194ad67dd8a4d14a2393c7538719184e30348368bc8a50b30ec5de8c2d186a4264aa48b8aa4bf49f442a87532266497c18c9285140221d4a7552858c8a170c93e88cb11b21d4c42a9133020604149428613063238b406b92b51fda4c36a758072a56b0c642b884bb00121c4c98e86ef00ca023440f5285a256125c697803f0d5a15c404680650e26114293fc8f729ee4a0a899c6450b8644ca93ec64524eb0e7c42f5133a26632fa92fc6450b864574914c08b036a34bc981515da516041c2f880170d5a12fa8a5c74f11ae418285cc0e50c56299a7f8c6530b9242e27bec79924513d8e8428c2c9d1326a437a90849b4713342688c6283871a4c0e14aa38b5a15ec37b8c570d261a3c65b8fc103b60a4424986631216243487a89a3000e136485a8f62931b30446068e69182d1bc65ed8bfd0d1a302a375c83d0b9a5b1c19f46958d2a301c60a868d17c918e63f78bc50c722d0a287c50f00a1151e6748ffe896f0c641ca916b203a03543298af310c2090c127836308fa151c09d41a3931a068c6178319072a1ae437884b714be228c46588d918762edc5518a4d18ae1bac9d28d4ba2d6035443a8fed19c712f42fb4aa3911643bc4438409173e1ef478c8f7107e63a22378c4b72c0a2f341ca886114be1c8c45188cb184e4f2c61d8da31396331464b840903eb53bc38e41a3872a1ae42fc875d096e218452f8723108e30e446581a316d258145e6862727a1068e67184b714be228c18c839513e62184391884718722a8c0d18715109612ac5f0916b01aa21d42fb41a399c612dc52f88a306320e544308723108e30e446588d9128e1d7437881f103ea0cfc0d1854f1fd9338e4e38ce3187626344658ec11a95338e525875d0d72220c67193c32b3d368eb028d4b979a42146134ce38632338c1fe92d72749338e3ae94c719c51bc634986b90de1338e35c8a4b2b3d2a8e1c583190eba50843c987950d72251c25b8a5f11b2232c0d186930de343743348b9f027a0fcca2983d70d2e0cfa0d1cbb707160c6454c8b230eba24244868c3b0d722a645708b232b3e330c9e68c27149a294c10182070416393c1b183672c2e5c4c20480db122a001c0e0814303451bae1c5831900a22f343138a6701b634fc09c8547ad16595a25bc653274912a63918d8d0caa35a2183d0912db107361e294de825706d407c40f7907620f425440f5a4fe03d402583a3026e035407b93b2824b211c5fe40f98dd600f437840f781f203d402583a3026e031c06a812501ee04b42a381cd09ba004c180812b1b464464796412b80960e8c07a8137018e035409280f7025a151c0e684dd00260c041fe812b11b23cb207cc04b074603d409b80c701aa049407b812d07fa12dc03981ff060e03e455144b7896e147428c87510b6651ec2b5887e8c1f15cc3584125874603440e78f7c81eb03d43a98125251e3cb22c6d50f182109be61b8c2918f630c2092c26f0632049493f83a301aa4adc2f994b90ade58e2137d27f0746049403180d5256e07342f99639021e15bc93e402b807a00aa092c0f501f31d4c79640f783f60c741fe93b481eb49fc02580f5011603ec0e6806301ee00648ae40f7a4fe0e8c07a81cd1efa034403180fb01f2012c04591f51d9a07fc19e80730ad615b49e340f5a4fe0e8c02581251efa497c0e78d6b01ee490427084dd0b1a3fc42908015063e03d46ad8ecd03fe01cc25e93a281ef49fc92f83a300960c04551826103f6087c67180f709be183c308826e824b49fc1d1804b01aa031c06881251a962b4c93a851d09ba137c920810f060252da6a5c01903f6352c0088ff109c2452a93acad3096e4c3c039830724e949fe32a86511e59))) (q (q (ReplayFast.packedGroup 6 0xc6c1f983a10682034419f88d7119623644518669027a0f5ca298d610f6a077c15182892c8601cc2b7856b146e1bf42d68cab0caa1ff2655c67f10962f1a51bc3a10c3a1ff481c8aa70486093c57f968b08a51ff602587fc944323641f98bb114420e848e995f29443236446b88cb177a2ebc4518b392c9e28845d686bd146e1a2c3898adb106a2afc1c58b73195601bc0368ebd01ae091c1008e2d25de2eac526862b224932ae46c88cb177a2ebc35e88a30e5a4fba55fc31b07e60cfc1a08abf0f6a035c589d2df23d92b6e18d83f3073e46bca758341241a033c06b87ab229e058404481af051247b2510c3f311b2235cb2788a30d4a1714389878714420e7c146920d0f5615c42f7864f0dd9288646c8baf11962ef446b964f0d4a1c4c3c388a3063620d456d8bab0d862884655864f0e5a1bb2510c6a50e2623644658bbd11460fcc87e8f1b01ae15c4396920d27de288256dc6a50e2623644658bbd11460c6c1f986451e62475c71692010ae2035c906872d07162dcc29986b727dd28de1f988d9175e232c5de88d7176e2ce4b2788a306361af451b906d174e2c4c52589470cd22b6c09e8bab07ae514c6b0828d0f6a113c19f838b08a52b6e5268c570c9e2b6c6cb90b916e52c4e46c88cb177a235c451950295b718ac35e831b149a292c62b8947217229dc3348b7301b604f46678d3f07ae079405f4a37863627944f1894719fe46d2513cff327fd28861c58b7293a3232c1cd84f907fa37ec4e888cb12ad27464e88487113e061c7f149d1887610e48cd848d055a0c424dbc8d32432486c8c3800a930f071c31e870684932a9c326950115fe03f4124850f0c3126065e38789179524ee7a78bda8e6b38a442844e58f0e21fa189c7bf2bcd09c61068a31192e1cd438d4139a8e2002c138412d855a0c4a009c6cb127617ec249852c80231cb443f400f91862692005c00b0022003c0098a37003604b471588c9228904b60058011001e004c51b801b025a45c445e91448017002c8a2403f841a362a01cca770d9640da005cadb2a36004c008800f136e002c32790948017004c008800f15b6546c09c84e501f228dc8c18a2111963bbc3f98039239e36442f6800b2562280201cc03f007244fc28c87ab1bc504e6008800f002628dc00d934f1c621f1c272934f001e00440098a3715b6546c71893430d8604e401f80391302221c3918a4d27fe315c32a964113a238cc8bb498189ca4d0c9a786c3110e293472784e526865c4c3618011001e004c09c8987130249047028887214e293462b85fd0e3632745134adb89ca4d0c008800f002628dc00d8e310e5e2b6c9a787c72b512b6e008800f002628dc00d8e310e5e16b427280f9268604e401e8b130d7242144e58c571daa279c37e868b15b628844658eef10f21ef4b724d7b871e10dc1b444e5a8e2004c007801109ca425251bc00f0022004c51b84e5268635ec4e89447269e48dc715964122ee50948a24d7b946e194c6bd874f2b5535ee0078011002628dc3298d7b2c8200e40355447946e004c008800f11a2460c97a8a20a46f004c008800f246d34663a78d189d5f193cb0644e58c8a35ea09cc00f0022004c30e8a371af64d0c09c951b09ca18bc4e88a370c3a004c008800f0072490406a813689cb04e4a8d84e5146e18740098011001e35ec9a1862f1d5d04e62728a37002600440078139248200fc6699343228a18ac75741398026004400781391c5648de0969446944f333c51341398272274451b80110026003c01f924119a6451431593428273115c30e80130022003c01c9241246e04e28cec975132611b251bc011001e004c51b8013001e00448ce4eaf874227426bdc5c31af5245e48b812f2b76305434a8eae922f245c1cf9433a65250caa87c4d324d62922a3fc59909c2118276ec6130c2e1b7c36d8e47248236aca294917a83e30ac32285c32b76308476e947f063643847d289171442033ca4dc5f30ade38b2a3fcb6d0e562e24106949b28fe1adc4bb9303192e2c6a48bc6450b86478487089171441507e5fb95bb283d0e8e64e871c84ab0e8c243848d086e10ec12a810f026154264c78cff11164fd2187c463061e20b2a77cdfb09f23af43074c43881253ba09dc645074231b406a9497026e04ec46c8c42aa030e8418c8e87209606a4b2b53639076478412387f107ae514c3b99362a9f715bc1a294b30bda1ac2a73d2e30be10f1e674818d0e1215bc24c83c700e553961cb9622a9c72c4401e8b2ea9bf1b0c35c8b8b007a2deaa6cc1c502d611baa6bcc4f0c762142821d04314a153265c08b8b1c6b22c43e38e34a9731914a674e899d123edaa5bc2f10e5e16b402181c70e0e279c4f48955135a3b5471f85010e2e472aa58c7c70e5e23a2a4cc6cb1d8523a6474857ea92f170c3298c6d18a64dbc8fb85bb8ade1aca187c5bb00e20c3aa40cfc5007a4e9248bc31b002a033c2e489170be617c47d6856f28fb01b4359546fa1722d1248bc9171ce951b613583b68e670f7c399546998821af46035467ad6a2ed2a0fd41f169d516642385fd168a03945bf545180861c044f3893119f248869108122a8972ebc5be8b431be22e5aa0fcbbb283e2e228c7d099182e2ef45c58c4117f22d448c78ba4a88b42745cc54039f66500c69f5441975e2d845a1837b18b950f65f58bf70d22) (ReplayFast.packedGroup 6 0x71c2ed8b4509662cea390c31b1ff61ba49d4901b0f9a4c246678deb0406167c2638abf0bf6271c4e58c57128e325c52687210e3a263440093a3236a30ea56dc31b07e60f5c262806d13ad05260a4844f2bb1275e03882a70d621c4a45dc69b01b2005418d83f31f5a01c403686b119d9113e30580d90b9e1a6c65588cb11b20c6c1f980cf1cea1914146844f2afa1ed422983d7011a02c48fc414982922fba3b7c38b0681052665588cb0d363fec06c88d711b2068c18d83f31442182c2048149182e2d4461193550c56228c2e480cf06820e2c42b8b8b0be21a2c74e469b81b2005c00a8cab1196236409785c51bc6324472495eb117641f2305c0d9002a0c6c1f98d4d0156206c7d641499ff602844518149002e0054451831b0b92033c73a83411f5a0e7c1c5885700e20ac41518a410be24f1c09e81570d16114c04685450f023d241ab860b169607cc5c2460b938a292c529894711fa182c3348b5e8c173e24250c67b16890d5e5a48b8303e718ac74e4149a75230341d68bff14e629345258a5118ae251c75385fb17ba1a6c346924d139a19a433387010af6052424981c7127a2d2c66d918b09b5036665588d71196228c0d1831b07e60d5c38981f3025e2884305833f06820364b238ebd07ae35843b9876f050a1dd43da84090ffa275c21f8d131c72173425090b30dd2167c10185a1157e30b45ff8bdd17de2b6c6064abf9ff62afca8c8d51180630445f08adb95b629ca6a8c7c70e86223c5ed8c0b17fa2b6e5288ea724992afe5f98e5517f1275e09788a3107e173480d87cd93ae3fec9d48abf0f9a2e2c5f38c0927b62d423e6c7cd13d52afe5a18b7d1e8626324f5cbd717c22ddc7a287c700711f363e690eb2dfd275e5a389eb1859182e65581f3025e0d5c38988d71196236445181a306360fcc1b6839f0716476c42a88570c160d14abb80bd2c8e01bc0368ebd07ae4d8c142883f0ffa173424d904f13ae49a24f5cbef17ba2e048758c0c93af3fecae593a9149a24c462b962d109654ca305c31b07e60ac43da820123da0f5c9e3850f0032078c0d7806f1d7a114c3c2808d0a8907ce0f983570e2632ac46b831b07e6182c6a889d713d601cc3db80d7050a3eb24f5ccab034615c42b68f1b15b6013455f88550a41275e6558a210e261e1c46b88cb11b2228c0d189eb0f6e15c48eb8f1b15b63fec55f88551b1a35a49e493052a7e330ca79922713ae494a4f5c72d0f56035c4f54d8781ae1cb26a8ccab11ae236404881a306360fcc42b88530c9e0cfc906804f03be1ed43d5828905a60982305ccab144207cc1ab87130f0e235c46588d91146068c18d83f323da0f5c20481af1b0e0d04906914d0f56159c2b885c50d02475c78d86b71f5e187432784532166080c3058c17187630d46168bf90eda2f4a305ccc31fb2354452689e31c9e38146e1860a9c0b2d1c6138c0d1c2e2f226e1d2430e35361e18d83d7035e0e2c8ed885510ae114c046947b1626171c2e185c523ea453444685f6962717bc2f885710fe107ce1ab87130f0e32ac46b88cb11b2228c0d1831b07e601c403687ad054e361c90691ed07ae143c510804d0716215442b815b1c8e171478d8453107e3bc4046881327fe4c1465f84c70d6e50645c58c3b16de07cc61643579956235c46588d91146068c18d83f30d16378c9608dc314021abc6c386ad04fa0a8c13c804d067e0d14a7d87fd0716215c2f18b13107e022c7ba8a21094616f49818519260a3feca9f929524a60d5c61d8bf917a61e243b64357a60a05641ab94f309a6489a6e1d15503be0a8c6c880d91f5932ae1f9887d1b8632ac6f1c6a5025d370e1f9887b10fa15cc18d80151b223f84039914f01564ac26c8c06d03163eb2655c3f310f621f42b9831b25820a9c500807322aa062c0ef8fac83470c6c1f983a123a60cfc1a0812f01a2031c28782a300e6068c43d857310f9068e18d83f307420d0406891d3025e031c287833f03be0a8c46c88cb03462c4c04482890e5a1ff438480730116235c29c8e6496270c6c0b0945308a635823fec087010a020c005450f86360fcc58941a391960fcc1d091d32a320c6c1f983a10682034419f91d3025e031c3fe82a300e6077c98e88cb11b2143c7fd88a303461ed491682890e121cb4b2185390efa1ef46558d610812223a655d1851e2205823fec31b07e647b41eb843f02c1068e1d083f323a6068c7ef46eb90962f620d1c3f311b20c6c1d0833f0682031c28788d723a604bc3758c0317e6068c60e46eb87420fcc8e9812f11b20c6c19f8341018e143c4658ffb0dd61ff49d14a3790962ff2375c3f30742474c09786f127420e841f991d3025e1bc446b86eb0d1a12a439d9605177d1bae35e831b07e60e841a080c701a20cfc51088d711b2228c51b868b0d1a1c4c3c3872d24f62f7c65586eb13363d2c52782f11daa2d6c40496050cfd32ae097868d06360fcc1d0834101a21a2c389872d17be235c93d80c71442232c46c88a3013a105c5258dc3141246bc92a92dd229d28de35e831b07e60e841a080c701a20cfc0978a211196236445187fd19b228dc5398409236a47b46a689470f6a05844f296051e22395c5ba4a378d7a53242878e6917dd143e553864d0742143a375c3a117aa2ddc3268aa70a1f540457f80fd049e143c37586168ffb29447538a4b128e)) (q (ReplayFast.packedGroup 6 0x1512953c08d0636438441f86170402413c38492a700e215147fc53098636514c14183d1087a391c22180ab2c8e170c3228fa5197e4384a2f47cd86361f3419f83410f6a0f441eb81af261204e23e6cf9106360e2c98687b5050a0d142e7883f0e12020c56980ab07a64c7409c81b70f9a3c1298ec08b08a61b9490d88570c294c361e883d723ea06bc72381390dca1fac90d88570c2a186441c85930f094c26055817d2c8e05842e186450db64f9c9464f9186363e441f3839b0f6a0d041e88f4f07ae10ac2168139015605f4b238e4702c2170c322947f0c2d173e2e785cd01054b9641c92dfa3c20ce42f892dd8ade17ca8e4c43d23914b06069818d0be14a56178873d046d49ee95d91d6a4d30e9c68652538116023422851f9977a0bc40e386370ff253146048ffb0e0227944f7894711fa19a455483b10cf51b0609786c123071a34604503ba076421281cd6fb24462f9a7ecd5971846307481f8bc69f3704bc451868b158a2c2453e8bd717c22efc5ed8bdd1ece02a446c88cb1e3a2e445ec867f17522f9c3e38ee72ae2293c9908ed5038207148fc4f1d91962f6435e8be69b233f645ec410f8bf21d3c054839f0c3a214c93791cf0dd646bc7f0818b1b22061c3578347063e195c126824f0262123406d810f1f3606cc44f9099298a3feca8c85fd19be4cea375c68b0e9e17e47f683fd0d5a1bac8068c0b17b6460c5e346eb8dd63c743a785f910962f5c5f08ba90d7240e2889d113137d490606d8ccea46f56f45e851f9a0f65c528fac3d707a206bc22951db8f8e266a8c3ca4d013946165e688c9174d460e5f68bb1183a30644648026a2ef3af443d5171888a110c09c5039977e2f5c5ec8bd52072462c74b8db49eab2f643458f5523de34b459e93a916ee3a745ea5155a7523a728a2c8c90b5a261a696c7531a59033606680829923480c6488082a27f4c7c6155125985a2ef45c58b6f0dfe2e92875c31907162a6c04481b32b8d42ceb1d81d0a14f0a14b1950a5834e063a84ac4b90a2d316625f8c59010518b63168bf5169a18bc5e7504f85620802808c83d202140de15887ba9fe7287c4064fdf9846302c35e8bfc804b00945464fd98cfe1bf27a7c42f07a13d1621781389e87022434b45d3987e2fd401c8c048ba3174c2e880829e0b06dc7824f3191b233ba790c7c1186d3afe4218bfc810b033c2e485f48107020c0424ea5908e51645bf96e91731021e1cb8feb261e4c32042c087010a04e273ac5f70bea170c32c414f829e1a1a734c74f0ca647c40278ea49ccb1b2c6034e578eae5914290462588022d143128bec9cab2e6c5d98b811be22d1a724c8d319e138c65a2873d166538ae605873d16c138a65fe873d16bd37ae93988a09bc70c6ca904dc387160e6c2004d578712412a6a8c843176134ee5398cdf14ed32ae1c3962314021c4a56dc1db196d2afe5de803d17591b9e37386e50271288695d966093af221c163888a938718a4380498d8d964f3a45dcb8b13362de23fecb8516fe1c945c0477996ce0e4c5c145e3889204e2227d4db17c110065f68bb11d7e2e6206cd16b0152036446594cf244621ec43e804d0ae6280495885e30bda20fc0a485bd1b9614620a4c477113a167444f40d9a2d602a406c85c70b9243e491187fd08020e6c0a4844f0c1728042f192e4889f0e6c911804d0b8a1724054887d10fe2154396904f01ae204c045816703aa063a200d0f922d602a41a08d0d01ae178c0088148862b0e6c6864149a98a1c84982913d198653cc52692c312ea393cb5c96b709fa1c943c484011be234ea06cd16b0152036406b814901160744a0783148293036406b84dd00e2033c8b585bd089e1ff40a494eb009a355c571414981b2033c06b84dd00e216f422787fd1aae0522227d16b003246bc0fe84eb009a0cfc28c851f0bda215443e431581b2035c26e80cf22d602a4046844f0ffa46bc02681fd067e0e6ca6283150ef21a942f68ffb0c1613a415a460b8f0e1eb4982872128323cac3054779a98a21f443f90e910aa1e1c3d68ffb260a1c84a0c8f4d0c151c86ae48c3a8c1744f46618a4d149e4b0c4ba8ed52d721c9440444dd940201cc43f84b38ae217ba227c0a928ee023406c80d722d612e426e8f1b0bde3fec3458a0102920cfca75932d009a120c28e8ae3298a1c8c2d08fa52bbe4c1492993d32b92452c9908a4d149e519c7278ed50f125b5c27e4149897202a41cd839f23b6531428e8ae30e4621542d0887b1fc21e1caef93d32b923a548a540d9a2d602a41a0834521fa17c42f991db14021abc25c92b103fa21543fe88130116058cb6740a987e60c6c65588d91196235c06c8015002e182c05485c9019e113c1a08fad0716476c42a885700e217cc79084bf02ae204c065c08d08a502a63058409195628840a4869b01b2005446b88cb11b2228c0d1831b07e622ecb2380af019602a41eb945315b6275c039872d0e261a2c2b2856b107e1de439084b308a6022c7ba93790f9b18543248e3689670fcc0d18cab1146232c46b80d90d360524510860b081222ec05e80af01520054b238adb01961cb4389868b06360f5c4eb80730aca15ac41f87790e4217e41c58ccf27ce0cfc10182431a0a398c30e8fdf0966308c4258d70896712cc35e93a28967222c5268a5113863a9c25990a5182112ce37e87010cfe) (q (ReplayFast.packedGroup 6 0x34745f38bd90cfe53bc5d490a3228e1db44048d9197aa288c3268ea7167a34b68a281c70cbe1c1268ed3b3249e17547a88bdd17b62f8439280b512762c1c67ac8b117b12c1e05a8bdd089e2f840978bd717be2f6433f86bd1dad2a8e7498e228bab2f745ed8be10e4a02d449d844f276602a45c8812f17ae2f7c53e8b09158a228c46588d91e3a2f9c5d4957117b249fc7a584110baa293452582e91aea251c5048cb71546371a375c6bd1b4902d605a93b289631b0c06d8b06866314445bb837516ee2cf45ea8dd90623391485c410f87424c52073c487091a0b3c18840b5816a039c0548fed239e2e4443d8fe10f4a1bac07380b5239e3fb47f08187031621ec3d681f1021e0e6c7ca848d049a384a087c0e7016a3fb443d87a517c22f6c93791cf01522e447f087ad06622efc39d867f03161e1c5d490a3021e2d6c7ca8eeb0742287459e895519ad043e07380b51fda21ec3d290a317522f845ed926f239e02a45c88fe10f5a0cc45df873b17b2062c0b487870d1629f45848ac5073e0d045ee8e1310be0c640878b7721f62f547388b3d20ce45144f389e913ea25d47278ed50e2a0d446fe931f09620384803433197c2062c66890a3066133460c5839b1ea23e52198cbdd17b22ea46688d2d1ce219245ad8f95167a3524178836d038e43ec8ce833099a32f643458bd717aa1ae47aa8f9507160e845bb915516791bae5f08bd9031652cc1a3831907360e7c1d08b7721f62ea45ad8b3d0cf6264c4ba86ff17b9039e46588d717ce2f8478a80e717b223645d488d717c2232c5f388a314fa2c2456286eb0f0e1cb40b48bdb01522e447628a4d149e294c7278ed51e2604bc5ee8b5b17ae36dc392931f073e3c74101880b20f6398c170900717aa44640e0802901c62cf2375c6eb11ae3ddc5f046eb97b223645d488d717c2232c5f388a3016a29f45848ac50dd616942d580a928022e443458ec5149a292c5278e4f128e3b545ed812f17ba3fbc5eb8f1d21ba19a46688147028a124c80391111339334678e86668dd7039c46c8ba911ae2f844658be7114602d45ec80a928022e443458ec5149e294476a8ea7101e0bc45ad839f1cc62f5468f861d1ad5039e05a80e68bab3a5476244a5a39a3a4c76240e791ae19fc5df8be111962f9c451812f17ba2f5c3e3872f1e3a221c5278ed510121e1c7cd9400816b02d45df93b30f5604bc5eb8bdd0a9e29f45848ac5015213e45c88ba917b212945bb90fb0baa2d6c3758be713921af47dd8a4d1496293c5288a531c9e251c76a8ea721ba33d446b8be10cfe1cbc3e38cd1101e0a6c7738f3b099a401c48481c10052039c4734cf5873e21e4793885f0d1618746c846eb873e02a45c890fb17b22ea45df88cb145e21e4709887b10be2f84851868b07b61bac80d864d167a419c0e38699a2fe45122eac4a516ee4ecc3d58bd909f22ea40548b91016a2efc0978bd717ba1bfc39b954712ee25d42698c97149a2f5472d809d0f7a2f9c77788cb0dce329ca4e889c894b4ecc3d584f9015202d40978bd717ba01c418c8cf5107e12945ad85d5119648bc653966b26361f843ac45d5977e1cdc18c838b17b22ea45c88be7139210446938cc5149a2f541248b3d0fde404402181c706f607c467c44a580e24ecc3d58cf501520c6441f84a507162f6427c8ba9172202d4097924f17b6428c68e8699010617540fd9473202134763d58071119648bc653931b0f0649dc3f58eb526c20a0267ad3b30f562f6427c8ba901522e4405a807110721c2438593e717b6020c92790a30d3237844658565245e4c6c3f59377247a04e234ccbe1025e2f5c5ee8be70d7a1044a428743020633d205ad3b30f5604bc5eb8bdd016a20e45ed80a909f22e445d4869927ce0e2c9278d971ea2398c5f090a30c3a232c78e901b17ce10443e387431a3a00e234cd3b30f562f6427c8ba901522e445ed812f17ae2f745bb90fb066225cc4bb8975128a325c526809d17ce378446585651ea221ec5ad83db0e56396c1db87bd04ca1e02198cb7717521bfc5ad839f1cc65814b7e40b5a7661a643d584f9175202a45c88bdb025e2f5c5ee93552dbe159429c8ca710fe228c46588d71e3a0cdc1988be717c255c4430883f0822293432486550baa1d0c4ba80b50406333cb7e5355a7662f7409793551ea20e7c73196051146232c46b901b275240445f38eb113d54d569d986990f562f6427c8ba901522e445ed812f17ae2f745ad872b26aa2ddc28886ff12ee25d464b8a4d0e3602743de8be70efa232c6535355871635a432a8afa8d331eac5ec80a9172213e403884ed17ba153c39187530e9a2f84851869927ce12944a88753015201bc03887ab2dbe1ed47088535194e4a5c91988cb282a5282252c019094a49da34ccba916b60bc453e8b0916ee144487d86ff06de402c4bb897507ba0f7c69e8993121608f433d869892a31d4c09793e70716520c57d80af12a217529a7c921210a2f622bfc57f1ca2266a194c32901054d0e430885f0e9a23821a6c7e30fca04e2124c319072a412c57f834d04914c7e39287c92c1e2022065c08b01954c2618d83d6a54f326472d4ff990721dfc2cb87828f9b1f3418d808d0506514c1e8843d05ba391c984834506824c74870883f254e080482787090c8a01c47fc812f0a894c7641c85cd0b964c363bf87850ace) (ReplayFast.packedGroup 6 0x306c60c87bf0e5e084c5bf8c0b0de216b4464914513ce27944f48e4f128a282476a8c7b1d0646ac53e8809040613343c3923310f610241ed83b9076e09b480c4213958a212c9d98d6718322ec427688cb1ce254f45a2803d17fa02a47c18c0b158a1a3410944af958a212c6b38bb109da4ecc4658e712a7a2d1405491cf18321a2c6bb8b7f1d96302c109c37101821cbc562884b276602a45cc8b1915aa2a342d688c9038e45144f389ef12ea26b472788fd1bde0d3c23684692e32038406e821307be368c38c84fb0f9212bc8034d77a43648bc78481389acf03043fc89b70661347607283751c6639148184d099b3e271267ac6b9004d32d606890ba9933289c9ff86130c32022c95044a58e9212925f2d05d1932522a491c68d0d7a52fc491866697c738645d3492591923a72422c1b701f120868fc8b508c67134c4c6462591663b12060cac51096030460e428ba98e2edc74790ee81832b144258845183e4ecca1a88d7181603043a68d93203640341458f5316890a2e30f884b108a307c46b966b16fe02a45cc943517fa044485c86251b86315c52c8925149a308cafd8e4c81832b1442593b3108a307ca1a86f1181602a446b8bc70c662f8c79380c1051619346118fdf168a176c66e839b07fa21ec1fe8caf0f6220849e28f94924b1e9427c45db976253fc45a939081832b144258845183e4ecc46b8f2716c62f8c6058bc70c6650d437880a917322ff458c8ad5151a406c32b900d022234843918c192cf23aec26989c7139634244a38c970cd2199c86e871d028a051c2c2820b122a414c49284910182176a5f1cac51096302c5e393b3108a307c46b8d4911ae30645bf80a9173250d45fe8f271b36297c5b18bb12cde2d144ba91ad149a2fb404e828b18452f560728fa121712e4643c903d10f52dde64c8c8a95ef0c7418f8082958b311405a4a7d8f1e09a43b347d5a3561c6433486671b8e05140a385810a521f524e4cd7710a126be068838906811f563b3878f133919fe463874b29ad17563a491cc8a2327147498af6866300f4a7793b2816b2f8c05a812f17ba2f5c33f89c90faa2f644d7851117ce533c3248655066210dc58393b28a232f645ee867f16b627245f08731025e2f5c05a8bdf11621af447b851114fa19242ea8d4894fb02d45ee89c9089e2f7c33f8b5b17c22f644588731025e2f5c35e8e23149e3b5477b88f70a222f542ea80b517be22c435e8e23149a393cb0b9713149628248d58a511d4e315c53e8b09158a42c4760861d167a00e40e186d501be26724d7cbe30faa2f644e4812f17ae02d45df89af17c22f745ef88a311b2234c5f28be7102e1af4afa8a18935f2f8c33f89c92d3e1f565f189c917c219fc5ad8bdd016a2f7c3ea8b7727d6393c50e8ba917ba428c67a47d597c619fc5ad89c917c22ea41788bdd0e6202d4227812f17be1f548518cb517ca1a541c5878b29a626bc50e8b911c9e2c3c1018c7a996b2f8c4e48ba90faa428c5ec8bdd0cfe2d6c5f08731016a2f7c4658cb5212e2cf467a8a1d144a393c47e8c7b188619ea67acbe117be24ec1894cb591962f6433f8b5b13922f841788bdd0e6202d4227812f17ae2f5435c8b070812352430e8eb909a62efc7608b3d17b624ec88a8e4b1e252c1e4658b03913e22749c089eb8b3a03e23eac9c917c22ea405a812f17ae2f7c5f388b30faa293471186bd17b11f564e48be117522f9c459867f16b60bc45ee8731016a113c0978bd717be29f45628e4f0faa27ac6a4861d17b21af47118f4b149e2944529878f1daa3a9c47e8b03239a2cf47608bbe96071af445981c71b4a070c8b0867a93d717544e4c9c911ae4eca4e4c9c91a9219fc5ee89eb139204bc5eb8a5f06622f624f5c9c90cfe2d6c5ee80b517be217c42d836d0e464ecc145838b01520e6c5f38b770a222e448238c9926d1272633f812f17ae2f7405a8bdf160619345ec8b0727660a2c5f386bd13d6325c5278f39196a27241c78d6706322bec0ee933093d72c0c5ec812f17ae2c1c9d9828b17ce1af433f8b5b13d62efc3268b3d00862f7439b861d016a2f7c6fc8203196a29344988cf517520dec0e39241024133d69d98cf1071e359c18c8dbd07fa4d7499e8881216620842464cb5816a32d45f38891081248ca583cb030cfe2d6c5ee89eb177e1cdc05a8bdf16ee2c1c8238be705164eca583c67f16b62c0c3268b3d16ee0dd45ee851113d62efc0218bd90e6e18743fc8ac514062814673895b12f6168c11e823b19160d4c15e82970812067417b840b1ac62e445f395a70dce227a581c9eb177e19fc5ad812f17ae2f745ea84d316062ddc933934f14052c0e05a8bdf025e2f5c30e8bd50cfe2d6c5ee89eb177e1cdc269898d17ce29f45848ac527662f6435c90851d72271c4e587bd128e325c5ed93fb00ce1c745818b911752081c3338669053e37124f5c67f025e2f5c5ee86550c921d345ec966b06632cf41988b5a8cff4ecc33f874f11ae384a33fcd1d073e2f6c9d98bdd025e02d45f085d512761c9433f8be719ea364430e8b071cc619544f58bd49b23175493a4cf599ea2f8233fc39f17ba04bc7a8885f29de428c30e8bbf17b62f84392893b089e2f5c5ef8bd90cfe53bc8a3876d101236445d44d1da7662f6c0978bd717ba02d45ef924f17c2113c49d87250baa35247a8861d177e))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x16fea1085bf198648dc4748f61184d02161cf80848b7f30d434d8c3a810b00f412f812f1f363e8465d91af0b7e2194b3586530c9e02122dfccbb235e00f412f812f1f361ecc7d088e11a0a488c62980851c060c640ff8341010e4aec2f580cf010614dcae28fb328063f3c6d9948c810b013c3d985c51d9a07fc95d8ea5010a17d49bd808300e614dcae28fcf0b7e45ecac686849d4b00f49ea861d25d6570c2e285eb221a0d04340831b0d6e3a949e44fa1807a4f0a7cdc64520c23d5643083a511c132ee65d825f007a4f0cae183db0f665084097839f1eaa4bac4238c1d1846306cafd8c1914ae52c45258bc7147a2824327875310de1d94432868b0a4623841f390889f131b0cacf4cbb84be00f49e187b3284204bc6208c33184230e46158725197607c41cf8f5527aa4f8c3a988f7247e3d2a65dc25f007a1ecc09785d70cba3d5465d4f778d6e131c9814cbb98723084615872518663104ae1942127aa4bac27689c5149a292c4fa8e4f14121c54b0b8cba9eab0e7c01e86451a0a50cc00483f924f53d4e5be94df16f13d46201885910a6444a73bc48d090a06a48cd4e218c2a45e4099425f84be04ba706cbbd182e2dbc8158bd298ab1adc388480580de3af4a0047d58b7e3f3c0458e208e430e7c62a469b97a61db4616425f91ae39dc78d864f0ca6013c34d8e0d10a61a9412f887f0b8a46e4a9085670f6e0ac442b82ad04c636343c385230c3a475c7a988d9114600f470190990e422f94aef961d1ea1097e73b8f1b0ca6193c02786a50b8a1a6c8dc95211c1a215c42991d71ea6236445188d7007a21cc19e95eb28020ccc29b883f010607a412f88051b1a1c84a9f87d5260a577c913950f29e539de34d934521fa193c35293850b8a235c88689491cee1a027a9c69b1c1a236435288d7007a2edc5da8bbd175e3d549a290fd1c5a3d4a7aac69b1c1a236446b803d177a2ebc5da8bb70d4a3c6c8eb8f538c9e2eac4e28a4d1c9e42fa7a8cc2f186a2fc46128bcb208a330c361872f22525b8a1fbc7051d2e38ca058c3210882463444e859d27021fcc95682d71dca0f641fb80b102c120ce46488329e9b0b6411346b58f8e1ad27a4c8c917593cb6372925c8503173c140931c9e3b1fac3f681389e2b302c607878918213c268c18be6863f0c7c8ba4ef7851a009a76bc6bd1e713a7632280269d2b149c9684e8fa98a3f5c61788b1181d398e59b863d172d393626996849c8b32940134e19a5ea009a6f0c5d7004d23be1b2836311de3e8a6ecc6130c2e45740da928b0be537163228ee09b872d645ae8db516c9368e2108c8c91bf2eb42088b9491af235c46f92f2817702ec0414d9f8c9e009a6c8c89d036e226a6b3c13901f21fa465840ff836e227201dc0ff0075237e46f87b11a9f28040134d0988425152668c39f0681237e46b887911be1ab401348df91ae237a641d12f17f901fe469807e958b22cc7c4493f86360fcc47883d7015605f4287430581120c1249ec31906ca353c0d390b292472d9c3c88b6291f70b4c11148ef802a088a402d23320fe333a3eacb9708223d223cbc6cb21dd1bc65e68bcb2ada3bf234cc40d081e0f749a0462185e2071c3df83132e0a286c5128a0911fa1d9c1d7867a8c3f0c649f6460f8822349c81a91148bb723ec8a244af838e0dc434c44a99d4e4512164c6b91249099e1ce94dc84230dd401f410f8e021e5c37e4027804e3cb2060c3df02820ee2013c211158a212c0878bb1004e2f1c9d980a91732030460588c9183204bc5fe86f104ce308c7ef8d27149a29444ba8c571d4e0b245a28655095259bc3a990f10096406c30f8f6b1e9a4932254cac510964ecc054810f181604bc37880c1004e2f1c108826718463f7c1648b4517fa2e645d888c91a4e292c4a38669028e05145268e4f18321fe46608b19151a0924b0284a920362d8c38d961723210b2642586370bb5099e60c8bb1181623240548b990ff2232c8e78f5116c63c7c4ab8267168a0f6c43d8fe10f5a062c7ca838b1d96320cb374211958a212c60580c10ff212bc84893b301522e6460d810f1762308c3128a4b141229f44a38a4d1c9e294ca7f88b316322b545468c19025e2ff47ef86f12356248c86e8dc70cd2242429485270faa1d9c0a29019122a201410882c8895f2b14425810f004e2f1c9d980a9173203043fc803d11963d4412a86f104ce0f6c198c87d0c1e21ea133cbb1181623245b187f91832255c8058b4512962dfc31b81c7132e35247538649201a1c0212ac40522ed043e562884b004e2f1c9d980c10ff2084c198810f1845084e46c83fd1ee613e47f087ad19a1043e562884b2766009c5e38c1911b202a40608c1b1ea23cc46cd87230c92302c80d88b11a123e3c06d96d0804f2b1442580c1004e043c61188b11815043e9d98ac51096099c5d883fd0736009c451821309da03043fc8331299e29647f08657021e03440e79299063e0952133c02701822b1442588c91815009e56282132036030442584af184600f4605900d0de2009cacb414b87720edc856814b127a24fc003826711dd12be56282132036188442580c1025e2ff4a4c8c18842713b406087f9158a212c1098c23181622c42574c7ba08643ba257c12f1fbe1bc47ec4213958a212c9d980a917322c6456a8a8d018200f44658bfd1ce22d146b38bb1095e) (ReplayFast.packedGroup 6 0x2e9435e87c71162221c5268e4f149e3b545288ea7268a1a4c5c6925f098e1c9483d8c572af229c457e8ab90a3a2d5496196bd05e24dcc8878e7b0f36203c5c990f5121a299cb8996f6a68b2e345cd8ba50f8e1c94458907b14e22bf455c87010dfa071c0e281c10b4a2cdc803851d10162d543cd937321e94d065c68b9d0f7e2e643c48b552cd20e2c5b852698caa49a299ec65310c14cc646b953690270ea4998851d11962684abc451d97362e345d288b31fc22e545cb88d7263a29347278b9f0f8e2e6492f8db7098e080c28e828d28b914761d48b9b2206012c32a87530a3a204c0469338a663529c5d1531d8d7a45fa3ead4012bfe01bc29d87d4a62b2bdc1a253059732518c5cc92d1919654da956d3e704bd45865cf87c711662d5439e82f108ae29c455c8887149a293c5288a531c9e3b5475388fd26e65af440781c30cf61e6c8b052a1886e0e34242526d901620343a285ae9b0b106c6c24e6b8d9239aa459c457275a49b445988d7173d49fe39e82f11b9e464c7cc89151efa3baa20ec00711d6246420e946c95471e2c3e086bd154637fa93dc4c70d6e3b1a93ac8cb113949be0b2883ea4d730542d68c38933b58044ce4cfd919233f2908c62724214976464971482eb0c840ba506b869241aa7ccc8c91f3142868508c40816300f4058503f916240fa76ec5cb1db9493e4419392a24f220cae54cd79b1a335a845c5f9224d0fde31583f68d6b22cc35a460f916a183a63dc8b518f51bc684586f0895f23242574b0791ae2c1a913c8c9244d375e3978dd6a49b033ca914a218b8a288291fc8d713a1472646394d69feb0d249b44c4b8362312a503c73d140d1dde57b87769f6717347fa402b9f6600aa6f1c83d1bc519fe115867e9a4f22d4693400f8c76003a4f6c62b13d93fc60ab96308bab23242ea4c598b8a3fc22e4c5c918b11c8618e8720935f0c644d74fc98e4a3f227eac5cf2bed355e19091c893b70c646ab4677909a276a2e4c6770ba10c967ea825e82cb171c19240cf86460592041c0cf010505460a8808282af055c04141038206020a064c0c90105031e063808282bb057404140b7816e020a056c0ad010502e605c8082816702cc04140af815e020a192c5c9010502ae055808282cb0c9404140a18142020a00bc01702c9058600b816082cf005c0b3410b802e042a00ac01502c948f600a8160820f00540834109802a042266bcb65168e2f246138cd717652a5e1bd8a96a44f0deca5b51ffa4a6114416e8280a3f33a4c6ff43fb872e0fea8d3c08d011203e48d351cd980e305435c8bf69cbf397c604513fa8d244fa72fcc0317fe2fec5e187c71cbd46ae35c85ad232a1c143489174a32330e46208c2b180e2f445a78bf7230718bca4c517f910e55c4a4750ad80362d2a837cb3b168642b48374d6d96be35b45ff46398fde18e45ec4ff59fea184a8bdc6e72e1a002a8bbc8d32432226c44f87eb0876002a8bacc151776071c5a7515d91a642c28aacdff1c4e2e9a8a8d1ff0215451e5b091ad168513062608bba859318ac164512f97122db45fb8b4f235a2f42893d7092a8617f46da80e5167544667c9897518ae55146da8e549f273e4c59c8b5706ea2dca889cb7917ee2fbc5c98b5d22a22eaa492cbcd178a2f0459d8ba7124a2dd2561cac31f4a020a888c6cb16f2105c5d550fb984e2e6c5ff8b65168e2ecc60682f10c1d43c635e8bfea1772d8435e8b5ea15b2d0c35e8b40a14731045d18b8917ee2db468e8b4ea087123482184869c1f383c6154e639cc62e3a3ffc7ff00ca020a850c7c7182a2fdc5e8926b1da5054e0a98082a12f00f4a2990a729c10ca619383288a1f062c50086a5019e0a8c287507f8ae6121c2428187055a01ca0d1c5f90d72068c9ee50679bf615cc43d505390760d9c0f48a9aa0870b3c996501b81aa37ec1cc8fff2536280200dc01b004d3fc606986a70be131662e386ad14021eb4a92827b1ff215120d1c03d1805006e80d8653034603540358c591fe217cc41e85c70e42006a7f8c1a3203601ac62c80d50742194c7f8883d10be47dc682856f20860d1c43a95a4a08707fc127903d98da01ca7f8c0d50742194c57991690e4207fc041849b09764b040394c598ca6005400b85c91fe247dc2b78c5880d70144035902b827639c222ac0d508a9406e0d18653072a218425b8758a02303f48994fefa21a2b2c446877c9fc3314c09741a383460e9c32a8d0d2b49068e9f281a29fb358dc09741a3976e30e47ec8bf321e22da47388aa70346228c4658249187630445c2836f1fc21adc35e810118053f8661d8c27170a52a4ae58e5319153f6661c84298bf22edc32a81a308522e7c45188cb18764f748778a4d12ea3f646a593a69fb3309c18c96052d7110a632a8a5e87eb3f3c1fa8429140221e27e7c87d0d5e3f827cdc4051f292686329885e87f70fec241499f851a3e6a4aec99f1342257448a805f197a1afc86e4fb3810a1d627d1c5c5257617bc2f89385097a1fc27d0c0d506553e2601e825f10ca31027bbc64f26853d8660690a1182d3a963a783a515262374186864f1cd202342314cbb838a1c12474d08110cb211cafd469b8c8a4ca2042c12f04be00f4a1087b31f42021439187530012570cad2839f27ee330c91b8dff143233fc7c4912725d61adc8eb944302011a1679c8f771c11)) (q (ReplayFast.packedGroup 6 0x19143c380091ad10d565268355126221a4094812f0c8a00f427684712abe219c63688b312460184685901122664b0c31e90589a17219c2388869025200f40978645149a0d544598061124631b449885cb2abe17cc05e90552586071c31e8d7286ab04bc43481291b7e1a6c2388867007a3f1409a8fe51c9e25d498e8869025204bc32285cb1246018410692671a160d52434c4712abe219c4348fe5268a4e9401e8fc518da50948c4d18925854d16636886710d23f9498e84d308e2557c6df862711824d1417589cb18ae325c526926719b2248c5178fc490d34c7427684712abe219c434838b18da23049aa93a51026071c42492c317be181c25b8050a6ab219c636934508e2557c460838b063221a498e84d3007a3f1453f934f908e306a9a2c6c30d725202434c62718d911c60138867108239bc6df839b08e239f432791be88e336fc43388411cde009c6e2812909da2e54961862f10ce2104737839b268a21a49a789cb18ae325c526847114b23f14474888688e336fc43388411cde009c2768b95263a371409484d307361e1c391874f0e3a248c101820d1fca11c49194b9591ba40745ca874f00d54d3e6df8867108239bc0138dc502524d146da931ca68b009c6368867108239bc9a28fc51b7e1b0c6e28128a68b219c4208e6f007a4e940138c6d0d7252e409453419312009a82cc0db01fa416496153318dbe1b6c09c531d98321e4461253059ca634e28c4c84d10ce39bc1d09188a5a3194c013518990ce39bc0138dbf13424cf47a088dd20eb1d3c028860698db31b46054473a61e11cca49406180c24e72636c791181d04a65f8879117d90186636806106da5084ac78cf111ba41d4a3c901d025e462475a92d1025255f2968c31920a620fa8c4c319299a08e25efcbdf0f222f6a73ecbcb0f222f1a678c06b004d31b6030836d284231b46108b6d17760df47378f4100a2181c9434c6d80c20db4a108923108e2ec41be8e6f1e8201449d5860781aa194c636832a80c3181c49192c306f6557c9688fe50c0e4b0c49183811cde0db4a10878711ba33c4a3c87230e9a187423892331a7e080c06d80611c2239f457d87910c8a30945f8808f1795018603883f900c237da73ec60712464b0c1c08e6f28424b447f288dd19e21d345e3836d18321e1c2388d3f01b648cc10194790c3a1c8c7088afb0c8a023c5f64471886610d409c88dd28f20c642384607a5a23f941b694210f0e2db45a7837b07022eec737831911ba352473e9349086a11c66fb86071c0611c49928afb08e616d42f485eb281a15d2303c319040238440f18ccf0212181c41f4df791ba0c641fc830b216637da73ecb4f16da0dec5dd9421070239bc46e836d1cfa0fe48c44e7da5a23f945b68b4f070239bc69f80db2466080ca10837b17762374b35874d17a2352430e872306da30ac18c8e111cfa19140478bf6a5a34b445b68375169d4b46491837525872d243c88b44835b4b0c0d6923ca58755940d68160a4bf07f41a24cc78dfa1c042ad8cc6a3cf15bc25f46d18da2106c445510387160c641b18ccf0366498a81fc1b302113a6e7d580829cf71d247754cf58d1a33d25cec68d0d7a40fa5cdc10322652e5632989f094ff3ce45268c571c9e180453f8d8e90271a44731453d9d2e421228ecb9b173255e428e853d10264b446468b9f26022e3c1c98b97007a2e5478b885f166e19145c986b9218239ec5ce4c8d91a247c2409c51d17324b4429e957924fa55e428e853d136a2e3c74d8b8d16e2204c59b837117362e4ca3a84d30c5e17fc4e589cf192e25ec88187bd113a10246464e9b8a7a147401e8b952af22e6446989891e520e944da8ee30c8a2e5c5c986b928760d64a9b453d8a7a2e5a58bd143260514f658b853c9cc71ae474d90848a7b2d5428e803d172a55e45cd8b9f0a7a2e3c3ac930510b641843298b931d122cda29ecb990a3a4b4429e95791cc62e6c5cf864f10be4d045cc8e7baa6e151e7e78547239d14f628e957911a639ec29e8b8e9cf72e6cabc851d162e2e7c4c48b3711a62d5401e8b9509da3a243ac90611725398e5cc8b97266214745cf88bd11922e8c4e88b8c962f4cc45cc4afd9f5e207c47748b3872650ca28ecb9926622e94abc8b9b173e529c3e38ba30a3a2e542e288b315fa2e4c14692ac95fb2e6c3e388b32af217145cb8b992a1e2e3c98092ac916755e45cb8325171a2e6c5b892c31fc20a3459b9425172514765cd94a717462e945cf87c717321c94abc8b170c3a2e5c35e851d1162221c46c90b11fae29345278b9d1c9e3b543c491e71bfe57745c7451d974a2e6ca538ba3162e2e5c35e865d173e1f1c5cc87252af229c457e8ab9171a22cc98e8a4d1496293c72789471daa497c83d84c71cc614745aa92c32d7a0bc49b98e7b0f361e244078b930b4a1bdcb8986670cd214b44dc805f027e0452731cba5171a22cc5cb861d294e2e8c5cf87c717321c9459b8e630c562e4c14685c32606334c96196bd009a04143c486ef173a163c8b0cae324992c5e5cb8ba51736529c5d18b9f0f8e2e6439295790d7a22c44438a4d149e393c76a8b1711b23f5c5ce87891bfe2e3c32790b12bba479a58bcba50d7a2e6c5cf87c71162221c5268e4f12ea529c5d1957917322e349a28b3722c20a345c99103162e4c045b8534597322e7c5cd94a71746) (ReplayFast.packedGroup 6 0x49d477786e708720adc46590750a3a1b9449e84090d6e364412f87231c3a1d4c324804d04aa009c7ff85c30f0e51ec8d0887d09ba1a2c1589043219a2da45c293fd041a25dc64b871d098e14646698ae329f6041c05950cd98fa1efc5b38b49272a2e0a821cc27184a2a4458e8ad917fe30342858b4717022d943e181c705e219ec5358991131e16ac4a390430e6631840a280e11239410e6e38ab29c3b355c77b8758889f113c5ee4cf59b2e2f3257dca0119d20ab473b493d8f7a32446ab88cb24ea3bbcb3a84370dce24f4760801b203a355c12f8d9718fa57643df844f180238f467a8bf0927b1ef46ab88cb1b2259d409c857724ea110428e8eef0dce10dc35b825f0e462bec8f78393127a217c30e8fff0f0e3874101824325fe153c8218d9718fa43345488b1d15b22ffc5d9850b17de2d1c0e38e0513ca27a44f789471daa43746fe900721a7038c01450cd8f7e39345f85043979a309c7268bf29c3b0c6470e91030c1a04243868eb09f5f4d6c4cb4f519832306c3df8c1c95f7355c3de8eef119659d43738d910eb20e2c6a482550c9e3d4457d82011c220424667493d9196195c6a446a7863224f4353843521653b7645e8c0e8c0f0e843034e6d8c7a489a6f1d5830f7e4d3a6cbcbc90f7e2f2a6abd5a519264d3c64987bf2b05324e6158c390f7e30ca648c19718751dc62e290e30ee20c8455f90a918cf4aec0ae827d07de0f5a3b8c7710d4a56923b8c5c521c61dc47d287092406150caba8fbd1292378c9c580f88ee31714067883f18ce1dc484495210c9e46dc95584be98cf171487195a5255a020c91191b9050f1714871803d221a12fca7e8b9b00e23ec47d78286957f0c8485485c51c72438c648815d1aae1a1c8748139221639b2543cb7d182e427c63349ff93fe514c34186870b2a04e24ffc15b192522463e091ea8d4f0ff4821833e8b7f36342df42ab8d721b0c55f427993fe476a12dc12f0b8a193c12d8b731b2e4ab47d3425b825e193c5d9803d177a17141a48279149a25d4727825b1756314c9118f9316ae08347fa851d063620fc155874d10c24b9476e84c71b1e1f345da42ab97662edc4af96ea84f304bc327803d177a09e48c088d70152228c89e4279807a2ef40978891296a434a12dc03d177a04bc62b825b175e1b0c13c95d5150e2ce212dc12f04b61a947d3427997662e9c84b8fe11671096e5d9803d177a04bc2e2919704b61b0c5d7425b98ae1a9c72789750692171401e8bbd1672039484b8ba7097a193c25c80730be22bdc041827903fa2e348668da324b20cfc8ef8f9304060aac004825aa12f134c3178fe88d4f171401e8bbd01ae1a9c2f8861d0ca6193c5d78b392d862e9a13cc31b0692171401e8bbd21ce478413c8155212e0f4a873c5710ac6439c7d495ee84f30c6c1a491e100e645ac8d7827916722d5c7c993b501ca54a2873c4bd174e50145d8496d8b8a580c873896ca1a717146568fbb11164bbc204960312db14ec3d386a30d0e25b40ae4891977a449c4af93c1112202a484c50cd86da0e846d18b388edf0c643b75095817a434a2eacb5316ea17545b950759136227422186e6a0cb16b41fb5055a5165b0425f85f2a08305f40d64fe597e24b24b734fc597762e246158b6d254e1bfa7dac847171139f646b962894c7151c01348bf96c62ec478f88bf14c6392c4054dbf8f160c4a6aece2718db3a4c4cd4bdf976222a428e94ff07c2576c7628a4b147a25149ab8663077121b6a7481292c6a51e47578f290e461914ae7830591ba0e3c18296711aba019c2ce812a88e32fe46168723246634fc10180db22c904d62558fb4825353a4329839528f221847a0907480c3219c4208e6f2312018473e8dbf10ce21047378129026a3f14978905517bd04d643384712abe41047f2813506e231b40e3886d08e2557c454931d13324d3a82ac63718d941060308e7d1b7e219c4208e6f0e9a04a430e8d688253018473e8dbf10ce2104737874d10922f7c3278d6910ce21047378dbf00c239f44248bdf25e23f14636811108e2557c0e3812920821af49d286b70c9e14ca820c0611cfa219c4208e6f0c9e36fc63684712abe4bc47e288a9208221ac380504188e2557c45480611cfa36fc43388411cde1d344f18cff1ad232b2094c867108239bc6df80611cfa21245ef92f118da11c4aaf8fc5025250947f2874d1f43193c6b44a958dce44e4866813892470e747d0486989be4252030c86700c24e723c8c56f1de10d561c4916880c321a40948e9d1b7e4ca44338355274a01843488c6c80c34d3c01384ed02b2248c43380611fca0d549d28869025211c4aaf931d152a36fc3c88ad5163256247e28d0b0a3a3b2c37f83e12a8e25d493d90409a172344ad38f2d22f5018603088691d3a04a2030c86706aa4e94434812909da11c4aaf8dbf06320e2c6a4932911462344491806100a205647e28c6d2a021af434892c3038e18f4a28435590d204a4238955f1b7e219c01e812f0b963f1432288a918da0d5434d91d70be6248c030868b257602f468590590716217c82a92c3038e18f402181231262264c4f390650e02147435b8e3926224c0c2518082a0b319146b44d0b825e21a409484ed1b7e1a6c0ac847110ce00f47e288472b110d56434812910ce00f47e284712abe22a41aa8d0b026a23a44444d0b825e))) (q (q (ReplayFast.packedGroup 6 0x2dcc5d9895f007d0bae284813284932da45a58b851a3a2fca109c329107d03666118435182e2dbc5978aa515da30b43958213177a036418c831b1716449484c820d06de25dc4ba8ed51a7a325c4c9800d0e3a396c2c3824917f20bac5a887e3231d0bae1b786550742297c9a18f41114610a47e4927e8493131c18c8b8b06de2bdc247883d09da17e43248f350c2e13640da89a71b56241c08883a1008e3d0471f8c3a81b3084c5de8c2d086a305c5b7824917160dbc06c82eb16a21f548929033213225d462089930fc7235c33d8c3a8fab02a49fb46c18b864b7c3e642eb8c920e8473893431a96009a06cd3f7004e10d43278249042630b446b80a9298a03641ed95908493084c21a838b049231047bb8ee8849309241098c23086a305c5b788d7015230ec242851d27ce0bac327865517ce04bc784882085d72dbc5de88d718760bc4054851d298a2fe41c58c2d086a305c5978aa515da217c0138d4b0b8a43e40b28b511812076431581c706f613fc0e1870521aa169401189930cf61a6455440238c561cac4aa8c571c9e0bac53384d501be11ec0118c7689ff18ac4f389ef18ae23f4175801d14ce0b94aeb42498716084c21a86492686235c054848504924f9c2e185cf1b02333c919810523fd11c62b5851884270e6c21a80270c9e46fc242821327ed10d65b78bd318e645e45a886c10736360c616912708e226a46648dbb0406333c9199103086a11ce084877688e32dbc5e98c7322f21b046c18b51185a449c18c8c170736009c651834917f2134c02186271f6e140427f8c3b0b4212ac46b88dd230258d4620847110da4d2421a8d110fc611cc6fb876f00e617a429a85748d8331cc36095bb004e2dbc6c18c23188245e45a88bbd06f6305c0e38bd300862fe43138c2d09a6204c8938c0907160c642e287d5199250149f38f888fab24b44d4812309fe02f4255966c8d832ef48bc8b51182e2f4c6398b6f11ae02a461d8485298a308c3888ffb0d822f4c5b78c1718762ef461187110d6e1d2487c86a51c1a1a043c3910d0fa938365e98c1716de2ef471e8e0ca30351e48938c2ca2f345e4678517b8e5a4b4a360c6c117cd40ae81595baa2f345e401346c18d8230b28bcc0510c0e407446e875918f940ae46b94c498e701446398de120562f9a639cc73004d269660b8c3b298a269282cc7591a6934be0e3837b024131ce639905922d61d62639c5c30c8a31cc69793030c2e06d4945949a9a5f31cc6118d2f23ae1ab4a164d2f8ade34bc7164c7398e641562e186452606185c0da905498e72dbc6c18b5117a6010c60b863d098e45ac61d85ad0a0231cc4d4516b91ae4fda89ec0c90be1449e5fc862f17f22e2c07284d32c914336152878083df0c6c7d290cd15860a1478c8f4d03dd442e0d7923ca19b0c6c38592e501060d12832c31b15860a1456f90a6a0231dfc3c185970a893bd64238b6298db31b44074e879982306221fc3d1087e10f409c4833a446009a242cde127ee305c5f38c3b032e097c616848510662dbc81c828d17a62fe47fd872f2d9520ce61a8c2d04be305c61d81970e6220cc5fc8ffb1d0e5b2c5e94e87986a065c9348c3b177a531461186530f1259a45c583191a963522419c653185a30ec77a8bbd298a20cc61187892cd22e2c73883191a9520ce5de85c3185a1cc41158653182e2f4c02888331716404482b8e8715d645e2242cbe7185a065c61d825f16a212148668d71185a30ec5b78731182e30d4054831520ca1472866c1971876097c5a8848516de302460b8e8917a6193c05483150a3a2d4460b8c3b0e6230d4832cbbd298a0dec61187890c41121681c828d17a62fe47fd920488f7038c06f8c62835323641cd83fd090a12340d4847b03a138f66498a229c3b0f6c8244de7982a2f445c491cd169e45d48324de381ca0dc4161890899eb189c8d54c9386f6010c3a481c70c7a16b449a8ce71d4e048c8419145017a379a63ec39526791e4604183408ef30e9c99e44ddada6308a227cbb51796303c8a28b4886af170c3228e2d0f2217ca188c8cb10b5065e8668cc301661ef40cb8de31926232c777927510ba1024188835720ea1b9c28e84392cea13741cf8e1c86af433418887bf1bc6324c0598bf11e62433418887bf2216330c0cb803d18021ef46f18c931dde1adc05988cb10b6217463e84dd1c7a1de4327844f0d1a0e2c1ab4779a19a330c0cb83110f7e38f48859467007a30045a487bd1bc6324c77786b70166232c42e8c7d19ea411474483f70ef10c4666190cd032e378c64980b31196216c9688cc3219a065c6f180b31926232c42d861d0f7a49d42048eef0d6e21746c88c7d168e0c4426e850b01520e2c1cf814916ca03e433d8649132e3a9c7024311968e00f45ff836d24ea10247778cf308720e945c086e716ca2fbc1888e00a21702cc1d0933d004d378e6f190cd8166330c61d87bd219a56920f9c6b903e5439e06d813d017543364658eef1b223cc4054966b029203e46c2d061004d355e0418aba8dab361466f86d4992318bc68e40b39986355c64880b309ba410e465825f247e0e7ca778dfb09f23c5c57d40b399221ef46ab88cb1b223bbc05980f9127a49d422b80a908ed387673890cc816732446ab87bd24ea3bbc373843909ba232c73880b289bb2edc5da87bf176502ce6488d570f7a) (ReplayFast.packedGroup 6 0x2b544658ace8e4f2b7c142968c806f2b4401b8aed0e4e27c44688a5915c127c63938ad115aa1c943958ae11e4e2ac2393cae50e4e2b4201bcad1006e1c9c5724037806e27c456680330d96180c4e58c9714ba2b8446b8aac95a327c45668035006600dc56891630c052b4635c8ad093e327c4425c84b15c91c9e3938ad4955b2ba44238ad494b31c9456a49f1825e00f45768a59006a00dc56886c315ea272c4e78c57192e25ec4f38a4d1b1e2b7452e8ae111ae2ba44f888a7155a36b4315840915f22ad4b1a8abd21de071c28e87010d162afa57cc03d15da00d4019925912da14724f8c65318fa2ad44f88ce11579297601a803714b92bd601e8aed15a21b0c01980370c0529664258ae515aa2964578cae111ae2b3e4238ae894b32b4401b80350e461c74501892119ce212c572803314b25ac4301862b0d722ab456683a11fb12b06458888694b32b0431390169097210c56a463797da2d146ed8b7e829b11141e983d1029a1cb413e8d4f10fd025e044808b087e47d204ac8db01273f5c01340799806235c60240779cca2fda03ac9b90a59015e60a8c0717762e245a782c917ed01565d78f291821007e029801f220e0122018c053003e00c463f405380a63a5c59540538c6e2c9c04a8b1100a63f84578405394b22c3431b8b27012a2c440138b151f0a0c9458094e311ae2c8c425807500ee015403c805300ae417c0498af50c565094a268af913d22c74980872f160902560138a59161a212c03a807700aa01e4029805720be18dc593809315ea025c5788095165e232c58a89b50c562c1429e8f88812b18dc59388d7164601d403b805500f2014c02b905f012a1c9458c4097804e18dc59388d71646024c57a83a90ca6025c59780950e46218204bc637164e009c329809315ea232c567409594b22c34425807500ee015403c805300ae417c04a80971d91296631b8b2701262bd403c807700ea015c0298055004e0a3471f8b2a909718dc5938a591656235c591884b165e22c458a484b8c6e2c9c52c8b2b11ae2c8c68c8b01114601e403b807500ae014c02a94d11096410a52cc637164e024c57a8d7119922c0459183a50e9e2c544538a59165d3e2658a86b928993e1635c86c329c52c7676a8b1d223d3c2682b8026963b1f1c58e4ee995e607ec0b24ddd86424b1a5c8c31907fa4fb2584c0db023129ee18c8ddc8c6f210c58c40939632024c4218b268127009c58a8e971656235c59180931dd2538a049c093160a01d403b805500f2014c02b905f1d2e2cac46b8b230e6208ac04a809714d62bc47448637161a19142e18315160234647368c930d16288c4cb8e2d101e29ec06b8011032d29ae02886530c0e4d34035463781262c1474b8b2b11ae2c8c03a807700aa01e4029805720be3a241ba837b161a2be458086452699024e74b8b2b11ae2c8c1158b151e122cbc04988c913a22c02049ce9716563c2459788cb007a538c58a807500ee015403c805300ae417c46b8b230e62025404980970c6e1ef40cb92751dde1adc7c28b090d1a29ac3c3887b172201c46538781078249ca7c2ce9716563c24597863711ae065c760c8cb0a8d18de74b8b2b1e122cbc46594e3162a01d403b805500f2014c02b905f11ae2c8c398911f143a288c7278ea71cb62be47608af10c6e2c243278d488c6f024c04b86370d1a1c1a784cb151d2e2cac46b8b231dd322c458c807500ee015403c805300ae417c74b8b2b11ae2c8c3e38731223e286467f8a1d1c9e36dc72d820315f23e149194ec98f8e31b258dcb1b0c2d3a5e02a805700ea01dc03c80531c7f211ca684e3d897217ba6b8c8c1162934664648b1494f70f6c1fe8a7b160131ce2b287829097151c4258b08987712e42f94c09a2360bca4d2cc031ed62fca479cc41210219d2279d5d10175121657b8086850f0e5c47940d998462694616802722d6121461d828701b208ac392942d207227845e984f318e6171478d910d0d021a1c8448fb102aa32e48bd815c89e72fe42698c3b182e16b43138bbd15da2cbc6048ffb09e6421475c81c1038e272c3e587c91d91269601380d9051a4fda2ddc3a901aa45a48fb8c530be64b042dd4287804e193c329804f01b20a1c1d289a511ba0c3468c8ea505b639a24d2c287004e12144f093f689e713cc60b4287982e009c3298b51177a071c616864f17a6175c6b886450c3a4fdc46b828709e730247fd90851d2e2692143c02727ee235c24285470c9e02a432985d71ae2187460b8c730b8a3eac27983191f4a020c3b791b710e60a1a706c543065137de25585f69be3559430d4dbb84ee04e26c1c1030175318e5728a9d18c523fe3c0826511fe0eda6c0cbf3117a2faa68ec89d2ce21fac0954cc9917a2c5205fc31915fe02fc8254ca1a576144c8a98e47197d320e0ff8319068631de7d2808298e704bc01e8c230d4a50b25f3c5a50d761bf24cec1c301be26720b8c86707fa187c008817088e30594321936f220217cc575804d010601cc26f8470934f13dc05d495f929203e434043c78be217cc1e384be829f17440c68189029e150c05d490780321c2c808486d8d4a21fa214c88708522222410d3730fba106465047e3a5d6320c36587d5908e301a32ad5c31fbe211ca34425584aa0cc2284cc030d7a304221acb4b176e2e146f88bf2885344449cd403f96ae)) (q (ReplayFast.packedGroup 6 0x12f457b8bc70e7218ec4c58b4501aa2884428836d06fa0dcc1a18b6316fe07ec2794a2182e228ac51989451d4e0ee43318e809317071c1bf91351db5252642180270bde17d42ba861d01aa16845a281c706fe3ebc234491f8e161e0a05ccaf7004e020c2f880bb0c3a496c01d80f3080102de421802710fe0ff45d8840507b621e445194010e262e64426813d02c6005400b81ad017202240d780b7010617c42fa861d097a1fc49fa8ded0e7224445bf8ecb06e60ee4849885092233ac4811836b070e088a0b8c8430a46009c9cf81711d7e00f42e286a510da1a0443c868707b61adc451813d18461c4c1fe87f197322ec4a7f83b920ee43ba3b1c4111e0505c69cf8843123e2ff401385c50a461a94343813d0d021adc4a4803d10862a34611966310e605c43d887af190a32bc3d28815104a2c4c3f88bb102aa302c60d861d173253fc8778a4d149625d462b8d7d128a0efc132876304d609b44888b7f089a0dcc6b192a504060b7c998813917da32a42bb80ed01d6124c75249118c3a0c641a0836d070e16ae0e5885082e3009cb318843007a308c29186a50b8a1a0435b884d183a05c403887ab0ae2259c60d909114420c6471183e591c6292c2158a0924a905c64218c1d004e598c439803d18462a342e285230d4a1a1c09e86810d6e21044268c0b11c6115c0b882b100e62c4c3f8816902aa18746de8b9916fe10847dc8a4b14a2251475383bf07720a4c1f2898b122216ac2aa86fc82e31adc352803d109a2e440b8896701ae055458c83470c3a0db41cb8ab0923f009c45196631d7d19ce0cb8f208c6302341c69349123d144e0fd828689d32d143188bec885f1c8c8ea8af482f71ca4614415b863610ac1f383850c3e3a841b182d30d2d053e2e2808902b6053c00c817b0636587c0db8689094e20fa1ffc5c5266219cc981417b829e17140bd85430e12252495d827d29da0acc72c414f82b600f419483ff029e56bc8a9827d085e0fbc04b414f87fe0ca42e281b7036a144c0a7894887ff1714194808b07fe06dc0ad83d909d23fc2790cf211861053e0ad83d322a614ec79f814f00e538661b38365040638627c4c7cb2d893e162e8815d0d0d3df66098bf5277e1ae401e8c0482df0ef41df816f18c1174e5fa8a9d169a2b5c01985d293ff17144ff4939838a070449c89089d932ec4a128c0a9b4f1f1c6d3906c80eb017c03a4ea5800e246274bd44b17d5395672a8bee9d2b0cf419c82629cd3451459f4b0196022f0270cc4091c31399614b82f69cbb08a499c4e5191ce2422721cc1d11ae308271fc915121138968d68bc698c72d746318b5f16ca2da4599918316b100de01b8b629c33541c38d4c6396d222945b6405380a6318a4cec053133913fe029900288f7014c27f40338066014c23d40238066014c0114cc78066014c6634de380a600cc6f1495d8066014c4ae441d8066014c20e4ddb80a600cc74a4dc780a600cc93f473380a61cca34cc0330d31361e0298f7c821f00cc087414b8066014c0a547df80a600cc3ef401380a600cc00943a380a60e8a0fbc05303ed35c60198f988dc3014c01986e099fb00cc0298cfc9a9f014c9c34d198066014c92e48ed80a623b2673c03300a6401a17bc03305ed338601980532bf91b5e02980330dad3326019805320313276019805323790f8e02983e2991300cc0298c8898ff00cc8ad42c380a600cc1614c7380a64312632c03300a643b2173c03305cd109601980530849318602980332049072601981c8987700cc87a48eb806623aa003c033000d239e01988e6965f00cc0298c60923300cc0298918922b014c0198914822b00cc0298114921f00cc029890e80f700cc029807a9223014c488405f80a6017a486c0531219242e029890a9213014c4844b2b8066014c6e34b2780a63272591c05318c92c760728e5c84b70aac12d4b15ab863e9c58a92ea96331a94a008d8721f92c56a1295f896230dd477a42ab975e0aac5d54b0dabca30943978bca960b3944a024b01974e509459d4a939c9e315c84b940516891f9625e8574861b23747528a93074a0c343f2864f1cd12be630e862323ee2b5a57ace4320b62d8a0efc1e303be31cc4834af19f5215944834add86ce2b741b14aed86ce40fc1b14ae99172235c2858c2695cb46145e24ad1908e59ba564c1b113d50c7618e88b92056078c45181fd03ba07ec0138b2d15a2512497880510c0e2b8456484c095c3333c9198add8892042256ccb7d16e623244608b8511ae2e2245cc8a31d1a386445c4ad59c4a0d8a568c8d7140221f419b885d10be2b3e3278758959b217442f86490eb12b26adc88c127712af63a88516957333fc6388fbb22492ad63c2859526192ac6a328c49137e21445148cff2aba4fd24dfcc49186e30a45b58c3f170e1f1c10684212505095601e83fd119e0952246c1ad0c2d039e1fe80e7091a26fa556c3fd2532004252ec0270732213432880d513e2356c9ce484b95ee20f4328884a891b123415680e693e32bdc41e884b81aa30ea01bc84716d900d63a28dfe80672b6442589f1006e2b2401a8033004e418469b872306da5804502897b06a60e2c55a4a59a2be1b9a165c3e7063654d416586e693e327c44254a17942e1c724f8cad515e227c45768ad5006a211c3e38db715d2325c46c80a9149e2af43128ab893e3) (ReplayFast.packedGroup 6 0x21f46058d5f114623340e38c1d0466190c5e38739018a3b6a119c843004e426c5a285c30be2184c30a80bd01ae131c06d872d023a30646238f511d6e24ca090c843183a009c84d8b4506fe213489b8bc70e723b6c60580c5895228ca053c1710cba210c806884317da02dc0b8865d004e029c18d83f310fa228c0628ca51bf64b5c31a8c23168a04845bf80e51d0e00e2090c3f31f8e36f49ac842b0c3e1cb48a68f4323d9031605383f310fa228c18d884317da02dc3c381710cba21342918bb105c6307421293f5181618d40628803168a04845bf8ee51b5e1104547836506d60e1c0f388fa8243071c1b980e521720fdc4e789210b5a24dc4bd8a3302420b0c1a992b3120208cc024480387e621f418d802701aa51843f888f102ca1ed48f69309112a442c65c8ebc884b0b8c1f9887d109a220c47142e387e621f4451831b10862fb432e80270f5e32bc46687a5102a208c90680d71846306c31a86e9048e0b8c5a28ec916fe0e1c3da843f0b3e131c60c81cb13190b8e421802728c20d540e5941c814f210c4268027014e4fd46fd8bb105c6228c46292f518390b8e421884d014e4fd46fd8bb1016e1e1c0b8802705c621f42a392f50eb60f6c60d8c1d0a9e15c4293842501aa17d42fb883d1dd2194467d4425908630745d88b99151a2d14274837f181610944ea8993038e4374234846f081e339a171c843109a029c9fa8dfb016e1e1c43988cd181618d41718425908630745d88bed004e315c6be87cf084a2d141bf84588f9f2f1c6da8c18884b2134b1c884b12923ba46ef885085c7210c5f68c1d018a2ec45cc8a8d02e22134013899313aa279c50e90dd0f9e15442d68bc7084a0b8c51486f510062d14b1c884b1dd22d8c6ef8e26900700741bf81c719ce213a212c8430b5a2f1c5d88a8d004e10944018a2918e220345a2837f038e213e236869908dd2036013963910963ba4403c35518d51f3e60e8a8d0dfa1c1434781bb038e07045a28ce710221ce40318dde884b16b44008bc710a24acc4a4924a85c7210c5cc817113aa437450e89e713062fb460e80c517622a3442682e30aa21094624880a88b7212ca304425900e339c428840f028a116c1dc42e38dfa1c14406868f0527070467340c590862ec401385850b0215e42fd89cb18ae3b544f38035101a1c145e38f1f0376071c0318b44814f210c5cc8bed016e1e1c546896b014e306c8e787a50e5a228c4398c1d041e29345278c571daa0a4c17180c50b0a16042bc85fb109e2022171c84317da124c31a85fa8527210c05b8b9912d6029c60d91cf1146083c5288ea71496251c439872d17da05c42aa90db027a063c0dd89c31815083e5cc888b1f7253fc6de8b7e818b05a40b8852d137226cc4b2805f137610945398a4b149e29444a28ed51d4e03141df82930771031609e81450cc6063c08a81bb0f9e0b8c4e1926c814f220c4218b9917da02dc5468171109a009c29485270a4a029c4ac8caf194a05a49a98bb129fe1d2c60586351a4e0f7414a8d3b149a292c4848b4512ea25144d780e916fe051466483731fea083c48a40a782e2149429385290eba220c4218b9917da02dc3c38a8d004e175c60e90911156388c5268a4b128a251c5048a7d0ece2cac135826d0cc626f408889c91212243407488e7124e031405349c98d26302a4decbed151a2d142748033007125ae441884317da1e1c5468171004e035406b8b4509d21cb46578c1b183a424429485271156388c01c8a4b14121d9c457c26b04da00ca3f8c02701aa58e42fa834528c222341588019040103a64848c61077e09ac136891501d2239a0b7c843184622b40b88c1b0a4a149c5468c1d2122388c2d68a4b149e29444a28a091daa3a9c53e80351a3e003c3b0866302dd1d2e4218b99176222bc8778a4b128e2514a7f8a8d02e21fc41db866316550a5645681710a4a149c4218b99151a2ec4a7f837f038e349c5268a4b14a2294c6be89451d4e23f442887010e0a11a4236866307ba1ccc40383bf12d626f413582f50e9616c205bc1710cba210c426802710f221fca0088a307fa2ec405b865f201a426c89b8b45178e19041bf8c0b1fbe37b460e87391d56451205bc843004e21fc1fe8bb1080621e445194010e262e644268523016e102476594ff06324fd46f68c0b183a02e414a8635129211644f389c9178e003c0e38b451dd211541c4922a939312f42ba85a10e0a071c5a280d509e719442fb4459909a35f41decc4910a10a564218bed181610242a783db109a148c0138eb115f20a54b1c84bd168a17d42ba81c7067216843828e2f20450a564268af910862fb460e8c0b081e10340b88027178e1ce433885ad095613cc4c189d513ce287486e918b0e0a198c22c83bd1bfa203c14a858529a113ce4d68ecf183102e660e8c0b109a426c5a28d5f038e0dfc89b8bc70e723aac00740b782e2197405b8843004e21fc1fe8bb1080a0f6c43c88a30e262e64546884d0a4613cc61190ef0fe2292c3318945128e0edc1328b2b18361e0c48f883910761c2404180bb01724e0c47144f382e2197405b8843004e21fc1fe8bb107b621e445194010e262e646f68c0b183a13cc41e81650b8618d44a489c91dd210041c3821d15b927264268b631bbe27224a4c83d06fe0df45a28ee916c513ce4218c1d109a148c01389490976)))) (q (q (q (ReplayFast.packedGroup 6 0x3b54753880905363a0482887a10d26017c509410f8d7a52fa074cb6f1a4e2d52069c52514fa2cac33180e8818b16142c08eb8816f28744f38745001e0a4c6fe40a781a6063a031c1710cba210c4268027151a029c34586ad14023fb41478c0b02e62fb48068635021e2ec4463816f01aa02dc60e80c513aa279c334916d1386273437e813d178e06ec0e28c3b1096018c1aa8b631bbe313c5208b7f041221447658c74818b210c05b8c1d02de009c0538c0b021e2ec446381730c6a05c432e900d17da1ab47f6868b109a35f4062894713ca45b44e18bc70376212c03183551bbe313c42840c5908605cc5f68027014e18d40b8865d201a315c4ba816f01aa043c50086ad1fda1a2c334813d14822e643e7884b28c2201a05bc02702de035442180a71816043c5d888c702e618d40b8865d201a2fb4500828f0d5a3fb43458a8d0ff24db461180b7183603145cc820f18f6293452585510af2315c4a385fb21ba124c03a416f9086009c0538c0b021e2ec446381730c6a05c432e900d17da1ab47f6868b168a02e41bf81f313ce27944f18b7f128e33fc18c845926da308c8da8d271731043e01380a7108605cc31a81710cba40345f68c0b14020a3c3568fed0d162a344268e45183a230c0b78b450466308c08783bd084a2dfa1dec8c301ca42e41bc803918ae214440089e71a3d08ce5a28c0b118621344678ccb055a0ac473b8b9106da0e5c5bf8ddf1c7642e20b7ce45004e029c42181730c6a05c432e900d17da302c3568fed1402148cac080d525ae0e645cc883b10964a6c1a38bc710f65b7c467816e82e7210c01380a71816280414786ad0d1605c432e884d046630740b982e307c6308c1de80d5251e4ae46de8bc70e722d8c5bf837707590ef64218c0b183a230c546884d004e2d146af810f077a109618c808716c6377c6fa43bd968a21345bf83790779043e5148a3319fe3a9c4eb81c3021d0f8e01388430cba0b8c6058c1d11861ab47f68a010d162a3442688cf06b23124665901b18361e1c15682a70562357c73b893f06da2e644288a291ea23222171c5c314021adc7ef8ea9119e3654665901b113e186c3098f05056236ac2f4919e82e7210c1198c1d004e170c0538c0b14020a3c3568fed0d5e1a2c0b8865d109a2ec414a86b70b063f7c35f8c4905c605cc06a90bd0c8e184c30a849709ee2bdc92f417390862ec45b1837d183a3c7c013884d1892302c46185c3151a21045a28d5f038e277c4288409146228cc51a88a11daa24d47538c9311fa1ef44058707178e252c2ab86430d320f8c0b996070c290b8e4218c0b1186009c2e1822b257207fc5a28d5f2aaa0dfc0e3885116fe28cc51a89351d4e23f48a29719178e24543218f35120218541a2804921290a564218bb1183a302c32e884d052a0b8c9fa8425168a31245734425804e170c421884d01aa42f495c8b631bbe0df41d68bc7152a212c25c8089153e2cb41a2816303c6269a1d6c8c31d0218ec75542e39086302c60e88c3109a009c4418e2311c6151c60d42959086302c46180270b86292c52889471d4e19a474080b9027a2f1c06a90bd109612e41a281fd134d08ce4218027014e302c3568fed14021a2c0b8865d0a461fe49b68c231fbe22b47228bb1016e306c0628b9921de293452889751afa3a9c05c864704664ae418c89f116c619fc5e34233804e03545cc92910466276ca308c6a817302e46054233804e170c228844d24a6207c08286150c3620fc3218e36818b210c60588ad063603148fd8f70816f210c5d88c0b115a0a3c0b880270a4e149405b831b018a56c44eb91b50da20d544a394d1168a357c4f281c2818b210c6058027149629444a38ea70cd204f452080d501732d146af8e60816f05c4292884317622a344208b990e9643bc1ef8a4b1212017c4a38a09142619a459587a3028a32743b340a782e2197401380b7014e02e465288431bf6009c84d8fdf1abe210c6fd8c23183a22ac1fe8787004e302c0628b7f1b7a187c06b82b10e5a01cc60d9091226e388c5e38a4f1daa00d2062c8431bf6308c60e802721362d141bc80c50243296c60c40c59086009c84d8b4506f2302c6fd8c23183a22ac2e18787109a10242108b9906363534adb8b130c862f1c39c885114623b5474380348173210c01380a721362d1405b878702e22ec4062812116fe08cc05c8c0b1abe0a542048f8323da0c6c1538b2d0ee61eda14ac1c710863074462837f151a21346248ae710a21a4c5188a29146628d476a8c711d4e23f41a8917d0e0a11a423680e1053230ea119c84302422dfc0628027014e426c5a28bb106fe02dc54681711082213465787a526da05a460d8c0b1abe4d4c6118525038e0a5420b83ad2a1211a4236829907c5048606288431762009c053909b168a170c2fc80b70242308c1198caf0f4a035c60d8c0b1abe539c2fa82950c86480471c423390862ec405c8121109a238c3ad4121804e170c84d8787108621349b68c1d017204843ad86e70dca225c605933528f62d8c0268757164a2f1c32188690be2289c041861100f90486421802721362d141bf884d183a23146058d5f038e08cc3218bc70e723b6c516800e8173210c60e88c50172009a062c8431762029c05b81710cba1adc32f8fdf018a25647f68c1d118a0482062c843004e426c5a2837f109a) (ReplayFast.packedGroup 6 0x30c24d3c14b00c6009cb1c91f7179e18743238bf51efa39324b3c5c321fd20962e18eb08ec701c4a3e43e5a73a018c01e8c3f004e171429186a50d021adcb3188a30ec60c6c38991570e5a32bc6188cc312ce0f94acf4763804e018cb3188a30a46171435286810d6e1a1c09e803d187e2e84412887f07b60ff45dc876321dd209601385c50d4a148ca9085f50956018cb31868118262e844518c1f0d6e1a1c09e803d187e30a454e814b0f0e21cc41287a5002230dc47181690f8e36f44438b87137e29345258a4f08421f3c11589f51c9e251476a83b90aa21c5479d880b053207da412c02700c6598c43987870b8a1a9429195210bea12ac3408ba11146307c35b803d187e30a40a58c3111ee1f4479c8203149a292c4fa8a090e2a1d9c0f88265068a2bdc18c84b9170e259c2108ca5102a2094ab9844d05be4cc24c6c1a91aaa0ab450049838f0e247ca10496d83f652524b5c31906a9257e1ce93708a1b11042868dae92b3059404185f0916b009c3529088915b0364975851d115a211c5a78bd127c618bc85148ad968a2d8c5bf8bc7276e3242440cb431672232485647a38f462df2124cbed181616b412447a1ab4a009c2e192eb0b8a228c6f38847168a1e845bf484187160e6c013864525d6194cad29449109e00f406c8841108e13745a2484f804e191497586530c9e083c4238d03168a1d2c5bf484191c259aca0f483581b24f0c443480d9d922d1215ac87f056a28020d1c1a317e5201e352895e90072cfc5d58e1717811f3e4588d448f472dfc5b98b85166a2d4c7a9871116e91bee5fe946f16fd1b4e01388b7140115e6699962e894303e409c93f1113d0ef67f9870485871bec5b1424998162ec476488c9038e03641fb803d2019052e1de8063004e09240a58c3f26da31220bdc06317ea2d340728bb906e2304c7be8e8d15ae071c85c83f7139e15e449b897b05864cfa09bc0d5073a19440259639256e04da0a5c3bd0492018c60f814b0da505b635687af097a582a0a5c063077a09243d184a102f60f6c1f98fed1742153c3e78063169a2ee4208888317ea2a7460993531efa2b5c0e38dad0daa29345258a5118ae251475385fb07721c04249866302da052a3e7c0270f9e200641e8ee88f9f009c06a8bb908221ab44418bf515f217d460993531efa12ec6d68af7149a292c5798c57128a07ec2fe90e7077105ee03183bd04921e8c5dc84a1183e1f3c400845b02f520060318bf5077a2d340bd87fd80c6148c01387fd182650945c38319070e53ac1a08a0101ae17ac657960b00e51ff601387fd182650945c38319070e53ac500887e8ffb009c3d88caf1402035c2f8816503f64b6a3e7c2491891116e01380d508b51e8e3d183bc861732bc4408a01061639da3d1c249004e329462444a180c60ef41248c1f094205ee0bd8bce8e7b0dc420881c7116a349c5268a5312ea23f423684691eb21a763998b2e89430ef4124802700c6128461b936d27ea307c34e86d3a0c62daa34ec3bd00c630a40318027186e170c2918c130cfe05ac97a467f98261adc35e8e1f180905ae0318c37004e170c321852f01ae32bc0b59137280105ae031802725722d3461b88db1772071c451936d0b862a7434586a5140221d4602828f03fe55545c395b306e2349466c83e3128e294452982150cd23a9c47e861f02d611a2297c0270be217cc5008875097207fc98a44a19b4209264338723004e235c0548f310a3a0924830828d0c8a34d455388a3119620d46b4836d01b210443fe906b084e390c60584a116c5109e213873d158d109e5b4872b184d092601388d7084e0924327924317921cec6134249884e02a428e87231e62235c18888611a0a35a406c83a1106a14bc1248e31215914be5ae873d17e509262978c11034618ac124452f8e7a38aca128b52884f1c8c79888671c862fb4213831110c234146b48c23074238c426ecec916fd109e3918f311762009c60588671c862324054851d11ae18743278653178e36345a285ad1c26071c4658c230d863e0487743bd8e46009c1de8847273a19fc5bf86c1073e488c7098d051a6a4cf45e3861d25d62d142138f29145e3b246114427908e302c451939d183a16b43d084dd0d861b4c71983f718ae06fc4f38a4d0d3a2ca44e284270a5e259459747a191461d2c470803d1a051b064238b630d82307437dc73118311b06423939d0df60e845a2839b17620db45b1867f16fe009c60c8159041a193c9788c0b184640ac76484171ac6362c5f6897511d2264c36094448e97302c5d88ec903e6036401e8bfc8df71c8c01388610c9e056233fd39d0e46009c1c58d691a6a193c9758159108e009c3918d690c9e2f1c63e8b450c3a59ac451838b1a6a197c60e872f1831197e4238c0b06320e2c0138f29145e30645d88c2309a6071c9db8cc514fe204c20494ff183625b45fe4635a9661aca30fc1c71f961c042a885790c7a242c670458396962fcc60185831709178e5a38bff1702160e34881f28aaf2e9c5ab8737176510962128bc489532f0439b8bee88b3088c16983d8884b1cdc60643e3813a394c6b143bd80c630f4615802718421c94394872b2b4a2f445b6864f265108ce7768916841f17e46f341739eda1bea0b8c4470bc5018e420884300c630820b7d5f110a23acc3a28b6880bf16b43a28a4f14a2)) (q (ReplayFast.packedGroup 6 0x148c7f694010f0e304c7be86d30e1e202c1aa8a1d14462d3456b8ea706f6071c06281c321aa008a369c2b128023fb441c87bd0f7e30c43c2872d0f6a4b6a2bfc063004e4e742a8936d186e014c41c8c290a4615fc305c7bd0f7e30c43d5877c8aff009c25e806307622ee45b5939d0aa24db461b82f10eae30a40a5857f0f0e15b44058a1d1c9e1c6426385170ca2146a2bfc06316d6009c9ce855126da30dc02982b107622ee438784bd05e2059441e8c290296148c43f857507b6304c2d085b3101e28745128e4f11fa1c6c8248203169a0e2456a455180c60ec45dc8027273a014c15885c317ea2dac1f28c051852052c2918c3f0aa23fb43058c37268e0bc43e3841d18da15fc3c385a10fca2f3a305c06307622ee461f939d0aa20fcc5d084111fda009c02985c31852148c0b693532ae515460318c3f07622ee4013939d00a60ac42e18bf502ca076441e8b6b183e0f946028c29029621f443f88a30f0e208420e8c370f4a304c61889cd0a52149c4e4441d8f8e35721d8c027273a014c15880630b862fd40b281d9107a2dac60f83e5180a30a454e814b194a0ff496b8c37169a2b5c7be8d551bf6228c61f87c704f200e475c820b01c6037c63942b18c160592029c06316d6307c9ce83e5180a30a454e802700a620ec1588ca507fa4b5c61b8b4d07621a2c500828f0aa230fc4678ccd203e2bec15385290a4e1efc1b68385234a2e1c5d0820d27d627f45028945141225ec65b8c8b06a609b420f83af01ba10722a8c06318264e740138ca5186e307c1f28c0518522a740a585230f8e19fc4588887149a292c5278e4f128e3b5472d8a49221e19a483d8b87092604f4664935917410ec6031939d004e0ac46528c3707fa014c5b58dfb10fe30fc4d78b871722078c82742b180a6018c5b5939d05620ec42a8887d11c6009c9ce855110fe20ec3f88caf01ae17d42f88643240115460318c3f177220ec9ce83e5180a2a74291802707b60fcc5d08411182619fc6938a4d149625d44a289472cf60ee41db813d0cc62cac618854721c61c2447180831b061fc21d8c063004e4e749b68c3705622ee4029883b16d6307c614814b18263a341d8855118621e243df8313143a286c51289f5141223f465b82650da603545a6837b209218841ed8ee517411b4e0a58063004e17d4255871503e211541a28e1d1699154641d8b6b273a009c8718709010617d455d8389169a15441ed8fed209212f44cb8c93179d154643f904f06890ec615880631772014c41d8b6b1852009c5c3870f041a1efc4d38c3107561c2c3848d568563018c5dc805310762dac9ce8c290296148c01386ad14023fb42a8936d186e3a3417883b1170e4b2c0f887b505621b143de87bf0f0230c21d8c063004e4e749b68c3718261ab47f6868b00a620ec5b583e5180a30a42918355169a071c7368bcf13e21b4c7be870113ca27bc4a388fd0cd2412433d813d076236bc5d046d3a73a009c3568fed10760d54026936d0c861b4a4f8d39d004e1ab47f6883b06aa01349b6861d15ae1b4e36985ed1cae26ce37291388da7009c3568fed140220ec1a292b10da617cc0fe87b50972040c386861511261e022a8c063004e4e746098a01051e1ab47f6868b1772014c41d8b6b07ca30146148a9d0296148c61f93530cfe26cc4e68b4d009a071c1bd8fcb0e0216842a8861d15ae3e7c1f18b8713e230c429487d11dae23dc5268a4b040e393c4a387190cd2131c09e8cc922de29045d049f19076009c87187090106040c92680bb0c2a13840d886ee939b009c1aa9169170e0db41f1c20d07c5014e7588052936727944f1894719fe46d48778ba08fe3018c5dc8c3f07ca30145fa86cb183e4e74614814b004e4bd457c9353018a20844d98207137a21cc3d287f1186214a44e4c7d10ba526f69ce8063187e30a4291802728021c4c0b68ba1082255ca4d9c06307ca3014365939d1852052c29180271c9a23dc5e78c3102da1e94a00405380c62dac9ce83e5180a30a40138b87041a014c50089b3186e4db46528c3f1826269c5dc8f9307c526ce013939d00a628040318c2916d62e1c1068523135e30fc6fd8bb90e1e1ef43df8c310a8e1df4439872d134e035c1d58f948e1f0bc40318b87183e4e74614814b1cb61b145028e4f0e1e25ec50e95e72cf6228c7858ba0935f018c614820d183e1f1c6db8a05192e25ec52789af202a2ee24d7d39d00c6148c0138d550cfe3852029c063170e2dac9ce83e5180a30a40138c13135e26f45dc8ca5186e26cc4fe8a05192e28244bd8a4f00a638d461f4053841a018c0138dfb119e3334369901f20361e1c94d831b0a52149c3df8b4d0ece0db45d0826b19160d4c136819d01ba014a4dec06318524e7460f8b87182608341f28c05004e0dbc1f18c3f26da30dc4d98a0512b625ec94a967b03e223c45d049b380c630a4106814b0a4627224d7c06318524e745b58b87182601c4106814b0a46009c06a8b4d06ea26bc61f936d186e26cc5dc83ab137a28144e4ce5b04de1ef455549bd98522e1c106895b12f62a5cb3d81f123c62e824d9c027273a4db403180d5169a304c1f28c05029637ec4678359199a2bec137832f14062cb449090b917e926be0318c29041a0f94602814b0a46009c35e89af07c6325c5dc8a4f194a30dc3e38ac0935f396c82387bd1556) (ReplayFast.packedGroup 6 0x24246738b2b178209b447381450dee034c85a8912878b42b45e6863d27a10cde00e899c8533553c5f54253a3b22f32128cb071196235c25091e51b2105ce58b8cbe82d707140e08cfc80a70aec4764049a3f23b5a011c06307ca30146148523004e4e740118049186e4db497a8ca5187e304c5dc86bd00a605b47f6845b169a1ff40b58bf480a7018c1f28c05004e4e740248c3726da30fc60986bd194a2ee497a88a30046014c1ed83f310ea21cc5d089bd082243bc95c8a4b14a22d347cf89451d4e071c1dc86630e01014e9ce802700c6012461b92f5114632949b680231852014c06a92b928c255cc18c95b280a7052c03183e5180a009c9ce8049186e4db461f8c130d7a4bd44518c29179e3b9c6528bb900462d347cf805304a22e1c0b9918684a3009c1c3969d0682280406b81f7995e21fa0b9ce4f12ea018c5dc81c7187e1af454e814b170e56cc04e837102e6294452991bb1d4e23f459790d5038611a423682991215014e5dc81c7180a1af454e831b06322e847dd8b87149a29441b889751d4e46ec86a873c8093008c9ce806307ca301429180270ff2014c0fb8c1300923ffc6668bb9078a2d340e383370d16280443a81ff2d3a2e1c1b882c917ea09445e78755009e3e7c8a289e713de24c44ba88fd04a60c6c5d0840b21ca13c2129c02705620d1459680bd0bd204746ec80db1c6e1b9430a4251804e28040ff8fff10ea0ac43568643136614bc2de85ed09b253ac5968551010607b415a825304a214822a8c643094621a412b8ae289b32bdc26f80f6866f018c9ce81f7009233345dc8c13078a2d340e380530ff2008c1f28c050a46009c43f94010e260f6c19b8bcf097a44dc2ba8bf51efa2b5c97c85a10b660c641c381710e0a0d944f380db18ae299a19bc049273a21fc03183c5169a07dc6668bb91826014c3fc802307ca3014614814b09da18f43aa804f096a279c4f48e4f1daa136438d91cb04060b8412e833704c1136603181f707ca30146098c2900a64e740248ccd17720f145a6863d096a27944a28713174221fc20183db0046148c3de87bf18624c6c3c09273266a09949738b86878b009c9ce80491ffe018c60980530046307c1f28c051852052c29192b917ea3df41d88137179e31342d684d3210a3aec6ea89cb0f7a30c46a0877d1d9e20e488443b181aa280443a895e809307dc011939d004e01241cb817b9bf6233c1d840498f0e018c60980530046307c9ce83e5180a30a40a580271772012406a839d25724a6c5fa8f7d140204dc5e78c4d0b5a134c84289cb18ae484476a89e70a0216a46fe8d4f0e0901260318bb91826014c0118c1f273a0f946028c29153a052c0138b4d038e0f1427680490d161abc5008ce90e5a0a3c0ff969d054e30c45c3893f0a52149c29287bf06e20b245d0840b02f2001c79d826d2ca227f20bcc3df02824344234404980c62ee41e284ed18262d340e380530046307c9ce83e5180a30a454e814b004e154425c84bd15ee3fb402485f90b86190c59685f1017a035c041872d00e607640f181ed1f2e30c4147969d127e0db429485270a4a2e1c5d0840b1992001c34983df02f226141dc4007921624344d1800709b20374951404980c62d345dc8c130ff208ac5fa8f7d15ae05ec5c3838700920d022a8c4ed00c62d345dc8c130ff208ac013910117ea3df456b817b170e01244b684c382ca17d2024c0631852052c06287870456009c05e80d70e5a154402489010afe070c4f389e918ae130c00e89148aff01244808063185230c43df85250ff2052c00f857f1f0e272c50e8a1b003a393c504891504de0b0465b455180c630a461887bf0a4a14a45c3814b018a071c3fc822b153a15440e1857f1266272c08d801d01b6339c687880b04062874727826e8aff018c6148c310f7e1fe454e814b1daa325c50684c31f0e09bc65b890903b6253410b455180c630a461887bf0ff22a740a589e713ca27a44988e4f1412130c08d826f196e076c01943c580c62d343c38c1300a61fe40118c1f273a0f946028c290296009c5e78755009e3e7c2d684b513ce27a44fa8c571daa42144048dfd17ea1ef43df82e10b8630c42a3872d0f5a035c62d87870956480441b87151d460f1459044b58b5a34b20fbc063185230fc3e380530ff2008c1158c1f273a0f946028a9d0296009c2eb8c130d7a221c5268a4b149e27d4727894714123b546db8a4920f616042a88bb911c6151c7ff8c310f0e3d2c65b8f871bfe130c13281db12ba12d438a81f103ee24fc86e8ba08aa3018c6098c3f0046307c9ce8c29004e0ff42a8845b25722f3ca878bf48aa34e741fe8063185230fc60f87c700a60f946028c130d7a221c5268e4f1492124c2c084c71b6e293c76a8a4b1412008c0a58523004e2d342bf887f0f0e37fc2618bcf0aa21eac89b8c3115b6174a2a8c4850aa2021a2bfc0630a46009c34586ad1b4e12140438bcf0aa312e407b405380c6014ca608c3e80a7009c9ce88a31ffe008c031805317720e5c6aa83b1a0362bea029c7f908ae3a32011d39d004e0ec42a8936d1d1a018c013939d0aa24db461b80530b862fd441c8c1f07ca30146148523004615fc5e7860b280a280c49090851825008e03183b117722dac013939d0aa24db461b82f100a60ac42e18bf502ca076441e8c1f07ca30146148a9d0296))) (q (q (ReplayFast.packedGroup 6 0x3e3a02cc3a1267a12f428a903c8007008c0018029804e194c52f84d901aa29ac39083b102ca47da001c023004e000c4f088d70296148c02c8c11176e309c05485470a3a228c46580d9082200a43de805d05822da4031897712ea325c526871d267608342e193e71709018e9fe8063260e4f9a160c8d7004e0a349118bf3198a2f32031c02727fa4f9c9198ccf02ca170c81f405d8046009c00188d700b2151c46580d9184e00a43ee858513c22edc054851d0822228c60890ad038e2a643ae8063098e124c38b824316d20dec12990ef149a292c5288a5312ea251c753965b00ba1dc49f3807921a61772129c6b726064f72014c023004e000c46b80590a8e232c06c88a30152147461389e1176e42b454c8c110eba052c0318ec5149a292c5288a531c9e251c753871b0e32080c2c0849304862da4061820b0ee2333c03c80db0a12071c014805c8487235c14692232b25017659789650a6214b486e805d0aaa187a02cc02300060164204802713c202a42a3851d1146232c06c8e9f2ac653fc20887c72466080c6db8c97149e221c87c82ab051a4f9a02cc0270046000c4f0814b0a4602a42a388a31196036412187c7111229344ba8e4f0e36080c02c8253051a170c9f3943e84a7009c5f582992896488c1c5807588e6333a02cc023004e000c2a388cb01b2148c4f088a304861f1c0a58889149a393c38c84c70e36080c52988fd14a23a9c62b897504a601d402c8bad17562ce431590b9007249045b940758152009c2e286a5116a201c340861d0c9e494c35b88032466422a02cc0230006009c2a388cb01b2228c29189e104861f1c4448a4d12ea294c47e814b1c9e1c642638253092616045278ed51496251c054851d0eba3fec1608b41168a299402c90dd20f60f7403a42c1804e008c001854711960364451852313c2090c3e38889149a25d452988fd0296393c38c84c704a63fec38d820314a23a9c62b80a90a3a1d7416092230b523314315852f1786346c01c45a9978215fe31e88028a5f18ac84542c18f8e222452988fd0cf6071c0a58a4d1c9e1c64249858114a23a9c5278ed516c629a45af8b5d20f6016431590d307ba267401c4253804e151c46580d9114602a428e89e111ae0a342e186450c2e4f9c06d8f93007e48e4a049556848702a428e802711ae2ecc60682432676349c32288b517fd090e5a38c0d11ae29445298ea711fa19ec5b2828d24462fbc9ef862b1c0901660a58a4d1496393c4a2871b0e320edc1dc858109260b040ed8147028a2cbc4b288eb00b214b2116d0cd24e5034e96784508007008c01380d3119605e400187871ffd05e68098026803b2ddc9f5400382f2008c069800304a215dc58384091196097c46b81970296009c054851d08ee3524b35861d0c9e1d64116801d182242b45f981a304a6309a00ec0270046193c30e81970296154400e82ab0a5e090c8008bfe8a5f2f0c35c8bc484870c64269940513fa280c4a289210bfe036c687824327d20f6c1dc866517f623246eb401d8296007429745518c9e18745f58be9215e2eac5e088c91bfe287c25a452f97662f24606850b08b73814060ca1f1bfd00760a58ebb1d722b945e18a79178a2e9c5e58b3b092614940e3845b1f0e20244058f89018227bc4e781c3003a30ea060c94121a60304673445b943a286c5118c571c9e282475385fd003a29f44ce422d98322fb48068ebb178d05e601180d30233009c1e28ccc800f1e245d8400381a6009c01188cb02e61b9c15b828d11ae41843ac84ed0d6e34dc1b686450bf2097c0cb814b01520c547ff8e711a9214743c391a117ca21f43458a01051e001c06188c90005030e6138b8516d24a9cb5c4007804e2eb453a8b7320d22ecc5ab8e5b13fa251c5048b2b0ecd000e0a5822d000630645488c2512c6322450c40038006306c5b396691705000e0a580270bae14a4293852508b629a45998b531912071c205892d02f2007c4868ddb000e249c07080030186046222dce270c4228645328c88845b2ffc6008b5f0c422d02069c023004e034c146822d045f1364535422d8046235c01380d30c8a0c54a6280a90a3a170c14680d904be065c0a5806321f608b460890ad185e2edc03c95df0a122da40e3860f06f623dc762838b063255f41178a4d1c3202f44988b08845b531428e80d9032e08b464b8a4f110e222431288df0d7a2eba116c0d9298a43ec28e80270c8a170c0cb87190e36131c1018ec70c2e1adc0da80db2ae21bbc526925312ea48ccb5b90991f26507427e8ac52aad034e01180d904be235c0cb814b00c6009c7fd80d308b65314acf8a4d13ea25d472780a92446147426c90fb0e321c6c2c084930a5e30448568bf3176e01e49fe8b69038e183c315838b06320dec116822f19f114be28e80d90a5e30045da8b4916ce0bc43078c0e8a5f080c28e80d90a5e507484c8f9309fa1e2456280252aae55145938b528a5f0e2cb688473a466440c0d9847289b3488c32788d712ae12864258d4a88b7009c1f2c64f0629034e011802701a6236466583c591b240244c640d38046097c7fd80d911ae065c0a594c52b3e29347278e0b217e0a641e280a90a3a034c3c48f3281a7052c7fd959f149a393c7058299149e3b5483d8a4b1412251c4a28c5713ea294472f95e5004a202c6ff88090a52149c86e8f870ece) (ReplayFast.packedGroup 6 0x44ca034c02303de000c062944900d20d240ef80272b4a596401b839f244604544238bb1168a2f1c1b882490b86191469a9433181600f40e3863d17fa12d44f389e913de24c476a88fd061e205c9228473183614742f98fab063631da08ac023004e000c034803724460e7c06280031776077c5a7837117a201a401b965903de569401194490692052c2918027182a45d431e8115007a301c427820f096a218442f8bf713ce1e844988e4f061e1d8c47c84730be602f408e80db0c2e32fc26385991c6e1b9ca9d90b688e715bc8959054861f38b48eb80bd2c0e44ca08ac0272866191485040c583de01a41a481df0006008c0a5802708ae0e6cad29659006e488c1878b4f182a2f4406280d927864284322811508c21b7c35b8da70d1638b48eb928b226504560f780031c1e4f0c01180d92b4a30542d68c2103be2d3c550965900d2052c6038655227e369c5268a4f0aaa1a4c7278ed51f92472c14d88ec818b000c60a81df169e2f4431e81ef2b4a16b4b2c80230296009c01e88d3180e34dc97594bb239a039485c9165251243040628eb918ae085424885530a5a1ef44dc807f113a045428e8409037e051448d430facb2569442395bf168a302c5e3863d061e4bac26994b10c6e036462b803d13ce4034681906c861f211c5e3802718162d14adf8645299e036466082ed08c21adc4438da7149e21ac89042ed908e302c7ef8d031b4d0b9e5e38c1b00562a8c5fe41ef80d2000c01181ef1e5200da0f7c06903be000c01181ef06924bac01b8a2f01b2507c423880c83df01a40018023004e1914994803680d3077c001802300d207bc17388471762009c75782ed2cb22d1471292ea85db371401342e7804e2d3c5dd8c2b1d5e2f448d68dc517ed07be03481df0456000c011814b004e07bc17382ed169e2eec6158375041a0c3c5fb80e5235a0d4c5e889770c9e325c72d94cf1c1d0c3e1a489b701b2383c6c58f912a090bb603488471762211c17381ef0456077c001802305da26dc06c9659041a2d1466083751b1610847c8851c85db000cb2c822b0006008c0a582ed11a6211cae192eb1982578452b42ed9a62009a173c00305ce211cad288bd18150b9e01180032892228c0ef814b004e2d3c615820d1b361874322864f297649445fb41ef83be000c011814b004e065c0f788a328920b9c5a78c2b06ea083472d8a0512f60d4c0728bf70c8a366a173d4491146009cad288bd114a3b7406c8c0d16860dd46cd801d0c8a102458141ef800656940a58023032e07bc72d8e4f143a325c5278a0512f627f451e89f3041a01a40ef8003004e5084012880910160b84176830f108e2d145d883750736322c1a98c0b0812036c0ce80e505ce1a7c975816910de32fc69a8fe307b6574a187c027169e2eec1ba835324d6036c0728bd117ee193c65f94cf0d6e20d20f7c0032cb101a600180230296115c03481ef2892065c160d5a52cb25084b908e5a83df01a40ef83491f16000c011814b004e07bc9788107acb208341a48f8b08ae08ac0838a0512f61bfc1a9851d1a164bac26080e51901041e4689659041a0d2411580271cb61c743de84c7196222740db81072a9a1302083c5c30c8a4154685861700e2504c083928b1b563eb20f7d659041a036447492a71ac5030e4688cb1061e163c416406980d2077c1a48f8b08ae08ac00180230296148c0139659041a030c4b98977128a325c72d871d0f7a131c0f787a90f4e344406b82c108e6234468392f1113a052482a884488e70b0428e84570692009c06c841708e620ec57b878501ee099425c83b720aa0f84260447385821474013847307b633a48d083b704ca1e1441c85f10c9e22b2239cfad068a078c3da878485830c6c65c91e11f5907be22b8349004e1df43c0883b0e121c2c13287b501060d1455d83db0582036420b83b70a3a0a0c0f782470782558442b88591ec90b061ed878111a223fc44e83c10a39030e1068c8b1ac61024ad080d880d3077c1a48f8b08ae000c011814b0a46009ca2495a505e2030cb2c820d0d6a036401e884f00d21e0c48f8781107220ec38480830f7a17c42f986c50ade07c431a40698692115c7c5820d0d6a036401e884f0456009c3c38069184259a43de8785107220ec384870b0106413c1a28ce90be101a63c384570456009c4238d03168a01a43a5851d25d646843e640c380065694178802308ae5124115834903be009c132847307ba030c28e82a70f760b0447c857123ae32ca239c22b0f6a0994ad282f108ae5124013883b0e121c2c041834515760f6c559851d25ca216442040c38006008c22b944904560d240a58523004e1df41ee87bd0a3a3f14132845704560d2401383dd0a3a030c17882c087bb0c6c142926e85830f8455941df8006008c0a5805880c70834726405d82e2225444b859e80b3009c32983a101aa4cf402c872102ca17c42f9856f00c64c3c02e925680c7009c06a80590e42194ca6581650be217cc2b78ef124de0c6c1d0933d18a61d8c359929d00bb061cb2f40598742009c32980592b4a3b847a080510c0d016601383a1267a194c52f88a301aa314c3fc8759109645a41a18abb03e20abc0f181dd107e170c02c85f711f2077c02e819711a64a745878877108e30645d88b7f1e3e1b145b1405d8ff2228c06c87e311c211f41f39407108e)) (q (ReplayFast.packedGroup 6 0x2f5c06c863716be2ff4426833111b2278460087891b36191477f851117d10cc651b8bd7175a0cc45bd84a101521882250c63716be0dec5a08653203a1284535462181b2237c28e863716be2eb417888b11c522ff45428bff0f8e20847628a4f14a63b5447e95e7101e1e6c6b84331975a0364458863716be0d241b78620830f24546c38eea81cf235c46c839b07fa039c8e7818706611a1674e94ac8cef475c71691331fde2b2c40c40458b5a189c2698705242214040e080450ceb241448c411f823e475a331c66317f90ea61d4933c8ccb170c32291d715d61aca31bca3717ae2ff431b828d0fa918de5fe86370cc7235c3ea463797d2300c5ff8a3717ae488c5e18bfb0c6e2ff4a8780d911961f5231bca3717ae488c5e1839f17fa34dc7938be917fe300c5fd950f01b2049460385471802065c82187891e92375a31ad0291d264472310cb7b273635b2307ce4f1da500b61b8867b005a263a305c441113a1674a989317036a06c491a45e5936e486421b8d1c8ba7235c21b8ea9216249d458186e70c120b6c6bd45a98b5a166644c8b0a8b0b0c6c8cc40f9811a022407c4581919e21ec049803d0b023af480d83308b03233c43e887b0126160421b8b87081230c4614803d186e3af41988afb06da00741cb8b6a8b03233c83f8c31186e30a43df803d180a304c1cc8385072e2d345c38b6b0e62396c501892121722fd444e889f27021b9c168952a8127233c049456b9d6a3eaa2aad4570cee530a2a9c18b080a0d0210bc919129e085a29ec375191514c61ba8da31ca641e2297d0dd1286070a28cd41b1a11028e0e3837b1a5e028c091447382820514134c26b04d2376a191d4210646569203ac20300e90c8e8468877108e22fa173c8471a062ec45fe88c1038e398a126cb7516762f045e28a39174d07be6158c0d168e2d949b58bb283bf47ec919417591ae0e2c5c888d903520934353414b91b2402208fce2d250a44ca059ccdb123101a631e90831352350467f89e9165244fa011c6451a91000e0a580270046000c0ef806901665964846838b06320b9c5a78bd1182a18f423981750b8634dc6e2869b107e228c4688bbb006e4f9cabe905301b2010c1bd8c33017a036c191811e82eb2f445a78c150c7a0e2cb2c92eb02ea03649f18e4d040648cc6679103049210243bb8cc511463c9a0bacbd1169e305431e8027007a32340ba81ef04062b840b24473800602cc1738bd103be2d3c60a863d00d2423418c8023071659640a595a508e600f4603851925d605d4842820318ae29ec4f3944919e9146600182e70296008c0598069211a0e2c18c81df169e11cc01e8c072b4a2f4460a863d004e170c3228d37165a533c4518357177612d44f389e91c9e3b542978519032d14be01385c32b4a0c6433a8dff098e50847d2924c88e72f4493595a5182a30845509659004e036470793c32142170c3228d351a6e20fc3ac88e10456115c043854f08e61954603913f1b4e2934527869300a7393c76a8db70536014c8e54473804e372435185ee85cf000c034908d0632008c1c580b303be052c4238b45178e11cc60595a5108e2f1cb2c88bd05ce00f45fe8d0305da4bac296c53d23290bb6423803d1a062f1c01385c30c8a2cb4a678357176245144f48ed5102e146460d42e7ab4a22f44238bc72cb2009c06c82ed29621714975883f1a6a0d5c17385199f5631da239c847168a0c641c59659004e11cc06c8c0b0c7a229c24892eb0b86371434d93e7107e55f45d880371836414c05e81c70086036c08d8323926624b464b83228923229c3618cc518863932239cb4506320e2cb2c8027007a32344688c0b1a6e18f4975900d03de39340b2820315b911c650e8a191c9e0c8e67f868481a7034c3f5817084930c8c576417598562f445fb91cd1c9904560678103153502ce011802700d2000c0598b892602077c1c5831902ea05949378a9b15761ddc9f381ef093a04520bac02300d2000c0598b89004e193c6b4874d1a920c641c5930103be05d49198ccf081206cc08485c327ce3e5c23e95e313662b520bac003004601a40598b89004e193c6b4874d2b4a35244518319071630849808b6d1856077c5a7814b0a46080c0ee81e903ca380ca41883f13060f6c0c485c50b86301c975827901b2234c8ba8bbb06f60bc4b8287bd032e32e4b4640b3804e008c327806903be000c291884716fe2d149118d491ad200dc451874d2b4a05d40f781650b8a02cc6678d3f03ba07942048e0313060f6c23a8bb11e3e0dec2338991147a340c43740b3804e008c0ef8523000601a44238b7f244605d40f785c702ca193c6b4874d2b4a3524451804d06320e2cb2c814b0212022c0d984eb06c6080c0ee81e506ba260c2f285190b4202cc48f856d23bd02ce0598e910e3507be18c838b004e20fcabe905303de083e04190eb24c507be08481e9287105d6013864f1ad21d346a483190716488c42385c327ce20fcabe8c1b01661ecca10905301ae05d425c84bd22760024386807317fa3e5ca0881e907de48cc5ef889701b105d601392230b8655f408ac02723ae041406b83190b8620fc911804d0c9e35241c590b3022a1acc3b1856b08e214647cb81e92a2e138494e817526850456013864f1ad21d346a4803d1f461a8c47083f928224c947ea904d0552505cae940c5a452) (q (ReplayFast.packedGroup 6 0x34f44bd800d1bc5051e033875316da30ac0618b89041a305401e80e711a626dc5fb81471dc61be41d38bd5169d051e6cf80668187019c3a687530186234c1c78acd028e17948bb4147886e234c58140c380ce30ac3a68c390ea62db45dd94490982019c0a380c310aa1d4c3a691a70cef00f418c93e70cee380c1a185b9031211045878d3f044606b479f4677a7ce20e43da85cd246622543c2877f0ace40da2e6c1dd044516e641c8319007a380c1a1818928265a3420391df0fd60a9458f8782828f051c033874d28922eec6158c390ea62db4260cc3328420c4c50d84859412000c7e0414781862154033875327ce173c2e685c3028e1fb444988950fd626c480241478ea64f9c41c874d020e25443da81fd0f0a4b343bf410788823c62061c0670e9a1d4c353802680cf051c51780670186041c0a388d118562174b1a83a7225d030e5b68067182a2f440838bf70c4e00f48e68147185653d439b89cb192e121426095312d76030a242c14711a23482033cc1517a2041c5fb8627007a47340a388d10e461d3c5b68c21185653d4a5d8e4d139e3ae4101820d126e1ef45c4806717760e2c66780db08c62d3c4d0928688c7010c6974107828e234424281070f7a1f9c3f481390dce227cb3984450a3a118c391874f1f89118e0a388d11b09041e0a38485177623446588f2d113a1b9c0b882cf1712118c391874f16da39c40834485828e37149d84147984216e44698147250e34dc83083a50eb1051e2dc88d3090a30846158c3917a21cec60a8b4f0c7a00f40738aa1239a2fdc8ec90851c9a1ef43e48e7f138e272c03f8437128e350428e8b891d9e12b4001866f028a051c59145b9985630545e88485169e18f4935803d289245d42dc803d090a009c8ba9449177630e45e88c210e7630545a7863d24d6039c2e186650b8e202450d8a2314123a9c8a28705096a1a2c35b900f023e475c98190e3092e2e6a2e3c5c3007a1e1ca1085c70fd61fb409c86e7018a4c0c8eb90cb1c6e1d8c7d58ea324ed171ea108787007a19dc2e385c30c8a1c3a332c1970f7a00f432285c30cee1d8c47c86650e1f15bc2b285f30efa3eac38480828ccb065c3de803d0b8f19947788fee8b7330548e6859917ed12162429341177512160138c2b090a2f4461c872f24d6065c60a8c39119250844048a1b1412000c8074485890a03262dc83570e121c2c06445b98b723fbc0628f1c8b7300f433291d700e2159447c877d2a761fac373813901f632fa242cbd1187230ac3978c1508ae49ac01e80e717ee52ec31390851396350428080410c0d120607c88a088ff39a45e043fb8a2a17da0d1c1a318210e660bf81ac865b0f6c1f0876f0a3a11046d790411a7d0bf609785c527cd0b8e204889e84cf30340e68bee84c32d840e68b5c8497000caed41cd8d861ae406c803d01cd04960e693e101b1028e02182e5024a028a0e6c1cd2771073e9499356839b00f407386b925d106ee8aa8dff16b1029e5db83731709017e65289e11fae0d641fe871700be21c439687ab0f5a035c6de81bb155a4b5c13383992572073c0538485107a4e342fa81310932092c1fd9477035e201c0b341bb81ae1d5402781bb1cea480425f8497093200642e3904f0be20e5c043865905c6120413081cd04510b8e0c792651c8e3f74a6a861a83773e7c06b88a325b652241a385f50be22bdc1b6839708fe125c32c818f1562391c7ad405f8e2e0ff47eb88a30e1e0d644f08ca50eba21b443f8629140206ec1518277172208a41688f9f009e16e49fa805f2aba29346be86f71fce214202fcffb0a12017a168c39922e506ee1fe887f05622804345886d1fae228c1ac89e1194a0b8c41d8af70efe1e0c3de92cf0932165c09c941505fa0b4419a832d0be6120c30e81bb2336191c7fd8727110e4fd2393ca4d14a2393c753870108f32f145578c0c85c70ff443f82b10d5a280435783590e2e21b43148fd711461c3c4f08ca50eba4b5c0438f9f08f21c9ca448dbd1ab607c41b68fa5097e17cc32c82e30e7a1424aae8a4d1afa214437bc9bf1741142683986f70a111cf661f8bd3185a2d445b78b8b041a2952171d3f500bf017c12a8c1280bf3e7c345805f186e2f3c6148b4d180a1af46d3405f90ce210c60e82e317fa2a345e3805f2db11c9e04187090efe1e0c967859703a204e417e82d10676120a23cc3fd10fe18a41ac8fd7194a11e46ad80830e121dfc3c194152c951c5e1fe83591fae2784652831b0e2e1c9c9dd8a0104fa3dc449f84790a1e356a393c31b1fae1cb43d58feb01ae021c23c88f10f6a47b238bc5c50d4a00440aa91571c1a27fa387c9e1194a1ce237bc7c721e1138e2718f228da702f46fb46638d5e32ba31bc6ad14021a9496a92c51b7118a63568a010d4a09ec48344f9907217c21c8c3912ba20d9a198d2e10c5209564218c0a8097012c1ce8cb512450496495891881cf4e8c0928c0709f230043318c0317fa18dc5af80e7175a12845fd88c9032e0cc43c482f11016287472788cb04aa1a9e6a48acf2cd513e62508125180e0f164658a6281cf18dc2508663024a039c603425596f64fac5ff40e789f20f1407382548d3f1c2c39342cb8736234c695953505962b2403f4621ad9a4912250c07917f50cc631b8b5f17fa1cac5ff407997fa213419880790fa90cc65fe87d5146e) (ReplayFast.packedGroup 6 0x365e880c5005a371403a806917a20314322800d122d031603a8b89185601a45a78bf7018a46b45b640c580ea00b4034800d1e52507a03acc15005a01a45a780750c3a18f4a138bd080eb30ac006802d00d2031445195bb23e251e4b1a8eaf071e191439194bb27c604d44e58c9700ea1c720a3d1030eed04d62fd8bf6818b30ac0168069169e3084006813517ee1914a3c8bbb22ea22cc5b6872b06f603145e881470086080c0ad8a03140a24d44ad8123047602f41c581f12905056e322800d005a51e44598b6d1856308439585c318821c6c9f39080818b19140624147826a2fdc322800d005a51e44598b6d177601a45a78bd10086051c35b9469260632fc06d8d2f1266325c2638c2b18422db4395800d05fa23ca0a3c069169e00b409a8bf70c8a51e45dd800d11662db41bd91751882077c5268a5112623a9c7a3830e8287036c30089cb192e07d209acc2b026a193c0068c410bf252ec0a382030285051e6679233081212c20a1cc2b184204d43278bd10e52003462086c31c9904d60068c410d8617e4615802d026a278c68a9427297504d60348b4f005a51e45dd800d11662db41bd8c2b18421cac8ba8c410d8617e4380868b018a2f44a5d80431a2a24b44d481230da6435a062d4270059019e48a9608805b00349e1802c80a74c14818402d987201a45a78c21001a31045508c2b1c1e1c9403384a100a62db40168bf723b609e4526820b040e393cb0b9713006630543158038805b0034620802d246e193c062806900a601345b68067184230e461587251c1e305489f8a4d1c9e3da472d8db7098e2e241018cd31d8e42c408286ef0632163c23e8ae31f3a1dbca088102805b014c5b6800d00ce30ac61c8069169e31042769191182a49ac32a802c818b014c0338069001a031427691910eb21914470885a818b014c5b6800d1842310461580671776208461c82f109421c947078069169e2a8409a8f69221e03145fb87e323b631b420e96172e26294c2ad8033007218ac2d789bb122a239c0a181bd241504d66208c2b104230e417887251c1e325c7278a4f143a44fc36786d11e26203c48a8799224503162e1800d188248dc327806900a62db45dd8c3905e256640268c2118561c9470784c71d8e1adc4438a4f1daa3c4c40794210b424582029d22300a6019c034800d23221914459891680a708ac00680670942308461c8c2b0e4a383c0348b4f18822a8422b83a500f22f4460a926b0caa44fc6d38a4d149e1a4c347805280f3193c7924067801a019c91b864f00f226d43a98f54818707a40af822280f32db40068c4100ce48dc32785c5184230e461587251c1e01a45a7807905fa3eac5c4891706ea083472d8a0512f6374c5d1831b1f4a020c11c4079801a310403392370c9e308461c8c2b0e4a01a46198079280e1adc29993e280f31ecc32785c51a920e2c6b496d111c200248f9815b0bde17cc080924725761a8ca088fe307f24c9410783ff0552505c2414067ab8613b46158069001a019c3228079013e1d64745409f8c8a1714042899f1166438c04f8b9b0012031425d912b234254340e886312851027e8eb86a30632021a03cc00d09da30ac033864500d22d3c31e8c390b5a3084620811f0d161a8c82a84c71492280c75386fd0d6e1182034c069074e0ea203bd201107d01a6615800d00f201a480e88a3072a3104629831901aa115455d81dd15fe333c9198bf700ee036c20492bf149a315c3018f77297501e60348c150ca651e463e8723203a0e540068c411856383c629831901aa45a4a348abb08fa0d7470c406996da30840068c41171230ac10680692012305445188dd187236dc64b8a4f18a644fa034c069001a3104035874d2b3101a61d0933c80cf428461c402d80f21d2403481351b4d00360068067007a051c01688d1295e4bc46c98d070fc222745a7869517ee03e40db80c31ace2e242db8e49191a20b202bc5450f0100b6033800d005a3e84013402d80ce00f45c48485169e00b4324864f03e62fda016c00d1a0a003442d88d3177612145a78c2b1712308461c8725028e00b40338c15007a039c5b6804d00ae083464c82e3098e1f3438e83db013e2812242cc21185630e4392805883e71a54061414780ce367c0068861073e003442d88d31dda508461c8c21185600b46b487f4818700b40068c15007a039c0f996d3177500b6451800d00ce367c42d400d80ce1d34006942118561d4c5b68c3901862e2461993eb090a27f2006c0670ea62db461580c3171208343a68c3918421c8c60a803d01ce2a840a38bbb28920dbc01691cd17ee00341d3c72300b100b6391805900590b8e5c48bbb06de083428e958722b100b60338649005a1d4c5b680c31712051c5dd836f0e9a30e41789449185608343918c1522ea0b8c3de83a717762e2428e9159081646721d3c7cd063632541ed83f108de1a7c4c985cf1576393c9458b1a85c72d3c5b68bbb171230ac72d8fc5140a2e8c47e8e1d0f9900b6033875316da030c5c4814717760dbc3a68c3905e25124615820d182a21541d38957169e45d426087ed005a1b9c17144c19776227483a8409233a45621d3c0670ea6030c0a3874d289230ac6108c390e4600f4073805900af2fdc8e68b6d17122eec1b7820d182a2a84006cb4f22ea015c85c83f70d2615644e589cf0b4a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9c01185c500563e9455f90e318cd00ae1c5807d0046097c19080270b8a20fc01e802b0c9e3e8c0388f77085637741f580c2805701f41908023004e171441f807f1a6a34dc6e491d7257604a42518115262200aa094c0270046053ca149303087a141a03fc02304be003401e807d02b2573a03ec07d004e4c041c9802300fe34d442e88a310c200f463e842b04be2384058c61d001a57e4975865f246d01fe3a7802a80fb48b41c9802304be003419080270b8a20fc0a7834900ca0d94b0f815d09460214a148129151d008e1908023088201f41c9922d09de0d9403f961f035a01b40bf850480ff02c4006802300fe1104190807d07260d9401384ef02ca4c047d283572aca57445698daf05ce04d42f842e7831a1acc2b785f3026b1874083d5c32bf24bacb2c82e7246d02c6011802711960fd4058407d820e01f40118441064204d40c692331a7e06b422c413588820c847728daf030206b447d836a820f008c220832124660e6469f407d80461104190807d026a041c1428f1d271e34fa09ac02700fa05949f3407d80461104013832100fa49bc09a8481020612748eb448182ca1204ab28a8f093a4d92240c3d922a6587c5238480826b008c2208d3e80fb008c09a8441064216d41b5807d03ce48d40bf8c4b247916d60118441064248cc1ccc1e50732079a221c1650ca644f2011c023058702a400641d1801a235c21382c31c85008e2218022834f069c0e843578b860c847d290e10205008e43380e701b2009ca5a83570caa3e9cae188e10d22407464081c700464bac315870113ce278c62b8cff14ee483c99d4023804e219c1ab88e100450d5e06c80e706ae4ee435e80e701b2219ca5a84e71496219444344e7928e128634883a887bb189c31e8b3e86af219c013838b1eee0d5c1ee87a708e347849064357804e0c847d288390e163a6c9f3835719a21ba427391e108e200ec689834d0a6a16d42cf4471864234fc1e180ba87bb009c190926f107e0f747fc944f094234fa20ec0d901ce363420e86bd0d22219c470901d296a567c5288ea708e2113c617447190ce238480e868510ce0364a5a80e71b1a107435e959f149a393c7048a4f1daa318c37490bf1b7e1bea20ec867296a30445d78c0f181a2d843c58dbf083a11c45f544638c7a118a103c20714e51c965d48b5b17c22f645df922716791c3e384877302a20f5a058c8d7119602c237dc4c727964c0c5f946f3a98a105c4fd92a88da714745d046d181b230fa292c5290a4a3942367c0e916ad033650080cc8d3f1f14b62467992161ee2320cce7101518fe045969888bf104463f845f12160a441db4637881628ac5148a35128a31c447e8def076e0ee423484670522029449c4631841a1f7a305c747047d180e06d8dee8c030354a3045e585e2231c31f81c713be41241ed869910221c1c3c3868b10fd0cb63f088cd065a2272179c29b05e516be1f3831b068a0d041cb820089b71c2c384877b0b2a164c6f89308816702cc26d45a986320e144ed8d230906041485945a7870a0c641b1455b8d5e18da2accf371e7e06c40bf923c8a2319046b940cd82ca38f406644c182ca38f44ac43a38dea132c2698c6f0c021f241d144b187123534b2388f089430c8421f839987320f62242c0031add06de16e81b70b3a04e206ed03123760374591442d885a3d12221c42b0885039e0738ebf1809110e6918fc7035a31a2209c1651a2e2562025c0f50ca2012c09b43ff94de327c0b843e5985a00f45ff4395864e47a2066c1650bde17c425e80cd00e50d763e28b2e82f32bdc561417396fe550403ad08d06ba2e2c5be8b8100ea2d4c5bf872b004e05e459a8a6d11ae232c5c283950c9e217c1b683ff02e61adc1f28b7315b20bc40e380a90a8e3ffc5b8819729e24684789970510fa288c512868b1d4e23f47e586990cf50f9601383e507290ffe1ae8b8b004e0e543278315119602a42a38149829209421cac8d7170a0d745c588cb16fa00f45bd8027170201d45a98179166a2dd43ac8e8920c22de21aec02729d22e2446b8b85072a1914327835c872b53a45c488d7170a2df444183ff256a22c420980a90729104ea74831517110ffea748b89004e1a9412f83ff0c9e3c6c25e8b1887ff53a45c488d7170a009c0bc811f06b90fe64a383a98006199a1cacb73171601d45a98179166a2dc484c93d71df10d763fc8b7d16f201d45a9817916ea1e8c46c8fd7170653c4288407596fa42340bc8b350cf20a345bc862b1ea6235c5c28b8100ea2dcc56c81c7244616a45ba40758cf20a345bc88d7170a05e41d288d91fae01e403a4179804e05e403584d9211905e60138b7f01aa05e4329872102ca47dc1d88fb4865b111422181390fce1e9464f85950f020f0443d430f91464bd2171d5f122cd0aa610a8413069d09e62d386f30e6611a211cce7d1831086610c894f121908ce0018764844b1ae44e1420b80f625ba094c129025d081e66f8f6a83eb46b460c41f3844a089c7a682db1e31077e2918fa881ff23440a480ff1acd060e37d8bec82bf00f419695b8826b234409a415baaba036203fc07f11a60e3c8c68ddd1b66167491841358c164632062c18303ad01d65c18b3516ea43045c04069976a2edc5b98bb3003a2d5a006c00d004d00b68678dcc801b003403a802d00d2193c757874d0465) (ReplayFast.packedGroup 6 0x96c27e822701cd06b605482c30426002c16e81ad010a039a16ec02707360b744308023036e0034092800b05861c8c672819701b2567c5268e4f1c0e522c16e8a4f1daa315c03a9581009a1d6403081ad0f6657e440480e7001218ac7958fe885bb003442482c3036e002c7b395c325d6193c2df42c3836e002c46982c2842706dc00588a3042602a49e182c388622c0a0f9c45703e6084c0f984572056008c0db807511ae003442488c1285655445f592f1145e01ac8a38bc4844f139c4fe41f383e602a411342859dd216ea0f9cc19004e21340f986d1007a039c0db828511ae4bc4006812517da302c5e382c189ce271c842428588ae21340f986d1007a039c01380a9001a06dc092800b032e008c03a8c1b17da01846058d03183a139c6eb874b13fa2f1c5a293eb0c9e532c5b141f3858607cc00580608507178c5f741f3804601d420b88830016306cafd824a83bf12a45ae41b78016008c0db81df11ae342c00680d9050a07cc14186c1283907ce0f98026850b077c46b800d10920a141418bda850b077c46b800d1a16036445481f317620a0e0ef827591ae089e423800c83e737140efc1df03e6084e054944883e70b0c0ef800b032e06dc011807510ce211c5d88c1d16c6306439882c083bf3a74054800d10923d9c16593c3059606b407395810016008c18d81df0a663e8c36d933107d209d421683d083bf0c6c011811f08c2328436d842c836f002c0138645051a063404280e7036e0e9477193c3035906de013828d001a4ee4013828d036e0e9c85541b7804e0a340c6800b010a039c00693af035a1914afc95a52cb20c6c6b582ec835b002c0cb800d01b2053cae1418d8d36009a0c1c639001a1a54424872517b905fe1fc8a4a829f1af4273902e82532eac85c8b38821b2ccc85c8b5c81e704947e68bea8187039c27386910b06279405540c18c8a170c03e85f3097e125c82a40ab8dfa1c042d68be280ff2fc45f98bed17562f0446488030f121cec060400b8016009a015c83b0e1d002e011802b00161ef403f80ab0b8a039c0b28f371e7e05fc09e80c307ea2784086872d1146036487c8fa90852148c86c8a4a818701fc006812501561714073802b02ca3cfc79b817f027a0f6c2ac828500161ef42c280f3113e03649278a4b147a251c06181df0cdd03ce01580ab02ca3cdc8f082850b0a171479f812902fe20e401180f31a2215c40a785f701aa0cf41ca81f31ad61e820a7c64f0ca61e82079c8a3005602ac0b282850b0a01fc00681250b8a039c79f813d00463ea4291866f13aa251c62b89e501e618743278653211650f49cc40f3805602ac0b28f3f027a1714073807f024a3ea4291866f13aa393c62b8f3702fe48f40458ceb107204a4044800b0f7a008c2fb80d5067a0e541138d6b08f2211c0c140ab80fe002c01590e101e6053c05581571e3a0d3406c802300ea02a440d85af162a238480940f3801600ac0d640af8be217cc25d86b280ff002c01580230b86438403f80af01e605440c640f38b861914575806f0e1212e424c849720aa54ec30b861318b23ecc07d859d0ddd02be03f85c321c2002c01580af00e601f407981ad829e06361948e730425053e18d8fa481e702ac7d287090a72568a057c02b0b86191403f83ef04fa0f441ea883b065253b463c849f091901fe2e1800b0ed63a8a005c31b0015015e2b984b2805f17bc57785730aca1df2005c02b1e323e9400589590152193c322861d00563c647d2800b088601fc0178057001a31a4083400b805601fc1e98f1902ca3e940178057050609f40c68a0100e600342b780af0016053c05d807d0be603cc30e864f020e00ac634414f80563c6463b40af80563c64017827d00fe0f4c0c6807302ca3e94011808b1d36059405780ba80ff00bc0158f191f4a09f405583c91f59015e141827d029e4c2c95d81390b2a43a47c283cf215100be0158f19005e0c6c7d280ab07b100be03f802f0ae615943c0402f805601fc017805680ff00ac78c816505ce17c202bc02b103601ca015c02300560f2c1e681af1f4a06b40b2815d015649bc0a881b700fe0d5c16e810d0e5a1ab4065805685bb00ac1e681ad02ca0f2c7d280ab24de008c0d781b700fe0d5c0a8815d05ba1acc29a92ab0f010d5e27c82e78bea193c41b42dd836e008c01583cd07963e940d6816502ba02ac0a881af00fe49bc1e182dd0f024aac957807285bb151467585650be906de01583cb035a3e9405583c306bd06b687081ad0b8a00ac88583cb194506b601583cd21c217141e58fa50e16442c0379011035e008c03f930d156a032c683810d2a1904a61428ce915e1043646583f4815f059403e810d0ca64b74221407d8c8a526a015c31b1f4a00ac1f3835f214e02bc74d402b8056039c054800d06363e94204802300fa20e40b285c3214e0f6c8f083f120ca1ef416e807f0116111406c9389149a292c7278a3d128e030c7d485230ac6158409286670d2213ac23c864f2942145a061c00d0f0e3444a24886f108e340a03ec31b1f4a008c8708ea31d3602ec0d9807d00fe030c13e83c11f59030e98487812556478203fcf1d238501f63bd930923c215942b185f48057008c01e85c5029e4384015845305aa4c248f0853b1fed00ae2e2842d24c2150435192bb0d120fac13e81b707ae20ecb4a40238642)) (q (ReplayFast.packedGroup 6 0x6fc78b8026837f232c46b895683071c4460c40c380d6030c81581cf2891030e18c838b00d63634005851d03062da45db80c3215a2f340e3863d008608f406c841120e20f6c70181f119f22934762917f2b820bf4284418387160144a80806b037e060c5d3817700d6036482c8ba9025e2e7407341bf87160144a808177001614740df8b59166616b431e81c7047a03643e38ec514a23a9c38286b7217604bc0808d34847b0144a80838b00d6060e01e81cf20b2060a0dfc0512a0205dc0358d8d0016147442682131676299411d86d1007a073c00681830cca2134005851d04761b4401e80e705e2472c50e8a1b1c9e251c88781be839f0e2c4658acc837f002c28e85ad0d22073c001879d0f3e1c640df866c84771f1c252421385e2002c28e884d0cf62aa4204841107b60f8491986d11c0600342e682db24e905de0358051001614745d98c0d16ca309c2858bc90b5a0bc4109823d2a0208ec5a389e7143a0dec33d81c70c7a261c55482e51cf6103c208829d0abe38140bb83e50d76417a11ec99304772554498821317922d946068bb300d60144a80838b168e335c1bd81c70c7a010c9104213979201ac613850b16ca30345d98d8d00161474426957b04261b443ac8c190476265476a8847225a2a9c00687bd168e3154777423b85e244545538b4684272d945d9807506de002c28e957b00d6309c178850b181a084c88a923b168d084e005898f20d633fc097809d01cd01ae01388d72cb2235c109823b1a6e234403580d90016003411e884729fd08f606c8051292e002c28e800d047a0bf412dc8471762302c5b18b451fbe4daa11ec00b0a3a4ee44238bb116c62d14a188c1a80d708ec69b88d100d601d211dc5f9071601d401b806a844f2d8c5a28463178d084e46b800d0bf2228c81595511a6e00dc1c5807483e7134c10341ad8016147403a8e012062421caa24159882229cc5268c5710ce48dc90b9582818742b41bd8b6880d70d24061806b1f25030e81580d9069201ac46b800b20d60d2408f868b2bf21fe4005851d0842030c5d78ba716ae18f439b820d0a7a010c6c5897712f21f743ed8d3d1d4e08ec11e8e6b1cc9030e46b800d0016147492295c281530d245d58b3f06e2002c28e8bab07c22fac0929071206a3be201bc349015200dc0648b5d01860c3407f40c3869200dc06480c313c24baa061c349006e03240548b5d01863c5c46592ea81872fcc5f58bab178200f41a48b3f0c7a030c760800c8187232409280c2819300f400589b70b8603fc0f9828d0192047c3b180c111f2062c35985651f563a6c384927681930a3406440378152002c28e803d01ce056401b8197035a2d645e58a79178a2f34146800d117a1a443c5927d11a62e9c20583e126ae290c51d8a0d12fe3f043b38473077106b632294cf006e19140d6828d0eb20c420d6c037007a039c00694492b7206b49dc41bf899a33220d6c00d0d2200340cb800b0a3a50849ab81bf148a1cbc47e81ac837f002c28e93571486291476a88fd1bfe06b692290ac806f191446b8eed0e9e00da0acc0a917822d745178beb17e200f41a4800b0a3a065c5f9872f0b5a05645d588c902920034a1e878b039d052600588cb0291056682192ea81530d2411580a90d6e06b40df88d3131205640928b3f001a0dd446b8b0708123f920acc20d0c8a32fc98190610df2036c263872306a605644bb8197218d06fe0d680a90d6e08341158349001614741098645037e32fc981800d01b6131c0ac81971b1a1c7c5028e4f12f62874b5c905d2ad6205cb5b4159841a08ac46886f902b2285a109c22b0692002c28e8bab024a102c1b7800d11ae3f920d6c0a90d6e08ac1a4800b0a3a45dc68381f303462fac5d581251192402c109800c815308ac1a4800b0a3a06b405480ff03e62fac5d58bf31192402c889821387b6232c7e741f38c8a170c07f8759062234d406480c12cca3a6a07fc00b1a0e23443f080ff243622742e186450dce0b54167883721862bac68840a9835a1d74106822b0016147401e80e70692115c4f088d3131226dc0068b3f178250f45f584a906ea010c05481f30ff21f8498c889d105e10242bb92ed12ee34f464b823d04760a5c17b91170e3507ce5f58d8117e641b427389e4835b08ac1a4800b035a003446b81bf160e09444e88476837f235c11588cb0eb241820dbc349181e366400e41ada7724ba40d6864504560d240db81bf1b8a01ac59c41bf8eb227dcadc41b78016147401e80e70dfe139c4b941ad801614743108645299e56e2054c1bf01c2107c0a2835312ea246a011cbab05562ed45d98bb7167243045d3400b83e6008c0db80750152235c0068849035a228c0058bab176640ac5d48f2725e201ac5ab8ba7235a2ce2005c1ad036e02a446b800d024a2124005802300ea0b2c7708cdd01b25bc430e87230e9a229cac08beb181a3d845a18b1d178906b605481ad11ae00340db800b05963374391874d2b9d06b60db80a911ae0034092884903e6002c011807517562ecc5d481ad007a096c06c8c53174e521c59c8a4d18ae425a0d6c1f3175e2ecc0db8bab0152235c006812501ce06b41608ba6835b235c006884903e62ea45d78bb300162ed497880d90fa2053a054c1f3036e002c0118213035a2edc1558bb517662ebc054800d10921e2c5d486ed2446) (ReplayFast.packedGroup 6 0x30469a9665010500ee005802f0a8e232c06c88a311ae00a407980ff06323e940a3917f14a23a9c01d8bb317922fbc3138e04807703cc01780a90052235c2a388a3119603fc00580d9073e0c647d2814722fe293462b815914a23a9c02787c702862cecab68bc1178e18ac3a192431c3202ac101868b049248cc4ac816519062b0c041803b24a649c4429895306ad05662a388cb01b2235c856824317e61dc431589a4828f1adc7fe90f929fa3a6c8dc41438f8e45fc5268a510c1e3a9c0a140ff8016147406c80f300ea4264580933b149a293c5288a5312ea3b5475388fd086a39543e3872f01fe2a4c0a1c57f167d03fe079800b0a3a073436386c905564edc5408b3f20f606f2054c00b0a3a00bc2a388cb01b2228c46b802901e602a403a8f9321320314580803f04c2068c11d82668153235c1c5875927ce083c43085e104920774a41402f8052002c054802f2056512451780ff07164f9c107831d0b7100be054802f0052002c0a18159052603fc1c593e7041e051c0ee85b88527056400680f3007a039c3488125001614740c182931a9201d4126844b207600da0c1c0f317662d945e48c2703062d1a149c61d01e61a441348bab178242bc5f98e6d16b909a60798691024a09a45e68b3b174e2d6449280ab220a084a134c0f30d2240ec4098bb7038e42b20acc00d007a0e7c09a885e828700340548125005e002c28e802901e60364134839f28663c9c58a8fa725d618748bf923700ea056452880e71d4e1dc4a588e04815300bc69b9061073e01ac3ac402f801a00a4451802f11c20324054825100d502a601780d911460034014814301520a4c03a4143801a228c01780d9024a23840148269019250cc30e8143149a315ca2c8293801a228c01788e1005209a406480b12865050e005851d21de3eec4458bb317562e9c5d8840909a61ca40a18d3e84d300340928029018a0bf40dbc1b70019031606c800b21323e4c06241ad9ca606b2064c0d900160db41cf838b00d6426409280c5a92206b2017c8a3001a00a4079800b0a3a00f407388d1005e0e7c1c580c9049a112c889812519ea189c88c89e6805f234401782690c8a0312134c00b10c21d640ff81fb02ca041c2f985f1221a15bc47c949e820f0cd463b40c5807a00a430e8107001900be006803d005200bc30e8645020d00be468803d0052002c13480c501ae0a4c701833f019220ec41e8af722a2005c14c8acb005d0a667838f1c8527035c01e800b28260ccc2038fa523be0a94483808284d30d0c1a3883d04d100a600583a10052009c303933d0ca603544d088cb047a01441278721068e0594134d413078d08f606a865307424cf4303800b109614548b48343253e17da117c1c5052500a600580d9205603cc1178fe101ce1af411e8fbb149a315c01482688517035478b8721076205948cb426981e603647f080e70d7a58141d0800d2866212432686532a6508f625b8026845f0e84005826905160bf411e822f01a24f9c2b5872d10722a0c875958b246508f611e802685170e84014828b1e8233c2145c8e112ad09a61d08e71053200a447040d180da03447cd425b81e6039c35e87ef001614744438a511d4e096c346906f01560a2a12dcbe117522efc2528b5a837f1d9c1348764837b0dc40e388c92e321a7483841b781b2002c12d851c824f23846c240f3824e0a744519449001606f41c58075024e30440df8baf01e62d841bd8c0d14c606da14ec00b0a3a06f41c5807501e62d845d78127182206fc1bd884d053a1b4460681b720160f841e2800c853b06f41c5807501e62d845d78127182206fc1bd8c0d21be1ad214bd2f100d506f607981bf02222ebc005851d052e036481581bd17d60a7460888d7001a21240928bd903de43bc7bb8a4d178a315c3178db4853b0a5c06c81bd001614745d7841120561fe499d80f31c562ebc5b0800b0a3a0a5c06c82f1037a2fac208902b037e0dec0888a4d14a625544ba88fd2896119c1ed876f1c0607c411b8203199e440c1248ad2837b002c28e8baf052e0364208902b037e03cc5b0837b1512302c606872b10420a64608907305e218945268a4f14a6393c76a88fd1492579c407846d2326361c2bd81bd12290a6646b806b0c924d0a14bc027052e34dc46595c2852f009c14b95c2841f0c6455d820f15350a5e07988d711961a9c14b4147999e2b840a340f3858203ca128c28d0c8a50ca079c0f3024f235cae140f3837e04440798393024e4ee400688cb23de217442f8c0b0cae18745f58c0d178a134c39188cb007a039c005851d1106304454485471ffe24f4607825105321e1c2bb89fd140628244908cb71f8217fc29488ae824f002c28e80d9175e1044815933b149a393c83980f3109a0a740738127260211e214ec00b0a3a03645d7841120564cec5268e4f01e630446068beb037e04448c18bc526024ea469d80db199e080c6db8c0a81e72fac0df811100163664a258975149a03cc06c902b267503ce0df811100162faca258979124201d40798297001903ce42480f317b2488c5e242979196298c0a441bf85860a5c5a1829d2c0a235c5d7800b0a3a06fc06c902b082241cc99d8a4d1c9e11e2161c29d05833bdc14b429d804e0a5c1178b42852f4ee4006423d98fa194c005860701aa1154028876f253e0fea0dfcb431196))) (q (q (ReplayFast.packedGroup 6 0x2f34005851d14ce315c52680a901b222c469c40a980123ca41d28079178e211c00689e12085021601b8bee80ff226cb3a86e680d33324337403f8c4e034a017c8c920910026004802f004e136411e402f804e00241d08607267a194c06a8c5300a2093c390828b050a0d1c0b28af7258202ba004c00901e6002c28e802f007e0e7c034807f032e021407380a9004e0a3469a800d2892171c39195b90d224d5c5218ed5141a08ccaf240b193022f32054c251004d01fe034818d007d01a601f802f00d202a403f88d701624ca203fc0a90012030c00580d9007e0314a5f8a511d4e293c76a8a4d1c9e315c01780f3032e42fc04280e7004e01fc5e48b3b179a2f1c5e092371302490c98f862b018101fe1ee807f242e3812062c0f3024a3ff412f800c818702a401f802f001203cc01e80e7145e008c061800d024a1a4427389e514363f4c0e387010c5618f45e040c3801200fc5178197005e00f40738023015201a41cf80f3160e232c0b88e1310be15dc391861d0cae3ffc3c380c3039a03045e4845b184d030e0cb80f317822fb45f88bf30aa2122c6ff40c1801614740e68eb90486134c59d8a7917962f1c0e3852f000647ac5078a1114123a9c8698a1b21aa1902054c03f005e002407988a31e4e384c0cb944915ca2204391802315d223245f981a323b101a601f800900d2228c8158f2702925122034c02f001201a400688d7029203fa034c86725d6002c28e80f300ea01a4004803f005e018412684d301522ed43768bb1145e1ca406c90991ae902a64338a392bf101ae01e80e680d32ecc5a38a3917dd00fe01780f3007e0034034806b015200f406180c501820a0c5d940c181e600bc01f800d00d201ac0618075015200f40738691004e04940608036818b2304a1740c3805e01a4035803f001a02a401e88d1026a3522054c03f001a00bc034806b024a0024079800b0a3a036481580a9297e03240f78319149a294c72788fd2ade030c6b4861d018a155c0ef8a7f09a62cec84e8b58818b0024017803f001a01a403595ce81871c8c9fc4069807e003400480f3001614740cb9449004e030c06c88e1018a04343228d371a920db403a90991b1601a4835820d248a2cca086c0c5007e030c470800b001a0024017802701520e2c18c841d2cd62bf408040c5818603640178009001605dc613956327b1030e01780c302ee099c0c140c3807e0034079803d01ce1a440178027289203141c580c3176e42b45e681c70c7a398c82c8bf2818700fc00680f30d2251240178d8d0012065c0868127018626544cb8ed51d4e06ec3c5844e824f008c5e08b5d1cda2cfa086c03f001a03cc3489449005e17e40e682692076034e3158b3a818b0034079803d01ce1a44a24800b0a3a01d401b85f9039a093481d844a807f00bc004803f00ea03140a485f902ee00dc01340c5801600fc03a8f930012097c073802f11ae36340cb80f301b240ac84c95df0d7a362c034825b21f6031455c820d023e278c5998b590d16451201fc00904be235c005810d1146232c06c90fb0012097c073810d1196228c01f802f11ae3634069410d805e235c3ac966a807f002446b819704be00bc01f8d490cae073c06c902b04b500fe46b88a31196096c06c402f801203cc005851d005e2ecc60c8b47007e55ec4198b65047230940cb8c2711924504295403f805e2d1c4198c192cb22d940048c25176603cc46b8ae9032e309c01f8962805f04340738de1005d0436004800b007a04bc12f80d92056488c0068f7700c20db41c5807521320434835956f0fa2092a017c00901e600bc41980270c9e35246b488a30e461d3406988cb001a5084348815f10de291447e88471295034e004819707161974079800b01b21af48bf8a4d1c9e1c6c38c8203098e333c919925303661bbc9818109041d00fe7258212805f20cc32e800901e63e4c0178b5716b62d8c5b380d316d2109c46481270f1203cc4648009032e01d4005851d08162134001824b007e47ac3688f691416052426389750c06334a093c009032e002c191851c805f1974013802f01a7235c97881b6805f000c03a8009032e00fc0178e5b0e62569201fc009001614744fe8a05141225ecb5b93fd23ba59ba017c86711ae065c0e88e5a80130024013402993a62ec2004c029001600bc911864f0012049c1c58d491ad200fc107874d107209240ee81e50442520c70180d715be034c69f8109259e232c33b4127805e00a49118009021a00a401792231f26002400588d70a8e228c46580d9213206b499d410d81e6002c0068125015200f407392f10d2251242259113018303044ea83a8818301d4079800b0a3a25d462b8e55021a42e437f8b388153049481580c4801300bc32792230052002c28e85c3007e00ec00488d7052e003406c902b036e42a47d589591d364aec2f987a92d5a02a4526897515a25962054c74d001614747dd8f0d0d6e1ef411a9302807f00bc91193e6801300a4017864f001200ee57b8f3509be0c7c6694009805e193c2e18fab0982488c7d28e9b0be62aec01d803f0ec622dc01e8009024d00fe005929d1f5900ee0058075005200bc9118f93009a193c07985470d4a228c465885501ce036484c8c990d7a43ec01f84c722fe0f8c5268b6916c6393c524402f805200bc46b803b051a170c7d5875927ce) (ReplayFast.packedGroup 6 0x366004865a81a700245a640c9801230a2062c0090ea9030e0048c1e815f00243ab40a98012312204fc00915ae012c626408582ca020c042408b981600a4383408592b2479c2f9407d89c2192c30940798dce173c2ec88a080eb17c42fa864311190156004939d0f4a233419687e1138221ec8e78fed113a1594939403f8a4619aa01ec00925fa2e1c8e08bb88037006c610403780124e7200dc00928d500360048d511771002e2e18e390642002c05d815d02ae1bbc8d4861480170c840f4944f06d5002600d8009004e00dc6068079184e16b4005851d18321cec01e800d13c2052c04280af032e309406c80750f121f3a01ed583006f01e400d84ed006e08ac3ac801b006e1cdc03c8009004e0e6cb698cef1e6234d406c88a3001a049401f803d20e6487a01ec01b007e00240138f31001a0e6c69a81252da6218430e8cef1146036401b873700f2002ca58803d149a1244aae403d803600fc2698009004e3cc4006839b1a6a0494430861d2da6036401e80370e6e08ac03c8c572252425c4d2819705fa01d201fc009004e3cc4006839b1a6a0494b6988610c3a33bc45180d9006e006c01e80430e6e01e4005851d17e62a045f587c70b5a221c31a8a4d149e29444d68ed51d4e168c87b8c64807b01f401e80d900aa002419288d9015200fc073407d80f200f406c90ad00aa2d0c45887c7001a022c0a780e680ab00dc1158079004e006c27680090eb21de201bc009004e0e6c00d84ed0016147401b803d01b201548578d9b062a218445192eb0bba57e406a813b00fa0144127930f05a1022e0138c532bf1015601b803d01b201e48568009004e006c02a80e7064a314c00694b11685015601b803d0116036403c90ad0012006c01f88a311b23b0c31395c2807f00f406c8079215a0024013801b2012366c5a1861d1162526201ec01b00f242b40048027073600f407388d31312533c0428d37168642bc0068125117a1a4481d403782220024013839b003613b402a809f11a65b4c01b8d3700ea2d7453d8319086e0914651803e813f015408880790012009c1cd801b09da036405492eb1a6a1d6401380550222036405492eb00f24f0c006808b003613b4ae180c5013e039c34880c2818b044403c8027003613b408f868b0187369cad240a980f20024013839b003613b4005851d13c2236479881a9015e34dc39182e100ea2fcc5f584210b5a22c479e408b8012009c1cd808b064a236469b8ffa81171adc00480270736002c00681251a6a040432a4055822200241cd801b001614742fc862f09a6022c06c80550812108403a831924660d9410180db0bfe315c52680af001a049403c93c301b2006c7618c11015203063948e4c815f00240ba8f30815301e452b800c8117006c31785f9010a00340928db5138e00f407389470942570c042c1190011015600d862f0bf201e400480851822015404591831d86039c09283250019022e44180790012009c00d88a327863a3c192863301cd02164418079004e006c0e68b0b198a315c45193c31d1e2934a2a407991ae596400480271b8a235c975807900123b8430e8cdd0e46009c46b800d1b8a04941cd801b09da2e5446e8f27010a01d4107824904063932042c01b0012009c6e288d709da2e5446e8f2700160d2445640798012009c00d84ed172a23747938dc5060a01d403c8275168a07d45b140798012009c00d84ed172a371446e8f27060a021403a40598386318202acc0d003613b40048457084a1cbc02a8b608037006c013403f80120e3c1b281a71d31006e004801b007e3abc327805901b201e4911839b062a4a3c9e18d35009a1c8c04580af018648cc69f80c104060414a8b930304a64f343b880a881870c649118009251e01343278d9b269211d489c84e10b1e0d7c6698f9d15c6504456940c180121f1c1cd8d350e4648cc69f8203020a545c98186b7250102be004864f062a5962054c6ef011a163c2e68f9d2649022e004864f062a0034ac180d90016147403a842100123abc3278315251e57e400693c32446022c77a87c70421022e06c800b0a3a01d421080091d5e0e6c69a87230c9e0c5494795f92786488c5b4820d0a7a25dc4ba8c97149a1c740ad84c704a501e63278009062a4baa02cc64f299e002201fc01b178219140048315246d006e00d8bc50c9e00241cd80091a1a570a00dc5f90012016401f8eaf0c9e4d34858915d1146036405780e700f202a400d40798bf202bc07380090c9e4d341c7807922ba42c4451831901b200347578c81041e18ac00c824903ba07a40f28e0308ea0d9406d81090072022c967930d032d02be004864f071e002c03c90b1063221846298101041e03e4477824903ba11d470140a9801a053c3e39658807f002402c81cd0bf2002c28e8a79246e235c19289e111b2052c8168cf3032e2f34073803f16761c8c5e485d31d72036426b84d51162586401c8a4b115e121202cc0a900121de4391814b00b102a603a8009015202bc32783150c9e00247578075299e0034005851d01b24f0cafc80e51622014a057c07501522d6401f8b3b01ca0dd405780e714ce273c4bd8353041a2f22057c0090016147401e832501b2003445380528153002c28e81cd00123ca41d28079007e2cec07280a901ce00f419280d927861084912888a8153002479483a500f2)) (q (ReplayFast.packedGroup 6 0x18422382d9266a01fc08683ab00e21ef416d82d70b4e4cac8f6836d23623c5400381b70756210c1218a8d168a2e645b1885113be28c451a8ed511fa105434c802e80e31e1c03f810d07560b642239335009a02bc15b80a90632228444e86b71146233c00395f101720dac06d86090c1a1844513883f029e02c44288a311466325c49a8ea700420b9c03c82ed045e045424e8ef10e1a01c40f68317013104560a785ef0be61a2c50080bd051e331c16140b98d6e0b6402680af0632080c11085cf107e1c3425184a7093a02e430e8a27029d02e61d580072be2228c054878710a228c45198a35192e3a9c47e811510fe1a2c05c80970e02163208ac00711461e1c1ed8fed10ea0b9416085750f12025c2d087051821043622393350112023418c806b0fda549c140883f0e12040c08a836b05a647b43c0838b00de15940b1887f067202ea03fc447266a0224046878728421fb46bb9527021a29ec1c28a830e120452030c01b006e1b9c3c383191d52005400383ab00c21fcc2cd85910b2e3c240db80270b862cb489c8ec70c36053c05880db00fe2804a00887f0aea0f6c25d85eb0e1a25b40b78a3511fa036642182c080ff02c40a781b70756001c3c38403005a05bc51989351086089c60540799bc20d72030c787002a0eac373806120ae3112030c6e7114205c403f8787002a3aa418c8061070e00b47f68875080a46cc06c8b2d227203140278e952672099c0fa8079092e1c3206cc6e7114205c418c80d9103a25b206cc6e70b9e20fc38684a3094e3ecc2cf85b301b100b61c3831910fe55541a0855303f607fc2e78a010059031e122837f0f122d2a04bd4670f122d2c0e38c1080c322840b8857726463aa40db84090756001c2fc834900d6018489c802680c302c40a780a90f0e57c40b78a3114663b546a089351d4e008403080551ea230640188c0a80c305bc51a88fd14663a9c49a95f1173e2da45a58c110086028c14e8e1b033d01563c48c0f1692277c5b34007976e001c5da40158dce0c640358d77002a170c7d290e31d36040c05d89110c3606bc0b88441112a164c0b1806d1bd500566bb86e71d520c6403580550fd63c7444a8a8b1e2204141b283870b9a088c25880190e1607943c1838b00de075c00a829880ab1b9c18c88a1264605c402a88391ff2173c3be8e8504f614d403994b328010156450817126460c64871883f0e12040c30d861509c2164c06c822d1bd6025c063895e8037015403083a700350eb632194e68757049408c878901850e965f8878917d90d7649d8be0816f18ec46385ad197602dc3e18034858f1a3c1d2416b8f1e1e340e2816b12160d7205fc63b118e1d144288a331d4e003c0e080bf0d1616b465d806b20a228d447e8a290dea28c476a888326fa133c3708d190fbe0b1c3fd43a7919a29641ff43a1881e05141dc422f8fa633da018c5ad0c76231420a8809101e0ba401884d107421afc48c8905074e08bc0e3855d2c410e9e383855f074b1a4c67340318b5a231440782e90536105431d850109f615748e3800f0e0e1afc35d869300610e862d6870520a208ba1b7cc4f023e0dbc0a142d995fe0b644ed42fd91920bf217ccc0905f10e7e2e18dd8809322c40244183807a060a173c1b705cd0b9612282e485bb232416e40f1829603c201dc64300750e6e0388cec84c3233c13043998cba1bba1cac65d0d61005e32e8016802b197400a43938cba48f20b0c65d02c1059e32e8166872319742a5438f8cba15221c5c65d0a890dd632e854c82c719740b143718cba1ba2073c68701cd0d7e34080e686af1a0c073415382a6039a1a9c6ab01cd05560aa80e6866b1a94073432d8a6e039a193c6a901cd0c9636f80e686471504073431f8db6039a18ec54301cd0c5629d80e686231744073430d8b96039a182c5c501cd0bf61b78dc680931efc02442f78ff22c32176c14f1c09060e0c1962c85cf053c28142e5836e19f216ec63d09690b563138598817302e406142cba362046212dc25b080103c607893988587053ca20424d849a24ba160c1b7129500ee425803a854b0c84286429d918e262a14bc175150d0a4e1c08510806b230c01a428d819e0e4205fc7450759025e1c480be80673d3c04b4001800200ca145c07114810a162198da880fb1b9403e42838e12138a13ac321087d09be2e18a9484d3190c4344267870e37a2130c3fd20cd097e674907e81e7233c80d409f813e03ca12dc4e90185029e053811884a71ab489b4251864e156a127c5c902c90936a5286d281e303c407f4245a5f60492121cd5f018508f607e93668477035c03a40098012408211cc009117108d60048740842700247be4211801219fa107c0090b0107d60048e7483df0024a8941df80121bda0eec00915f107460048738839f002431641cd801209ba0dec0092a1106de0048e8c835b002428d41a9801247120d3c0091cdd068e004967a832f0024ad9418d801219c20c1c009277905de004942282eb00242aa415f80124fd20aec0092595056e004931282b30024626415780124eea0a7c0091f3d052e0048ad68293002473c414780120eaa0a1c00916d504ee0048c12826b002454e412f80122ee2093c00911c504960048c30823f00245c34119801230da086c00911c904260048bce8203002432c40ff80122fd2079c0090c45) (ReplayFast.packedGroup 6 0x44004409f8bf204bc1b6809f01aa034c1bd814301aa0c1419a8101031a443408a80e72c462c4c389409f860a0cd42fc86d10212030c01e831906da0d041cd85f507e63fb4886857101ce0d7c0d889eb027603e498d8078807b0db401e80d504e64ae402588010582027c16d8a010bea44340db82b9025e047c07f86d305ba102c05386d105ae34ec9c680e6814f0ae416e803d04e64ae4025810901fe200409d80d505b628042fa84ab013e0b649b685fd014e272c6a08ed1019106de18781b685bb00f413992b90096027c16c82b90186047c07f81090696030406442db8806257a15cc2b900190b6610982ab06e63d4a16bc88306da00f4160827310024ae402580d5001a0ae4061811f0276084c07f810919b2292c4a286d30586257c500887d10fe049c3d2807885870f6c7f68f0f0d5a04f42fa84bb15ee0d0c0fd80ba85830fcc8e942b986e63bca139c36f18a204ba12bc305066a58e4093818d1ffe15c43ad41a18342484a10dc06b04aa4ccc8d89249029e02a44288a311a8228cc49a80211d4e3b5401888431ea107e609d812f0232049403080c901a604243df8dff1436288c5048ea705ba3f020c4c0a910a228c45198ed51a8224d47538021001a210c60e8c0b18323d440188bc6829304bc08c81250192102c3df8c9a815b170c3218253007602b47f681ff068a01b6036801a815b1edc0c4406d9366094c2de88cf0b8601b4057814904d2020c7f68f9680db094c32180ad1fda07fc01d826909be2b8c12b833e803701b412988cd0c86170c30a861309be2b4c00d81f900963fb4aaa928d2702122200dc6430b86185430984df15a6233405488cf1146094c4d9801b027604bc0618119024a018406481430f7e389c17896691436289408f8a0911fa03547f68105196e034c13f867b15520ebc369401b919a190c2e186150c26137c56980a904a6233c4518f3501aa3fb40fe8f9702ba0db400d8003108630741218c1b18323f047bc8850815b1b9c2e182fb043609cc056421b8b861b9c44b8893043602b60568dcc831301cc50085f1031221fa024c72f00910ace19a830511061adc15983fd024d0adea2d8d29060a0cd415b82b9190e222c44486b706be0c5466142b9a8b6222c69486b7066a21fc182835706be516c15c8011063a05f403a933a8573516cae042b7866a0c14a2d8883024e350c159c87910fa0acc1af8357194e0ae2140c565072109ee57b92f7010509b641d870b0e121e42135c83d25ee0592122c0e706be06c4733423391623b62116c6b706bd089e2d682f32395082e36486c7110a203c14d911b04160be2111c31506bd08860aa80e6842f292c504823283db0a8417f91f480c3018406141e58e0a19841dc41af8cce250c38041a78d7a0ea20cfc109027604d407f815909964144664417786a605da0cec52306bd05de193807282df4c24a2986968283022434b8032800b2cbc4b287691ba200142498e091b1e1cac10b413f864a0c7c09c407f90f621e41938c8680c337840d383ab016a329403040698362058a030c1a7016a049403086d107561e1c097823900d20c1419a887f07b601fc3698411019233545258945027e17d405c80e7027a05da09fc6d1025e1b4c2088239024a032466a8a5311fa292c4a2800907b60c1409d8115018e17bc09f83570d6e16540a086470c861824069810920e21ca41b6803d066638620a0c6b70c3a1b4420881250192335452988fd027603fc07c80790fee042432880d3038e41c42358da506f60b842d081430ea220c209fc6d307b604f41dc411586be544407340c7a0fa3c04ac683568173158ca00407f866a1c4a03cc12501920024582860480e3266406440698472069c05a806102761e1c034807100fe1b4435e812f0832223c525894700f20ea2058c32107e60d5204bc5c31c72185c081849d15c62af4026407980f21b4a03fc071034e02d403486d30276018436882390f0e01fc03c81250d7a221c52589470a4e199a03fc071016a01a4369813b00c21b4435e8239025e069c09287950f261e2409a878701923ce45268a4b14a2393c4a38ea700f2331c04b932100fe19e42d889bb122a04fc3344097838a070471f407f8e5213d438c40798d161c4a038c06100121b42034c13b00c21b44097807100060184368812f082204ec35e8239026a04943c9879500fe223c5268a09128e25140d383ab0f0e1da4333826b04da1a2c34980690cde21fc485848f028a0ecc59780790aee3fb4084837502d901fe4a386bd0fae1f643af807f0d26242c59781450cdd01fe3eb87d90ebe19ac0a281411c7d01e63c9879512160edc1dc876104d609b40a28cc9165e12b4264849480e3292c69340618756069c4668de125ea02d202ac01b0f0e0c6403580a928420eac1988f15199a06dc0038061074a1ae403c807f146228a45198071192e1bd449a8ea706da0e1c431937d004202643c4879b0f32015404b8c25169206744b884d5133902661d5937d10c61ae40548f51183630645a297130f1e1e3426b833680ff001c1d588512566031c5a240798f0e50846668007036e3c541d580a906320e240388851004e210c7ff894912d6115406a883f1fda21d40f185f509761c32038c3ab015201ac5188a29192e1bd443180db06ce080c4218f512d4101868d883aa8037006c05487870632)))) (q (q (q (ReplayFast.packedGroup 6 0x212c32880810be607c4255871513f227cc4ad88fd143608fc6e78eeb0d3e011c2d28674815b04640a182f1046a047c0848dfd143a393c9f580c8803b06fc5008403051e0ac4345813b02fa1b449b6811900d6049408f812f007a034c16480ff03e6190c01d81f90da6102c06480a9003a050c05681490d6e03820a4c6152286184a070c11f025e1b4c2058119038e04d40648149042a0fe44b9899113ca37bc234870301c20f7c61d41f993662a7c8b886e725b107ce0be86d126da06d60da806a837f05f4368936d00c2049440281bf01aa07cc42580ef073601ca0f9c0b101fe04ec9b681190212073e3b680c8837f05f4368936d100a04ec08c806b023e04bc06981c7037e03fc109814b21720fdc4e78df30b5a24dc369810913da0fcc18d80bd07360d041a28073028e07ec25e84c2837f04ec09780d3038e05f4368936d023201ac08f803d037e073c1ed83f31fda11a436982531322265c084814f128a3a9c2d681e5095d073e0be86d126da01ac0da81c390fa170c32184c10386051c7cb41cd8276046408481d1029e16b47af8dfe83874db405641bf82fa1b449b6880500d6047c097840908161b4c1f9831b0e260f44153807304a606d60e881f882ff1a2c19a809d0d7a05fa0d9c72b019105f608f812f082e092a058c5c326e9023e1b29263270206d4450403d811e00f4058406f83c601bc18c896d0bea12ec08187ff01764e5c0b14113869a4af2068c319067a06cc15c8083094e15d4413882b1d29015e0f186ad009e04042098057043a07ec1338259018a20a47ff409f81a204042f8403d813e1ab401e831906da115406a896b0226078c0fd85f50976574405d8185026209041464113811e00341be884316c503be25e84f2816335441bf80a790862d1204fc08f007a0c641b68fed12d60d0419f80d700e607fc171408f847200f418c836d011e036c053845512d60abc04f8e1106cd027e05380d5007a25ac22a82af1402259c07f84051fda02c4088808f01b60c641a4836d045604dc0f181fb070617d44be84bb1252028405d80ef0322058c035809e814f04bc01e831906da034c1bd81430506029c7f6807301ae0d02053c36d007a04bc069837b0286078c1418a010632044c1a080d10be20fcc36980a700d609cc080411386da00f409780d306f6050c0f182831402023c06d8319022609ec43f816d80de159c657856d022e20fc43e83650946017208bc12710f9044e01e812f01a60dec0a182831402023c06d831906da045c08985eb1a8e104a08bc3f30da60cf4037836d007a04bc069837b0286078c04782831402045c18c87871df6159c39681150237049406481190f7e02a406980db026a0d941b384650406046c12980ff042604ec07181cd0a5e27f450481be8237013c0628262822700f409780d306f6050c1418a0106da078c1f9808f01b6032408981170632046c8118367043e08740418fa50946129c09281150aea168409d86eb0da205c499385b30319046e1b6803d025e034c1bd8143020b0c640f1883e814f04bc1bd814301861b4420880a701fe041416c40a78da2042404780c9022e07cc04f408f825e00f404780a702860dec069845501aa25ac32882af1fda280467140fd90fa329c1f98114814f0db401e812f011e007c3688283140204dc18c81e301a2035c039825301fe05f40a58083014e0cb40b68115024e3c2a00fc28314020c649b680a903c6034406b807304a60c641418a0103c6034405e80c926da0464035813701a608ac27680ff02fa04ec109814b14ce071c4e589cf18ae3b5449b89e703864354041811b1f4a007c09287bf1f0d03461a0952f0be9023e01e836d021203f49b681d1023203440a182831402078c04780d5257217d407f813b02b203242559130811f00f407e80d102864db40e8806b025e0c641b6804f011e09cc0628a1501063e940fc408f81a2050c9b681d1021203fc0e782310406023c064423186da00f4027831926da4cac062933883c7170c0b2880102fb087412440d1a6da04640e8806b021204bc01e831906da08ac1bd805101a6115406a896b01a20abc10082731402078c07f883f0192134c0be85f70c3a45942ff813b0462272c2d68f5c82fb177c19540fd818604bc01e831906da05f407f85c3020a20fc16c814320a60dec07e80d285b30cd42e1803d06320db495c804f05b20fcc7f682dd0bea25b488684bb02060d7c1b3821f027d0b7618c833d022a06cc196808285b300f418c836d06820b5e43e887f059f035c6578126820b170c01e8109025e0c641b6827301ae0354069804f06f6050c1418a01020a0fcc6558f97067e004413d914f058305040b0428388065a72082c12f0da21b4c208803d04e6035c082801104970494030800904950416097803d04e60354069837b0286170c368831906da3fb419e82b902761af40d98083020a0d9c06482030e5223dc7d28124820b050c3688319020a0b041b193350406032409c872911ee0a0c09242c186c252f422841b3843a06cc03242b9863217ac25d84130ffe08740d9c36704b206cc167845084e7170c18c836d29060d0415783f31fda101450089670be217d406984bb06f6050c4b687ff02064cbc0b180ba82fb1b44097803d06da17e404f8159014f0c6401c8d3b0812104436983f31ac20d0419f817d0a1e) (ReplayFast.packedGroup 6 0x19a434f867b033653646ed409792d65a7402683190c8626cc2de80af08ba39042f6925f0e1901e60978061003e04ec00e8a010806002408c969d046a050c1788335024a1b4435e8f4a8013007c09d812f003a2804201896b01a6071c09283350d164db436886bd00f213b400480ff02961b5438081af13ce278c294852718ae33fc7b58ed713ae02ca004c03d003a007c34583351402100c061896b2d3a050c09d812f01a64db43fc828f012e1b4c36884110d7a071c0928061026a03240048ed710422664aed8a5107be3a9c30f4097803a007c34583351402100c4b5813b025e034c0e3936d0da21af403c8643056238e4128870d0012137c99085a1012d01e609d814f00e31c041fc89e4803f0184092801d0276007c06a896b12ce3fb407f80ef021201c40e7811880e301e4061401f82760184092812f026a00f406981c700e2046409b811d07b60fcc7f686d302d2094c36880ff0426052c03580c30a5e007c0a18235140e00bc0cf8995131e068c14f8c3b028a038c48e401f807a04bc09d80d300e204741f981690da2007403581371fda094c0a586d30806018418c838703c6027c00f833d0235047609b8071023204ec09780d3038e0184092801d026a00f408b806b10fa21fc061801b01fe084c0a581710da614bc0b68143046a281c0cb80bd033e068c33d8993132a24c414f811d01c630ea0d1c40f0d3230ec017829f1329067e3828a1f1dd5065e50382f1046a21f443f801b038e0c641a4839b068a1edc10081f11c22153c25e81d90bea064c33d8993132a255476a829f152e0c4c10c4193881252ac45087bd2e0a1a641de416d803a01c409b811710fe0c6409783870506078c1a0801f04f61edc06d816c82e30a94772844103ce0b4c7b7401b8632094c4d98b2d0c861edc0b884f909820a9c156801b03d2224c16f86e6826f01c4069813b025e00f409b83f302d206d4368417f870e078a0b4c6d307b604643399071131e33fc6e086bd056504de03881b5022e01c6069813b025e00f49b686d100e204dc1ed83f31fda1b4c129841120e25b7407f413780e2030c276936d0da21fe409d812f01a6071c092801d063204d443f87b1195e1ebc0b480d7068a0d041c3814304021ed400c807501fe084c0a5817f0da6474440a8823026d05fe8778a4d149e294462b829f1d4e435438289710cf104de13a930923da0554204839106e2323c10340758b8601d2038c12526da1b4409d812f01a6071c01e813707b60fcc369841100e104de08480c3026e01e407f417d83ea17c424d888c80f34db43688079027504de00e83190b8621fc3d88caf01ae08ec1a28341003235fa031c345008f0d040fd8146807f0c5408a401d807e046400e85470186047c0978135007a04ec093806b008e0354031868b14021ab4127887510e20ec41478143046a0bc409b884b0ca202042f981f10546032425c86c5041a1ef43e587c9046e1e0469e89550716265450e8595266e102417e413780d6046408480e101fe14b406440e1a6de191c88684bf092e54747d9406381aa04ec08c811f12ce03fc03183db07e63fb436980ef0212038408c88010286402c06440e180d617d425580c9210a43cc768406381aa220c09d81190eba030c08f887f0f0e018c4258651026e02042fb8143046a07c425582f10e2a27e44f9895b11fa286c94a8dcf1dd63c4c104820d0b4a1f7a031c87f0f0e03544b380ff042604ec08c811f026a04240e881590b5a018c36980e1107a2bdc2fa848f095603246eb84d31c9a1f24593928881c304243c380d512ce03fc08c860122d2050c73d8a1d12ea06a2031c10901aa259c07f831b0c0203240318142808f00fc00e8547024e01ac09d8119023e04bc01e80d3008e1a2c500824f10ea21c416480ff01c200ec59680eb04da07fc0a340e1823e01ac0698119059203fc07086d30816071c084804f228a27bc47e867b08da050c17081ff056a0546062965504b903ae7d28e9b0689038618d814d153e09f47518f1d0272136c3c04047807e00742a38127023e04bc01e802b0da6011c07085c30c863eac26040e181a603fc0a582131be502762e1823b00763e92023c06b0da6047c205813b01a6071c08c8109029e16b402383db08d212bc4c88997128a3a9c0f24047823e004443f80d70f0e07d42559201111a125c24d85f10192040459680470d6e186c029ce47214a36aa023c119027604242d6814f03a21c140e689e712ea26b47df834e80570fcc18d8713029a00443d687ab08e2075406b8147031e091c0fd81650056054458985f5165a12e4080403f803a151c3ae811f025e00f49b687a502761b440cb804701aa014c3458335140221d41d8809d0d7a050c5268a4b12ea251c01f81a30da500fe18d827d05164f1c09e803f2579014e06a813b023e1c4ca00887f12ce1b4c07783db01fe084c7ed8053149a292c5288a5301d625d462b89451d4e23f41a78f0f076e11a423381db038a0a440cf8192808f4db40cb86d1003a04ec3d2811f025e00f4069817f008d02b63d286290a8e21d4500831b0612057428781ee808f047ca1280ff0b861c4ca00887f0da60f6c8388991131e251467f83b9013a04f418a80e6803b05f4368936d0232018409280c3023e04bc01e813b037e28041588403003a044406a82db028608d417880ad09da)) (q (ReplayFast.packedGroup 6 0x2222097c5e906320ac4357833504a2143c041833f09463b1c30b8f5706b605846b04059816600f400c814f00122804b4e8af510a228cc49a8021051e0ac419a868b1c724fcc09a8a331d4e28a467f814f1a521af42be812f2ada2ce45c6905100b104d660b812f175d010e01e814f00122bd44288a290dea28c464b8135008502ce00c8335001200f40ad816d016502361a281fd011905b63568a0104a203ba0adc03d0012006419a80b3003200f40048335029e056c331804f14021a2c18d81ed0a1e0ad40179655145210bc67f825502ce32b45de8ae716a1059e35e93f282b707440af8851146228a476a8cff26fe1af484f8f1516fa1bcc444408d811a0d120a2cc1701c62eba077c31b048e02360ff81ee80a71ae435e8bf880873d8423c40198032004443f80d7011a051402180ef00a61c244124145803221fc3d281d1001200f4046909b02b2214451486f500d6095409ac843025b2f1c5f690851831014e035801101ae21fc021802b01de07d43848497165a014c993808903aa059c0c7408d8032008e43f87a5024e151a00cc009007a00649b6887f100a0744096831912d6053c4288a331d4e008c5968255240207d40468135017a1e1c0e8896b029e21445188c97063209542e18b2d0bf228d447e8a33126a3b541a4806b0d6e1afc35d814502e205b4263861b02b63e5c827833e82e32f2c5da8d89185d05b60b68bb71d062eca0b6c16d03763a0c6cb8b2516c905b65a58bcd173e028c5b4415b829e036c1ad88a10f7a06ec5db8c5d1695051605e85c310a228cc49a896b070e09ec25188430c362d140149606811b01ac6d78ee5011a312c1c98f6e8047002401e936d03a2053c4288a331d4e28a437a8a311daa013c3c3806b028a059497180c50046095413386b926fa0b9c6e182ed06264f2a0a2c319107e48040c6412d80324db40358009007a04b484d814f031104d64218bc7183a00a4007412d825a006443f936d03a201ac004803d02b221445188c97026a03540a2818d100204da0a2c1d102b2214451486f518e228c464b87870ae209540ad87b70d720b6c85f956b27fa2c946e1412d80324db4402887f00120c6c0a2909b0b862cb40279201018a07d4046812d028e05747cb904e825b04b419d81fb1cb90236035808d0112514c13f816982c21c32096c12d04ba07a411441458636006443f936d03a2002401e815910a228c464b81350c0204de4219594826b07440ac8851146624d407780bd1086060a097ca2919fe52fc5148cff0d7a2e5c7b08ec48247048c15b86bd1a4e53fca7b8233173d048e5cb909f1d8901de2088b9716aa2cdc0e38292803b057c0e88edf024604ba00cc019063221f443f81350b8601dc00e413590fe21f400c896b059e03ba097cbb517561b345db412382462fc45f992091725048e3658a7321de53dc3668b9e823b10d45cf411b90a204365148cff013f4fcc022cd2914e62faa00cc00927e6011443f887d024e32bc06b80ef001200644008af5003f210ca0e4019808a21fc43e8127195e1ec40ac8009007a0634886888d04aa00bc00c801f145233fc04f822d297d03be080817c81c7053c12a90991a521af45268a4b14a206f44988975128e3a9c010884307522d145e38b7f00522e64347890309e246ec234846d0e660aec59740b3829e00bc5148cff02be027e84c8d291ec2452a022c0092136053c2e1803d10fa21fc093801d195e1ebc3d8910d097e006412a93f3003e42640178a2919fe52fc694822c805f1b8c428401f898a088409e86bd195a292c4a380030cdd00762e182cf0be9002601e812f003a0c640048547003e0f6c1f98fed10ea21cc369804504a612f407f8071013e01ac9b68fa50276084c0a580b102ca07640bf80c901a6071c08c8135028600bc23d89930e0a315c2d085fb098e06b2058ce9b0be9027e7f6854710ea01c4069825301fe0fcc36983db0da204ec03cc4112a2a36b2038c0d501dd01160618135021201c4035936d0232074409d85ad002a03fc1098159019214b4269908501820b543498eb91396315c16281c703821f2476a89e7030e0112038c6d30da2104409d807101fe042466280c880e304ec36883190b8602c47d28e9b0bea034c88690710422585200fc01f003a25ac06980090a8e04bc01e813b038e01e4035809f0d1621c400a821300e100560868014813f030c18c8fa526da0464035896b01a604ec0e3813510fe00443c387ad0f56035c1a2834100ea07c41c391490426050c11a8e110f6a08040cf82f1054a1c2c7d585a10da6064c33d8993132a27d476a87151c4e12ac3de87850716164c0d64079803a25ac069812f0276071c00f80090a8e1b4409387a510fe18a434583350d5e093c35e800b00e3052c038400b8632190c7d28e9b249a040c270800b017601a430a401f803a0024097803d003e0464084896b01a60c64097813b1f4a010c3458a012d3a050c73680c8808721fc008888d01ae07d200fc10912d6034c9b687a50276053c368887f038e1a2c19a8a010d7a5a74380814313ce278c021893119fe048c693888b017a1b4c204881a8013007418c812f026a00f40928061003e1a2c19a8a010d5a0ac409d828f08065a744b5814301a6071c0048119046a0bc42ed810900f220fc04b821302961c040d789e513d227bc4a38ed511fa) (ReplayFast.packedGroup 6 0x28c476a805d013f210c5d88c1d16c63d44af38c1880bb21fc18c887d26da0e1c141827b020a1edc9a584a3011e15b402e409b871e16542cb96d480ef007c004936d007a02f4014c14b0152026a00fc019001200a44b5884b0c02057c0e5801e808f10248f690988053006404f8047066a280415880290c8617cc25c8af7068a02340fe810319a6185405d84e103620e62014c04714020cd4345800900ee5a74059814b0006210c60593b7005206ba023c09f0032002402385f9075902264cd88870d7a2faa023c019013e0384004803d0112011c18c8341070e032c12a93f3108628a402990271efd011e02385f509722bdc1a28341028e07ec6e64047907a059402392da81c3006404f8009007a0c1404485f509722bdc1a280dd02aa054c0fd80cb27e6210c5148c1b29fe502c60c40dd81ce41f41ab409f807a002400c80d7013e094c03980e12d3a0b5c0658a2919fe0c6419a85c3107e04bc06e40e18032027c16b868b066a038400480f102be031407dca4b128e210c1d486bd181503c633180d704a601cc321831b04a2143c2bc815d01061d4426f82690b6e04e47ba8ec681c3006406b825300e600240af82550d7a0a5206ec0c527e5032e0e58851018f210c12140c5821e53e4607409f8032002401e814b00ee0b5c3458335140217b42f4969d009a02cc04f80c510a21c8c421800d0a42302c9db8b990b4231ea062ca2919fe021204fc00905ae1a2c19a807714025a74059814b007a16ac5158a291466251c67f8ea7013e0242059cc17177a308c5a88b6f00a63ab204fc0450d961024334813d1ac102465f5805301e1022e057845c811307dc08b4085a97e0114aad82aa80ef0024021c84302be2d1426e8bec80630c1408a80c70bdd006600c8a01006202cc0218009007a4db40e887ad0d5a03840ac88511462325c06a82db12d604da018c0b30086006450087ad0c5200c418c80151f4a0404042403180ee00f400c814f001202cc9b681d110a228cc49a80211d4e28a46388a31192e350469e8ed50d5e075c027804314021eb4314854705620cd4345816d011a20ec57b8017013e024406280cb0112064411480dd23aa051c9fe834703e20a8c66b877f0f7a55ac2ea8be70b5a022c7e489150062396c4b4822681bb28a463882e105421dfc3de829901b605cc1a88ab701ba2e9c6f78b8e81bb28c476a80dd176e472c5d940dd94663a9c5148c711bde45145cf40cb907636ac78e935f04ee4a5a048cfd101b60a6494b80910546054482e409f8202042c2f9829918bd01de004803d003202cc9b681d1029e21445198ea7145231c45188c971daa013c0218a010f5a18a4158868b0bd2020c3848eb100ee027c5968107073e0cbc263849f0efa03143de8ecd059655ac82e85ad225a3da404540b380322804021854705621ab43578335001200f409380dd01aa25ac16d8af500a200cc065936f0c8e12fc05980fb1c41032e84c8159023500ce18d8f7104fa0a2c01980cb02c20e2c08940dd8086151c00c812714021eb431482b10d5e0cd406e816702e20c641a28ac31f4a0a8c08180bb02fa05fe034863f02c505f618c803304ea136c08941718032010c06e86af029e151c0938a01066a1a2c004803d02da023484c8af70166064412a802f145228cc51a8cff18e224d475388fd1a5200845e98bbd18462d445c58c2d174a1cfc573898705521aec13c8b2e82cf28043d6862905621ab408085f3010a3bc4886815b29da5b7c8fe40dd8086006450087ad0c520ac404187091d6200640218a010f5a18a4041848f029e151c09383350d16002401e80ad213200bc5148a3319fe31c449a8ea7004203740b38d291ef61c0206ed099182e2d0c5be8b970dba30346b280dc82b70cd41b88a010d5e151c09380b303ae02b4085844d002e06e2059c709069a36c494b853f1b75010e00c82b10d5a1abc50083350d160024021936d0166056c9b78647097e125c30981698d6e0a520adc01900864db405980d514020b6c4b586ad0b82074435783350d16002401e815910a228c45148a33192e31c437a8ea704aa056c85f93fd2a8a462cab5415b86360a2c40d92b122e2111444a889702c20a042cf84c726fa4b82059c04326da002401e80ab8436003204fc009007a00649b681d1029e21445198ea7145231c402783350d1601dc08e8e9701561ae423f82aa80ef4db43578a01066a0c6c1288a9f0a1e020c0ae80c504520974150930923da11140b0404380321ab43578a01066a1a2c004803d008603544b582db15ea01dc9b784bf013e0954059800d23924cca059d099145233fc6388d292249027e18d824705820a2a03bcaf502b221445158a29128e33fc03b9099013d01de145881b027a10240228c1700a619a2021c01914020ac435683350d16002401e814f01660d24b4e8af510a228cc75380431de209540ad82251c7201da0adc255026b210c0144043807a00640a78009140202ccb4e8af510a20c641a482b10d5e0cd434580430be60d1408081fd0bf201dc71c828b028205a203bca3511fa28cc49a8a2919fe2bd40a782550d9e01dc5e98bbd16a22e9457386bf0d76028a03bca2b128e069a02cc88b182d010e004803d0032053c50080b32d3a2bd44288a33126a28a467f8335017a010c02c812f00ee043c9f94077982e2f145d78f6100ee))) (q (q (ReplayFast.packedGroup 6 0x1600583f31fda100c00b8319000e004c00f803d0012053c0178a3511fa28cc7538935145233fc5188c97145628242fc87f90692153c1ed85d710ce00740028c2316a22e945e98c35182e0f9439f81c7081e1034117846f122a243c051896913b2277417a86d900b61a845734005829e106c20c84112ada53fca7b8b97166e093439f81c71b3a01ec4b095672ac637e400281db1979007e2e1883f0f5e1ab418a870b1f4a0d7c0818325027e044ca4e951e803b28ac5148a33146a251467f893511fa00842338469003a4d445a8401d911622246b28199057e1b5c0e381c508be2cda009c14f00163fb4356854f07e60f6c004803d0202104c0ec801d005e28a467f86f500561d740098ba7177a2ce45d78b8d17560aac022842310c6354c2658000802728a437a8cff1456251c0a78025003e00a404484110026161c7b58b92805728a467f802b010a2ef2015ca290dea33fc0ec814f004a007c0428029974a2f4c5fc8c17081a1ae49be88630996133c0004025945228d467f88fd003e01149a88468803b1ab41828015007e17c2003c14f002e0c640058fed07e6002401e815f03a2049c4288547146228a476a8cff0de200742e1802502462edc8478baf000e00d2012c6ad01fa3ffc955883e803b049c2a3814f00163fb435683f3001200f4080801d0029007e59f8b370f2e2d42009c41b083210445978b9312ca29dc06f8012802f005c9b6800b1fda0fcc004803d003e094c035825510862fb435c825a803f0f6c00d801e804750dc5cf401f801a053c0e88851003328d447e801904a9006e4218eca803304d4234401780163fb4004801f00160fcc84c83db001200f400b814f0032151c093800b1fda1eac1f990990d5a10141ed8009007a0c1418a8115048a0d7c07385f50be21adc0d8813d0ad204040899215027e09940f783030e4600bc5158a35128a23f41da801b001a0eec46a84688033002c7f680090032007e1298042802f051400f801701c6003200fc14f10a2029c5148cff1a522f4c14e8bbc803300f4004800b07e63fb42a783db0dc6053c0178a33126a008451a88fd145233fc51589452132095400c801b97a62ef414e8b508033222459895ed08ce11a40e2845e802f2f4c39f8c22802b0c1401885f08017002401e80190036151c00580d512d6194442583450c0207c43da801500d64db400b868b14021abc35682b110e207f42f984b9003e01f4137838b2a39007e11a806b066221445158a29128e31c437a801f20ba551443180db017604f447a401f846a0cc44288a311a7a053498481d3271a04cc4218041183a2d8c78f860a802f006c00580d50032212c300801526da08d4441834503e219444b5875d001200f484d887f29ce0cc43c38851108628c45148bb118162dfc60e8b631e3e3b5469e86f501da389c11b8589058a18c200ac00b0032212c300801b01aa0d143da865112d6151c004803d008e007c19a8a010d5e1ab4158812703fa17cc01984b90396005427b80bb00d2058c30c81a505d500561988851145233fc63880452249002e00d85470032008c50086ad056221c400b83192d3a0134005936d002a20fc05780eb054600a401281ad0bce147a012cdcb0b260092014c5bd0b1600963f58780801700f400480230036005c18c82b114025a740658a331d4e28a467f8a2b128e151c43886290d5e0cd434580190016024405986cb0112199c3de85230f020a8c07540178036008c2a388710c521abc0eb86ad14020cd43458019001200f401280ef011a20ec57b803b091e005c0ad814b02164db414c8173252e1df413282770a7e04e40c880a910a228ac5148a33128a31c437a89351d4e3a5c08e8e55004204a45f3802909e2102c6f78b23014a0efa014cb3721722e4a012c01b0046151c43886290032002401e80bd01061c24012936d005200ec59640258036008c2a383350d16002409380ad2132210c6058c2301f634a2011c01b001200f443f80110f0e1e9406b801f00460c641a283411f4a0e1c03a82350f6a052c4288ee5145628c45198a3513e63b5475388fd004a210c5a28bb1181630745b185e51731008e00f801b0022035c43f87a50032002401e802b00c602740ee81730152210c4288b4517da3b2c90e8a28803f008c00dc019001200f400f806b26da006c06a896b0ca2212c025808103e201543458a0105620a3c0fe85f30972028402e870d1659017612a8235066221444218a2b146228d45468bb118362fb45bf8c1d16c63c7c4a38d3d11fa23d435c823729b2199c102852480ab212c06a807110fe0e6c3db401b803e4db4035801900120174036831906820e1c11a801b0d16280435682b1107e025c4218b45176249e4605401b803e4db4036805d06320d041c3823500aa0064004803d10fa21fc00d814b10a228c476a809e80db017400f936d00d60064004803d00da2804356816d011a2bdc25c808b01ee131c054803b029621445188a29192e31c437a8e97023a01dc72a408b813601aa03bd37d1d062fc2036c06310fe01b42fa4063907a018c0b2406d897a12e43db8af70119017600f936d00d6006400480d700ba1a2c50086ad056217b42f4808b00ee01b40b4814881174db4b4e804d0115017600f936d003221f443f805d0036070a02ec01f10fe1e1c9b68009007a052c03b80a910a2) (ReplayFast.packedGroup 6 0x21443e38d008053001c0028dbd07fa5a7401380d714020042012c00507fa001c4b58c44804300141fe80d7066a004200ec027003700145c88dbd00be094ca0881068033001421591a2802f00141c683ed085628fc797815509065a1c03982e1064e1394405400f860a0cd425c831d022a17d2003d1b1001e001c0ba80051086302c5bf801721220c1c5268a4f1afa3b541fe8a5d03a22f1c622863b006a21443c38377199621fc1d88b62802f001c0028a5d00323112007c005000e56046224007a362003c0038fe710862dfc1218b9908420482007d1b11de6003c0038fe7046a05d44218c1b04862d8c4288a31192e4fac60c400f801e009a004c3350011003e38b8004800f001c0134009800a0fb4007801100120c42007c00507da21fc0088221063a0c8c3ba8329085a468a003c0c7000a005c003800f066a008400a86430036292c50483fd10fe330c3c3800310861d9460d401b82ea3f0c00d8f53003a5562010c00f066a008c00b400f800e005c00f80212362003c4218a4d276e2dfc5a28bed18ae3e32010c02100461a2c07d4023800a0ff41cb826d04d6004406b8fab02f212e42fa4021803e05d40448045110a557200fc00504a600ec043400782ea00141f683970e2e53941438513063609ac6ad8a01000e05bc0a080831fd605840548cc306be210c35b8b7f168a0de439a4017800a017c00b401d88420ada00cc05f0009005e00283fd072e09ac0e881752362005c42194a310a1005e0e8822b02ea001422b8a2b146228a45048ed519fe00647e1830700360adc35e820b208a0cd400b401b852e2e5a00cca2919fe28c476a8005072e0ff40ba94e5050e144c18d8a0102de05042d780831fd6055c0b087871986004c17b400f91563f0c3658bf1001e2e4a00bce2311221adc0ce40139c463bf435b840906be56dc9a5400f91561f0483c88ba800b0014013400ba5e60fcc18d800b195e52cc0c0816e801b1adc109830d064e088a005c3f310f500260aa90a6800f4d2c0ab4005836e00f4004800b1fda100c20286ad000a0354038909b000e4db4006831908aa0e2400780db25c207440ac885114521bd4035886304a9003e1b28367089238440e9824102610036004803d00163fb4356800500e2001c9b681d1213605644288a331d4e28a437a8c7114623b54515894700d604442a783f3001a29d45c68bab174e2edc5d782ab16e64df42d690dd001e065426781c909fe3db414d400d801200f40058fed0d5a0014038800726da074484d815910a228c464b8a2907e60f6c006875d002e3664011801316f2102c5c940138dea01ac35c8013081629b45ba9085017d005e004800b1fda1ab4002909b25c200f400583db00123fb4356800500e2001c9b681d1213605644288a3511fa11a42338a290dea01ac2a78255038a07049be93cb05d20bbc42194d1099e2f1a009c06b0d7229c45cf8b71171e0e8c05f400d8036426c970807103a2426c0ac8851146a23f42348a331d4e28a437a8a311daa35f4035854f04aa1ae49be81c110862a345e38c1d1836133c0b580b6800f00340058fed0d5a0024002909b00e2100c1f9803d02b2001c18c8389005e28a467f86f5002e151c0938013003a102400c805306ca036c431801e803b01145e98bf91ec6305a00bc03d0012002c7f686ad000a01c484d8159000e00bc51486f519fe0e241f98017021a102400c8053003a007e5fc90ef172500760298a6701b60da4101810f025a30b40608bd28033305c2088b96802f0014003838908aa002c7f686ad0012426c03880d5080a0fcc18282570bea1ebc05c80dd06be061492380f9103e04c41b4824100a1004e3d586ad060a0c541af80e701f206c41a6931a800f002c1f990991fda1ab400280710012426c0ac80d5007a001c0af8045149a292c62b8d7d128a214457a8843073a20046058bed16fe2e6453380db0585001e0058fed0d5a001403880092136056406a854f07e60f6c01e830504ae17d43d780b906be1adc0179099145233fc02c8fbb154a2e2c31b8ba4800b002c7f68009007a005c002806b26da001c129801d0155001e006800b002e00140a5936d06323fb435683db001200f400384bd0152214451a88fd0026002412a8135007a00240058fed000a01ac9b68017000e02a40a588510032095451989350042102451a88fd1d4e28a437a84ed0632153c1ed846f003e4b8caa5883f070e0194047870c803f0af40d086b9044a25c438282c700cd0066004800b07b600f400c40139f4a02c441c80d9070e0412003c00b002e00140a5936d1fda0f6c004803d03a2214451a88fd01b20e1c02b400580163fb4002825307e60f6c004803d001a210c0af8b4518162fb403c8b98800b005c00583f3001200f40a78013000a00bc5148cff003a001c0628bbc800f002c00b8013000a007401e814f001200bc5198935146a23f45148cff1462325c5158945000e013c1f983db018a2d445d28bd3186a305c1d0800900163fb43568c230e7e0fcc5d285c30bf21ebc18c834925ea20fc616822f014603a41c380d100dd00762e18319080a0fcc8718fa51d3620fc081817f0175001600b80130b86001c0a7831900163fb4356840508060fcc004803d005e28c45148c9719fe007c0028bb1174e2ef439f8b310812559cab194bf0e361adc101950b06ad)) (q (ReplayFast.packedGroup 5 0x6cc28c80c88023009c0028ca5000d002e002809511b6002a000c00500020c641c28027000a0ff446d92d71fd60c2a000c02f000e030c004813b023200140ba86d107fa2e440008673024a000c4e2888901fe10242d480190b4d000600386d1063200240028dbd02ea030c11a811901921f1c000801d01fd000600283fd027600240a185f90d86221c5268c571c9e4dcc88797132c2e009c96b80210296034c0008a76801f001446d801e8013009c0048ca5000900260038023001200943684009800e030c00d80ff0232002401581248013009c003811901921f1c01180a90186006c002802d1fae228c10980110012003c0678887149a393c38d820300621eac04340318012003c0678335000a3f5c23e887e8023006c0038005004e084c7eb88a302320324011838d01fe476c525894707520ff418c8feb0021008e00380230da200be003800507fa083a011c0070232008c09280c3003603fc015c13b138a000e001802b1495008e00380050046024c36840238036001c061802d0192046400287c7004e03d400d80051fae228c08f80ff0296034c0728039066a008a016c007019203fc08c80050212017c05a813b0426481a00dc01b000a236c1fe8d591355007e03f87b1195e05dc6bc401b800a001c1fe820f02ea1b4400d8061024a19cc01385c3015200a400f864304a636f4b4e9411019900a600380c30276046408480291bfe084450d85230057282444840298186046408481d10465006e00280270036007c02f4007804e00ac002800706b203cc014836d070a46c44218c0b18322dfc7a88b63118609c4065402b800a001c1308dfb00d60e5c0148395000a001c6fd88cf199a0e5c12f8439087604e421883fd0aa6062c41d96891d7a3ef478e889a805300140bd8ccc804b001475488cf086e22742ce802527021fcc4f5823d060243246f292a0804b0014467838d086e3aa444e859d1aee48bc78e8f73025606ac12f836514c2121c0f587830aca321a00bc2d125ae07848274007800e057a008c68b0021001e8d8800507fa001c00b896b004d005e0128007000a0e145c8831907fa05d400b82351086090c5a28c1b16c60e044288a2919fe388c77e93b7081216a41b18019859a4cb200bc025000e00141c28dbd06320ff40ba969d10862a3460582432122306c0548019276e2fb47118a4d1496293c52880270006315c7278a091daa3a9c135808704f628043b28099002e0cb408a40199832306c0028b9103f60ff4b4e8dbd0632173c14282890032009c0438a0104a600b45e387872696012408a4025800e05d4012884304862d14014823516c600741c08c19276e) (q (ReplayFast.packedGroup 2 0x77a001c027001600141fe80010012000c0078335060a05d40038119046a21fc08f8061024a1b443e080170052034c008831b042e004a008c1250012050c19a86d3002a14c432180fe80170014652802e8007004409280c302761b4435e800b023205d40018e228017000408f80090286002c369813b0d7a) (ReplayFast.packedGroup 1 0x1b8005004e002c0018ca5000e04ec368800104261af400690f90422008419a9401063a01d2000c027001600140018ca5000e05d438b80010012))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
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
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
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
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1110 := (m.sepC 22 (by decide))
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
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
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
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1600 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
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
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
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
  intro h58 h90 h112 h114 h115 h123 h125
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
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
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2195390 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z2865,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z894 u114 114),Z3789,(R Z894 u114 114),(R Z894 u114 114)⟩,⟨Z1523,Z4135,Z1523,Z1523⟩,(R Z2195 u59 59)⟩,⟨⟨(R u71 Z303 71),(R Z3210 u122 122),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1043,Z3919,Z1043,Z1043⟩,Z1633,(R Z2323 u125 125)⟩,⟨⟨Z513,Z3351,Z513,Z513⟩,⟨Z1194,Z3989,Z1194,Z1194⟩,Z1824,Z2458⟩,⟨⟨(R u70 Z668 70),Z3591,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1395,(R Z4071 u115 115),Z1395,Z1395⟩,(R u7 Z1971 7),(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2898,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z935,Z3830,Z935,Z935⟩,⟨Z1547,(R Z4151 u114 114),Z1547,Z1547⟩,Z2225⟩,⟨⟨Z368,(R (R Z3263 u123 123) u125 125),Z368,Z368⟩,⟨(R u70 Z1086 70),Z3935,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u65 Z1681 65),Z2354⟩,⟨⟨Z552,Z3405,Z552,Z552⟩,⟨(R u121 Z1255 121),Z4006,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1851,(R (R Z2620 u49 49) u59 59)⟩,⟨⟨(R u7 Z706 7),Z3641,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R u90 Z1417 90),Z4087,(R u90 Z1417 90),(R u90 Z1417 90)⟩,Z2011,Z2778⟩⟩,⟨⟨⟨Z141,(R u58 (R u57 Z2947 57) 58),Z141,Z141⟩,⟨Z980,Z3876,Z980,Z980⟩,⟨Z1573,Z4167,Z1573,Z1573⟩,Z2243⟩,⟨⟨(R Z442 u26 26),Z3280,(R Z442 u26 26),(R Z442 u26 26)⟩,⟨(R u7 Z1122 7),Z3955,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1743 u114 114),Z2387⟩,⟨⟨Z590,Z3456,Z590,Z590⟩,⟨(R (R u90 Z1318 90) u122 122),Z4023,(R (R u90 Z1318 90) u122 122),(R (R u90 Z1318 90) u122 122)⟩,Z1892,Z2662⟩,⟨⟨Z749,Z3708,Z749,Z749⟩,⟨Z1456,Z4103,Z1456,Z1456⟩,(R Z2063 u112 112),Z2808⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R Z3102 u122 122) u123 123),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1002,Z3901,Z1002,Z1002⟩,Z1604,Z2280⟩,⟨⟨Z480,(R Z3314 u112 112),Z480,Z480⟩,⟨Z1163,Z3971,Z1163,Z1163⟩,Z1777,Z2422⟩,⟨⟨(R Z628 u69 69),Z3524,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1365,(R Z4040 u112 112),Z1365,Z1365⟩,(R u70 Z1935 70),Z2710⟩,⟨⟨(R u65 Z826 65),Z3757,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1485,Z4119,Z1485,Z1485⟩,Z2147,Z2834⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2880,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z903,Z3803,Z903,Z903⟩,⟨Z1534,Z4139,Z1534,Z1534⟩,Z2203⟩,⟨⟨(R u71 Z311 71),(R (R Z3233 u59 59) u61 61),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1053 u69 69),(R Z3923 u112 112),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1637,(R Z2328 u125 125)⟩,⟨⟨Z522,Z3372,Z522,Z522⟩,⟨Z1202,Z3993,Z1202,Z1202⟩,Z1829,(R u121 Z2531 121)⟩,⟨⟨(R u70 Z676 70),Z3602,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R u90 Z1404 90),Z4075,(R u90 Z1404 90),(R u90 Z1404 90)⟩,(R u7 Z1978 7),Z2754⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2903,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z950 u115 115),Z3858,(R Z950 u115 115),(R Z950 u115 115)⟩,⟨Z1553,(R Z4155 u115 115),Z1553,Z1553⟩,Z2229⟩,⟨⟨(R u65 Z396 65),Z3268,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1095 70),Z3941,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1687,Z2363⟩,⟨⟨Z557,Z3422,Z557,Z557⟩,⟨(R u121 Z1261 121),Z4010,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1869,Z2650⟩,⟨⟨(R u71 Z720 71),Z3652,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1421,Z4091,Z1421,Z1421⟩,Z2023,Z2783⟩⟩,⟨⟨⟨Z164,(R u58 (R u57 Z2952 57) 58),Z164,Z164⟩,⟨Z987,Z3881,Z987,Z987⟩,Z1579,Z2257⟩,⟨⟨Z451,Z3284,Z451,Z451⟩,⟨Z1132,Z3959,Z1132,Z1132⟩,Z1747,Z2392⟩,⟨⟨(R Z601 u5 5),Z3472,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1322,Z4027,Z1322,Z1322⟩,(R Z1902 u69 69),Z2666⟩,⟨⟨Z760,Z3719,Z760,Z760⟩,⟨Z1462,(R Z4107 u115 115),Z1462,Z1462⟩,(R u121 Z2100 121),Z2812⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u58 Z3169 58),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1013,Z3905,Z1013,Z1013⟩,Z1610,(R (R Z2299 u41 41) u61 61)⟩,⟨⟨Z487,Z3318,Z487,Z487⟩,⟨Z1172,Z3975,Z1172,Z1172⟩,(R Z1797 u115 115),(R Z2429 u112 112)⟩,⟨⟨Z633,Z3545,Z633,Z633⟩,⟨(R Z1373 u123 123),Z4044,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u70 Z1944 70),(R (R Z2726 u49 49) u61 61)⟩,⟨⟨(R u65 Z834 65),Z3761,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨Z1509,Z4123,Z1509,Z1509⟩,Z2156,Z2841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2885,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z911,Z3809,Z911,Z911⟩,⟨Z1538,(R Z4143 u112 112),Z1538,Z1538⟩,Z2214⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R Z3237 u59 59) u61 61),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1060 6),(R Z3927 u115 115),(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u1 Z1647 1),Z2332⟩,⟨⟨Z527,Z3378,Z527,Z527⟩,⟨Z1212,Z3997,Z1212,Z1212⟩,Z1837,Z2560⟩,⟨⟨Z686,Z3615,Z686,Z686⟩,⟨Z1409,Z4079,Z1409,Z1409⟩,(R u71 Z1994 71),Z2758⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2908,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z959,Z3862,Z959,Z959⟩,⟨Z1564,Z4159,Z1564,Z1564⟩,Z2233⟩,⟨⟨(R u65 Z405 65),Z3272,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1102 70),Z3945,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1705,(R Z2377 u112 112)⟩,⟨⟨Z574,Z3434,Z574,Z574⟩,⟨(R u90 Z1300 90),Z4014,(R u90 Z1300 90),(R u90 Z1300 90)⟩,(R Z1878 u5 5),Z2654⟩,⟨⟨(R u71 Z727 71),Z3658,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1431,(R Z4095 u114 114),Z1431,Z1431⟩,Z2034,Z2794⟩⟩,⟨⟨⟨Z190,(R Z3077 u59 59),Z190,Z190⟩,⟨Z994,Z3885,Z994,Z994⟩,Z1584,Z2264⟩,⟨⟨(R u90 Z459 90),Z3295,(R u90 Z459 90),(R u90 Z459 90)⟩,⟨(R u71 Z1146 71),(R Z3963 u112 112),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1752,Z2398⟩,⟨⟨Z612,Z3508,Z612,Z612⟩,⟨(R (R Z1345 u25 25) u59 59),Z4031,(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,(R u6 Z1909 6),Z2692⟩,⟨⟨(R Z787 u112 112),Z3733,(R Z787 u112 112),(R Z787 u112 112)⟩,⟨(R Z1476 u125 125),Z4111,(R Z1476 u125 125),(R Z1476 u125 125)⟩,(R u121 Z2107 121),Z2817⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3198,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1027 u5 5),Z3911,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1614,Z2303⟩,⟨⟨Z500,Z3322,Z500,Z500⟩,⟨Z1181,Z3979,Z1181,Z1181⟩,Z1801,(R Z2433 u112 112)⟩,⟨⟨(R u6 Z648 6),Z3572,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1381,Z4063,Z1381,Z1381⟩,(R u70 Z1950 70),Z2732⟩,⟨⟨Z845,Z3775,Z845,Z845⟩,⟨(R u90 Z1513 90),Z4127,(R u90 Z1513 90),(R u90 Z1513 90)⟩,(R Z2166 u122 122),(R Z2854 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2890,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z924,Z3826,Z924,Z924⟩,⟨Z1543,(R (R Z4147 u114 114) u115 115),Z1543,Z1543⟩,(R Z2221 u123 123)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3257,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1071 6),Z3931,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u65 Z1673 65),Z2341⟩,⟨⟨Z548,Z3385,Z548,Z548⟩,⟨(R u121 (R u90 Z1246 90) 121),(R Z4001 u114 114),(R u121 (R u90 Z1246 90) 121),(R u121 (R u90 Z1246 90) 121)⟩,Z1847,(R (R Z2615 u49 49) u59 59)⟩,⟨⟨(R u7 Z695 7),Z3619,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R u90 Z1413 90),(R Z4083 u114 114),(R u90 Z1413 90),(R u90 Z1413 90)⟩,(R u71 Z2002 71),Z2765⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u121 Z2942 121),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z974,Z3868,Z974,Z974⟩,⟨Z1569,Z4163,Z1569,Z1569⟩,Z2238⟩,⟨⟨(R u65 Z412 65),Z3276,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u7 Z1113 7),Z3951,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1721,Z2383⟩,⟨⟨Z578,Z3441,Z578,Z578⟩,⟨(R u90 Z1307 90),Z4019,(R u90 Z1307 90),(R u90 Z1307 90)⟩,Z1884,Z2658⟩,⟨⟨Z735,Z3670,Z735,Z735⟩,⟨(R (R Z1451 u25 25) u61 61),Z4099,(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩,Z2049,(R Z2804 u114 114)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3098,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z998,Z3897,Z998,Z998⟩,Z1595,(R Z2274 u112 112)⟩,⟨⟨Z469,Z3303,Z469,Z469⟩,⟨(R u71 Z1153 71),(R Z3967 u115 115),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1768,Z2408⟩,⟨⟨Z619,Z3514,Z619,Z619⟩,⟨Z1349,Z4036,Z1349,Z1349⟩,(R u6 Z1920 6),(R (R Z2696 u114 114) u115 115)⟩,⟨⟨Z792,Z3742,Z792,Z792⟩,⟨(R Z1480 u125 125),(R Z4115 u112 112),(R Z1480 u125 125),(R Z1480 u125 125)⟩,Z2135,Z2821⟩⟩,⟨⟨⟨(R u7 Z287 7),(R (R Z3205 u122 122) u125 125),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1035,Z3915,Z1035,Z1035⟩,Z1620,Z2311⟩,⟨⟨Z506,Z3335,Z506,Z506⟩,⟨Z1189,Z3985,Z1189,Z1189⟩,Z1809,Z2449⟩,⟨⟨Z656,Z3578,Z656,Z656⟩,⟨Z1385,Z4067,Z1385,Z1385⟩,(R u7 Z1962 7),Z2739⟩,⟨⟨Z872,Z3783,Z872,Z872⟩,⟨(R u90 Z1518 90),Z4131,(R u90 Z1518 90),(R u90 Z1518 90)⟩,Z2170,Z2859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2869,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z898,Z3791,Z898,Z898⟩,⟨(R u90 Z1525 90),Z4136,(R u90 Z1525 90),(R u90 Z1525 90)⟩,(R (R Z2196 u41 41) u59 59)⟩,⟨⟨(R u71 Z308 71),Z3211,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1045,Z3920,Z1045,Z1045⟩,Z1634,(R Z2325 u125 125)⟩,⟨⟨Z516,Z3352,Z516,Z516⟩,⟨Z1196,Z3990,Z1196,Z1196⟩,Z1825,Z2459⟩,⟨⟨(R u70 Z670 70),Z3593,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R Z1399 u26 26),Z4072,(R Z1399 u26 26),(R Z1399 u26 26)⟩,(R u7 Z1973 7),(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2899,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z947 u115 115),Z3831,(R Z947 u115 115),(R Z947 u115 115)⟩,⟨Z1549,(R Z4152 u114 114),Z1549,Z1549⟩,Z2226⟩,⟨⟨(R u1 Z370 1),Z3264,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1089 70),Z3936,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u65 Z1682 65),Z2360⟩,⟨⟨Z553,Z3408,Z553,Z553⟩,⟨(R u121 Z1257 121),Z4007,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1852,Z2647⟩,⟨⟨Z709,Z3644,Z709,Z709⟩,⟨Z1418,Z4088,Z1418,Z1418⟩,Z2016,Z2779⟩⟩,⟨⟨⟨Z161,(R u58 (R u57 Z2948 57) 58),Z161,Z161⟩,⟨Z981,Z3877,Z981,Z981⟩,Z1575,Z2251⟩,⟨⟨(R Z446 u26 26),Z3281,(R Z446 u26 26),(R Z446 u26 26)⟩,⟨(R u7 Z1127 7),Z3956,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1744 u114 114),Z2388⟩,⟨⟨Z593,Z3460,Z593,Z593⟩,⟨(R (R u90 Z1319 90) u122 122),(R Z4024 u112 112),(R (R u90 Z1319 90) u122 122),(R (R u90 Z1319 90) u122 122)⟩,Z1895,Z2663⟩,⟨⟨Z752,Z3710,Z752,Z752⟩,⟨Z1457,Z4104,Z1457,Z1457⟩,(R u121 Z2093 121),Z2809⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z3103 u123 123),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1003,Z3902,Z1003,Z1003⟩,Z1607,Z2285⟩,⟨⟨Z481,(R Z3315 u112 112),Z481,Z481⟩,⟨Z1167,Z3972,Z1167,Z1167⟩,Z1783,Z2424⟩,⟨⟨(R Z630 u69 69),Z3525,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R Z1370 u123 123),(R Z4041 u114 114),(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R u70 Z1938 70),Z2716⟩,⟨⟨(R u65 Z828 65),Z3758,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨(R Z1506 u26 26),Z4120,(R Z1506 u26 26),(R Z1506 u26 26)⟩,Z2150,Z2835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2881,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z905,Z3805,Z905,Z905⟩,⟨Z1535,(R (R Z4140 u112 112) u114 114),Z1535,Z1535⟩,Z2205⟩,⟨⟨(R u71 Z312 71),(R (R Z3234 u59 59) u61 61),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1054 u69 69),(R Z3924 u112 112),(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1638,Z2329⟩,⟨⟨Z524,Z3373,Z524,Z524⟩,⟨Z1204,Z3994,Z1204,Z1204⟩,Z1833,(R u121 Z2532 121)⟩,⟨⟨(R u70 Z677 70),Z3603,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R u90 Z1405 90),Z4076,(R u90 Z1405 90),(R u90 Z1405 90)⟩,(R u71 Z1988 71),Z2755⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2905,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z951,Z3859,Z951,Z951⟩,⟨Z1561,(R Z4156 u115 115),Z1561,Z1561⟩,Z2230⟩,⟨⟨(R u65 Z399 65),Z3269,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1097 70),Z3942,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1693,Z2365⟩,⟨⟨Z565,Z3425,Z565,Z565⟩,⟨(R u90 Z1296 90),Z4011,(R u90 Z1296 90),(R u90 Z1296 90)⟩,(R Z1874 u5 5),Z2651⟩,⟨⟨(R u71 Z721 71),Z3653,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1426,Z4092,Z1426,Z1426⟩,Z2025,Z2787⟩⟩,⟨⟨⟨Z187,(R u58 (R u57 Z2954 57) 58),Z187,Z187⟩,⟨Z989,Z3882,Z989,Z989⟩,Z1581,Z2258⟩,⟨⟨(R u90 Z453 90),Z3291,(R u90 Z453 90),(R u90 Z453 90)⟩,⟨(R u71 Z1139 71),Z3960,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1748,Z2394⟩,⟨⟨(R Z602 u5 5),Z3491,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1330,Z4028,Z1330,Z1330⟩,(R Z1903 u69 69),Z2667⟩,⟨⟨Z768,Z3721,Z768,Z768⟩,⟨Z1466,Z4108,Z1466,Z1466⟩,(R u121 Z2102 121),Z2813⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u58 Z3175 58),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1019,Z3906,Z1019,Z1019⟩,Z1611,(R Z2300 u61 61)⟩,⟨⟨Z490,Z3319,Z490,Z490⟩,⟨Z1174,Z3976,Z1174,Z1174⟩,(R Z1798 u115 115),(R Z2430 u112 112)⟩,⟨⟨(R u6 Z641 6),Z3546,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1374 u123 123),Z4045,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u70 Z1946 70),Z2727⟩,⟨⟨(R u65 Z835 65),Z3762,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1510,(R Z4124 u112 112),Z1510,Z1510⟩,Z2158,Z2846⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2886,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z913,Z3817,Z913,Z913⟩,⟨Z1539,(R Z4144 u112 112),Z1539,Z1539⟩,(R Z2217 u123 123)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3245,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1065 6),(R Z3928 u115 115),(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u1 Z1653 1),Z2333⟩,⟨⟨Z533,Z3380,Z533,Z533⟩,⟨Z1213,Z3998,Z1213,Z1213⟩,Z1839,(R u58 Z2561 58)⟩,⟨⟨(R u7 Z688 7),Z3616,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1410,Z4080,Z1410,Z1410⟩,(R u71 Z1997 71),Z2759⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2909,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z961,Z3863,Z961,Z961⟩,⟨Z1565,Z4160,Z1565,Z1565⟩,Z2234⟩,⟨⟨(R u65 Z408 65),Z3273,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1103 70),Z3946,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1707,(R Z2379 u112 112)⟩,⟨⟨Z575,Z3436,Z575,Z575⟩,⟨(R u90 Z1301 90),Z4015,(R u90 Z1301 90),(R u90 Z1301 90)⟩,Z1880,Z2655⟩,⟨⟨(R u71 Z729 71),Z3661,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1436,(R Z4096 u115 115),Z1436,Z1436⟩,Z2038,(R Z2800 u114 114)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3095,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z995,Z3886,Z995,Z995⟩,Z1585,Z2265⟩,⟨⟨Z460,Z3297,Z460,Z460⟩,⟨(R u71 Z1148 71),(R Z3964 u112 112),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1754,Z2399⟩,⟨⟨Z613,Z3509,Z613,Z613⟩,⟨(R (R Z1346 u25 25) u59 59),Z4033,(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,(R u6 Z1912 6),Z2693⟩,⟨⟨(R Z789 u112 112),Z3735,(R Z789 u112 112),(R Z789 u112 112)⟩,⟨(R Z1477 u125 125),Z4112,(R Z1477 u125 125),(R Z1477 u125 125)⟩,(R u121 Z2109 121),Z2818⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3199,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1031,Z3912,Z1031,Z1031⟩,Z1615,Z2304⟩,⟨⟨Z501,Z3328,Z501,Z501⟩,⟨Z1184,Z3980,Z1184,Z1184⟩,Z1803,Z2444⟩,⟨⟨(R u6 Z650 6),Z3574,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1382,Z4064,Z1382,Z1382⟩,(R u70 Z1951 70),Z2733⟩,⟨⟨Z849,Z3776,Z849,Z849⟩,⟨(R u90 Z1514 90),Z4128,(R u90 Z1514 90),(R u90 Z1514 90)⟩,(R Z2167 u122 122),(R Z2855 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2892,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z925,Z3827,Z925,Z925⟩,⟨Z1544,(R Z4148 u114 114),Z1544,Z1544⟩,(R Z2222 u123 123)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R Z3258 u123 123) u125 125),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1073 6),Z3932,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u65 Z1675 65),Z2342⟩,⟨⟨Z549,Z3386,Z549,Z549⟩,⟨(R u121 (R u90 Z1249 90) 121),(R Z4002 u114 114),(R u121 (R u90 Z1249 90) 121),(R u121 (R u90 Z1249 90) 121)⟩,Z1848,(R (R Z2616 u49 49) u59 59)⟩,⟨⟨(R u7 Z700 7),Z3620,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R u90 Z1414 90),(R Z4084 u115 115),(R u90 Z1414 90),(R u90 Z1414 90)⟩,(R u71 Z2003 71),Z2766⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u121 Z2943 121),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z975,Z3873,Z975,Z975⟩,⟨Z1570,Z4164,Z1570,Z1570⟩,Z2240⟩,⟨⟨Z417,Z3277,Z417,Z417⟩,⟨(R u7 Z1116 7),Z3952,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1724,Z2384⟩,⟨⟨Z579,Z3443,Z579,Z579⟩,⟨(R u90 Z1309 90),Z4020,(R u90 Z1309 90),(R u90 Z1309 90)⟩,Z1886,Z2659⟩,⟨⟨Z739,Z3689,Z739,Z739⟩,⟨(R Z1452 u61 61),Z4100,(R Z1452 u61 61),(R Z1452 u61 61)⟩,(R Z2059 u112 112),(R Z2805 u114 114)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R Z3099 u122 122) u123 123),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z999,Z3898,Z999,Z999⟩,Z1598,(R Z2275 u112 112)⟩,⟨⟨Z474,Z3305,Z474,Z474⟩,⟨(R u71 Z1155 71),(R Z3968 u115 115),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1769,Z2419⟩,⟨⟨Z622,Z3515,Z622,Z622⟩,⟨Z1354,Z4037,Z1354,Z1354⟩,(R u6 Z1921 6),(R (R Z2697 u114 114) u115 115)⟩,⟨⟨(R u1 Z804 1),Z3749,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1481,(R Z4116 u114 114),Z1481,Z1481⟩,(R Z2139 u41 41),Z2823⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R (R Z3206 u122 122) u125 125),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1037,Z3916,Z1037,Z1037⟩,Z1623,Z2313⟩,⟨⟨Z507,Z3337,Z507,Z507⟩,⟨Z1190,Z3986,Z1190,Z1190⟩,Z1820,Z2455⟩,⟨⟨(R u70 Z661 70),Z3579,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1392,Z4068,Z1392,Z1392⟩,(R u7 Z1965 7),Z2745⟩,⟨⟨(R u90 Z873 90),Z3784,(R u90 Z873 90),(R u90 Z873 90)⟩,⟨(R u90 Z1519 90),(R Z4132 u112 112),(R u90 Z1519 90),(R u90 Z1519 90)⟩,(R (R Z2191 u41 41) u59 59),Z2861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2872,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z900,Z3792,Z900,Z900⟩,⟨(R u90 Z1526 90),Z4137,(R u90 Z1526 90),(R u90 Z1526 90)⟩,Z2197⟩,⟨⟨(R u71 Z309 71),Z3231,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1048,Z3921,Z1048,Z1048⟩,Z1635,(R Z2326 u125 125)⟩,⟨⟨Z519,Z3353,Z519,Z519⟩,⟨Z1198,Z3991,Z1198,Z1198⟩,Z1826,Z2460⟩,⟨⟨(R u70 Z673 70),Z3595,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R u90 Z1402 90),Z4073,(R u90 Z1402 90),(R u90 Z1402 90)⟩,(R u7 Z1974 7),(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2900,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z948 u115 115),Z3832,(R Z948 u115 115),(R Z948 u115 115)⟩,⟨Z1550,(R Z4153 u115 115),Z1550,Z1550⟩,Z2227⟩,⟨⟨(R u1 Z379 1),Z3266,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1091 70),Z3937,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u65 Z1684 65),Z2361⟩,⟨⟨Z554,Z3412,Z554,Z554⟩,⟨(R u121 Z1258 121),Z4008,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1860,Z2648⟩,⟨⟨(R u71 Z714 71),Z3645,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1419,Z4089,Z1419,Z1419⟩,Z2019,Z2781⟩⟩,⟨⟨⟨Z162,(R u58 (R u57 Z2949 57) 58),Z162,Z162⟩,⟨Z984,Z3879,Z984,Z984⟩,Z1576,Z2252⟩,⟨⟨(R Z447 u26 26),Z3282,(R Z447 u26 26),(R Z447 u26 26)⟩,⟨(R u7 Z1129 7),Z3957,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1745 u114 114),Z2389⟩,⟨⟨Z596,Z3463,Z596,Z596⟩,⟨(R (R u90 Z1320 90) u122 122),(R Z4025 u114 114),(R (R u90 Z1320 90) u122 122),(R (R u90 Z1320 90) u122 122)⟩,(R Z1900 u69 69),Z2664⟩,⟨⟨Z755,Z3716,Z755,Z755⟩,⟨Z1459,(R Z4105 u112 112),Z1459,Z1459⟩,(R u121 Z2096 121),Z2810⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z3104 u122 122),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1004,Z3903,Z1004,Z1004⟩,Z1608,Z2291⟩,⟨⟨Z484,(R Z3316 u112 112),Z484,Z484⟩,⟨Z1168,Z3973,Z1168,Z1168⟩,(R Z1795 u115 115),Z2425⟩,⟨⟨(R Z631 u69 69),Z3531,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R Z1371 u123 123),(R Z4042 u115 115),(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R u70 Z1940 70),(R (R Z2721 u49 49) u61 61)⟩,⟨⟨(R u65 Z830 65),Z3759,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨(R Z1507 u26 26),Z4121,(R Z1507 u26 26),(R Z1507 u26 26)⟩,Z2152,Z2836⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2883,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z907,Z3806,Z907,Z907⟩,⟨Z1536,(R (R Z4141 u112 112) u115 115),Z1536,Z1536⟩,Z2209⟩,⟨⟨(R u71 Z313 71),(R Z3235 u61 61),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1056 u69 69),(R Z3925 u114 114),(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1639,Z2330⟩,⟨⟨Z525,Z3375,Z525,Z525⟩,⟨Z1207,Z3995,Z1207,Z1207⟩,Z1834,(R (R Z2537 u114 114) u115 115)⟩,⟨⟨(R u70 Z679 70),Z3613,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1406,Z4077,Z1406,Z1406⟩,(R u71 Z1991 71),Z2756⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2906,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z952,Z3860,Z952,Z952⟩,⟨Z1562,(R Z4157 u115 115),Z1562,Z1562⟩,Z2231⟩,⟨⟨(R u65 Z402 65),Z3270,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1099 70),Z3943,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1696,Z2372⟩,⟨⟨Z566,Z3432,Z566,Z566⟩,⟨(R u90 Z1297 90),Z4012,(R u90 Z1297 90),(R u90 Z1297 90)⟩,(R Z1875 u5 5),Z2652⟩,⟨⟨(R u71 Z723 71),Z3654,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1428,Z4093,Z1428,Z1428⟩,Z2028,Z2788⟩⟩,⟨⟨⟨Z188,Z3052,Z188,Z188⟩,⟨Z990,Z3883,Z990,Z990⟩,Z1582,Z2259⟩,⟨⟨Z454,Z3292,Z454,Z454⟩,⟨(R u71 Z1142 71),Z3961,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1749,Z2395⟩,⟨⟨Z609,Z3498,Z609,Z609⟩,⟨Z1339,Z4029,Z1339,Z1339⟩,(R Z1904 u69 69),Z2690⟩,⟨⟨Z771,Z3722,Z771,Z771⟩,⟨Z1468,Z4109,Z1468,Z1468⟩,(R u121 Z2104 121),Z2814⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u58 Z3176 58),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1022,Z3909,Z1022,Z1022⟩,Z1612,(R (R Z2301 u41 41) u61 61)⟩,⟨⟨Z493,Z3320,Z493,Z493⟩,⟨Z1176,Z3977,Z1176,Z1176⟩,Z1799,(R Z2431 u112 112)⟩,⟨⟨(R u6 Z642 6),Z3547,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1375,Z4046,Z1375,Z1375⟩,(R u70 Z1947 70),Z2729⟩,⟨⟨(R u65 Z837 65),Z3763,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1511,(R Z4125 u114 114),Z1511,Z1511⟩,Z2161,Z2847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2887,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z916,Z3823,Z916,Z916⟩,⟨Z1540,(R Z4145 u112 112),Z1540,Z1540⟩,(R Z2219 u123 123)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3246,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1067 6),Z3929,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R (R Z1661 u41 41) u49 49),Z2335⟩,⟨⟨Z534,Z3382,Z534,Z534⟩,⟨Z1214,(R Z3999 u112 112),Z1214,Z1214⟩,Z1841,(R Z2564 u49 49)⟩,⟨⟨(R u7 Z691 7),Z3617,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1411,Z4081,Z1411,Z1411⟩,(R u71 Z1999 71),Z2760⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2910,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z970,Z3864,Z970,Z970⟩,⟨Z1566,Z4161,Z1566,Z1566⟩,Z2235⟩,⟨⟨(R u65 Z409 65),Z3274,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨Z1105,Z3949,Z1105,Z1105⟩,Z1715,(R Z2381 u112 112)⟩,⟨⟨Z576,Z3437,Z576,Z576⟩,⟨(R u90 Z1303 90),Z4017,(R u90 Z1303 90),(R u90 Z1303 90)⟩,Z1881,Z2656⟩,⟨⟨(R u71 Z730 71),Z3663,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R Z1449 u25 25),Z4097,(R Z1449 u25 25),(R Z1449 u25 25)⟩,Z2040,(R Z2801 u114 114)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3096,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z996,Z3895,Z996,Z996⟩,Z1586,Z2269⟩,⟨⟨(R u90 Z463 90),Z3299,(R u90 Z463 90),(R u90 Z463 90)⟩,⟨(R u71 Z1150 71),(R Z3965 u114 114),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1760,Z2401⟩,⟨⟨Z616,Z3510,Z616,Z616⟩,⟨(R Z1347 u59 59),Z4034,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u6 Z1914 6),(R (R Z2694 u114 114) u115 115)⟩,⟨⟨(R Z790 u112 112),Z3737,(R Z790 u112 112),(R Z790 u112 112)⟩,⟨(R Z1478 u125 125),Z4113,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2112,Z2819⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3200,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1032,Z3913,Z1032,Z1032⟩,Z1617,Z2306⟩,⟨⟨Z503,Z3331,Z503,Z503⟩,⟨Z1186,Z3981,Z1186,Z1186⟩,Z1804,Z2445⟩,⟨⟨(R u6 Z651 6),Z3575,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1383,Z4065,Z1383,Z1383⟩,Z1952,Z2736⟩,⟨⟨Z858,Z3778,Z858,Z858⟩,⟨Z1516,Z4129,Z1516,Z1516⟩,(R Z2168 u122 122),(R Z2857 u115 115)⟩⟩⟩,⟨⟨⟨⟨Z35,Z2896,Z35,Z35⟩,⟨Z926,Z3828,Z926,Z926⟩,⟨Z1545,(R Z4149 u114 114),Z1545,Z1545⟩,Z2223⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R Z3259 u123 123) u125 125),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1077 6),Z3933,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u65 Z1676 65),Z2343⟩,⟨⟨Z550,Z3388,Z550,Z550⟩,⟨(R u121 (R u90 Z1251 90) 121),(R Z4003 u115 115),(R u121 (R u90 Z1251 90) 121),(R u121 (R u90 Z1251 90) 121)⟩,Z1849,(R (R Z2618 u49 49) u59 59)⟩,⟨⟨(R u7 Z703 7),Z3625,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R u90 Z1415 90),Z4085,(R u90 Z1415 90),(R u90 Z1415 90)⟩,(R u71 Z2004 71),Z2767⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u121 Z2944 121),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z976,Z3874,Z976,Z976⟩,⟨Z1571,Z4165,Z1571,Z1571⟩,Z2241⟩,⟨⟨Z421,Z3278,Z421,Z421⟩,⟨(R u7 Z1118 7),Z3953,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1730,Z2385⟩,⟨⟨Z580,Z3445,Z580,Z580⟩,⟨(R u90 Z1312 90),Z4021,(R u90 Z1312 90),(R u90 Z1312 90)⟩,Z1889,Z2660⟩,⟨⟨Z745,Z3690,Z745,Z745⟩,⟨(R (R Z1453 u25 25) u61 61),Z4101,(R (R Z1453 u25 25) u61 61),(R (R Z1453 u25 25) u61 61)⟩,(R Z2061 u112 112),Z2806⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R Z3100 u122 122) u123 123),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1000,Z3899,Z1000,Z1000⟩,Z1600,Z2276⟩,⟨⟨Z477,Z3308,Z477,Z477⟩,⟨(R u71 Z1156 71),Z3969,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1773,Z2420⟩,⟨⟨Z625,Z3517,Z625,Z625⟩,⟨Z1356,Z4038,Z1356,Z1356⟩,(R u6 Z1924 6),Z2700⟩,⟨⟨(R u65 Z821 65),Z3754,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1483,(R Z4117 u115 115),Z1483,Z1483⟩,Z2144,Z2824⟩⟩,⟨⟨⟨(R u71 Z301 71),(R (R Z3207 u122 122) u125 125),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1039,Z3917,Z1039,Z1039⟩,Z1626,Z2315⟩,⟨⟨Z510,Z3339,Z510,Z510⟩,⟨Z1191,Z3987,Z1191,Z1191⟩,Z1821,Z2456⟩,⟨⟨(R u70 Z664 70),Z3581,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1393,(R Z4069 u112 112),Z1393,Z1393⟩,(R u7 Z1967 7),(R Z2747 u125 125)⟩,⟨⟨(R u90 Z876 90),Z3786,(R u90 Z876 90),(R u90 Z876 90)⟩,⟨(R u90 Z1520 90),(R Z4133 u114 114),(R u90 Z1520 90),(R u90 Z1520 90)⟩,(R (R Z2193 u41 41) u59 59),Z2862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2878,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z902,Z3801,Z902,Z902⟩,⟨Z1531,Z4138,Z1531,Z1531⟩,Z2200⟩,⟨⟨(R u71 Z310 71),(R (R Z3232 u59 59) u61 61),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1051 u69 69),Z3922,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1636,(R Z2327 u125 125)⟩,⟨⟨Z521,Z3359,Z521,Z521⟩,⟨Z1200,Z3992,Z1200,Z1200⟩,Z1828,Z2461⟩,⟨⟨(R u70 Z674 70),Z3596,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R u90 Z1403 90),Z4074,(R u90 Z1403 90),(R u90 Z1403 90)⟩,(R u7 Z1977 7),Z2753⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2902,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z949 u115 115),Z3854,(R Z949 u115 115),(R Z949 u115 115)⟩,⟨Z1552,(R Z4154 u115 115),Z1552,Z1552⟩,Z2228⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3267,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨(R u70 Z1093 70),Z3938,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u65 Z1685 65),Z2362⟩,⟨⟨Z555,Z3415,Z555,Z555⟩,⟨(R u121 Z1260 121),Z4009,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1866,Z2649⟩,⟨⟨(R u71 Z717 71),Z3651,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1420,Z4090,Z1420,Z1420⟩,Z2022,Z2782⟩⟩,⟨⟨⟨Z163,(R u58 (R u57 Z2951 57) 58),Z163,Z163⟩,⟨Z986,Z3880,Z986,Z986⟩,Z1578,Z2253⟩,⟨⟨(R u90 Z450 90),Z3283,(R u90 Z450 90),(R u90 Z450 90)⟩,⟨(R u7 Z1130 7),Z3958,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1746,Z2390⟩,⟨⟨Z599,Z3467,Z599,Z599⟩,⟨(R (R u90 Z1321 90) u122 122),(R Z4026 u115 115),(R (R u90 Z1321 90) u122 122),(R (R u90 Z1321 90) u122 122)⟩,(R Z1901 u69 69),Z2665⟩,⟨⟨Z758,Z3718,Z758,Z758⟩,⟨Z1460,(R Z4106 u114 114),Z1460,Z1460⟩,(R u121 Z2098 121),Z2811⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3158,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1009,Z3904,Z1009,Z1009⟩,Z1609,(R (R Z2297 u41 41) u61 61)⟩,⟨⟨Z486,Z3317,Z486,Z486⟩,⟨Z1170,Z3974,Z1170,Z1170⟩,(R Z1796 u115 115),Z2427⟩,⟨⟨(R Z632 u69 69),Z3543,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨(R Z1372 u123 123),Z4043,(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u70 Z1941 70),(R (R Z2722 u49 49) u61 61)⟩,⟨⟨(R u65 Z832 65),Z3760,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨(R u90 Z1508 90),Z4122,(R u90 Z1508 90),(R u90 Z1508 90)⟩,Z2154,Z2840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2884,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z909,Z3808,Z909,Z909⟩,⟨Z1537,(R Z4142 u112 112),Z1537,Z1537⟩,Z2211⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z3236 u59 59),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1057,(R Z3926 u114 114),Z1057,Z1057⟩,Z1640,Z2331⟩,⟨⟨Z526,Z3376,Z526,Z526⟩,⟨Z1210,Z3996,Z1210,Z1210⟩,Z1835,(R u58 Z2559 58)⟩,⟨⟨Z682,Z3614,Z682,Z682⟩,⟨Z1408,Z4078,Z1408,Z1408⟩,(R u71 Z1993 71),Z2757⟩⟩,⟨⟨⟨Z88,Z2907,Z88,Z88⟩,⟨Z957,Z3861,Z957,Z957⟩,⟨Z1563,Z4158,Z1563,Z1563⟩,Z2232⟩,⟨⟨(R u65 Z403 65),Z3271,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u70 Z1100 70),Z3944,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1704,Z2374⟩,⟨⟨Z568,Z3433,Z568,Z568⟩,⟨(R u90 Z1298 90),Z4013,(R u90 Z1298 90),(R u90 Z1298 90)⟩,(R Z1876 u5 5),Z2653⟩,⟨⟨(R u71 Z726 71),Z3656,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1430,(R Z4094 u112 112),Z1430,Z1430⟩,Z2033,Z2793⟩⟩,⟨⟨⟨Z189,(R u58 Z3066 58),Z189,Z189⟩,⟨Z993,Z3884,Z993,Z993⟩,Z1583,Z2263⟩,⟨⟨(R u90 Z457 90),Z3294,(R u90 Z457 90),(R u90 Z457 90)⟩,⟨(R u71 Z1144 71),Z3962,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1751,Z2396⟩,⟨⟨Z610,Z3501,Z610,Z610⟩,⟨(R (R Z1344 u25 25) u59 59),Z4030,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,Z1905,Z2691⟩,⟨⟨Z777,Z3724,Z777,Z777⟩,⟨Z1471,Z4110,Z1471,Z1471⟩,(R u121 Z2106 121),Z2815⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z3182 u61 61),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1025 u5 5),Z3910,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1613,(R (R Z2302 u41 41) u61 61)⟩,⟨⟨Z495,Z3321,Z495,Z495⟩,⟨Z1178,Z3978,Z1178,Z1178⟩,Z1800,(R Z2432 u112 112)⟩,⟨⟨(R u6 Z647 6),Z3550,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1380,Z4047,Z1380,Z1380⟩,(R u70 Z1949 70),Z2730⟩,⟨⟨Z840,Z3764,Z840,Z840⟩,⟨(R u90 Z1512 90),(R Z4126 u115 115),(R u90 Z1512 90),(R u90 Z1512 90)⟩,(R Z2164 u122 122),(R Z2853 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2888,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z919,Z3825,Z919,Z919⟩,⟨Z1541,(R Z4146 u112 112),Z1541,Z1541⟩,(R Z2220 u123 123)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3247,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1069 6),Z3930,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u65 Z1670 65),Z2340⟩,⟨⟨Z537,Z3384,Z537,Z537⟩,⟨Z1215,(R Z4000 u112 112),Z1215,Z1215⟩,Z1846,Z2613⟩,⟨⟨(R u7 Z694 7),Z3618,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R u90 Z1412 90),(R Z4082 u112 112),(R u90 Z1412 90),(R u90 Z1412 90)⟩,(R u71 Z2000 71),Z2764⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2911,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z973,Z3866,Z973,Z973⟩,⟨Z1567,Z4162,Z1567,Z1567⟩,Z2236⟩,⟨⟨(R u65 Z411 65),Z3275,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1110,Z3950,Z1110,Z1110⟩,Z1720,Z2382⟩,⟨⟨Z577,Z3439,Z577,Z577⟩,⟨(R u90 Z1306 90),Z4018,(R u90 Z1306 90),(R u90 Z1306 90)⟩,Z1883,Z2657⟩,⟨⟨(R u71 Z732 71),Z3668,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R (R Z1450 u25 25) u61 61),Z4098,(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩,Z2043,(R Z2802 u114 114)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3097,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z997,Z3896,Z997,Z997⟩,Z1587,(R Z2271 u112 112)⟩,⟨⟨(R u90 Z466 90),Z3301,(R u90 Z466 90),(R u90 Z466 90)⟩,⟨(R u71 Z1152 71),(R Z3966 u114 114),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1763,Z2404⟩,⟨⟨Z618,Z3512,Z618,Z618⟩,⟨(R (R Z1348 u25 25) u59 59),Z4035,(R (R Z1348 u25 25) u59 59),(R (R Z1348 u25 25) u59 59)⟩,(R u6 Z1915 6),(R (R Z2695 u114 114) u115 115)⟩,⟨⟨(R Z791 u112 112),Z3739,(R Z791 u112 112),(R Z791 u112 112)⟩,⟨(R Z1479 u125 125),Z4114,(R Z1479 u125 125),(R Z1479 u125 125)⟩,Z2117,Z2820⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3204,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1034,Z3914,Z1034,Z1034⟩,Z1618,Z2307⟩,⟨⟨Z504,Z3333,Z504,Z504⟩,⟨Z1187,Z3982,Z1187,Z1187⟩,Z1806,Z2446⟩,⟨⟨(R u6 Z653 6),Z3577,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1384,Z4066,Z1384,Z1384⟩,Z1958,Z2738⟩,⟨⟨(R Z866 u26 26),Z3782,(R Z866 u26 26),(R Z866 u26 26)⟩,⟨Z1517,Z4130,Z1517,Z1517⟩,(R Z2169 u122 122),(R Z2858 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2897,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z929,Z3829,Z929,Z929⟩,⟨Z1546,(R Z4150 u114 114),Z1546,Z1546⟩,Z2224⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R (R Z3260 u123 123) u125 125),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1079,Z3934,Z1079,Z1079⟩,(R u65 Z1679 65),Z2345⟩,⟨⟨Z551,Z3390,Z551,Z551⟩,⟨(R u121 (R u90 Z1252 90) 121),(R Z4004 u115 115),(R u121 (R u90 Z1252 90) 121),(R u121 (R u90 Z1252 90) 121)⟩,Z1850,(R Z2619 u59 59)⟩,⟨⟨(R u7 Z704 7),Z3632,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R u90 Z1416 90),Z4086,(R u90 Z1416 90),(R u90 Z1416 90)⟩,Z2005,Z2768⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z977,Z3875,Z977,Z977⟩,⟨Z1572,Z4166,Z1572,Z1572⟩,Z2242⟩,⟨⟨Z434,Z3279,Z434,Z434⟩,⟨(R u7 Z1120 7),Z3954,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1742 u114 114),Z2386⟩,⟨⟨Z584,Z3446,Z584,Z584⟩,⟨(R (R u90 Z1317 90) u122 122),Z4022,(R (R u90 Z1317 90) u122 122),(R (R u90 Z1317 90) u122 122)⟩,Z1890,Z2661⟩,⟨⟨Z746,Z3707,Z746,Z746⟩,⟨(R (R Z1454 u25 25) u61 61),Z4102,(R (R Z1454 u25 25) u61 61),(R (R Z1454 u25 25) u61 61)⟩,(R Z2062 u112 112),Z2807⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z3101 u122 122) u123 123),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1001,Z3900,Z1001,Z1001⟩,Z1601,Z2278⟩,⟨⟨Z478,(R Z3313 u112 112),Z478,Z478⟩,⟨Z1158,Z3970,Z1158,Z1158⟩,Z1774,Z2421⟩,⟨⟨(R Z627 u69 69),Z3522,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1360,Z4039,Z1360,Z1360⟩,(R u6 Z1925 6),Z2703⟩,⟨⟨(R u65 Z824 65),Z3756,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1484,Z4118,Z1484,Z1484⟩,Z2145,Z2832⟩⟩,⟨⟨⟨(R u71 Z302 71),(R (R Z3209 u122 122) u125 125),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1041,Z3918,Z1041,Z1041⟩,Z1632,Z2317⟩,⟨⟨Z512,Z3341,Z512,Z512⟩,⟨Z1193,Z3988,Z1193,Z1193⟩,Z1823,Z2457⟩,⟨⟨(R u70 Z667 70),Z3589,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1394,(R Z4070 u114 114),Z1394,Z1394⟩,(R u7 Z1968 7),(R Z2748 u125 125)⟩,⟨⟨(R u90 Z882 90),Z3787,(R u90 Z882 90),(R u90 Z882 90)⟩,⟨Z1522,(R Z4134 u115 115),Z1522,Z1522⟩,(R (R Z2194 u41 41) u59 59),Z2863⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2195390 ok2195390)
