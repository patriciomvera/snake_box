import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s2438093 : Store4 := (node (node (node (node (node (lf 1204357) (lf 8781505959783715651750) (lf 51682952798278) (lf 141304358756543)) (node (lf 84672462880915) (lf 105016045559979) (lf 69825498701911) (lf 1736711)) (node (lf 14832345243) (lf 106115691389089) (lf 7584161895) (lf 139648178307096)) (node (lf 8486285992611741450374) (lf 8560262138234951729288) (lf 61030076833839) (lf 117661166649416))) (node (node (lf 319495) (lf 8855301943827497287824) (lf 6510288921) (lf 1157564759124345056)) (node (lf 47830836387863) (lf 139100906021045) (lf 140202699612319) (lf 2064391)) (node (lf 12819095703) (lf 13624713411) (lf 132506789388489) (lf 12215287862)) (node (lf 97318121808009) (lf 5436448837) (lf 8855513644349823500462) (lf 17047388286))) (node (node (lf 1286289) (lf 12819308727) (lf 122610379350171) (lf 11275378728)) (node (lf 84122774184073) (lf 1564735) (lf 123710025179297) (lf 13422362641)) (node (lf 8265006124671624741008) (lf 8412670170696942895236) (lf 1071986469458493610) (lf 14228570166)) (node (lf 129205167038635) (lf 16040714443) (lf 141303419314353) (lf 15302656096))) (node (node (lf 1695879) (lf 4362543129) (lf 121510733455517) (lf 2064517)) (node (lf 102815008792731) (lf 140200551866551) (lf 129757943210180) (lf 2064401)) (node (lf 125906229502117) (lf 8486466157489704943750) (lf 139104396091597) (lf 126456320278586)) (node (lf 12685025453) (lf 8265082710607389065360) (lf 141304224653501) (lf 16913350762)))) (node (node (node (lf 1335431) (lf 106114751783085) (lf 122610110881991) (lf 140203773386943)) (node (lf 117108257235091) (lf 104466222637226) (lf 123710025195727) (lf 14630469639)) (node (lf 12684861589) (lf 141300197744801) (lf 7047274537) (lf 105564391079976)) (node (lf 1384489) (lf 120410416455883) (lf 132507192090799) (lf 126457259802696))) (node (node (lf 1368199) (lf 101716973625493) (lf 119311441764505) (lf 1157563658807279808)) (node (lf 118207768879251) (lf 106115557138589) (lf 9371954918371161129118) (lf 10200743953)) (node (lf 35736342749209) (lf 112713432342723) (lf 1080992019110461640) (lf 1736884)) (node (lf 128104984289417) (lf 15906480331) (lf 1974385) (lf 126458199326806))) (node (node (lf 1679517) (lf 105015642742935) (lf 999920078253801626) (lf 12885991488)) (node (lf 88520954912905) (lf 69823350956087) (lf 141302345441489) (lf 14362001425)) (node (lf 11476983971) (lf 56630151028807) (lf 132507057873125) (lf 15302311990)) (node (lf 129205167022243) (lf 8781650092566125297862) (lf 9445818464107209818288) (lf 16913268832))) (node (node (lf 927837191354318982) (lf 101717107974297) (lf 139103322218709) (lf 10201653272)) (node (lf 120409073885339) (lf 9371810785588751548590) (lf 1062977070777794724) (lf 92369177608216)) (node (lf 56628003282983) (lf 119310502125765) (lf 9298240007368016167116) (lf 139650460008506)) (node (lf 15906349229) (lf 8855446076609772716176) (lf 140754468700348) (lf 17047715966)))) (node (node (node (lf 1597603) (lf 132504104607919) (lf 1777753) (lf 141304359002305)) (node (lf 117108525703317) (lf 104466155389082) (lf 140202833862871) (lf 1867783)) (node (lf 3468267126628559306774) (lf 141300197695649) (lf 62129453998121) (lf 119858042454056)) (node (lf 3837174995301750308872) (lf 129207314784459) (lf 140203907735759) (lf 14363033686))) (node (node (lf 110512261243017) (lf 101167217803412) (lf 123709622493385) (lf 3162383)) (node (lf 6715326495144419672198) (lf 139100905971885) (lf 436900847076180048) (lf 1474577)) (node (lf 123708011454623) (lf 125907840311491) (lf 1080992018976014504) (lf 1867956)) (node (lf 8560118005452542083208) (lf 14832738501) (lf 508966138500743216) (lf 139652339056726))) (node (node (lf 385041) (lf 35737953558569) (lf 122060489179290) (lf 14630821978)) (node (lf 119309428007061) (lf 106115691405471) (lf 9445746397716005191840) (lf 15033573472)) (node (lf 99517145063587) (lf 127007083520195) (lf 139104127639781) (lf 16912924726)) (node (lf 1053944578930204834) (lf 114912858317001) (lf 2089175) (lf 16107995248))) (node (node (lf 663569) (lf 106115288703129) (lf 139103053717709) (lf 1474695)) (node (lf 120409073868947) (lf 9371806279240076607646) (lf 57181517430822) (lf 105563317338136)) (node (lf 127004935774371) (lf 119310502125705) (lf 9298226494919463764140) (lf 123158187999296)) (node (lf 12819243183) (lf 121510330671253) (lf 69826438225983) (lf 12819243183)))) (node (node (node (lf 1351813) (lf 132504104607913) (lf 5973401673) (lf 141304224686305)) (node (lf 7822122132367603810436) (lf 106115557187741) (lf 122610245099727) (lf 15704342535)) (node (lf 14966595743) (lf 9445602264933595480224) (lf 128108608659625) (lf 128654135607336)) (node (lf 128104447402149) (lf 129207314768067) (lf 140203773485263) (lf 15436775526))) (node (node (lf 237585) (lf 34088619008038) (lf 1008925627905540248) (lf 3342673)) (node (lf 1253401) (lf 9298023808194401697948) (lf 141302345490653) (lf 12482723857)) (node (lf 123708011454617) (lf 125908377215173) (lf 130307900137643) (lf 2064564)) (node (lf 102816082665643) (lf 14027448523) (lf 132507192074417) (lf 128657491050586))) (node (node (lf 1433745) (lf 3825655849) (lf 139103322218715) (lf 15435874309)) (node (lf 7969822186296669536392) (lf 140200686117039) (lf 130307766132933) (lf 15436226662)) (node (lf 125906229436579) (lf 127007486173379) (lf 139104127639725) (lf 117660227125306)) (node (lf 11611234469) (lf 123709085556937) (lf 1761463) (lf 131956831289446))) (node (node (lf 1712273) (lf 833265998702641304) (lf 9298167940976408625308) (lf 12885426183)) (node (lf 981886983818403986) (lf 292766964886405152) (lf 16040911015) (lf 119856968712216)) (node (lf 100617059360931) (lf 128106595131529) (lf 69826572574827) (lf 131954281152576)) (node (lf 16040452267) (lf 118761551593620) (lf 17249067247) (lf 16040452267))))) (node (node (node (node (lf 1335429) (lf 62126769446953) (lf 51682952798230) (lf 17114718431)) (node (lf 1220629) (lf 105016045559963) (lf 69825364451415) (lf 1736839)) (node (lf 10805813397) (lf 141300197744825) (lf 62129454243913) (lf 12080971816)) (node (lf 8486322021408760414342) (lf 8560262142083443769480) (lf 132507192090855) (lf 119860189937736))) (node (node (lf 581639) (lf 8855301943827363070096) (lf 5973286937) (lf 1157564759124345024)) (node (lf 47832447000599) (lf 139100906021037) (lf 9371954918371161194702) (lf 2064519)) (node (lf 14966579351) (lf 13624729795) (lf 132506789388457) (lf 12483723322)) (node (lf 128104984289445) (lf 14027432139) (lf 9372026984762365821102) (lf 119861129461846))) (node (node (lf 1417361) (lf 101717107859607) (lf 121510733373595) (lf 1474693)) (node (lf 119307280507029) (lf 35738356244535) (lf 141302345490641) (lf 13422960712)) (node (lf 8265006124671490523280) (lf 8412670172895966150788) (lf 129758144315562) (lf 117659958689846)) (node (lf 102816082649251) (lf 14966972615) (lf 9445818464107210014928) (lf 126458870415456))) (node (node (lf 1433759) (lf 3825541145) (lf 139103053766861) (lf 17046741118)) (node (lf 120407194837147) (lf 140200551866543) (lf 129757943210148) (lf 2064529)) (node (lf 6641602578041397330052) (lf 3837319128084159971396) (lf 139104396091565) (lf 128655343566906)) (node (lf 15906250925) (lf 8855378520966094717072) (lf 141304224522429) (lf 139653681234026)))) (node (node (node (lf 1597575) (lf 132503030849709) (lf 14967054551) (lf 1153061708313116862)) (node (lf 117108525670547) (lf 104466222637210) (lf 140202833862875) (lf 14630838362)) (node (lf 14832345237) (lf 141300197728433) (lf 57731273269289) (lf 109962437656616)) (node (lf 3837174995301750325284) (lf 129206509478091) (lf 140203907735783) (lf 131954818023496))) (node (node (lf 1630343) (lf 103915996881045) (lf 123709622509769) (lf 3219847)) (node (lf 100615985504407) (lf 139101174472885) (lf 9371954918370892693662) (lf 10201735192)) (node (lf 53330676293657) (lf 117111478853827) (lf 1080992019110461608) (lf 14362771542)) (node (lf 6789194545579406164104) (lf 14027432133) (lf 508967238281003088) (lf 128657222615126))) (node (node (lf 1679533) (lf 12819292327) (lf 122060556427418) (lf 13422862408)) (node (lf 101715631349909) (lf 69823216705591) (lf 123709622460577) (lf 14362484822)) (node (lf 93469629776035) (lf 56630687899719) (lf 139104396091627) (lf 126456051843126)) (node (lf 837765199746654370) (lf 53331750412361) (lf 9445818464106941382832) (lf 139653010145376))) (node (node (lf 139273) (lf 106115288719529) (lf 123709890928797) (lf 11274616839)) (node (lf 102815008776339) (lf 9371810785588751548574) (lf 1892455) (lf 12080840728)) (node (lf 56628540153895) (lf 128106595147973) (lf 9298240007368016167084) (lf 14228652096)) (node (lf 8707709976289488486564) (lf 121510599237829) (lf 139104060407996) (lf 8707709976289488486564)))) (node (node (node (lf 873787397950718084) (lf 106114751766697) (lf 53332287348809) (lf 141304358904033)) (node (lf 117110136316053) (lf 1548349) (lf 123710025162911) (lf 1867911)) (node (lf 10805829787) (lf 7121298999747529801888) (lf 7047028777) (lf 123156577386536)) (node (lf 97318121824421) (lf 120410416439491) (lf 140203907735727) (lf 14631469146))) (node (node (lf 6198790635083801870468) (lf 103366241058964) (lf 123709622493337) (lf 3211535)) (node (lf 7895918115861830975622) (lf 139100905971869) (lf 436900847076180000) (lf 1474705)) (node (lf 106113677893785) (lf 125908377182403) (lf 1925227) (lf 15436513382)) (node (lf 8560118009301034123400) (lf 15906480325) (lf 141303419363565) (lf 123159932829786))) (node (node (lf 647185) (lf 35737953558553) (lf 1810525) (lf 15033475168)) (node (lf 6789122479188201341064) (lf 140200686117051) (lf 9445746397716005126304) (lf 1867793)) (node (lf 125905424130211) (lf 118211393167559) (lf 130307900350669) (lf 139650191573046)) (node (lf 1053944579064422562) (lf 123709085573321) (lf 2089143) (lf 2064612))) (node (node (lf 1187977) (lf 101716973658265) (lf 139103053717661) (lf 12214255623)) (node (lf 837756402579759250) (lf 1581121) (lf 16040927463) (lf 109961363914776)) (node (lf 100617059377319) (lf 119311039013061) (lf 9298240007367613317292) (lf 15302393920)) (node (lf 16040468655) (lf 120960776315076) (lf 8523726942) (lf 16040468655)))) (node (node (node (lf 1613957) (lf 7084346957107568115856) (lf 48934106505241) (lf 141304224686273)) (node (lf 7822230220957683957892) (lf 139101174472891) (lf 140202699612375) (lf 15704580202)) (node (lf 10671579287) (lf 9445602264933327044768) (lf 132506789404873) (lf 131952670539816)) (node (lf 101716705222823) (lf 981897982156300482) (lf 140203773485231) (lf 15705210986))) (node (node (lf 368657) (lf 34088619008022) (lf 1008925627771322520) (lf 3187075)) (node (lf 3246879176145877778452) (lf 9298023808194401632412) (lf 123710025212065) (lf 12483436602)) (node (lf 7084274890716363292816) (lf 125908377247941) (lf 131407411765419) (lf 17047126142)) (node (lf 129204361732267) (lf 16040730831) (lf 132507191877809) (lf 131956025983066))) (node (node (lf 1695889) (lf 3825655833) (lf 123709890977949) (lf 15436128358)) (node (lf 7969822190145161576584) (lf 140200686117023) (lf 130307766132901) (lf 15704662122)) (node (lf 99517413531813) (lf 127008023044291) (lf 139104396091621) (lf 119859250413626)) (node (lf 12684992683) (lf 132505178579145) (lf 139653413519542) (lf 16913317990))) (node (node (lf 10134659219) (lf 864792845495894168) (lf 1826911) (lf 12886007872)) (node (lf 10805813403) (lf 106115691421881) (lf 15503777959) (lf 123155503644696)) (node (lf 127005338427555) (lf 8560262142083443769540) (lf 69826572574823) (lf 16913006656)) (node (lf 12819226791) (lf 120960574849172) (lf 17249067231) (lf 12819226791))))) (node (node (node (node (lf 1597573) (lf 91882494649641645491191824) (lf 48384350666774) (lf 17114718399)) (node (lf 86321931657363) (lf 103916399583387) (lf 52232909938719) (lf 14362001415)) (node (lf 12684894365) (lf 106115691323553) (lf 62129454243881) (lf 100066832859176)) (node (lf 8486322024707362447494) (lf 8560262142083443753096) (lf 140203907735787) (lf 123158724870216))) (node (node (lf 1122439) (lf 103916265447589) (lf 123709622509781) (lf 1157564759124213952)) (node (lf 87421443301523) (lf 139100906021021) (lf 8265145767599913156766) (lf 17046683655)) (node (lf 14966841503) (lf 111063963566275) (lf 128108474212521) (lf 12886376512)) (node (lf 101716168319113) (lf 13758980293) (lf 9372026984762097385646) (lf 123159664394326))) (node (node (lf 1679505) (lf 12416639143) (lf 122610245001371) (lf 12214902838)) (node (lf 119307280507017) (lf 35738356244511) (lf 123710025113761) (lf 1736721)) (node (lf 11208532131) (lf 8412670172896167501956) (lf 130857655943338) (lf 119858981978166)) (node (lf 129204361715875) (lf 16040714439) (lf 9445818464107210014896) (lf 128657893703776))) (node (node (lf 1695903) (lf 106115288719541) (lf 139103053766813) (lf 1187975)) (node (lf 102814874558611) (lf 140200551866527) (lf 127558718357668) (lf 17046683665)) (node (lf 8412490009117514285188) (lf 3837319124235667931144) (lf 139104127590605) (lf 131953878499386)) (node (lf 12684992677) (lf 8855446076609906966672) (lf 140754468831452) (lf 16913399920)))) (node (node (node (lf 1335443) (lf 106114751783081) (lf 14564384919) (lf 141304359002353)) (node (lf 117110136283283) (lf 855787295844155546) (lf 123710025195679) (lf 15033171975)) (node (lf 14832607389) (lf 141300197728417) (lf 7584161865) (lf 14228455464)) (node (lf 3837174991453258285064) (lf 120410282221763) (lf 132507192058063) (lf 16913072200))) (node (node (lf 1122313) (lf 103366442524836) (lf 123709622509721) (lf 3350935)) (node (lf 118208171548823) (lf 139101174472877) (lf 9371950412022486253726) (lf 11274616849)) (node (lf 106113677910169) (lf 125907571876035) (lf 1049465172316979368) (lf 14631207002)) (node (lf 8560118009301034123428) (lf 14832771277) (lf 508967238281003056) (lf 131955757547606))) (node (node (lf 918828892453732484) (lf 855785096552431766) (lf 999920078253801626) (lf 1736837)) (node (lf 119307817394325) (lf 106115691405495) (lf 9445746397716005191888) (lf 14630920282)) (node (lf 1351717) (lf 113812943986883) (lf 132507057873101) (lf 128655075131446)) (node (lf 1053937981860438178) (lf 62128917192777) (lf 9445818463007429755056) (lf 15436906598))) (node (node (lf 270353) (lf 106115288719513) (lf 139103322218701) (lf 11275395112)) (node (lf 120407194820755) (lf 9371810785588751483038) (lf 60480119693382) (lf 100065759117336)) (node (lf 96218610196643) (lf 110514274869385) (lf 8855504637150434525356) (lf 117660629778496)) (node (lf 11879702699) (lf 121510599237781) (lf 1153060608667254972) (lf 11879702699)))) (node (node (node (lf 1122437) (lf 132503030833321) (lf 6510288983) (lf 141304358904001)) (node (lf 117110136348821) (lf 106115557187765) (lf 140202833862863) (lf 15435874311)) (node (lf 10805829783) (lf 9445602264933595545776) (lf 132506789404901) (lf 15302197288)) (node (lf 101716168335525) (lf 129206509461699) (lf 131407411994831) (lf 15034122336))) (node (node (lf 7379382255801213173892) (lf 846777897163456660) (lf 119311307448473) (lf 3326223)) (node (lf 7896026205551489900678) (lf 7084401006900703232156) (lf 436900846807679008) (lf 12214255633)) (node (lf 123705863938201) (lf 117111747322053) (lf 131407546245323) (lf 15704948842)) (node (lf 8560118009301034107016) (lf 15906611405) (lf 141303419363561) (lf 15302606938))) (node (node (lf 9961593105864873607174) (lf 4362543159) (lf 123709890978005) (lf 1867781)) (node (lf 7969714099905612644488) (lf 106115691372719) (lf 9445746397715736690848) (lf 1867921)) (node (lf 99517413499043) (lf 127007486189767) (lf 130307900350637) (lf 105565599039546)) (node (lf 3288703013) (lf 132505178595529) (lf 1892567) (lf 17047519358))) (node (node (lf 1319057) (lf 106115288604825) (lf 8265136760400524181660) (lf 12214919222)) (node (lf 981871590655615122) (lf 292768064666533936) (lf 15638257831) (lf 14228324376)) (node (lf 127005338443943) (lf 128107132035269) (lf 1957999) (lf 126456722931776)) (node (lf 11745452199) (lf 990910679573102740) (lf 8523726910) (lf 11745452199)))) (node (node (node (lf 73735) (lf 8855234388183685070992) (lf 5973401625) (lf 141304224555201)) (node (lf 1237015) (lf 103916399665325) (lf 122610245099679) (lf 16107044871)) (node (lf 12819095707) (lf 9445602263833815416992) (lf 132506789404841) (lf 16912810024)) (node (lf 128104984289447) (lf 1053955576194228418) (lf 9372026984762366017742) (lf 16107864176))) (node (node (lf 630801) (lf 30790016876566) (lf 1794139) (lf 1187973)) (node (lf 3246879176145877778440) (lf 9298010295745849426076) (lf 123710025179345) (lf 12885426193)) (node (lf 8264866511433774596240) (lf 7822338331541218279556) (lf 130857723322570) (lf 102266795671606)) (node (lf 102815948431523) (lf 13893198023) (lf 141303419347177) (lf 16913219674))) (node (node (lf 1302663) (lf 35737953443865) (lf 121510733455565) (lf 15704563818)) (node (lf 7969822190145161560200) (lf 105015911309487) (lf 128108474179749) (lf 16107044881)) (node (lf 125905692598437) (lf 7896134315035445444742) (lf 132507057823949) (lf 123157785346106)) (node (lf 15906218155) (lf 132506252353741) (lf 6980042808) (lf 139653412798566))) (node (node (lf 10403094675) (lf 864792845361676440) (lf 53332690034775) (lf 13422362631)) (node (lf 10537361557) (lf 141300197744829) (lf 1071984270166769830) (lf 15302066200)) (node (lf 127005875298467) (lf 7969930299079227113608) (lf 69826438324327) (lf 139650862661696)) (node (lf 16040452263) (lf 990910679573102740) (lf 17249067199) (lf 16040452263))))) (node (node (node (node (lf 1204359) (lf 97318524526761) (lf 423386749323493398) (lf 17114587327)) (node (lf 99516071190675) (lf 105015911211163) (lf 123710025195735) (lf 14362402902)) (node (lf 14832378013) (lf 141300197744817) (lf 7047274569) (lf 102265856147496)) (node (lf 8486322024707295297670) (lf 113813212455107) (lf 132507192090831) (lf 15302459464))) (node (node (lf 1237127) (lf 103916265447573) (lf 119311441764553) (lf 1157564758318907584)) (node (lf 100615582834835) (lf 106115557138605) (lf 9371954918371161194654) (lf 17046757502)) (node (lf 8191210140627843104918) (lf 1613893) (lf 132506789159081) (lf 13423247432)) (node (lf 128105521225897) (lf 14832738507) (lf 9372022478413690945710) (lf 15302574166))) (node (node (lf 1417373) (lf 12416639127) (lf 122060556427466) (lf 12483338298)) (node (lf 119309428007063) (lf 69823350956091) (lf 141302345490593) (lf 1736849)) (node (lf 11476967587) (lf 1630279) (lf 1941613) (lf 123157516910646)) (node (lf 129205167055019) (lf 16040845519) (lf 8892402629997261095088) (lf 131956428636256))) (node (node (lf 1695919) (lf 101717107974313) (lf 123709890928845) (lf 10200743943)) (node (lf 120407060603027) (lf 7084410014100092207262) (lf 129757741613220) (lf 17046839422)) (node (lf 8412526040113757855876) (lf 3837319128084159971336) (lf 139104127590573) (lf 16912957498)) (node (lf 15906218149) (lf 8855446076609906933904) (lf 140754468831420) (lf 139654083887216)))) (node (node (node (lf 1597587) (lf 132503030849705) (lf 999917878962077846) (lf 141304359002337)) (node (lf 99516339658901) (lf 103366643761306) (lf 123710025162959) (lf 15033491552)) (node (lf 8117414157133615939732) (lf 141300197695665) (lf 7584161833) (lf 117659019165736)) (node (lf 3837174995301750325256) (lf 129206375243971) (lf 132507192058031) (lf 139651399532616))) (node (node (lf 40134926082057) (lf 103366442524820) (lf 119311441666201) (lf 3195149)) (node (lf 118209782161559) (lf 139101174472861) (lf 1843297) (lf 11275477032)) (node (lf 123705863954585) (lf 117111747289283) (lf 1080992019110232232) (lf 15033860192)) (node (lf 8560081976655523119240) (lf 15906513101) (lf 508967238012370992) (lf 16913186902))) (node (node (lf 253969) (lf 1515577) (lf 120960977551514) (lf 14362386518)) (node (lf 101715094446217) (lf 106115691405487) (lf 8302034753247350751392) (lf 15033171985)) (node (lf 95119098552483) (lf 118210990497987) (lf 132507057873069) (lf 131953610063926)) (node (lf 1053944579064430763) (lf 101553901350691461298487312) (lf 2089191) (lf 15705342058))) (node (node (lf 401425) (lf 106115288703145) (lf 139103322218653) (lf 1474567)) (node (lf 120409073901723) (lf 9371810785588483047582) (lf 60480119693350) (lf 102264782405656)) (node (lf 100616656707747) (lf 128107668906183) (lf 9298240007368015970476) (lf 119859653066816)) (node (lf 11879702695) (lf 119311307415701) (lf 2089087) (lf 11879702695)))) (node (node (node (lf 1220741) (lf 132504104607917) (lf 53332287348761) (lf 141304358772929)) (node (lf 6641530511650192507012) (lf 106115557187757) (lf 140202833862815) (lf 15436144742)) (node (lf 12819112095) (lf 9445602264933595545760) (lf 128108608659657) (lf 126455112319016)) (node (lf 92919941079177) (lf 129207314800843) (lf 131407411994799) (lf 1867988))) (node (node (lf 7379454313395251101828) (lf 1499191) (lf 1008925627905638600) (lf 3178801)) (node (lf 7896026205551422750854) (lf 9298023808194401697964) (lf 123710025212113) (lf 12215001142)) (node (lf 123708011454621) (lf 125907840344261) (lf 131407546245291) (lf 16107602032)) (node (lf 96218878664867) (lf 8707854109071898132676) (lf 132507192074449) (lf 126458467762266))) (node (node (lf 1302673) (lf 31339772715033) (lf 123709890977997) (lf 1867909)) (node (lf 7969822190145161576596) (lf 106115691372703) (lf 9445746396616225063072) (lf 15435874321)) (node (lf 125905692565667) (lf 118211393151171) (lf 139104127639757) (lf 14228602938)) (node (lf 11879686315) (lf 132506252353743) (lf 1892535) (lf 128658296356966))) (node (node (lf 1450129) (lf 864792845495992488) (lf 9298167940976811278492) (lf 12483354682)) (node (lf 981886983952629915) (lf 292768064398032928) (lf 16040911047) (lf 117657945423896)) (node (lf 127005875314855) (lf 128107668906181) (lf 62129856929895) (lf 128655746220096)) (node (lf 12819226795) (lf 120960776315028) (lf 8523595838) (lf 12819226795)))) (node (node (node (lf 188423) (lf 8855301943827497320592) (lf 6510288969) (lf 141303419248833)) (node (lf 30238650343447) (lf 103916399665309) (lf 140202699612367) (lf 16107233392)) (node (lf 14966579355) (lf 13356277955) (lf 128108608430249) (lf 139649252048936)) (node (lf 128105521160359) (lf 1053962173398221003) (lf 9372026984762366017710) (lf 2064596))) (node (node (lf 9887797121271134814212) (lf 279253966913847318) (lf 122610379350219) (lf 10201636888)) (node (lf 88520954929301) (lf 9298023808193998979228) (lf 141302345490649) (lf 12886089792)) (node (lf 8265006124671624773776) (lf 8412634141899923931268) (lf 130857723322538) (lf 105565330604086)) (node (lf 129204227498147) (lf 14966972619) (lf 141303419314385) (lf 139652607492186))) (node (node (lf 1433735) (lf 4362543145) (lf 139103053766869) (lf 16107217008)) (node (lf 50031738740763) (lf 105015911309471) (lf 130307497435301) (lf 16107315312)) (node (lf 125906229469349) (lf 8486430125394151096454) (lf 132507057823917) (lf 15302344762)) (node (lf 11879686309) (lf 132506252353737) (lf 141304224653533) (lf 131957099724906))) (node (node (lf 10403111059) (lf 1531963) (lf 69825498701915) (lf 13422878792)) (node (lf 12684861595) (lf 106115691389105) (lf 1908841) (lf 16912678936)) (node (lf 6715398561535624495238) (lf 8560226109437932765320) (lf 61030076833871) (lf 14228717640)) (node (lf 16040583343) (lf 1761367) (lf 141304358887615) (lf 16040583343))))))
set_option maxRecDepth 524288 in
private def p2438093 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x164020805b008a249c2a385df0aa213542d185a10da211d449888470d86145c1c2493186721b0c423c84711b9249e2ba86cd124e1b9c36384691261249e49a892691f3211c2ee88f90d6524d62c5840d121e01e403a80590082016c02284eb0b4a24d423a89378c1e135249ac05b0b16016427585a50b421b7c20686cd08a611a436889350d861744365847d121924d6021863d067213842738525126a058c1fc822b104924d602d80450022051c1cd85428b1715d420686cd121e01e403a858b0b0a1b9c49889338c321352483c3390d85162e2ad85750d9a01e403b89070a2a162c2e686e70c3224c6368892f88fe17ca483c40d121e01e403a805900b6169c30684d50da21acc2ad807900ee18342e685210d86107c29186af09fe23ac1558906925b057c28c84e492570b1c2fa440d91e21032494c51909c1211642286b2924f173c36c49258696101248bc51509c123c637184b388d21b1a206c4110d9a01d40398041008a1b4423a847711e2103425980d3086a093c36189170dce211c2ee491788521b2c23e84350d86114c48b841108fa17cc2ba8903124713fc2ee49218ab623aa259c4b30dce1aac1f586d10822248c21386cb08fa2482491c5d1087112ce35583eb0da21044229847f1246109c36186b300ee01d448684b30dbe04ac35f861b05560c7442b824f11561aba491c6d108fe1aac20886cb0872248603c807308020d1c1bf84ff0bba098c36a85250d5d247e30d8916923b15f42f9491b8ab6172248cc2cb0bed245e48686de91b3098c46c86ae908f13fc283850d0db2211c36f440d813a104420686cb122b11f420148ed801e03c447648fd86fa1b0a47cc25504c223f435b86ab014e024c47c49138c0614f2487c6e3121e1b1c02d805708be11a425249118b4a14f2487c5d10dc61b1c02d805708be11a4254490d879a107c258490b811a08ca057c07500e6093c12a82610d6e1aac057842901b5242620f8907916e1afa482c277012609ea481c07900ee172c2ef85c6920304ac25948ff84060bd2136c07500e602bc13680da908b01dc03a824f04aa211435f40c781a2031c04048fd80ea01cc127826111f7036c35548f980ea01cc02b8665016602dc13480dc91ef080c2d648f58af217ca46cc07700e6093c12d88d891e3011402088f091e711642f448f187da11d2477c39d088d23b61ce845091d718342f348e98c1a1792473c2c71105239624085f28b630f342d848e38afa13ba470c2650639237e13185dc817b028c05e403f807e015246ec3cd0b55236e2be88a4908f01e403b860d108d23660d981770d6d235e160828891ab0d2c20042b986420e941a142b78572011c15b485d8c36234c429856110b9234e2f485e708e62212429c2af10a523461d783ab09c1233646688cf88da15942f248cd90be17942f3846f10a5232e41a839a8ae30ed4026846f0ae123261d8833c918b0ec41a148c1918215942b388c4918f23042b18561118b208c02688c3855e17a2460c5e50bce0ab4411c465104522fe1e083b90b9522f613a813901b522ee155822e9173144c45bc25f0bb922d624784cc90fb041c1da887c9167086418a48b182da06c2457c5750be522b620885dc9157144c2ee48a98596220a453c1e50099229616485f491470b2444148a1859217da44fc15f0a46138a44ec48311370b1c2fb48998ac60ac42f348978a0213b61a584ec912b057c291854909c5215e1378856912714042ee4635852a08b2316c0550c5a18d2448c2a10bd5223e14d85e8911b1574026488b855617a2444c57b0be5221e19c84e0910b158443e4883890217da440c1fb00d121fe23d85f290fb158c026487b8af617d243cc33909c921de19a83f290eb11ec2fb487385360a2a438c2a1051521be19d886d87f621ae11584e690d3120c2fb486787ae1722432c33b0099218e24c839708a1218619783f290bf159c026485d88e2179242dc2d31029216623f85f690af086418e485588aa112a429c2ad0099214619c846907e5213e0af822c909b18442f2484b86720e12424c5510bcd211e2c585ca908b0aac18e48438c220aac2f348418762013241fc33b07de08cc154883d854e013241ac3a7106920ee27284e30766157c026483987520774026483782d613ba41ac3a90bc920ce0dc828c90631fac3f8482f821a0a2a416c28b024a112a415c0f1089520a6051823a847305ac11c48278146100a412c5f90bcd208e231804c8c670b8c148462f854a206a315c53f0a8a07a41d4804c807f18cc01f862b0c5d20862bb84ee903f0e642a1481d83ba0a2240dc5590aae013240cc397102f127c2234815852a0a2a409c2cb0be920461a683930649203e190853c90170ce4404c09307f11fc640787790e7e20243f8825904b6093c38486f10ee6202c3b5480f901e1d3c3ec82550bba13fc3f7850709c21e2c19c87fc901f2024406c24f04aa097c13087210e0a1bb43a487411017057c04982309013177427f87ef0a021434270879906721e22403c339100b057c27248038e66140439b47fb8fe61fd43fd815f10031cfc3ffc25f0e091ff63cc85010f391fee3fa825904aa057c38447f988221fac1f983390fef1fdc3d2841f0f011fde20a84190f091fd6127822d0fe71c843f8c2550e491fbe3e685010fa11fb63d384150f811fae3c884150f29) (q (ReplayFast.packedGroup 6 0x214c41a83b3089e26f41fd42eb8bd20bac2f249c19036179a4dfc3bf127526f603e8984937715e440949b98f8615ec3e349b78af6204a4dac6d70d2a00fa4d9c5130f0d26c621483f2935f139427081e702c5232e2a888cb128617924d6c16b11c526ae3a9866d0ef9232e2b385e703ca076c273853f0a860ccc1e088ca93530f341b349a7934a11cc238881b10a6179a366c6cd0016001c0048650934b17942f482af1035268e396847d0e552686392825f0e05267e38182590e4126764ce899f0f66120c3d2499f88fe12043d1499d8f961ec423e87be93370724315437386e60ddc2e34999812a0aa4117470593321c1413186ec9333096c12c86e8932f046409e49958ad6013419d84e6932707e40fe814a932307244b1853e931f258c29e498d80ce0efc2a286750395262e09180b492ff0f0c1b04949929225fa4c4c2c705961cfa4a4c5f7123225224c3c9190e9e23d43a64985823e03ca4bfc75511421cf2466c3c70b4a129e03184aa802f006400b82308947129c03284a290e716d42de853c8f0b1e1420f84230df51e163c284210de51a9e19a837c806f01cc01b46a38f82108437e4043801a07d40e58043000d1a3e34787a5083a1bea34fc69b08ee0fca34dc3f902160fca33dc90f08ba19ea34bc21d03c61a4e0eb853e8d1f105421086f68d17194c20a864e8d0f1cbc20a872a8d070124079467f89ce19c60a386708cf710fc2308675009919de118822f03ca059217ac2c304a20bd233ac53d03ba1512338c1d902c519b616182510471197e30e88cc8027197c009464f8c9e1a1a326c64d0d051926324867a8c8b191433a46618cc21a8a329c6530d1d198e33186a68cbb197434d464b8c9619fa334c6430ce118fe31f86688cb7196c34b46658cae1a4a320c6410cd9191e32386768ca31944345463d859a21ca012c63d0cc9005600a802480d307b44bf4037802a00da019c015006500d600a80348017002c0344009801201a2003c00700d1004e34f80128d0f1a1c00946838d06004a33dc67b002519d633a80128d471a8c009468f8d1e004a353c6a700251a6e34d80128cff19fc00946718ce2004a334c66900251a5e34b80128d271a4c009466d8cda004a33bc67700251a2e34580128ccb1994009405f80be004a02ec05d002500ae0158012805300a40094025804a004a030c0610025009e0138012907f006c41f487d80ea21f2463c61b118d260e2bb8896840b01bc10243cf80e20f3a4bfc07712fd2536137894c9193006c46448c5803623121f3c07907cd0d86015836086bb00ac1ae435f80560d7a1a0c01b068100de012803687d301e41f443e180f20f821f2c07907c90f8e03c83e2812f005c04b4099802e026204dc0170135087603b821c843701dc10d422180ee0882111c077044504ee03a813a828301d40a04033804a00ca0a1c075028500d60128034827b01d409e40b1804e02c2059c027016502d601380b4830b00a40c2417f805205fa05bc027016d0cf600d833c843f01dc10f41678032059a09fc075027d060e0148182830f00a40c34181805206021a1c01b06850cfe00d833e868b006c1a24165803205920b1c01902c5254603a895092770e9449d42b980360ae24c0c41d104d25fe0eb821e92fb012c15f497b8062036a4bcc397088d25de16085f492bb0d2c4ae49758b8a0eec2e64973872e165429e4971806203724b7c55b0f3d25b624185f292d714e4227496982ba138a4b3c5530a7a0e942704965823e0a2a43ec5e710fa17a24b1c54d0a9e01324b0c5470b5918c60e0828880ab18c402a495f83ba07324aec4830801256e23f88f492b300c4069495782920a224aac1d90511254e19684e092a3044c07d813c929f0e54192494d82be18d2446c33709c118ae148828901fe18aa2b5c55f111915a62b4804b0ad5252e40985f512930b1c39f49478092011c2b642eb8896111c0f480ff106a0132174c2eb00c60ba220dc0a3083610124a2c1f90399250e239847100992506236846f009924fe024804b056922060148880927b005c00d83f88c77078415a46318c7618c249dc321073924e600b8109110923f61a5847d08010d1e03c8073068e0d2c47e4937890223d249ac4550d8d24ce44f86ae9263117c371491f82be139a48dc15f0355242613a831292071b8c478c40d08be1b1a206c40d0da921161f880d48b63080c2d8423b859208ea2c5c4230bb91036371840d121e01e403a858b108a23c436f890312661484291861b09fe1b4436189090d5d23e620f88b691e323c447c86c312361b9c20686cd0082011436884751096145c49886d892371034366890f00f201d40398041008a24dc368847506720df41a385d10d9611f420a840091f31434422840d121e01e403a8041008a246c49b86110da211d435f841f11f202bc2ee491b8b5221143668453123612cc368491b8dce12bc23f891f0c4d21162c5840d0d9a243c03c80750082011422984d50da211d448d86df126a212c361850d1089212e03c80731095246e03c8077123524d627f89350db2145c361807900ea13543688845908a1b9c23f890c926b01e403a84d50da2211437389318af624ba422c07900ea135436885d10ba61b2c35b8415108a1772493c48311e9211e47a86de86c70d2c1e683628b17162c36f8575081a243c03c807500e6) (ReplayFast.packedGroup 6 0x1b1a200c24f01b6236435543478bde0ffc03c807500ae016c1a3841508321b1c36886c30daa2854256840d099d0d1e49a86d50d8e10041a58907068d24d603c807500b2015c02d847b0906120436686d1126a133a565c09307ed293e1c18a4f07092b261668ac701fa2052563c265045d2b1610c85c495870abc40d4ac185420a22508c80f14212afe39e8769135a1d8a55ec1c90a852ad6118822d02122ad255dc22d15730a7414f804c956f08c411684e309ca04241d98ab583d20132559c1c7051207fc29f4ab185160a4408681db00992abe0ff82f100ca168a556c3b5021a0132554caa908de25044428aab8546179a554c5e90bca0a944424aa790360acc2f44aa587f6137c1194aa38d6e0024003800b0c892a8622a8a5e94c32984225463f8d56002400580070c7d2a7e0848096953b15dc39a4a9b8e061ccc39087250cda1c8a420c37711910006000884094a30004528483d800220f252bc00114ad28de0008a3690bf000442f4a5d800229724e0c0011381269e00089a6914f0004453486580022192175c00105d5275600089d4939300044e449bd800226f24cac0011329232e00088ca932300044c8499b8002266a02fc00100bd263e000898e8cf7000433d405d80020172013c001004d0186000806080530004014402b800200aa43ec00110f9250e00089428ad700042b5494180022502315c0010c55258e000896291a700044694571800215c2442c00111092176000885c91830004460465f8002197a429c00110a5231e00088c6904700044114839800220e241dc00110750136000804c9037000440d462f800218ba54cc10d02020a32549c3b3067d2a464c1865a951310d404b4a87874a0e6a4ebc1e1043d235e07f80f28ca7074c0f5463588d228c2012c0010052009c54386110c3a198c3298a91004a093416085d91106193a012c001150e18443318a890026017402f86450c6a191c178802515262a544eb88d6952f042c23a83f107da0df24ebc66313ae14fa54ac1d903952a4e1558a910459235e4dd865c804b2a44155822d00022a4454482ab00be00940f3822f0cca057c42f821d02060c4a31aca91150e1844331861d0ca62a2400982ab0c6a08bc000805d004a235c2f5810b15260b0444185f50c9e15ec2ea865a95270004438828901ea076441148d79506235c2bc865c95232a1c30e86531512004c127826f04e2190431f850f15192a3e0f3822c950f00041558025150e179c42f8664950f00040128047150e222a546c4210bb92a26155861b1512158c2f34a898c360aac54485e89517040c18c4a8980020094543c9430c992a16083813c923709bc48d4a838aa21992540c24f0bb92696085822e92bf00044d248d78002017c4af88d70be929fe30785e4934b18744d24a7584d6093205dc0a3017502ce08d80b28caf195c0c0493d839614fa32bc1fd14e9190e18b83130b8218822d6c44700330f1c29e4017840614142d6400384ce08c2000c6570002104400180190bb9001615082328007190c1278016800300140018001127a193253ec203079a16ba53dc2e3051129e623f88a094ef10a41fc4a7583ea14fa319c1c70c65006e2bc85f48033006c00c84ff09c929ce22f83fa9167186c45942fb84620bec1194a718942111a537c295051129b630e85e894d705cc16a824c94d3049408f828c84bb080c12e42f584060bd2533c483104d299606e80d9022a04fa531c54b0a7929861df844e84a7094c4144a5f884a0fda52ec5550aa6013252dc093045d29661a5841a94af0ac4159804c9083179c2f282b105662102453c5e70bca138c08688a694ab0d2c529c50b09e1294615182a5128601341d985e4949f0c7c1b04a4d82020a3a525c1dd051d2926145829103b60afa523c28b03b60a42522c113099d290e0af84e29483046409d4a3f8da200240038652947b09c431a40b1823602c2432c3f707f20434432483d933220f251dc4db09ba0eda51cc335141128de004800b004d22d61eb88b4946b0cec48b4a3387ba135a518c6190bc928be10b85c8945b11a422a87bc945714142bd8a2294530ee41f14a2783d20ad2512c45507ed287e23785e8934b26942378a1e944701c403785ae943b01d403c890309a5217e2b2885e9437286c2a880190036139a487ca1d00ea01e448784d6944311a41fb4a1f934a27041568940943b01d403c84d494372124157865e943310ac4284a178862285622a89de84bb097409582f694270c84508c3a5067d283e4d483fa941b145c4434a0b8672282621383f2940f10a41fb4a0588be0fda501c45f13bd28061d2844e93ff0ce41fc49fd8bb21a124fdc5d90d9127e61de839c93e327c422349f78a9213824fac4e70ce2150a4f9c5150ab6138a4f8c11f089d26a607e807d012d0076011801d135219f24f7c5510bd527b62a884e693d710d44ef49e987460f824f3c6b3000e002c004866893cb041c06e49e3801219024f0c33909d1277e19c83f293bb0ccc1f949bd88be17942f489bd05d5276e39b857b0e65276639a85790e6d275e2ba881293ab17a42f385671045274e3e385790f8927460a481ca939f1df41618752832301ac0378190939b15ec3ba49cb837e14fa4e4c00b000e00a24e3c02f031d270e2a489c2938b155427349c38a2a138a423c5510ab6211c36d49bd855e))) (q (ReplayFast.packedGroup 6 0x1bc412a86ec8e7f098412d873e9483135c52084cc9657234c58f8b298bce17942388a56964f0aac11685e71116079c1da856c964b054c2724b2382a208b2590c5e90bca2c7e2b08a56838b07140044b1d88d229fa58dc7f70bb92c660be816f0a5d2c5e42f85ea962b16fc2684b13851e047407a4b1185320a5c0264b0f8bd62c361528b0b85460132584c5e90bca0a9442f48798a4a21e2583c22d120a08ca554c61915512c16241884a960703d4026811d05462c060de828895b7022456d4ac38e2a14243e6404180822b0a556c04115592ac60208ab0956b010455a4abb80822aea554c04115512ade0208ab692bf01044af400180820002528c04114a120f6020883c94af010452b485f8082217a52ec04114b9270602089c0934f01044d34a1b8082286a453c041114d2196020886485d7010417549d5808227524dec041137926560208994919701044654991808226424cdc0411335263e020898e8013010400440078082001a005c0410015250e02089428ad701042b5494180822502315c0410c55258e02089629273010449c48d38082234a2b8c0410ae12216020888490bb010442e48c18082230232fc0410cbd214e0208852918f010446348238082208a41fc041107d20e602088389077010441d4033808200ca01ac04100690136020804c9037010440d462f808218ba2a0c54b0a812bfe020846108ba013257ec261083a1772492c41912492bee0f3823295f301044a1856e95ef01040af8a4309ca0ecc55a4af58fce0b243bc4ab980822ae2579c1e903ce08d2577c041103614fa575c041009a208c1c6844693c7010400589e292cb09842ee43cb824a25921a4c34907960d9a56bc04108ce11ac026418b829a062a569c5430a7a07e40e54aa780820024003800b0c8d2a76302853c952b0104231846514ae2702535c041154e1792529c0410672277c27084e50d360ed40f3804c946f05ac5294a35877a0c8c1cd49e980220e540e649d180820e44026845b01c6112a4e4c15313251b4608d86d0936b040c09d498d824a24ce08e844a920703a414748f18afa1cd2440c25b0e41211e10585c88dcf049426946e38242020236fc3b913d11b6e052805c8db305c40d846d582420b9a368c07f01e51b2e0208007146d1b1e39b8a9d0e650e8e1dc83a307c91b0e15c8451088e04041d884788d7f0104004800b000e19821b0c3610d6f0e041c183ab06851ace01881b48d5f07f402bc04100ad167e02080fd009916762ce80670b3d1aae21089008cb319644da46498aba28d21a3c3c7131909b62be85f4825709ac53540bb884a2882059c1f513a102c60a38a94815f01fc058407780820024003800b0cb501ce0208009000e002c324405b80fe02ca02cc0411101015e00489c88083016c02c80570082279a022c33907f5010602280730d5e010412f86be8083011403986af04b21adc56980410d8601cc35780af0d96011413186ab068e10d43634073808a093c02086c30daa01dc039815f0a4a06d2057c04500821b0c12c82630d6e1aac217826c808b011449180410d861b5405d80450bba1b5427084e5015e057c42386de81770ce43634075825602ea022c0750da2108456b86aa8083010436a8045015e016402b805b09fe144c3578a4313cd010603a86d100821afc20f8045015e1b542ee825f12661aca206c6270bc90116371840d008a01d4020862712061792206c0450b9e01d4368841f0082174c3f8404580ea1b4402086bf0dbe2bac36d841f0a1a103402286cb0b9e260c36c440d8dbe143457586db081a1b9a020c6e300821acc4788ace80831b9c02080af15d61b7c36d850d081b15e457740418d661b8c36382ab081a17b430d80410dbd2bc630d85e680831b5415589ef00812bbe03a86d10a8e02bc46e86de95db024c1fd4aeb8daa15443714ae984b21772573c00d012d02be36a855b0dc501162ee80af0d8d0106481884d0dce01d4368805900ae010402d80450db623d423f847b0d9a112c22385eb073a0a6c00780f295cb024c571c27304612b860af8adf84de08b256ec14702c92b6e21a83f695b3072429f4ad78822240c56586c695ab024c1194ad38ba61b9a568c273086a024c4b84acf8c22222a566c27114b528760078096942b11ec22549358a961792487c5a50a7d01d603a86e2908f143c357423f84aa08fa35dc159046512ce04c8232880315e4495407580ea183c30c86ba80f30e6422340758daa1004373893500f201d425984d308f6211a200c5cf080212cc03c807509a611ec48786d910961b0c21886c6926b12cc2f246bb80ea12cc03c86bb08f6133c208861d0d7e1b7c3638433126a1aaa35dc61d0d7e1b9c25986df00b2015c02d86d5142a0b1c35d88f50db627bc15089e6942b17dc373493584c21774363850d08621b0a498c60f0bd1103622f840c91f703c414748d987f601f4225484b88322352256c0f1089d1006365849114390d1e1a386d90802106436386c30daa145c4254401868e1b6446c809d080213fc36a85190d5e177403a807311f5100646c809d095a1b0c1a386d908021774371850d0a261b5435986df0d5e156c521440180ea01cc20048d98d8e2364498840c91b32364201490789022432256c4ad0da923ee127826311f5236603c807508f6120426786d0895b0d1c36c85171096) (q (ReplayFast.packedGroup 6 0x2f941608be305d20bb4033893b17b211ec5f385e5089e2ec42ec84ab097e28145c34be797ca2f8c1768067127605f40f881f705d22eb426e8be706660cec02f8bed0482113c11880e717d52fb6046808b17d70adc5f4c1eb00992f9e5ec847b17c60b045c34bd997ca2f8c5ec82ec97c7181c5f14be580ca24ec3614be38ba6112c223811d1276019c173427d81aa09f25e0c47b09322f8a5d6cbc102fa2e040788be1088e0a0c2f5898d05822f945d64a5582d629525f2c2e3102e1afa5f0c93b064201825e0cbc1131a1f4c2f58b810bca2ec417e8a0506ee284c2238601097e0bb45f082e897bf2f7c22448f191e21cca5f1c5f716a12f860338bc697bf2ec41fb4bdd97622e025edc4bd097e17225ecc06717af24ec223435d863e0d725eac7e10afa1f6a5e9c273045d2f461ba83ab07c12f3e0038012904305ac4104bcd8ed609543a04bcb889e1a0e00580070d060d0a5e4c8d70bd52f0615c87d3088e2f045df4bc78bb212aa5e0c6010bc92ec603e8bb08497012402582ba82fb05f44c6800904962f1c5de8bc0978f13745e34bc1849605f44c6800905c624ec5df8446849705f44c6800903ee016412584dd02951026204835c84972ef4031824b002200345c080f3176201245d9833e849705f4008824b178213745e18bc7001203bc092844912760e440e4833d0a7e145c29085a4978f07ec5e2c1c302952f0e17182e500112f06125817d0572111c092800905c62efe1608bad88f617dc3ea424b82fa2eb426e824b12762ef40048125177a24cc00447a98bee17d45c7857b0f512ef60ff81f70a7d092e1258bbf024a2ef25dfc44901c62ef6004805903ee052a5d6c01106860ae4024824b84961b0e092811d0891092e0068bac82fb1b0c0be824b06ee01940068a6117620fda5ddcbb7012a05540264bb181fa03ca125c0650d86019c5d882f1001a2eec26e85d7177a12641df83c70a7a298412580f3008e073a5dec97900ca019c17885d7001a298407985d9008e073c1254bbb80ca1b0c008800d067e01240798a60976305f4361806700ca003424f8819088e29841c480f3008e03f407f80fb039e2ec45d9c37707ed2ec6008833f09ba2ec42e7852f0296174c2fe819f033a0c741734bb18a4614545d7c14b0ba606120bec6c300ce019400884ff175e05f41c4833d0a4a2ec45dd82ec976317445d88a7f0f3d2ec63f5879f0bd6295c4268ba282fb1b0c5d7806500ce205c17882ed09ba2ec40be83c70a7a2ecc19b8bbb8f3e2ee642985ea976f2cc45dac26504592ece008833d16322eca0bec17d00ce0194008800d0bb211340798049008e03fc07d833d06ee0dd429284cf043a17ac3f58621063a1e6412788930fc905f626e8067002225cc28b817d067a2ece0a5804b039d2ec603286c3102e2ebc008800d0582148419e804901e6113423d8b86975f1b0c03282b9001a00441a18049175b03cc2274b998bd60bf42f24b878bee1e82361c0670d8629841438b9909ba148c28a8b8697570c0c17f85c897531c142ee4ba78f9e15f43e64ba58c2613325d1c9a10bb9092e0a5824b0bb52e860338065045a08cc04c8a3d04d20bba5cfc7e90f5e12043e44b9b97361e9a3d4c7c309021ea25c7c7e70f5a12043e34b878296092c0c248e38fd21f8447187da8d871b0c0328b9909ba2e3c530833906760a1c14180e90296013427a8b19170e07ac109852e971f1b0c5c78489173a1e7a5c7cb8f0f3d2e665cc8a60973b17ac2f2829b0c4d2e6e24087c097330a0c5cbc5eb0fa52e56116823304e602625c9c8910fa52e4627a814a8d87127c3618b8f971e0e245874b8f889a0a0c2f546c38d8613745c78a6106720cec143828301d2173c297814b009a06740f54b8f8d86137424f82e100ce173c5c78525030a052c143844a971f004419e83a5088d2e363f287af0f1a1f6c4c187e097171ccc39587370e6a260c39346c38d860a0c53046c3893e17f42e7852b0a520dd45c58377099a1b0a5c5ca61066a0a1c074804d029e07ac0ce814a971301341c8898e92072ae44814b8783f60bba08dc11b00fe02da5c2c04900960af250fc521110d197e0af826f046913be30e8a1f0cbd05a60b4858109dd2d460048b509467187c5194b8385aa0c6a5c0ca611276113a5bfc45f13aa17942a8885f01fe04245beca61089e24ec1fd4b7b8b92170c0f681d70a46086a59ac04d16622cd236cc1510db12de62918af696ef10c45b34b75933e17722d8c50d0b612dce37685dc96e310a45654b6f82b608d25b6c09314ed23fe12f88fe96d707ec0bf4b698c1a2caa5b3c51714a52d962138a5296c721342f482af10bd2d8601a81aa96bf05cc12644b9897e12e41f94b5d8b161baa1adc35b00552d6e2898b59883e177226bc4d7091e0f8a5abc2cd05152d560f885c8969b098c5a64b53820604f25a8c0070016198a5a7c42311bd2d36289858a9697002c00380090c9d2d26287871689ab26d426a84d3084a042c04c4b47836606c40ef821e968b013419d83f296871e142ee4b4183be087259fc43315ae0fda59ec161156a139a59dc353081d2ce63ee871f0e7624b43ea49d1891a2742107c589041e171a59bc1ef04392cd6047822e966717042de81ea96630aa4153804c965f112c22380e907220132318c2a30c612cb623489308e7f099c55a46ed8e7e) (ReplayFast.packedGroup 6 0xa060be825d118a232426e852105020c1c17442fb977a070429f8543072e1692174c7290762305455d847900020c0c313428182fa0974462879f10460a8c2fe89d484bb05f41748bbd05020972178cbe50e750a0600882fb068e0494005425d82fa09741748bbd0502115430481250cf60bc41e38bc6850305f412e82e905022ef446485170a42210418382fc908310fc29e83c70b491b561f588408c1309741748281177a13740be82fd07e2117c609893285fb13741d888c910820dac28b852105fa0bc4090840f0bb50bf63948bb7182a189c17e425d85d205f412e843f0c1214f212ec17d04ba1154183c4590f3d09760be82e905f6097422f873902fa0ba417d825d15fe0fc414083390762174c2e783070a5e302454e430785020ba426e85850a7e076c119425d85d20a0426e817d0762232442083790a4a14841838bbd0762174c12e82db181611e40808451072e279a12ec2c104ee0b9c36a811701b60972183c5fd182a0bf654a847885f7003c1cc82fc85d3307414082e90666004417d812502fa13741d88ba10f3e208c22c84ab00ce0bb40e988c110a60c1c0f54ba1983a0a0417d812502fa13741d88bf5104617645d04bf58e7205f414082e906660ec417d848708f2137460a4bf188b60132174cc1d02fa306c22f828108aa0bec09284dd07620ba4255806717c62fd417642e9983a307c0be8c1b08aa117c1f8828106720bec26e83b109322f445f8852f0bb2303c1744bf1824a2fc45ff4c1f983a05f460d845505f604942ea84ab0bae2f8a60ec60705f5306e17d812502fa0a0426e83b111921484303879f1046116460d872897430ba417888c110a60c1c5d04c1b94ae00043138bb7060e0bc45d0c1f703d50bee0be8ba105f5305e3cd8c170f413066119822d04d2026260bc26d0f313056085810d04652f9639b887b0e652f8e0328be292672fc417442fb926605f45f2845f07e20a0426e8739182a0bec1744c1588be0fc4609c739048208c2499cbe50ba624cc2e885cf02fa117c1f88281067211541d8852f131a303e39c8c099662197a4c6c7f70fe124ce0be828117ca174c40b845f07e2115426e893317a2019c5f882e692672bfc60482d9131a24ca604c81705ce07fc0f885fd0b912f9614084dd02fa0b04464884106d6145c292852118121e7c22c846517ca303a608c22d0e51303e3d487a0981b052c02f4c0987621e7c41185d31812302e30888c09813205c17381f703e207ac52b8a9a84bb1e743ca870d0dea09743b54c0784d208c2602c3c70015300e0ed8542980304846014a9d8c0a272c54e8bbd08860b9c36a8c0098070474600c08100b92ffe176862516ab07fc5aa4bfd966208ba5f2cbc10bb2103c49d812117c7019c1784bc1881e1b442284bbf8ece1d443bd87db0cda1c725d0c00f06420bf25c3c7c9082a1eba4c6c6150b2228ba499c8171276001c17e481780ca047449d8450850305f4140860188be1f4a140c17d05722314007828108a2181c5df42fd88a20a06080811d01e505f60be881705fa180426e8bbd050224cc199898d170e2ff43304b8794022ef44158b2f089601840e082830a7e07ac2dc84f30b4928063038b2f0382181429f428193de0a8c1528281009a25e61d285429267205c3008bbd05fa05f4499812517fa25e4196866092f324cc0928817177a2fac29e83c70d7d1b0e55c82328c030bf45008601131a0bf43618bc117fa205c0be8be51426113c14385428d870bf440b817d00f220ac332460185fa205c0be82b90d8612b422386010a7a0f1c00586610a860a042f5460183fe203c02f42fd902e05f417e8bbd170e0ccc4c6833b12f2180417e8b87066605f44c68817177a25e41a380070cc1196e003865a92f32ef4225897901e603fc2f58660970f205c17e8bbd02fa24cc09283470016284419b86bf0c0317945dc86009267205c5de817d00f224cc326897992f2001a508cbeb17420cf217ec81702fa2e1c4c68bc1142217ac2f28bcb05fa180630082ec94232f040be8817170e26345e58be3000e29841e38bb1176628425f1c17d102e2e1c4c68be317cb0cac3304be39426113c079804715a52846508853c9797111c2258a1317622eca5e0cbbd102d2eb63a4825b0df92e1e15c86c3170e2eb41a38446975b0ae45e54ba180962b4a5c3c1ff0a79205e5c38817140317ac14182a3054a2804026481782fa2eb45c3881706662e0407886608cb721d433146418c8a197400986411042196a40bc17d175a13745c38bff17ca0b0427f881717c60b345e08b9908f62ff45f08c0100160cc42278489050e0a0c07487eb174201340f5821316e930062fb866297832f045cc4be3902e2f945f182ee97ff019c0fb81f1127612b4227805f050603a41988be897c72f8c39c4bfd800e0efc2564be389ba2fec5fe833717c52ff65f584ad0c992fee1988be384822aea5ccc82b17c2111a40bcbe505c6205c24f800b000e193240bc2e317ca20ac5f08817001619325c3cb8717322f8a5fcc7e30f1e1f9c3ee89830f612fde598890a97eb1ce441ec265107a08b25f9c7e10ea21f6c4d6871c97e30bec39c40c5818a06aa55fc761157e1c1a5f7cbb70e712fb620c877e93b3276439d4beb874a0c8419e4be78ec215ec3b24be3970e2f945d684dd0f3e0cec5c08bb10e722f665988232970f)))) (q (q (ReplayFast.packedGroup 6 0x14bc135890f170a2a2c2ec898d072e14f44668446951701940318c430b4a112c29f812303b602cc1264a718576010c03f84dd0c1214bc4878b850c06244c4c6c52d04d6001c0b9812b041a029c5b049138c061234621844a921f2cc400183a5184d18260cf807e8c070e5c24484468a5b11140e281db0c11111629f86af181a169215dc5d7056e092c021807f09ba067c19e852f0006309c084808d072e0aec0ed8c47121d067e19c879e808701fc0218c0b0bca17ac4748a7f0ba617442fd8447074a295c2e7898d09fe0ce4292819e839f112c227849f1275067e3f58ba2833b1fcc2ee40c78f22107437a404382fa010c250807f018e073c2e7806300ca1374538844b074a044c0768c1f00ba14ec2e985d10bf2052c5d7819f033a149418d83e309a626320e7c4a100ca2f5a063c4a100ca29c422583a51276161460f404380fe05f43cf833b0672010c245844b17622a840638819151606a600380e7187e0132063c48b088e03142e78b8c818b122c309834100d31614305404380fe1e7c19c833b09ba05f40e788191226173c2e8852d0a5e01a406380070b3630fc614820d0a7e01341fb804301ce0312063c17d00fe13743cf8339039e244c2e985d10a5a173c2978069103202dc063844b0c0630bc33040c7976203cc1fb80ff01f606a421c4069903218a454580070b3630fc614853f0c1602cc1fb8069088a031621c80c7018a0202545cc450d7d244e3cf81cf10322f4403f84dd0b0a30bc29f8913089617ec2e48b7b042e08440e549138b0a14fc6178683122626520e7c07f0f3e0ce426e8b8117620fdc0e785cf0ba214bc21c8ae30e7106a613a80d303520c4a0e7c07f0f3e0ce4291803717022ec41fb84dd02fa073c24d849f08722f442e985fb0c06046c2e48b5f01fe2a2c566873896bf265410582e8951703fc07d823304ee034a0e7c3390a4600dc28a8b8117620fdc20884dd09fe111c49d83410ba6174403386150236061421c81cf027e2a040694a4582122a2a489cc3f05d11a0e02380e70c13017c0e5452d9226111a1a1cbeb1422312c00441cf9276019c02380e7039e052c5f04341927619ec24f860a85731a0c3a0407f8fa6182403f834100ca27c449d8391142617ac429837706ea179415c8627091a291422542b98fa618241a089f10572284c1bb8a050bca019449d8391094217e461043418fa618241a0852d068617ac2f28bcb097e2894613839114ae1cc21a1c3410fa618241a182b90092012c2278c2301e514b61a087d30c1201fc296852916be0cd42f28bcb177217ec3134c0f80f6009a5afc60918491a0e161876a8a5b0d043e9860912e630e45e585d50b9e12aa1a0c7d30c1201fc0be82870a5a122c24484871276113c613837906861a0c1a08049009614ac36885e50bd618742ed82b5098f099c5af4379981e12fc2f2434186860d04024804b06ee0de428f80f30da200342f285eb0bae187426382b501aa252613d86768a5b1f4c304828708f601fc29689490bf61792296c7d30c120a1c23d807f0b9e17ac2f286270556175c296873a889b03cc0e283c7089930a66258391185e14fc0dd8c28989714f40fc85429893001c004866092331d7c40987488e971d2c2bd874f12321d923a5c76112321d2a623c1bb00be05b40a54c458b3630bc02f414f829e052a621c0630b4a307a620c0630b4930fe2cd81bb0a7d30f61748c3b81da017261cc973118a0d0c15c804b0a8627c40e28ad2986f1134267811301e530b60ad822c930b188c2698113027525263ea87d784ba17ca33dc3c1127514b64c3875e80ff05f43e9860911d214b433d852700920e941a08be5089e309c2f5885d08f6261403f8949127d14b63eb852d06ee1f4c3048935118e17ac2da8c2d066a281452b8109186b0ad40ed8aee98671d54164873c9863076429f4c2f838a14fa616c2b90a79307e07180ed183e0132615c49d0bb523963be876d11ca1dc2614c04d0396022c02f4c27888e3014227452d942614b42c1853c984b0d0c15c80490096111c2278985184700345694c2188962f2c2cf807d183f272c02e4c1d976208ca60dc7af0fb623543c64c1385861d423ebc7d30c120a1c3eb83770c121e5c607cb81140a301608f8bb08faf1f4c304828708f61f5c0be8a13067e0d0422780490bd621744c286d1127e01f44a4cc0512921f52602c5d70a5a099c001819904991bce37b84190de52ffe3b382cb0ea12fee27687ae850f111c14382b897cb284c19f83b1088d2a763b382c70ef524ce2be892a8fbf1d8c16387768faf1f4c474860988be23122ffc2110b910ba600380f2850f111c5e5806512750a062fa825d84ba15ec2bc87d684bb1f642be87de82fb09740be83b105020c8418f82870c1224cc26e832d06662f944118459054627545ff800b17f60fa41748a9d0bfe0f225fdc28104ba0a1c304893309ba05f45f2882305462ffc19988c711d60bbc5fd872897ff07dc0f881ea97eb1e644c1879097cb24cc1408bc786661e7a143c3210a862ef4407828708a204946024ba1801613cc1e44a9d85c6127c005493382fa18043cb48418382150a40bc3c9001519ee2918527067d18260928816868f175c297430795721b0c0ec8155051e03c4332428182fa0a0422f83f104ba0ec418384dd0d861ce2183c17d0c020a0217ec5850a7d) (q (ReplayFast.packedGroup 6 0xdac28b85250a420d8c22f872908b21194411845f076200041588627176e0de45ec822d04e2026403d840f0932127421f8007189611ec0d387a086f32edc3f587990f3a1c34538874086c701fc021811908be2324292845909fe17443f58c0b08be09ae3b588b70e190466135807f0232010c28b88c908aa145c28a84530baa1fa43d787e50f92241c3c6426b8b9e046602183b100fe137427f81190a42148c46483f108aa1ce45ec871d0f921e3447c877a82330464021807f09ba067c464852f07e209aa15dc5d90fe509ae39c87e90006196a08cc07f02321e7c19c85d10fee13fc13585230ba60aea135c07f02321e7c19c85d1064e13fc3fb824b8fb61ebc3f287c906c61e3208cc04308aa1e7a021c07f008604642f285eb04961454135862717720aac19d872884d701fc1258519008609ac08c85e50bd613fc30e874b06762e041bc85d714ae111c49d8065176228142088b748e97146428a82930eae1e843b5879d0e1a190e16388fe8497010c135807f023217ac125833b14ae214c39d83438e461c94478892a8497092c5f58343118e1e843ab876b058e305a1a1c7a105eb097443f844684d709ac03f85190a2a010c08c85e50bd6092c27f82f50c4e2ee41d284f30a790bd62f582930bca18741a1833b14ae175c39b87230e4a1c0c17a8720868725cc5f5833d1422175c1a18049075600342468c3708220bc65e685dc84d701fc02181190bd6092c321852304d60cec17846f38af624aa178c5eb10a6295c39d87230e4a0b1c1784697913627342f946438bca17ac12584dd09fe14bc46385b510e614fc1d28beb03b6295c4ca8109140a10445d1424b86720cdc52b87288233010c03f84ff0232092c28a85230c862fcc3f446438bb2190a341c7c30eba24cc3b84643808601fc12585150a421e7c32187e90f921f6c3d7878d0902212a321c4ff09ba0cec39c8bb7088a1dec3d78afd0dfd14ee3798423083a1e02222c43315950c462fb83110fbd0d1e02b86cb04990c462be84448497092c08c804300fe0d1c0cf83110c861ce429d833b09ba182427f868316e21e145d4468397ba2a8229dc4ff0c461ce45b886ed0a762d0a321c19f0fd21a5c5f584468623067c3cf8683062118265988ade8623067c27f83110fee0aea188c19f0c1213743f487390d2e0cec41f8b3117be190c47783b9099e0c44116469788f6069e4c381a70ec51a0e28c8bf90cb71f943ed8bff10f5190e2668a2917bd18263f487670fca1dec20087e08b731b44225453b9542121c21289b509a10d1e125811900fe13741a38b811762000c39c43478c120d1a296c9cf0ed111163b082c70ee9092e08c824a8577177438e82590ea10ade3a585f28497019449d89f0834f23d43b2411980fe13740d3824b067616b408c82b70c86162435f42b7823201fc12585ad0086069c26e865b17a2233208cc52d00fe092c2d6833b0086069c28a84dd02fa11145e8853b0232307c472411993e216e42da82bb0896046415b831885770adc15d453b8a4614540318185088a27c431286970a761a0c472cc2b08951a0e076814b00b914b603f824b0b5a0cec02181a709ba14b43418bd117de233646686250d2d1a0e5f7865a8cc7131418c465b8b5a233429f8c2f0cc61a0c22588e507ee30a40398aa7058e196a472c4bf097a1a5a341c683132a06ec17446638b5a30bc29f8b510cc630a40f681bb07ee2f6c4ca80e7089523362ba858900e62a9c4958b508a5b01fc12585ad0676010c0d384dd0bb211145e88bef088a1894296869796f614fa296c5750fd223944958766888b12342258c1f022616d42db84d2849701fc0d3852117d6284429e85430b0e27c40e241a780fe13741258985034e145c28c8973121e0cec2968973088a13cc321cc2f0e722fdc330452d80fe1374021824b130a069c28c897302fa145c487833b088a14b431084f300c6307c34b452d891a112c2798c1e888b2c1c39c42bb983e038c29d8be8834f010c4c2824b00fe13740be86090a5e09ac19d85ad088a233415d8621034e176c296844b08160fdc081804d132e084c13a83148a5b2ec45038950834f190c0d383188577233429682bb089514b65d88aa10bb51116466852d12261114255498d81220fda222c4450816001c1fb8c4b011630a4026853b03e607aa489c8cd0896111400380e712251116222898c8a5b180c1f182bb0c4614b421984cc919b23342ed45ad872e16b2545c1bb150308240f546978d2e0c6408c844a94e309644494445838a111200cc397003129863ae84810eb127364e68778930b175c304824b00fe1374297844d0e71244e02681bb040e07aa296c6230896134c07d8984889b099c116424b80fe092c296851712e61134487cbeb13e20d0a15ec1e1057914b6125804300fe1824135844d86760ade598873884d72fac19e8a110a7a150c6258049001a113403285a4849709ac03f84dd09fe092c15b852d0a2e146419e890f0baa13cc3fb853f03b6013404a8a810461243e279853f03b6013404a82310fe32cfc13d452d849609ac021807f09ba1824297833d121e0adc12585db119a14b40468ae30f0a1fc2296c8d714c214b2487c2b70496180c489890e931b017c35f490f8a5a176c0468aa0919b0194621849d08950aee24385da84d7175c15d804300fe13740be8a71033e) (ReplayFast.packedGroup 6 0x10e2135c00d01e220ac046826b08ba0cf60b086c286632bfc18fc16109cd081618785210f3e010c39c8b6d0f0a13fc2ec85231751015602a863704090c3e3cf804308aa0fcc21985210a4613fc38e878d169e1bfa13ec393001509ae22883a71572081e145828f03ee07320e9c1e50519010e04d85cf0085059e00580ef08a1010e0b3898708be1e5c0b3898708be116404d82070086074c1908451001e0ec426e85150e52000446b8626840f059c4c3845f0f2e059c4c388230546117c22c84650136074c1d885150a2e27541f48beb067a189c228831f066203bc5d0409b84d6026c3cb417d8b26182a04dc09b0ba6059c135898708b2174460588310c1a0c3a04dc2070086003c0b3898708ca0c840e9845101e6018c032845910460cb400884dd04d60ec427a834504d6059c4c38459040e010c196843b086e0ec426e80110642208c007846503a61144079806500c613d408986d102fa148c01b81810bb60934329809b04f9194e52b8c188877059c1d884dd040e010c190832d130e11940e98459063e09ac5e0843b06ea1ca227ac8c710a614bc3ba82130ca5110e4c4852c87931d8c3b487610eaa236c39e437594ae2392103c16702fa261c411863102fa059c4c38823148e110c10384f5130e09ac1ba836b02ce208c15181d3076205f44128289079206e44cb44f5930e059c411820708b226ac13581d3076205f45f5833d07d20c7c22880ef0546209427a82888b3b1e541e6877e840f26ac26e826b03a6059c1d8817d130e208c2328459054627543138801136a0dac1ba88170b3a081c4cbc32d11da265a4dacbeb067a0fa4420831f0b3a11441e480ef0015081e10383c8932f26d4077899700b926d6004864c9357137413581d302ce0ec42908beb067a0c7c228810101de01344c382a313aa16fc2da84f51665261e135879e92371c340b5874090f7031c2ee484798261d9a419c585101d205e103884089eb06e440b44a78056009c207426b82ce117c3e9816708be0ccc27a42078886291a0e9c1d3093605f40b389cf104626ac4c3826b08b211944da83b10f2e003c19685d509ba14bc39482070c4e0002103c20710a607ac0fa865f04de246c04c80c90625074e4da879704d626d44e689ab065a074c2e7879d0f362fd43bf41d382ce273c22c89b504d6074c1a2c627061f000439441d3939a059c4e78459094e05f41d889ab002226d41a281d309ba208c42988c103d60c3c608434588822ac2135c9cd108e05f40b38441139e208c4d5826b130e20cc4da83b114520d1428d88c710f528a628a89cf118e26ac4e6817d02ce1104411826b130e20cc23d8311108e26d43d04833854620ca135c167139e11644da826a908f059c4e78459104626ac24f84a10c1a2f440058593108d09ae3cb87eb09fe148c463826a9423035413d49cf936a1e7a4e6c9ab02ce10fc23d880f0032312c2ba800b094226d42f987a0936b26ac0b3845f06661f4a4d5c16708820ec40be8ab10085265e0de8290930f126424e800a86631374198880196222004026498584220c6246bcb31109608cc11680e304e20262425c8d7183914c658a84ce82cf059c190800f109614c422789f1179125563bf841f0f2921ee23d87a106230c442f948738bd60cbc585484b82ce14c4448884b065e1ca2425c1670642113c0748531161617aa3a7c1b9051113ce2fb84f311ea1d3a400c1b9150117fe400825504b21c22298c167178e1f4a279c77711421d320cfc1091491059e279804302ce21cc0cf44f390e617ac39c419f833e0e945868738833f113c142854282db05b410041798b2618542ff416782ce21cc3984167808621cc26e816709ea17ac15182a5132a1ca20b3c04309e613740b38873033e1ce45ce85eb0546073c2448487091a05e20e7c44708960e94074804c833f010c27984dd02ce21cc0be81cf01de14c4223849f0bf6212c00485e502da067c2974531839e03a41d2804d037a0a24151873889e7010c5cc89bf095a21cc334416782ce010c0be84f509e617ac318853d054a0e9402644f590e61ce20b3c04310e613d4298851b0a3a284c19f8b81095a012c0b3866910f617ac1428b9090f713d43e9453189ea010c0be8955170203bc07885cf0cca14c428f8be510f62e743e9487b82e2122400489330386068c43d4531970203a42988335009a06f414482a30fa5255627a87969267212c0bd800889eb010c43984f517020cec074804d0e72244e15185ea922306f40a544f58a2e010c26e887317d612b422784f50e7217ac142814b0c991d3e57a874e919b2334009490f809a0a5c58048c583920a42439c04302fa21cc46283b107e22bfc483cab912aa1b0a47cc2951599231643988c500860fbc5c984dd06761b0a462c17d008621cc44883f70fa6023404a833b1572013414481bd0cc121ce021817d10e60ec44628ab909ba0a24145823301e2167c0de864c91df102c22348e58466034411648cd9306197243dc4f3040121ce02188910f3d212e5e2800882f300240e1814b02f2176a259c295147a12ca3e1c48b17491e0655e80610eeb14f462585a4894f019c253474b984e0fda36ac57b114916b66138b8112760de60328bb086c7312c2d6891082331da43ee89ab0e3d01fe336875080f71c343b5866d0e81010e03f84dd00861b5408c845f1192))) (q (q (ReplayFast.packedGroup 6 0x6643e98797118e117c5958ba70ee616f4448892b0ebd130e30c85ec8687044c07d813a85eb0664398420584be0984374419983320bd404d820505ea130c2be82ab15c2066417a84c30afa0d0c3a987dd0fc6231c3f3857709fe20dc38f44c383320bd404d84c3040b154410284e7055e1cea261c19905ea026c261857d02be139c42f856709661e822dcc08d07f5130e0cc84c30fce1f743f185770efa13fc38f82030afa25840cc84c30a5e0bd43a68a5708c617943138a170f4115f60cc873a8987066426182f4855f0abc3aa44c38a461c7c3be825f09fe14843c7863916b21f2a0ccc09b05ea06642a884e70afa130c0af815302ba2b4c41189ef07220134084882307f61ca2261c09b05ea06642a884e7098615f429785b90e320aac3aac161104627ba38cc5510ce2150c1c88291177116e62a8874d03ca208c2f28627142e1ca4157c1e50aa2056452b839115a5066638c82f5013606641a182af02be1134159885f09cd0d0e13282ab045a136c0b088230bd50abe38c819905ea026c27f82af10be159426d85670bb212cc55a824f04d221ea157c57d098614bc0cc825d05ea1d3452b84630bca189c50b82ad8eae24ac3b541998e32130c2be82f5055a1d54460809b05021f5c160847b0332217c2ef83428333026c3b485eb055e16e40cc84e68b7316e453a47699022208a3aac2ad0a4a130c17a809b0e52117c5bf8b8b07e6109431342ad898615f417a809b0a5e0ab442f84650fae11ec1a1c72907f603f422542ad86861f5c23d82910bd60abc156872911b21da23a6c5eb13aa116431347198e32130c2be82f501361d3442f856709661d5c12e88130e810f2612e83c88e9b09743a685eb05560f223a6c31f10451c6617a84c30e32149404d82910e520fcc39b87330e422e2c20884291126096c37543c992960f2238cc52f133e1ca450187370e661044449457d85ea081442f846501d2130c2a88a150fad130e17a809b0ab60814261857d09ce05840ac882315a627bc1c88a568afb130c17a86390ab6081446385210a46026c27f88090e9a200438c857d0f36117c2ec83448e3313fc29188c70eaa18e42ee85d9104a1c6412f8776904b0c44495868309021db23aac707116e1d523a6c74d157d20263cc845f10da17aa3a6c94b0afa1c643a6866d0eed20062ec87f689870bd42ad8205118e026c1a1855b09ce130c2f289d503ca208a31cc55b08b228c217ac2f50fd11106243842b081d0bd617a809b09fe1ce431c879f088214940af80030f1a024c37f858b04c21dec41e845d184e0ea4273444188821e7c39c809b09fe14bc50b87c90cb619a621a88088cb71bfc210830e814f029c013464188221fac404868e8c73110417a865a846b023c11a462d8cae2bfc507425784ae08f2220c09b0e7211042a484e702c20bd40ac8ad307220134259879e89ab0b2c12c82388967025441843a18c5a18e41d043cf84c61baa1d0c36506ce0e841e744418fd2148429184ff0fb61f843c68bf30afa17645fd440b88aa111204dc4d901350bd610284db05ea154c52e873901d22ae460a844f0a720a3a17ac669040a136c26c84ff0e72102c2ec82f50a4a11041da879f142e0fec049868f061d11062b78ab915760774120828885eb17642978bf905ea1cfa205c7390cd2081426d84d909fe102c29284d50c8215bc02483a9076a12b422084b28c830a540ee878111f60b441678185122219043b0800a89ab13542b783a9076a11043cf44d5853a2c1c3cf440b8e7219a410284db09b213fc297894d081615bc1d483b50fd2111c23d84f288830fcc47785da881725340258047167a0a740ee86c3049e09cc47d8289051e026407782ef00ce176c1f184d50882102c1f944d58c4613545a14781852e207217ac3a9076a0bd2334c20509b615742b587390d8602543cf465795fe112a31bc78d06961eba2dfc5910b91130e29185b5050719c429f4205840a010c2738637050616fc0a9815d104617945ce85eb054a01342618669105612e439444c3902e0e342618a3a8b7f081402184e70c6e0a0c29785bf02ae208c5ce8a170e5116fe273863702c607942f5829188be1ca2141c5230086081427386370ce22aa432b8157028a208c2f285eb0b7e16d42e082a5009a0edc1c482910506112c09284ab08160fcc39442918522080407780088caf148c102804309ce18dc4638aa90a4213fc0b181e50bd6117c4aa8ba28c6f22440b0882285f71ce455c828a840b200410280430e72139c0af81590cae0bec00c877507222ae455983cb0d7d0bee41282fb0f0219841c883970392052c0ab853f165e01342d28bbd15310bee07884791056114417d8bbd07220e5c0268637000d20961cc83250a7a0f143ba48018fd2081440087390086139c102825d12ee2092418caff07f520960ac816108f21e7c57f83fb0cc2112c223838d0b3d205e225844701d20e34026481182ba139a23cc0f11056291c145845115fe10ec08683a708f1200623d87d68ed32bfc3b1c3fb15120fca3b0c81100c11cf614b895712210c36266830d099d074e33881d302c5194e1388b348c6f0484085808089eb0024005800716961064325443b88ae2fc21f4c3970b0e14f21c9c2cf13090cc622a83f2861f177438e82630dfd0816187879f0a42010c102873906620d161f983fb0126) (ReplayFast.packedGroup 6 0xc845434aad83d22ab2359c2750d650be6036806f05f12f062a884e29767156c2f243e98a920fa25c5c55109c22e2c27142af8aa20abc271497582c2138a385c5cd12ea0f82281c70b0a16140c38d470b8f1614143854ba9956e057c0da81b1041a061a5d3c15f08992ade0ac8ab6974b120448e4b9382be2b8a5c5cbeb16fb312c5afc0b10a852cd60b5818e9657094c37d4b278b9a172c2a785a684a70b0c129409980fa03f404c49a585522692231c4631046295c0f385e683a3074458fc9d50522295a31cc6390ea92bae58f85e8954f1f942bd87e895130194620444180560184220491992321f523f1c25d0aee1f8a4e6c009179d20460ef81e1046500a60a2802880ff1d9c38e807f0ef50bae22f82ea852315944e6426d954e182a12bcb3504d9088e0518256840301e461d844a83a3208c2ef831e833b2cac0cc819d10222d7a0cecb2b033226141488831164e302c04d8a8910220bac2258447033a2df45c985fd1716178407f82b114ae139c1118aeb071205640c181d1040230f25c5c5eb10be136c5c54ba387f60dac42f8ba190d617aa5c9c8310ff22e225c8c85f0bd6139c0f282b4833b06644088b2b089620c45938a890ff20bac605809b09fe174c0ce815f09ce217c2f08b8b81fa08ca001c15f00052046595819910622c9c04d88230ace0c7c0cc8b2b10622c9c54488110ba6117c3f58b8989fe2dd2408c8230ace026c4084b8588be2022593c9850a5214ac1488b2b033213fc3cb873108be240c59385d30d462dca593c61104de2c9a5bec5d3033116de13086ea85232cac4c285b70a56154404d84e7055e19c42a1839105222d864f7844b03ca2cbe07f804c8b6f2cac2db809b0aa22cbc273815f0e5120c622c860f05d516de0cc8831165616dc5afc5f905d516de2db8b2a969f0e4429e4831965620c43cb4b3382b61132418c45f089620c403c844701c60e4440d8c1e965726143e98b33165614bc50b879e878b0f141e0832500c12cd603280630b412cae3e98525166a26145954aa788aa2a9a59ec43b13a2111a59acb330fa626143cf809b142e2cbc2974b338f3e2614599852f0fa6026c0cc84ff0ba21f243d784150e7219a41874b33930a2ccc3e9852516552cce3e98b330a4a066427f85d10f5e1f2438e84150ba62ba43a84b338fa6026c4c2852f0f3e2cbe5978aff0cae0fec22383910b3d2cbe0ae89c496572a245c641a9985e06a402f4b1588c22bfc52e8c3113892c2e1378bfc9603084c18947dd8c1a1f7257ac59305b2182a56fc69b07f6024421c4add85ca11e402e4a378abe15ac0748656930b261404d8199146e156c47488eb104607942734abf8896134c174c11301f60ba255ec16115fe0d12558c3a708a12a862c28549154128de0cc85d1130a148429187db0e3a1e343d7834b0ba628dc3a84aa788960fec08e8bb095432ef429f8a998162139a33ac3970ce912ce2a584b2952b04744044a898ba2066203ac7730f821e9c3a480750df92a063bd87c90ea21ebc03a86fe930b26143e987dd0f2d0b9e2e982e694eb164c538c009000e002c33242e780ca019c2c882e70c15292613e839c930b066430687d291f70b8c4cd805e90632f2c404c44b17620fea259c4b3104623a2259c0470b0a2bbc0ed88ea86d7011c25942f5811e2f4a143cab50466023c13d426d85b6128430540a98152009a0ccc8fb1062066417a85290f2e117c3e68731147e0dac4048627055617ac4a387cf08be2474136847b050e2e6a1b5c1990f2e0bd4294883108be1cc448186fd147e1f343e88331130a18745c0877306d609843d3841d11250a1e1608447141220e45608286947f117c2f485e50542295c1d983a9147b309c1fd480988be29ac31382ab0bd6206c2ac8808930b261402388090f2d119640d84650c5e17a2518c4210f2928a61d183e5077614f250ac72f08421baa501c463161a179a0fac1f50292061a4f1c43507e5273e0b781aa939b118c2f249b58c4e17a24d5c0911449265e40d85ea93130f042d2496b81d225ac43d48f38c3a23ca4c3c5390295261622c881b008617ac22c8a6b14ae17841ec863888830f941be440b952a29aa1b5c40b06620dac22085d9015d19d633a882492ef1f2421086fe92c307240a546f38fca1dec379876692af040c082822e927324e42f249118c3617b418e81331109240e21a8aca85eb0bd447dc1990fa916f62f485bd0bd507de0fb828a8fbb117c46989350bca221449c80ff16f916d60058a3e85eb16d417a45b788be1e5a2dac8fb106206642da85b70ebe1e5c42e889b0ee516de2a5804312061f74024804b0c7216dc5c44903904610fc42045b5906206642da48fb833220c423d85b58f2e152c021845f0896111c2f580790bca0fec1c885b50b3e307c1518bb091df117c1f9486d8a9e21b2097c12f1761236614e8c2c91af056c5ca48c781fa230650983fa8dc711e43718006916f21ec1c8854290f7240c026486d853a08540e0815b03d520f652b85e8906306643e9482595fe2cba404caff096602545d9471995721c62400c06d00de0bda3eecb0d0a9617aa3ebc00713c51da61ed83b68eab295c2f5471985160a2407487188dd318c4374474d96620b3456482890e33070402644f18046008427846e990462cba31cc391076d0cc621883308afb076456e42f585ea)) (q (ReplayFast.packedGroup 6 0x24ea062c61705a603bc07480c506e9025e08d809b02da185c22a844717fa21542e78257012e2ec439c8809074a0d0449d8b31077208bc18084d282fb1404283878a812f185c22a844710aa0b4c078860b06820f042d083f307f62fc40f9843305120a5404b416d8136046c22a844717fa173c0be819d02da2e3414b83dd07ae24ec1b581b9009905f62e7809b02362ff45c6885501de11542238613052e0f741eb839d04fa0b8c0be42978c26215422a87c309a610cc1a1416d8136046c5fe8738823717442e7816d15fe117c08d809b033a0af45c681b9979e1f4a08dc7f702da117c22e8aff0136173c08d82d3052e06e415e88f9051207643048503061d06e616989850c2a085c305859107c21e042e6411b82da117457f846103720fac1f882bd1572241c52286c3045e0b94170811b02b604fc01b8a10857b05b4104c45f0e7106e60b6845f0136173c0dc89850e721f4c51b8abd09d106e60b68aff08be117431481b905c21ce455c87d30ff61fdc49186548373026c2e7860b08f21ce455c8289037206f41e285a082db17442e78209130a05b404d844b088e231439e86150ba6046c15e85ad12760d0445f83f705fe08641828439006e034a15ec09b08960d1454a80d18c2a1f74225860b0b220ba440483fb07e6038c4d480d105791cf646285cf041226140b6809b0896111c39e85ad142619ec49d83a500ca0ee41fb8439119a2f3c18d804d0436039c2e384df109523361428208918b173c10489850136112c22380e9118a1cf21bac60b17de0dd2462ca131732073c2b5883982ae138a39ec209068a0a12325c5070f0d0dd62c88a74850b1f7439c42098ba205b404d844b088e173c10483e7050a0dd42d683a507ee10e439c856f96622b321bac5cf0136111c225816d04120f9c142819d0fa620240718bee850b0b4c41580e901de09f432580090712243a104c5cf171a026c22584470b9e08240ce82850ade16b45028439074a1fdc2e982bf01ce2f8439e815906e91cf63f985939006177215fc85f009a17ac0f284e2850b284c608420981360bac0b6844b088e173c41580e901de08242fe827d05122c341c4807716962c8400488cc84130a1441c85ea82db174404d844700ce24ec03188090136111c033893b068a0afc16c8af50896173c47680e917e2164c1fd83f317de26a429780d1019a083410488170c9627240b6459381360afc3e983e78c220baa15fc5d107ce173c4c287dd0136111c033893b00c6112c1a288090b26019c17180e917e20a2446282bf12fa082c5fd43e78ba20f9c04d844700ce24ec60643e780ce0f9c04d84471276018c22585cf14e6202407e807d05c62fc4560873117ba217c02f84e709c2054c297409b8136173c3ee849b09161fdc327c47b183515be1fd83f3184e10e40488bee895b1f743e941c38012070c5e182888137122c23d809b08a6117c5ef409b928e126c24585cf095a289c60983270b5a026c1fb84390fee1ce418d850304950c6e1398af6857b0c5c15e831a895b251c250849f0936173c5138c13013626fc199833b170212b4074804d0c96055c00481c317861cf427182890ade2312325c65d0026193c548864a9827289c24d848b181b0d1439c4a27928e26f62fd8b7e928f180460687d3137a17ec2f285e9147e251c51349bd8c2226f2606c6010936122c2fd8c0d18230d143984c0d8fa629442f44bff8a1a1e1a5fec60f05d52f7e3f287c9121a1e32104c29704120c4a5eec85f0bd62f745ef4909825a24225fdc3e10b8d2916361829d03b20a3a00bc577002d19d624f85990ce9094e37e87490ebe094c3d34097948a025a5fbc5970a89274e4e9879c97eb07042a7853e91db03c4476882a92fb01244be4ab1837a0a3a476cab111d907fe0ff85a295bb2b743c849d38af21e6a40ec9d30f9515be55c881d0add172e1eb84890b96085c182843b09a52fc641581c30372205c02f4bef8caa13841d4804c8cab13940f384e0807f195434886d3007d0d1e176834697d305cc0d941f783ee0a3a5a3c5cd0b8607cc10d471780ae2d1a281c5030fb21c5c288878884a309443814bdf8bd60edc5864bdd871a2c32462c1e9057d119623288c497b70e5c2274add8f2a2b743b54bd78aba2232282c5050e192f4602480470add25860ac8960979f011c0b0883a95bb228c3a04a0395722aec1178161011e013243dc55310f52756273804309c50a464ea82911619231650185e48fc71afc0b3c2e502cd18ce3f180f10c65059e07788c500c6128456e839902cd1f8e2cd81c70fc60e642a2422382d6088a5e6c26f15ed2bae2928af683df06d40d881ef030d2266306889910462bac4744bcb8dfa209c3a4410f81ce043a5e4c7e9154e17ca5d1c8890f392c86003800b0012192a581c5770f3526ae2a48bbc86cb0ebc1f2402d805a0d923d4c5ef0f51208600689aa83a307445d145058a0a2082275c5a909d52b2614f8ac891972dfc46548cf8c3222644a08b2089df187427788cf10a525ae4b5804c89e717bc27946e381e21b8a220c015088126ae58180f880ab01bc02a42e78c1a0b9a483c04b120d16b61f885ac91f710cc4d547e38b3623ea275c4eb0fc52be61da8af8978f104c47e444384fe110a57ac61515e920c62458830978b099445d4409878610224f4c06713d1286e30e8a1a950f) (ReplayFast.packedGroup 6 0x42442f430187de03f44d4881b0c710bfe28287988183030420742f1973623d2170c0430e750af62a786930b890a7600589cc852f146452142858016001c004865c82af1c2413186f08087010c3cf883102ad09ae29083e084971e943a38b2b0ee1082651886f480d31854034420184ce2bda0dcca57174d06a60ec81cc833b1f44287871482fb2ffc3e841578ba2055c021879082af010c0ab879e82cf09543ff41578086055c0b3876a82af173c02183ff0fd60bcc0ab85d302f9055e021815682fb1ff4178416780861e5c605879e82af2264394414f8c961f320a0c741021f09542ee40c582fa1e2428687d8812f109c1fb40798632032c18a4043812e010c19c80c4808701e41b58043012e0314079c56b143d0316256804280f30a14021c0430916025c50b824a8087010c04b807906720cd406280f302821f4c006845f0402043a0a0c079018a03cc021809706560cd40a083390fa5050604b845f07ce1d5452b890310362a0c04a85d3046608bc0a8827a821f023404b845f02361d5452b8adb0282043c40d40f3818a025c03c833900861f4c2fd840a818b025c13580798086031403c8aff08be173c079814f011a059c0ab419b955a2bea0b3c6330cea1b8a0a7c0f3018a01e42e7845f15fe053c0abc19d0caa1f4a0a7c45f008618cc33a816702ae29c2079c20900f303140218097103201e4223844b0722053c481836b0b72282402680f30336202402e85cf02aa06fc2e989c5175e1824129419b808603bc0dc86be81e7018c31980f2829f03140cd8096818b010c0a781a9018a10fc3e98aff08c22c5452e89c50b362d7a062c1a9029e010c062836b07f6309c1c8804d04da1f4a062c14f0942127c35f85cf03520fec613804307220e6404b85fb0ba6181c398829701160314026429787f60fcc21a8763153e017c08181d104f20c5c54d41d18a4a2c920e7c8810dd506a60a784a1093e010c31986be829f010c22f8a73029e309c1c881a906d6206c3aa41a982361cc45c8810913dd053e2fd84648087025c0a78455091610c442a8a1717fa111c2b481a91276010c03283d3077a133426783830c2e03ec09d80c9144906a60a78331012d053e04b81a90672053c0e783350fa616b422f82968353073c0a781a903a20dac2e7819d17de195457f844683a31f4c04b81cf0cd206a422f83e7141219042e785d303a21bb40b6425384a61dca0e7c097039e09ae19c8730839f06a404b81cf03362bfc0a78221033a1952110c5170ca9073e30080970352066a0e1c27512f5066e4f18256829f06a4170814f04d6173c0e78157812e0ce457f845d02c20a7415e819b02ae1b0c0e1800b07da11020e7c1a9029e0b8404b833906d6073c2e7826b088e112c1fd80ef0442012c14e819b02ae2922110c59f07520884174c15909cd088640b8660839f117c42f8890829f0b840d4809705d20cac19a83010ad2053c57f83f1060d053e04b833515722e640e782ff037a055414481eb15760b4c0a7822086030b8404b82e9066a2ae40d4845f07ce224448181cf03ce174c3fa85d10b9e1a3c0b642e985d21f4a0cdc2e30e9d053e0cd814e85ff2fc453d42e983520b842e787ef012e19a422f83e71412174c37686410bb9055e033809706721d8432a8157037a14945d742e1812e06a439883390412112c41580e90ec50af617280ef148d06a604b81a90672126c15e8aff08be0b84320866905fe1952170c209057b025c0d483390936277c1fd87f9086a0af41b582e105d2309c5f782ff89fe149418742eb8f5e1bfc4c0875085d306a415e82e10942025c4ef843506720dac09e849f05d20b4c14a82890d7e07b42fd831885d306a415e849b0ff20b8404b89df086a0ce41fd80830ba61bb454042e1812e0ce40e842bd857a1ce20cfc19f05150af64de81a8852f1d542b6875514ae2bea0d4c7d303521cc213ec3510649078621a83f4835317ec51f416d8fde1772076c4e30b8e07b405840c594ba30fa04bc097018a078422a807910aa173c13e816d052e06740768455052e025c0628447072201e440c885510120af42cd81a8857b025c22a8819018a01e45fe8c48835306a452e84df01ce212a14bc097018a111c1c888250e32155450040ed967a03b42aa883900b909f60f080c504972ff43e941e1818a025c2e7824b0b0a261413e829703c20b842a483e913ee2f3c4b384e30a7e20cc32b81a90161078603282bd08c22bfc22e896313960f842e381d703c2077c40f890b00b90b86125809709661f4a15ec079088e112c1c880e312c6307a14bc097049612cc39c427d812e03142c28bf51049092e2e8824a84db05844e2424b82da173c0628297033a025c3fb826d0fa609f43ed817d049505b614b816d0e710a5e0628097104a18cc33a81b90fc509f61938abd09c909b622f82af00f22f941a24257941e112a0b6c5cf018a067404b845f05d6112c03c844702da0e44071881b0bf2307a0dcc45f0ab2244a0b6c45f170a01e45f2833b16c22f0208dc611134d03463ed85d300fd03162e7849b09161fdc327809708be17ec5bf85e50bd2206c07f8109089e284c539409b8a0e177204bc5d1023605b430b809b08aa111c42a85cf012e261457a80c50372164433d82e9157e20241ee85bb01c60b6c0268319054e03420dcc61708aa111c136860b0b96))))) (q (q (q (ReplayFast.packedGroup 6 0xa765e587a6850b019c177421585420a3c10380470096077423a889080ef0ecc1f9407387e60fdc1d9859e804b0a845898ac080270a842f385e91092217c2b38101182a0564103400b88fe226a003c6bf001600240038013004a01ca009c0130fae097c00987d7042a002c0048007115629c4590829d0c99015e3078a7f06ea179a015c55113e9004e004800b000e1934538801316a2279c0af802b1546173c2e88ae500ee2d2c31f80a3124a21e4590402b8026174c5a840158aae2d3a009c11100e617bc10a800b0012001c330801304aa177401584ff14e2279c0af8bc10b4e27cc2d140138012002c00381110cc204a42da85ef002a191414283470bae176403b8aa91696004c38b8121094900ae004800b000e0854330802b00ae1212094c11100e60854004800b000e00ac02b81290aea19841628255090b177432684ff14e213f414e80770a0e2c82094c111025217ca162c1110bde002c00480070c8a0a141a38a7113ce0a845d3428584ce279a094c0730bde002c004800708f6120423f8b4b0ca217642ea8aa305de01dc330892b11b6191c37482848223002c00480070cc2009601289e681bf25042f640a181be04a4162848501420442252c3e70d99128623e8826892311a449a44418906228209ac091026a03521f2cb2d08d207a453f438187b21a9a10ac009000e002c10a801308220e0425385d508f601dc2e8888916a10e060048007001610445a584f5083a193431f89e700160024003809307f20ce433242158012002c003864d082208542ea83e4842b0854208800b0012001c09083810d16129c2e884a8870300240058007070218fc2118b210a4219921c0c38108d21afa1c0c4110941085620880090016001c00a86cb07022c8427a841f0846129c2ea864d0b6a18fc24885d9042a1104250cacb13cd110625d8844842b0fcc1fc84b909762b5c25b80db164e085410b890487031044004800b000e00ac00a83810c9a0ce453843e58012002c003802b002a13d434583df0a360e0a183c55b11d10a7619c802b00ba018402f8015053a285c218846914321b341c083fd1696145c290830700ee004c1f38b50853b061c030805d00be0ce42508b4b0b6a0f94024804b0aca00a450684e70a4a01dc09087d702c61b34012807304be0a721f2c06100ba017c19c802b002a0f94220837f082210d427f85250c7e237c3eb44a19412109c2388440893f10c4428429d8c9a0174030805f082a2f1c2ee8b210a0219840c3829c8937011c0e08aee891710cc4ee4479910a025405d446d92de1ff2232cb410625115604a8aa488870aac2ad8af0887f0ec41198c1507e211d2217caad021a139c1d883211806013220bc26f11b10fd6240847d0ea6010c3a2416782ce2d621f3c48311110d863f4847f0f790d4e3b989010df90d3656e87a08497092c3ae413f8a5a110c6194105820a044c09f4329961a0a2a124c94b186617d2106cc2d0099070e0518417122906ce0b0804c830f156c50f41238556189a066c7f716e21e12061c48f167502ae2f385e505462502052caad1651021e19a83fc80f3048c095405986a20cb41bf4029809a217c446400380f210d43cf83610052013400182750062147c36c834d087e021c012835106520dfa014c0030a3e0922001c079086a02ac0e182ab06c201e42178435000609d4018802904260834026843f010e03340528025018623940c980590bb60b5c12640598c220b6c18b4029838609d445d83610d66056c026815104ea00c40d981c3055601e404380cd005201640c380c2869b0aac1d683af0bd5030e194800b069a030a0c3c19306a6061a1e8c52506350d860018275011e04cc4ac435385ae2422124c15b04261aca03cc0790387070c18d87d2838714943e94199810e024c326412b894a010c25540798492000c018827501b2021c0498199014a00940e1812d069a002c095834f06a201e416c85da80f3000c0e1803104ea0364043809303320294012812d069a002c095820d069e0d4415580790c22176a124c03104ea000c06c8087012606640528025055622f412488d700990926194838106fa149c1e88365075a17aa0f7c3b508e9066613a808f004f04cc4b840038006009c04983f912060ec4585412180860662013c027015714943cb40a582a20aac5ca4027814a000c13a8031004e019405680ab025a2ea4568812100220d82090c00304ea009c0968971011e02b405280ab00622ea40328a4f03de056c115804d075a0ebc5cb402787ce029400182750062024c043808f017e009c607812107020d341a786cb016e08345f440278022054455b88b10012009c1a986b68243303c1948b31009a084c12440a5800609d4018851f02ea0294365835507ea021c2eb85d5016d029628f827500621b6400180a5024204b402e897106a2023c1c1838107562cc4580804c82eb05d410681b281870f441bf40038006147c06183e68817185442b4003806209d4061840b000614945d4443f84ea22ea205c4350f2d092602c81b3062609240c3405980ce018c10681b300b20c4a1fac275006225c41c1838102660eac5988b6f0099009e01380b707d305440b781b087cf09d445d8af70fa50f1628b84e0877b0ce434d437588da295a1a0c8d30b6617aa198ca5d09ce05840ac8ad3074e0132183cb2d14fe) (q (ReplayFast.packedGroup 6 0x5c00087970a4225543bf85230e1a1e7c394844311721daa03dc0010f2e1e7c394807b0282183403d80170016000427f87970f3e1ca406f818b02be113429287fb08dd062e394879f0f2e002c000801700f6037c3b5879d02421e6438685d30e82246c10182390bd6062c23a83a709fe20dc2ba853d0589062e12c800109fe1ca40c58c148473159442f84db050d05062f385e910be136c60a40df8c220cc42f3856509b60bfa03dc01700f625543cf872905561dac00084ff0ba6050203dc0170f3e1ca4155876b0f2e0a843ab800109fe002c3cc85250e1a01ec12f85d90fd6177200bc7970f3e1ca400b80c784720ac4159885f0961005e00587990f3e1ca43d0827f002e0a8415582ac802f005c39480010f3e1e5c06f876b0f42002c3cc827f018e004c2dc40c78e5200043cf8797002e037c3b582af045a002c3cc86190f3a09a412785d9018e224a157c7a10e521e7c005879904fe1e5c26d81610881037e30e8265045a136c0b080de802f1ca43cf800b0f3209fc3d0800109fe1e5c3a0801714361e6c4d68ae10e1909fe3d0857b119e1e7200bc741114a1daa000c00b0f321e5c3cf8729069a1dac00085510ab615943cd8a57002e08e43d085fb0e1a057c39f83c48473183c30b4017869a1dac3cb879f0002156c3ce85510f36151c00587990472005c3864239869a1e5c3cf80010e52159452b800b08da057c39f8ab50ff609cc10485dc80030d343cb879f0e52180452184e10002147c3d082390f2a09fc3ab889110460ec43c9804d020221c4160885884ff1e7c3b587290f2e180428f87a109c60564270827f058e0ae41578b8b16fa2f5c196839b0782019c49e42b98016305a11cc61912822d1c2f683dd14ad0006394879714861c34270879f0c020d3411c87a10ed61e7c39480010c4e250444885eb0b6a1d5a11cc34d0ed61ca43cb8a430e1a097c00587990572174c11c874085731e7c39487970c02290c386834d0ba60b0400587990a121e5c3cf87290e820ae441b87570aea0b1415088910516259c2d1451f91d623a43068a5707620eb4274815f168d12c64a08a7e887f10fc2f54441928222442dc43c591b61d021a6c7970e521e7c0058799069a110c3ce82ab0bce18443d0857b0bd613bc3ca8601104624bc3c9434d8f3e1e5c27787290f3e1e5c2b385650ca61bd42a8800b0ab611b410482ff02be237c38642ff8f3a1e6c1558bb7045a1d0413782fe80171e5c3cf8729069a1e74005876b078a05d42b285670e1a143c38686530c110f16394834d0f3a11043ca87970f3e002c3b5851f078a2554273859d0556179c30884b08a3f0d343ce87970e521e7c005876b08820a5c386850f055617ac1d885cd0a2e1804026810b178a1d0432982590a3e17722e6c50f12aa175c574874088df25542ee400b8016173c3d0400b85e60d3422087950f2e1e7c39485ef0c4e004c58f875700161e4a198c0130aa229ac4248001021a0cc2220c34d0f3a1e5c3cf87290b9a1464386844105260a8415582b105661d5c3b5894110be29fc32187a088831e5c2e685190e1a145c1a6879f0e5213bc3b586170c1e1e842fd85eb08b22504237879302c2139c464800f1832175422087408c2f179c2f48567128117363cb879f0e5218044a085cd0e1a0a5c2b28a5712621ca43cf8797052e05d43b5856502be1cfc3a0834d0aa21e844e988a48b9b1e7c39487970c0225042e684ef0ed5182628f88df0de918062b389748b9b0d343cb879f0e5217342b28a570bf624c43d045fb8f3e1e5c2a885470f3a143c4e988f68b9b0d343ce87970f3e1ca453f88910f421d5c16385b513de006c3cd45b5858e1e7414988fe869b1e5c3cf87290a2a156c25b8bcf069a18644a085ed0556295c4688b46869b16d42e785d50bae0d322dac7970e52110c3cf4495892a16d2288c51114f9172e1e3812a8b7711fc48e444188821e4210ec317063a07c410e45b992561d5a2dac497000d162654383c10a7d161e2c38589000d16ce4e889f089630aac0b085eb08a6208c25885d513390a1603282848b5b14fc1e085428a8b14fc2a283a907350bbe048810d07ed0bb6032806705d904761478289023a0bba171c2e505c6001a2d3c28b0f02168e080804c8b43022c02e459797921f6a2c8c1c9051d163e566809316620cd41fc411185b60b6408841d1867207422c6c35106f70cac1bd457395ae2d1208ac115099d15a628f841116ce175429d454f89c613840b0833b009914b604a846b07ed147e2ea80c68a37079c0b2435b8a322bda168c2d105110d662cb8006841b0b4400341a38092011c154808f0cbe15ca0bac1750a32017c3cb417580be2f343cb405f84de01841d983a9075e0ed449685b9041a2b3c155822d14b6054402e827d064a0fcc01a835906b6017c0ba8007068a187409886e7062d017e13782ab045a296c0d1843911e6187418a82c10faa1e9c43487b480bb017402f420d80c20ecc49687d280c309bc4cc8b310419017e030805f000d0bd60248a5705e91416071844e8a07018c0e58b1105a20c6227ac58f0b1a001a266c1d7043912ee21889de896f156c44f417f828a05fa259c093095b10cc51044ab84ce23644a18890894f1df4021876e894b2bfc51e44858a4a221a1bac0ab10be11bc15285e8868f15442f284e10762229a162cb030f39) (ReplayFast.packedGroup 6 0x1e8410183fb012a129c42f891f0e3d16d620f88b9167116ce1018aec8b4f1e84101833b1079167e39d86270faa0004217c33904060fec04a885f10d617b21a3c55110920d1c4f685e5085e1494464459781120fe22c4c011096915de22f85ea8ae30794084804c8a73054c0ae804d038a195a29bc7bb08fe1f1a1b6c0b100ce2a1a06ac36d01a914465e085510ce213842c485428a0b0fdc1f98091103621ca26dc09308d5130e55985a4896b14fc2a183c107350b7e4c985a485bb0a2416f82dd000d129e288877c86bb019c1ae411792862ab40f18116894b1f6c3f285770fc1125655387da802f1d1c00b87ca8923160c29f446d88da07dc225844f077e001a236c0ef1059067e4d4819e88d708c40b08865045d11463bd877304a21c9221dc47d0902129a128c2510407250c158820284a30944170c85f050702541598aa484a30a0c1288ba085070fec128c33b0ea9080e4a18161040608ca11dc33309cd080e4a1816108e6217c1f884e682ff10fc0bf894308be177c0b0820282ff224422a885e805b05fc38180a30e66142439080010e6208ec39d88370e7215d401686c70ab62c7450a85d105c100b601688cb0c1a14fc33889ed17820ce4297423b800205fc396873901461c8421d823b13b623c4193872e82ff1ce4051804302421cec21d89db11e215d42a5873105062f02051c0a30baa1cac2e7873b02fe21a211dca790e49028e390872504a21cb422887210dd6028c021873b04761c92228c5d50e5510ee2f7817f0be910360ae81ae87fb04c400343cb84e612d21bdc34f06f50f0e1348a5a86c70f5c30a85be85ab0b5416b800686c3187c5988317062a04dc10b804c869b125430543278c321242180c14502c5029626180a514d503e622f8a7311de12e421984c901f2112a12bc45f17721032123ca5d0a9d017e02f8a42848b2884234809113ba217c2b988390111020604087e881f3117c180408d80860d8a02ec08d00b90396072805c81d703ac02e4085810a0172044c08900b903c6078805c80fb01f402e400f801e03e207ac00f01e9003600680f88483003407a40b7801a02da0d1c6ff0e3a2d343c6408b800200b62a8808b0ef6152401687e50fb614040d184110852259437f41a3805a022c0048a5d0aa615442a4869b0672174431181a304821f220d1c46b14be040c1a6408b805a154452e8257011610942968738811700b412b85490aa21f943ed8a5d0aa6151c0d187c90a02022c34d833911ba1e320d1c5490aa21744553408b882210a40d1402d8aa200b42a487e50fb629742a987af0dfe10742808afd0f3e0c3c045877a834714043cf830f01171ce404a8c08805b15442a487e50fb6140452e802d170e091404585dd0e7209640d1408b848a15440168b870a921f943ed8501011509162a88751005a15242a880090f92174c120402d8aa215240168a5c8347068c38e4135812211ac19c83fc805b1ebc3f287db0a021e7c048846b08660ff419c878d08320d2c016809d124900b6048843308d60ff4193802d026909061b0859683e317cc34b8be682ff11b4390410f82b2052a073c47f0f6d033618e81f1062d002600485d702fe00242ec8551008629742a487e50fd21f6c040800106720daa004c5510ea200042a880090a921f940bf855514ba2bfc1b5809509be0ce41fb878d019a20fc286808b821e1dea040c57b0f5e225c3c640098aa2002439c4019887616ca004c55500320004120808b0012048421d804314ba154c1b5809509be020402e8ab70466176c07f8245130e113a040c0950086039c55a8081048e176a12bc5510f3d0716073805c8117155421d8553090e112c2cf8a5f00010026000808b0aaa10ec52e860304ae14140e2800884af155421d860314ba23ec50b808b0022274429c8535001205ec1e183f306d6095c20484fd09b6052a1e1c4df0295022e2aa843b0032297400088fb04820174073808b10aa297c2eb898b010109061cc8333094907160e28bf6803300640bfc5510e71006652e80e90aaa090429c84510aaa090429b8a5d01d2154c55c81f700860f2c003886300322f6c1e1894d0e9a30540bf84db08eb13f42ed424190f622da00cc0430032154c52e8ab90e3225ac085822f04820a12215c43514a5030e21580c2804b042c4a1845f011a07640124463845a0aac44585e70216118c42f81e710360ed42b88af908e913d61ff84af08fa13d45c745a3959e0ed42f341f183e22d022cec093159e09c45948af31285166e3f2873701262f122ccc51902ea290a28fc09108c20fda27ac0430f75135e0498c0689a3130c151862f12861792261c5e908e6270225ac09314c911be27a84fc88db1c94164873a87eb1d1c1fa8742822f0c7418a81171509110e08481e504560ad2220c481096910fe58489430ace2aaa0fdc1fb03090f162cc859b000d0d3626b84d0865b234c234893914410bfe040805c85c31cac39789a3104e1baa162c2db06310ae639d86eb0e5a1cac5338720855f0a84002828f00fa03f401242ad8272187c18e42878a422f5a13fc3b5155a169a11cc211170508d623484c2840710fc27341ef8556062e30e85ec828317a40f785e681bf1cac4d1848105c101ee04789e4802f2074409400b82be0a5c42f85e10469000600b879500f61e84005800102421e4c23f87991746))) (q (ReplayFast.packedGroup 6 0x4b609680ad01ad04a60338be308c903ae0f684cc81bf0004011c4350b1d008618e81e30439007e2478493000d0076350801f0cf21a0406f86950d2200840118a0d003a1a7430d86490a2a214c043c70b0bda085c4a1401d80421a3406f86950d221a040118a0d0cfa107c286801c804700843468691003e19e434080df0d2a151c2ad85510d3a1a6404386110d4a15e40948b6701d6104401141298cfa143446e40eb8d021a1406f86950a2e2d92043c691003e19e42b288530d02159c4a185e880431a4400f84ef0cf1007e043867301be1a54010801f047e0b242e786a481c310cc30783e508d22cb425983f305de294415a4023803e008c20389150902167c35240df8cde1a8434884f10a02142434e84b70cd5021e04389fc815727840ae8942810f19bc00f8023080a1a44340841d0cce106433e8411101501c65f6879080df037c397406b8392070407580e1071e0132032c06300ca0b7408e4053906a14f2028c55b10a608d2027c427077900fe2338a32807b10cc122403b84060fec19d8a57046500e62928806801702ac35c803f00721b0401d86e500161af400086e10d621b4c308842e801704a435a800b058500ee01f80390d8204a42f785db0d8a109c0384039809e014401d8053007200f432c80870d5a01ac36485d10dca01bc36e86b10dc212dc36940bd8a462f32035c04f00a200ec0298039007a196420c8190807f1754364803f0d82106403540ab81560b0405e82ad0d7a0b4c37282310dba01bc36b85d503dd08c605582c1055a1af4370885d000107be03586c8817b1b1420880bd0d9e107c03886c0817b104404386ad00e21b042118230815702ac05e4071810e1ab418d800080df01bc038850105ed02f600582d703de1b4a01fc5d50d9200fc035c06b017a1aa201fc0870d5a014c028804f007a00e401d8411007e1b1216bc8010d790ab6005880084630ab435440ab82521ad411882d705921af4000834b0d82107c21186cf0d5202ac47c8738869708c420880870d5a0c6e0298051009e00f401c803b007f0a4c01f42d7810e1ab437285d10d92105420e86cf0d521b14156c14d0d610a4e2928a5283df021c0f786ac846304a435a80870d5a02f4354806b0d92174437282c90da61af40f7c94d0d6102f60298051009e00f401c803b017a00fa072c0e5009902f600580870d5a177427f831b0d6101b641a8b0c80d704a435a800b00d601b405e40ab8c3a0a6c055827f0bd104a609486b083bb077403941918a0e0d2c15641298252002c2ee84ff010e1ab41338af70da5063e1338aea825304a4354841d13f504a604386ad0bb21b2420a86cf029a1b12005c1ef0d9e002c35e82550d6a0b5c00586bd04aa1ad42d781ef0d9e01b4038812908821b22094c00b0d7a09540c7400b849e021c356805300a2013c01e8039007604a436e86e1075a184437281910d6a096c35886a9046215ec36b800b007d06461498190875b04a412786b10556118c45d41918322288a094c1290d610b5e20a89fa8253021c35681290dc21854155887d081504a604386ad049e07bc09486a904b61ad43708219178a0aac30d88b3063a0b5c5a9412982521ad43708bc501260002094c6e503de1b3c2dc80870d5a000c1278237075a2cc437082190c3622cc18e8be3026604b41f08129110a2d521d6c6e503de1b3c2dc8237010e1ab410c824f0dc20aac30d8561062a0c744888be3025a0eb45aa81288b73021c356805300a2013c01e80390076253401f41ef83de1ad412a86bd0da613bc3704231810e1ab400186c10a1a288a0f7c2310d52098435886bd0b7207bc36e829314461b720f7c08703de1ab22dcc0870d5a16e436e81ef8dc2187c10c85bf0556056c4708941026e22140f745b98ba61b940c8c57b032116be2e986e486cf053400042938a0206462eb86d6829b024c572815b167d021e0a6825904be098c35886b50d7a1aa40c886c90526104420c841506ce1b1436086cf010e0f0a149c1910d9216e40368071052611043674293829a098c35482318d621b1425986e08323053412c818f8bb21ad20a6c18f029a1b820c7c5b9009e014401d8053007200f411885af0cb10536358814d119e1b3a0a6c6b10526013c028803b00a600e401e82310cb201bc0358509031e05ac35a8191029a08b41348a8d0d5116fe1558bb48b731b9402780510076014c01c803d04621964284806f00d6174c35a8259166916be51586dc85ef15ec2d742c380de01b416182f685f30cac1f94231807600f4027805100a600e401f85b905f21b042898231029a064217cc5cf0baa1b9436482f90d9e2ddc36242f980da01c420a844084631ac437085bf046200ec029803d00a200e402782f9007d16fe127825f045a0aac35e42f98bba22ac28780010d82061c36e423185f2093c12c86b504620d9c4fd42f985f20d9c2df42f98dc208cc149c29305560be435e40879662119c04345cd8a9212422dfc5d50d9116e612c85d70d690d9e20e86c501261aa2156c06b00e20d9a090c271055900260048121110d11b60268ad710ed0d8e074846c8223184c305811106c60f5c10b830515ae134a2dac5231589169e1df8a8709cd167e021868889d718744d344a781520bfa198c3310fd1048628b81208663189c3f387cb0e76167c3c7877d0faa0cc42d385b509d6) (q (ReplayFast.packedGroup 6 0x13944438301135e19c4008800915f22f4411a40098a2e2ddc19c88870012057427e83550a8905762ca836509ee0dfa0abc5430a7e2a241e086ae82930fcc1fb83350b42013202fc05f096e1bb20a2c03b07de139a0a0c50709d904f61fb83f301220cec15f412d867616ca036c8eb00da298a092c2a1028208c460a8101028e085208dc20502ad039e38987470e5e06e43e040d985b601a206bc263138d033e290833908620f7c060838502ba00ca060c43115ae277a05fc26507ba0f5c16a8360815b067c1fb83f9076211dc080882e811b060c0c281fb03fa266a040c84f125a0cdc598404181021f9201ec145030100c627a87c6800b269c01e80050bbe154440d8557012a123c1fd833f0022018428d4005807a0014155811b09d621742bb85eb1286080c02081d90b7e1f5415b80310159010601e82ab0bd611c44a18473023600142bb84eb10ba2b340308041011a2f1405680bf056e00c64dc80310a6d02fe3c78701169a1c7a056c2031231023629f854315120f0409e8007151607cc11483128083046c42e853f0a862ef44c440058556046c27589a710ba01040028b9d1286070431882af0606009445d4005934e154440d8557133202540308303000a15f4560404188be0d8c4cb403d815a13ac42e803d08be01044f787308083269c2f1804110a621741c8808c815b046c39d403d8e5e1cb44ed892e806315ec0734015934e046c2148567006202b44a1847108be178c05f803d002902fe0e08841093612d41ca85d5098500c64d384290ace046c2758031173a0a6c4a1847108be048c0e080bf011202a414483090606035a05fc42906560d3c06c8a7714521784060837c806310a4018401582361cc400a852f04ad02b64d385670bd60fcc429833b0e6100f613a89a7007a17ac1f983f70616214c197833b074a02242a18b7d029206b42ea8528807b09d4148811b09d6269c239894308e2048c2f18213019e0fc404480d9007a001c2548bbd18962c0451a80bf081d00f60568909024a103c2ea803c81b30d5c4a740cf842609d453b812d01ee129c19983210bb2150c5be85d50a5207d40d64031852213ac06782750062009c40d80d9132e28e442940d988e2048c51481df14ee036419580a883bf02241a78a96819f046c4d384eb0e62282c2a8840506722d9c23989430246178c27383a307f2165c01e81df0ce20e541be8aef019e03242d28bbd0625009e04880268523117c28f874b132e0e444294257823613ac2a88bc109c20cec199885304ae12d44f781d912850156234810903d20152107c4731109058e238894308be2c344108ab0824711c44a1845f037e1622013c275004d03e6343868f0fd6024c20883f901f210543fb87eb06721f0207cc68f0fd61fdc208868701260fe419c87a680f700c4139807b079501462ec8744807b0c8c1ab87748033019c031812a802b154400a8a1b08d200644f7886f0ea900564658551002a080c3aa89ef0c92048a00ac0190bae005200cc0510aa211a44f780190096011c15181e503b62e444ea83330969006601e846913de154400c80f909ce275419d82a5161a114439d872d0e56227439140f988d227bc465855109ba19c407c853f054a15d439d872d12da1caa00cc55117821444338853f12e600641ac403d88d227bc2a888cb0a322f04270833b066615c42eb803d144208fc20884bf0a720ae2028c7390aa2283446586270a2a27cc2c185cd0a7a19c40ec86df1286083c0b180b0802b1ce439080510029061e42989ee802b1ce44af872f0e76154400a8723173a0a444a1872d093611fc457401592be1cbc165881310b215d4396845f002a2ee2028c18700a10a960008a5f084a04241f989dd0ae60cec0ed84b482c700042f58b0d05460a9419d864907e6138427383fb173a14640b1843315cd033626484cb019908d657383fa8317214c0c5408788f208d2028c55b0c36192428a885300a2021a220c2ab088117b62b18234889311ec224899c8bc329a425445b988f607c2209c41311a916be30880010817102c42f8473118502ae29284730155013e2928a0b009e02ae42f80aa8b3f024c4a185e30b1d142e234850a82eb0aac0ba85ea8b1f09cc5b7457980ba0fda2b3c5df131a206a2aec6db05fd13d627a87ac8a170aac53644f184fa0172274c4710ac20cd43b444cd81262f4a113c2270e9112de0498b9286970cec1a5440d83c61032235c09304d210a423544938a4608020d9c1b3176d123e04a8bd8863f025418f804c88cb1044000820307e60fdc19d809514ae2c5a231c44309cd1106000828384060a0a21dc2e100010a0e14185ec885f14844f0440b8002184442685e708e2214a203c50d0e4d101619c848500550a0e42f828300010f9635185dc87c30f842e887d487c31f4439880010bde23d431380a50f9d0ef60be85dc875b162c37c42e184060b821d0c5d704b90d2e2ae84e8863b1bf420e87a6863722b41f942918086000439c831b08be0a445ce82a5161a0a8c2b9833b097e10cc316431b800215dc39c42278ee6228c3e041d58456089c0da401d83aa007217bcad700ab01dc026401d803a0152005c00b003a0e82177c587131d0b5e3b8843b0ed90b0e28584ec855b10443f58acb0d1d09164d98714847f2b5c52f4231854229340a041ef88a624320c8c5090fb1) (ReplayFast.packedGroup 6 0x1c9413086eb00d700043988739086a0762034c72900b3287c393405381520212028c3f707f6109c549404380861614306854b11d60144029885280a3183449a805100da16140868c3480a3152c30685850bce014c52b40438fa616140218549040a14f4028861300b216d40358069069a0efc24b8179150e057433f406b8b0a01443098059015a152429e80e51542181c0888bea80b3014430985850a9214f4102804316f60f5c54380591356001c1728aa080b3014430985850a9208145bd83d70a7a010c1ee839b0c160d3425e81bb030a0002028c051015a08140e385850a9214f402c82e5000e0ee42fe8b7a80b301440568059040a16142a48ad90a7a01ac2e880b713ee139c2908523006e074c145822515720a7c11583a714ca049421b40b780a201b410285850a922b6429e806b074a0bea056c2050b0a152456c853d00d6010c16986150b6a216c03481d30b4d016600082050b0a15240288ad90a7a01ac03685d10086287c02c84390bfa060c14580ad074a2ae2028c20d0b0a152429e82050086034429086df01b202c427383a517d602dc0348615145e2eac028804d13321ce205bc5850a9214f4021820501b202c42738a8701a2148c27f80b7041a174407c82e7061d03662c285490a7a010c10280d10a421b7c05b85d109fe03e42e9817916e503462a480d0816f16142a4853d040a010c05b852101a3138c1b689f6816f16142a4853d040a1b7c07685850a9214f436f820d0ba20814291803701a201a430a85d302f203645178bab0b9202c40e5830509ce02dc06d8beb07de034a068c5230b0a152429e85cf0dbe08145bd860d01a108362e885850a9214f41028043077e00645438a98840b152417e41ff8a7e01ac29e4085810a0bfa0fec4510001054e0a980a683f716dc39241f38fd207cc3f387d515521cec0bfc2a102fd07ce38087e90b521cec47c84b30661077e155828283b302ac4ef41a98086004a04fc09f0479051e0a381a8837300dc53241a5878e0eec2674077876a01da0c2c53d101e0e3c34d804c83070fcc34f83b5074e14f20a4c943029104a60c183f680770fec01d833b09be1d52092c99b0c561524083853d00d60a2a02cc5490a7e287c29e86df16f5004e009876f0e5a016412f82610e221be40928ae500010496396815f0f6901663de80590f661cb4092841f08421e4c3c186f91206080c3da41258f7a1cb42ee87b50876000427f812914861c42081c42713fd020621a89fe80db1614306854b00d9004e009872c80a3184420540458c222d8a014c6df0b8d004e3de80130f720aac3da89ef04060002009c013020602043dd81250f79004e3da87bd00261d1415581850051004e02c80450f461ecc3de80130eb622a42d787be80271ef402c80450f4614cc3d9801300a218443dd89370f7d01163de8045024b186c0dc40518c36223c42e8124808b1eec02280810205011602c87b300a21ef41558045034906e622087b4834b17743c9825b0f6a080c5b886f882071edc08185010f75040e3db850902061ed20c2c0590f6610842ee87bd04c61cb40d285be82c711cc0b140598f2601640c2410790de2ae202cc10700b21dba0c2c7b5030a06e43c1850d0bba1ef4232872c83731eec3da81b90e8a076438884930e5907663da81b90e8a06143c187930a261cb41d681d1886609a426d41b98e5a06143c181b90a1a041c3b782550f261ef425983ac83731eec3de88cf0e5906b6119822f02be1fc20d2c7b502be1c420a4c2f90291068617c8578833f10642ee4055965a2c742188055144106160008a2d09761ed202cc0590e59060e282808881cb0f7c29085c280d7071c0e0806b000e0e2c4f480e483030b3c106415d8c3e0f5c1ee800716622bd416c82110cc504a628985090f061edc00487b481031ed4287850d0e221e0c1378080820f1ef427787b4820702f438840a388ce012c17b897907e501ee4308578807f04e4219803f0add016612f82610e22053437c4003800610d403d8902808b1084014c793159a1be2004c517110e00240148551067224b439c40298012074419c892d0a2e0884443810715f2011401481030a2e294c21a8339001224b44438221020e2be402289a903a209f450e8059014625141e0828d0b9e07fa081c10300120ce449681d10a2e221c110810715f201142e785d7155e0164014c5a1005101660048517067213941a88059032e13f2081c5170672002449682210b9e040c014c0290e71040e0048517110e0ce4110810715f201140e88b7709ca2f4405185a1020617a402c8627034a0684189410780120ce44968517110e02d62ad87388147042455680448013145c19c84e5110e00242ad80a302b21ce2051c5d70a2e221c004856b0ab6294c21a8b7716ca0ce44d7836b0b9e267417540098b9e175c28b8b6514a6221c004885f067208844a183fb012a15442b28435006601645bb84e50146025413c8671020615c44d48943051e04a439d839d0892069a004c51714a610d4019805916ee2d9419c822109ca221c0ae81590302173c12385530c4202541fd8aad020e040411782ff030600242eb80eb04f6140c05a418384862dac59b831904f501665bb83390a2e221c02c827d07720d920c0c517067213940ac8221110e2be45e883fb17de13c20aec51714a610d401983390442)))) (q (q (ReplayFast.packedGroup 6 0x4141608079049a131c0b7805d001e13a41928627043e0dbc1b881d50bd1003e0248221070e003c1238127000d01e6024809d0da2036c152818300f208f2082c10504c20b5c2fb877c820b1bec38088830ded036e34780db04c21bbc37b889d0e01036e16b84030ed9034e238803508720d1403d8077067605bc0a880db0356175c29485c11651034616d80a788720fda006c2e708e2051402481cf049e135c04980d107862dc4006815107f60e9419780a705fe04140698197049a174c60082ed01ee04ac121400d85ce11c40498173028a2dc40e7812d01a200345b481b10ee6097c389870f11ce1c1a0d8c77d04be1c7a0b9c33503c10036173812d039e024c1278677028a11c45b880d10092175c1fd85d3074a06dc00684490f9a1e1c3e084130f4d0516259811b05d60b9c024804b049e073c08d810d045a233c2eb81730aca05142b94173806a14a40da81b102e6275a116c1cf049e0f0c116811b05d7057c3b982610df90b9e0e7824f14ae0f0c117822d012a01340ad811a836b00d429481b485b708bc1fd833514ad0a2e110805c84fb17640e7423785622cca0e9c095044a0a8446c81d30bd2062c02683a9065e12e412142198562163a0e7c2510ee609440e741ff8bde04fc2fb82d704aa0fd20f4c28b0126160c0528a630b3e23020e7c2550e9106de11284b31206189c1a28b29076620f20bdc92905b20cec4a18bb882ef15b407ec04d12860fdc08485ea80a30aac566403190b208940db805110a617dc2fa888308f6090c0a9825d0baa00c2028c0510bed01ce195827c80a32164112847b0902090c11e805100e600c4071c5d5050100c6018801b0f5501ce112899713de231a028c2250bd608f412181cf132e27bc2ac81bb02ee14d407180fd038a01cc00383fb00a20da41bb87a902f613f20e7c281001217545cd41b7844a17bc31388750bca17a40f48243047a20d45974171812a0a5c28c892d06760ccc026805d02e210320c5cb2300b903c60a98542816b07fc40a406f81d201bc4c880f080df05dc29e40278e6201bc4cf80cf0e76009c291851913b5009e000806f019e1fcc01389d904ae1ce2013c027133e01bc2ba87f30432171430d873880df000439c87f310ba1c8401381cf133e1fcc39b806f002a1cd4067873b0e62062c39781b70e660b6c398818b0e762e7405a41b788520b6428c8943027901be067873b004e073c3f98731031601bc2f9418b88d210cc1f9833b0315009e0138730816b26ec3914027819e02d40db85470e6e009c393850d079a1ce42a889d90b55009e11b81cf0fe6267c0138728847f24dc395423790be1ce20dbc7f30e5e13bc39c41898376090a073c573012208fa055c1530485011651684ba8073011401c83390a4a201400481b705ce127c3478592808b00240db82e7007202ac2928339100a12142b2849f0312073c0358237008a1ccc39a873b0e562e94073403980721ce2173c525085506de2138292822b007c1af83e3000e0454207410f80ba14b408781b70ae509a61348a0283b3072c0ec804c83f308440fc85c88417083426741d383a622420ebc1d704160472080c32313f1014e5b6833308522db456583b105123054080815900a50b9619984e085b716ec11242d98a3225a2168c265133206cc19d83f3143e0852104c4110412277c3c242bb93520fec1fb82b9867208562ec843880c7018c0a38064830b08540c28006855f047c07b42a584863014009429f937e24ec1bc823c853726fc1d28a130cf608f43aa837301fe18ea079c43510ed034615083c280e303e429d81d100e1033e2e787310e660a6c152829e8183030406880f28183033c060855f085d0a9600087390ab62c7214fc28d00d6000439c855b12420c1c034894303ca10bc04d872685371ce414d872f0e6e1ccc3078617053e1cd4152885f155a042439480bb0e56260c25d8726854b1cbc58e8728853f183c30b83750e460a3439285510ba6232c258872103ca19b41a38702853b138427385250ce10a6e14684af00d6200c2e8829181f21772034c72f083e01a2146c7390b5e1cc2092c433024901d6376807480bf146402f411788d2045a0ffcad903fd0a2e0a6800281b3184406c4289887a11da007c43d001d003621e800c848310f412040f5887a03d213cc43d073d09d621e839a81ef10f407b4247887a128a009c44f0025090e2238012847b112c00940f181e2004a0e2c1c5002508d622e80128463118400940e381c6004a074c0e9002503be0778012844b117c0094221871a004a10ac49d0025084e2468012841b12240094205890e004a0ecc45b0025074e22c80128397115c00941bb872e004a0c2c4990025060e1c4801282ef0e6400941538722004a03ac7ed00e904d618e829c80bf080402f41178bbe045a092c619065904460f48a8e821b10c4236403b840600ea06bc51301ad0196168806481db012c5224027886a009a072c42706f5036e13383e881b30aac2d140d1886a04d205bc6110b3902b62188380810b11c451c406d8aaa25d2035c9a10e4a0984375806d00d61c9a036c2bb0e5601b403780f90e5e00043988739010a1cec2e788d50e65021639282610dd626843f9824f0be6175c4ed88f11106148c16089f717820934199815280db0ffc03780f913421fcc0bb873300da2354393406d9342) (q (ReplayFast.packedGroup 6 0x2bc0018a5708e2003c0918b7100221fdc049811b054200340db802507f6158414d8073065e0eac121811f0812172c09385dd09fe09142e3846f03262b8a008c4b3001f00442e9800f0006295c014808508e2046c150817e8053003c3c280110006295c238811b001a029a012c4710092036c1fb400f80060acc158810d119e003c2ec8011804a00445b4800314ae11c408d82a1001a00a404281a904961e9c23e8134804b00445b4800314ae11c408d82b3001a183c02b83af020a29040be88ac802300ec00182a114ae11c408d80250076004405286270006295c23882b302a6090c009811f05dd00ee00182b3056204340018011064e295c2ab847102360acc150800d02fa053c05d844300f500460018a5708e2046c008803b001a000c52b8471023600440ad85d50275012607683f6807702140ad40298f0a0ef2008c003020a233c00182a1027e295c238811b00220a043ea40118baa003e0018a5708e2046c0be800d029d000e0068029012600ec266800316d22cb403c4003805200442668003012600ec119857d086a0f0c052800d001e11a4112894308e611c42ef862702aa0fe4068832b09222b0c14880a905fe0abc07b840f02260352014c00d001e11a410180290bae250c599809c8053003c10189430052003c2348203010601242e880748093000c00780a504060894234862701a6009609f87c110b21f52007c00f165a000c2f5854b13de00342e882ad0b9e05b2007c003132e02542f5854b014a0044031862680070044006800f16d201245968025000601e62e8819d05210096007804916d201e4012822f04ce0674596800d0ba2025a03cc025001e01245b48011025601e204bc68f0bb901e62f583fb066a00a42b64025801e174400785d3001e2cb4041804900e9003e00880250172024c1e18063099a2b54007857d00f2089404b80af0baa1f0442c81f3023102be06387d4812f0b04560813e80f300944818010804b00440128063001e01e44a180970bb200a204bc079044a114c008802500c6003c0c1868f0f822e6c1a94079804a004404b8078810f25b42f9847f0f4901e6008802500c601e4007800d068216f4043822f04ce175c04e408787ee0fec1b48233045e09ec0ca847480f3018c4da4073802626fc11e406388d210c41fb40258022003404a8063010a0134039800f004a2ccc2ea809c804b0044039800f00c601e411280af004a1f542ea8086804b0fc4112808502c60094583805d0a4e0d3c07283d504f20c92057c00f06621f0423f83e080f301cc04a8078813b2b0c1f2408782ca1a0c3e240798bd201e42f54073812a00440318085009a109c23481a100e601942ec80870022127c3ea85d5079101960de8ab100ca0902039c469141202140268427040a03b408e8ab1048602bc061893a80c7018c007809d08a608940c1807302de07f2039c0630022003c04e8225028a250c599868f08e20fb40a1800d02c601742ee84ff00e62b0a0c1c7cb0efa1c040b986aa828700340a1409d812a018c04e817f83fa1f540b7c7c10f4e239c3af414580c61a3c04a800d0bba13fc0ad885f0a9d006e0a2801b0ed9059e018833082b71f5411387a680e7163403983d504f1027604e889080c7004424f8011012a04342f6801108d210c403180ed025a1f52076c2a5053e0fca031c469012a00344488aa905c20c740768063028706742ee411d837a2ac403282dd068609041e9820a81db0034234889105c22aa40088431034202540868155037a019408e806712661fbc18e85dc81a318c40e080ed00ca0a1407a827501a104ae0148942814f175c093401180221744053820300222da4234817d02dd00460538203128611a400880930786086412287c10ee6059c3c34011814e250c1018469001a1e140088b33028500a6119815502b5004600680a708d2080c3c2812b014e080c238894300520fc419f801102b708cc0ad8948805300340538469040604ec3c283bd087200d41fc802904a505ce23e847f0f6100a6107894308d2058c0eb802500ba2c1c28e81af09f613e40148324814f029c5b4804902fa2cb4006817316e22d0a0b9c0a716d201240be8b2d02df003458d416588fe0c420a8c75d103a24aa096c12d0eee1db44938778825b04b43d587ad08021d62096c48310d2226c3ef89270ec9029e053812d001a17ac46782e102fa12cc0a7c53b0bb9051624184f280371eac3a1801b0f59050e12285dc818f216443487a4814f04b400785eb0bd2189c4428095014e158c063412d801a2dc40968087028605f42ee86fd08461e1a0a1c0bb012a2c5a09dc785024d04b65b8800f0f0a0034095c5d5024f053c2ee400f8506003c3134123812605ca08dca570542159419d846307f5018e5968267046e11340a8822f0316081c03180f503a5041615882b30219036e0a982a480f710941f9807b142614f42ea82df151204ec0d240d38a96048c05285e3128621b458380251291031e0498acb07f62a4c00882f502ca2392024c203018e00ec0bf809510be1d542f5833b08c5006e164801a801f156c1018755007617ac024804b04562652006c1cf0ba6003413e800e81a3161c2a0400d801a046c1738471028a01240e782a1095602762f48079910a189a007c24f039e003408d814505ce11c406880d3066a0fcc02481430096) (ReplayFast.packedGroup 6 0x6e07489630049005e00187d2800b0a6400b40038002001442e8002802f060418c40058006001400b8acf003611a4000401b8002009c0018005002e184402a80b70036093c2e7809c804f000c002801701b2210c137802702220132013c003000a005c567826f1349006e0018843159e02dc08b4017800a0a340014005800a000200ac2710266023c06e4005800a094400a4005800a1f5200ac73b000b00c400282510001004625b8000800b000400280110062000c11289eb002e166c0088031000a08944f580170bb200ec00a872f047e1cd200bc0050062005401d8011002e08945ce807910be10a400d4015844a000c03289ef10a60cec0a9802a800b000439b803b005a00c400a80270076154400286710a7e15d401c4015807600b40138011006200ec001801504ae03e45c440398bb2021a013c03100ca0162008c001006209440138011006200ec027822500ae012401c825d10fe089411e89a905720fea01cc03900c6014201cc03b00620044027803900af089400182bb0c7900e6027803b004e00c401c8011044a0854024404f809e11fc0138011074217ca013c0110062000c2a8806504a20014338802701e208940c3402780621544032825100220014338853f0aea24bc0134005800627b419c85d70009009e0188251009d0046000803104a21cdc000803104a2009c38280310076015c07c801101f200242c94057804e1c14018803b00ae08941048a0b0021015e02b8059807600b2028c031007600240284057804e00c401d800304ae13fc02b80f916e9015e0188551000601640028a0b0672040c0428405044a11cc14e8a1d00ad016601387050062000c12b803b0a2e0142027c03b0e5d009e0188059000201a401d804f01f2009c0188039002101a6018800100cb1544001848502f60012027c001006200ec013804f00a31e1400840318fa20194018803b00a21f3a032c7310076019435186fd00d2067446f871480d31cc40188003178a0aac5998001012a250c4cb406580060aac01883c30f2d01462ec82f0806300c4398879700a2000a00bc017044a10a40244061830a0182018c0310e0a067401d83e4806300c40004061831208f40778006806300ec3518060802f00ec0d3801707ea00c4530406180c20894034806b0e610186032806900c21cc2035c00300d605d42ed4061800601ac01d8087018e17c415b817508e20182035c003010a0182032c0030e62105c4a181750fde0192018c2cb006101a60be8065975a177200bc0170eb9018e1e7870280b3000c1558ae08077000401d84ef000501560ef800280771cc42858002805b1cd44ad872e805309543a9400d8426001a001c001001a000c067400d83fa0034014803b0006156c034802d0e6601ac04d8058805b00a401d855b122e1924001800d0e761cbc0168723058e216428a855b05ca27cc3248009044a17ac15f81e5001e03fc07e84910b0608f420480b309f900b60148009001a000c2eb8b0d0bd6250c23983eb07e20b640168277037100ee001800d00520cc431388cb087e1c8c163816702a1004e0a98013004b01bc0778586803703a40398ade801b00342e9801b0052156c31a401b801a1764001800d00aa0094234843107e60cac510849f0faa00ec0488089021a006c2eb8997103606fc22181570295006e02a84690862003424f8003004a006c3ea403b8006003401d85d70e56120c0f8403b9442000c4d4800d08d208f42eb85b8804b11a421883f306560cd4510849f161a17ac01d8063012202242eb807502ee009403281e703c60f4c1068243099e040406580c90706273c295403b87e60cd401d89a900e90156014800d08d20154219848b095a04f41f980890122136426e8b190ae6052c0ed85ea80ab000c29d81fb002100962f581dd05b9003600685d1004a000c23483070e6100960068055001a0384012406389a203cc2b38b0e801b018c006401b825a0122006c01b024a003200dc00d086611a4001801b140e26c40488083132e206c03d893f056a076c04b848b0a8616b413a83e3040a133c097823c812f284c2a1408380061cec041813f01c6006a041c469001a10cc00180790e61006e001873b08d20034219801b005201e4001846913de24fc2a8848b086612b407e8089037e14fc2ba824880f711a44cb8b0d086604a40e480a280370034219800308d200a439d80790036012203cc3f3027a0cec26c8b0e80eb2c340bb8a4b0bd500360068063893e00a201dc9a9007604241518ae7029100ee4cb8591008e0522006c469001a18640018bb30e610036234800d0076009405d842507e600a44f7855113ba0cec084804d03b6150c02bc5ad04e900ee00184690052009405d842507e60cec01d8109057e13fc031403b8052009400180bb135200ec02b4063804e2d743934057827e000c01280e30e7500ee234842507e60cec4ee8329050a17540fb8114804b000c01380248053000c398400d8006009c00680258a7600462ee84070e6d003e08480ff00e60fea006c469017608144d4823c800700340018a5708e2046c007812316e200445b4817d09662c6a008c00314ae11c40078b710246046c00680110fee029c0018a5708e2003c0918b7100221fdc08d800d004a029431381270bba07a4122402580060a8409f8a5708e2003c5b880110236))) (q (q (ReplayFast.packedGroup 6 0x31c03c80410bae0122014c00100aa00a4005805f002d00a600080470052002c038806e808f000402a8017174e2cc41548029001a02ec0688069084a029c5fc40298052020400b4029801600440378055002200340318029002e2e9c0238b310bb210e40008069867601dc06a402980aa063c00b400d801601cc034800d0bfe1bb40388000801b002c0348073005200342ea81fe80e701cc0348079001501ce0068073002d01e6015825900ad01be02b825b00a101a62eb800c806f00ac1318050801b003401b800b00cb20340fe402980521df201bc00d001600fc02a8037001a002c0fe826106ce014201fc1fd04be00aa012c53d0a7e00940a981bb04d62dea01bc00d007200ec03485d9110600b2006c055001600340288263006d003602a800b001a015c12c8037813e00aa006c0490016093c06f8031007200dc2ec800d160a00b201bc0df006200ec20f85d900f201ba011c02300a9007e02a8a2d0862030c1f983f7066a2eea006c055017e187c09c8239001a134c0e581d91662085c090400d841a0032007c52112a5002e00585cf001d005602a802d000210741e18050801f002c007804f012e00c428685d5033e00b2007c0390016005c04b800f010600c4039802b006e144c0008515007e192402680150bb9003e00b80970002015400580650a2a00fc324804d012a08c41fd8333003e003c35d40978016005c0048000810701a400585d5016d02062cc805480ff015417484e109ce09b456b83fb07e6017418f822904560e3c0668a3a80f70154136831f00a60fea039c0550a2a2f3200ac055082200542b440658a2a00fc2c185cd138627dc05980b10baa0d7427e4045945a111201fcbcf00a9007e0e28072801701ec00f800b00a200fc0248097006200b42e9841b00ad007e005807b005a00fc00f800100a2012421885d300ae005c14982230055002e005804f0092140403d802d005e067c018402f8002007400b401f8016007c024804f013a224a013c055174e2ed4563852f02b20b9402e401f80160124027803b0a02005c00f8b590061007e000801d80aa024c040400b807e0124013801d003e01140158083002e02f403f8051006200bc21180490a1212bc0fe804300ca16a40d485d9005a025c16185810afe02840054083808a007c00e8017010601540e88000808b00740fe803f0022005c06e8057014601442e888290059007e024803b003e00ac284809b003e00ac01d804516b600c2022c0170a4210ac000401f8076012401f801100a2027400b801f0062141c2c5401f8a4601440d4804500ae00045b284a10059004602a8011002d0076024803f003a174c02b80a50056005c05e803114aa000400f802c817b030400040a580aa027e05e8016803b01541798049007e010c03285a9007602940188017017a00ac07080510ba6015c0b5809f005e107c283818d01ae0d240b4801c81c300c420f81a90002031c47e802c814b015401d81a901be014400b80bd0066174c02b8001014a070c01640df81be015206ccb7900a901ee2e8803e80e3053402a403f807e012401c807b00e200e401f80d900aa01c401f8049002e225403f4071800200e401f81fd004e005c0388075125501c602a84930056022c2ec8a1f006201c445540dd8a46011206cc075049101161008054807f012401f804f0072009c02289b700ad011601c8045007e012402785d907ce00b2057c92f007500fe0008055002e0124057801f018200fc003802d0062014452c8056815f015400b80bd005600e40138049015e01540248017017a00ac28485d9052101160008055009203640278501002e03740228a2d006211142c5805081bb03640278049002e224c07c80c70139036e02a80630092013c280804703660cec11a831a81b3005c013800100aa012405e802b0072032c05740d396b200ea068c05504ca266406c81b28197034c06580d081b30cec0258553021a035602a854f09ce057c297400780aa187c13280bf133215ac0d9833b08ce0ba41fd83b700ba0e1c27382d504560c5c18a8131000d032602a833b0666137406440d380aa02fc1328999145a15ac0d9833b05d20edc14583fa81a3015413289990ad606cc19d8235143e0d12067c1910e35011e02a8265008e0aa44ab8ba70439007e02a84250a5a15cc02581b3054e058430f856b042e08ec0f581f517b2043c18f801f10760fc445a83fd0a61032e02a80c704ca26642b581b3046a0b42064c05d17b1031e02a82710852136a061c05508620682055c235030a02aa05dc43105250296290842702060ce4505810b070a0f6c05240b98b9e012205bc869005902be26a8056815301240168b050061029e0248031005a01d40a0405384620132001c00300a5029600182888147000c423409d800625da020c0030081026e001865a812f000c31b409180061252044c0030949021e00181a2810b000c471408380062efa03fc00300fd01ee00186f280f3000c5cf407580062f52037c003183501ae0018bf280d3000c54e406580061f82031c0030c410166001862480af000c3a8405580061ce2028c0030dfd013e00187e48093000c3ed403b80061f2201cc0030fd100c6001878c805b000c3d7402b80061c72013c0030ecd004e11a854d0025009629f82bd0b8a07b410d4005826e0012003c211000d) (ReplayFast.packedGroup 5 0x22c50f8086800f003c00b800b00720b3404a80070ad602bc2ba805500e9003e00b800b011e00e4065801b001e01aa017c071012a02ec05880bf16ae018c03e82350442090a014c425014e0102012c04b00d2024a00ec05f0a4602041a5856b00ee026a00dc0cb0bb5004e005808f0bb6002c0068071000602c403c82cd16ae00f402d824c801f004c00d809703ee0a3c03081c100a5003616781c70179000e007804f0006005c014850f005e00aa001c003005a005c006802500ca00042ee801d083200c2001c03b002e002c0008059000500ee006802500ca06a401d80490baa00042ee804501f100ee006803900ae003c02786d503f9009601280170002003c027800d03fa030c063801d005600ec2d88030804b151c00b8001001e013c00580c7016602b4012801d007603542e9803102e607ba014c00f0fde03140698029019d00be02380d0802308d4118809b00d20132007c00b001e004401f80008023003c05c800f005e03e40068017002200ac2e985ff0a12177202ac0b500a9035e0b880548007000c02a40d5820e0152069c3d100a903461ad8054819b057402a40c783a20152061c4b700a902fe0d98054817b29bc02a40bb958e015205bc6bb00a902ce235805481632ed402a406d80da0152056c3c300a902a642d805480bb017402a40a78a5a0152052c29700a9028e22a80548143258402a409f920e015204dc6c300a9025e55c8054812b2b2402a409395760152047c94d00a9020e49680548103227c02a407984ca015203bc09500a901ce119805480e30a5402a406982c20152031c15900a9017e0af8054808f09cc02a403f80aa184c0498445167e066c483881105c61814433402f8ba2003e006800b002e003c017805f000100be01f8039005e02a4007800b002e0164000403f801e0114000400f802e0044006803f0056018c00b800b001a003c01d803903fa011c53c8056801f002c00b8011001a00fc015800f00c700c428980d280bf01542eb8515179e024c3248ab90359016602a842d01262db4073833b0679009602a8269078608d4083401180aa09cc06c400f80aa01641e8805f0a92004400d800f004a06642ae858680bf01542908287179e2ae402680e9011e1aec103404780aa0a1c1344045808a0152008c055003607242c88ab90a9a03c2006c055001623e4000400b8022003400585d300f1004600080550022002c00b84b700dd00462e9800d8016003401f800b001a00440fe826100a100a62808b48801b0004014800b001a00da020c4250ae5008e02a84670862002450583d9015a030c4ee897f02b20c345da400d805200340058023002e)) (q (ReplayFast.packedGroup 4 0x1c05280830766026c0018009006a035a003c0050016005c02485010a12013c015801d0001001600385cf0002000c028800503fa001c2e8800c800b01240058007002e0b4c0478005017a00ac075800f0ba6022441b8056801f0b4c0548071001e01541e285f902260b12007c07114ba09fc05140058016001c16980bd015201c400b80030086174430a800f013202dc039809f128a051c305806704220e4c00c84c5000a15ac0bc400f800e1854021800b05a602f405481a9002e000c00780fb022625442b5824101ea03340fc81cd00ba027a007c07106320e4c10b814700e601dc4ca40078002000c007806f002e001c2b485dc801f175c003c0390092001c0fe8011009e003c36a80568023000c028800703fa098400b80110182162c0184011800602742ee400f800e07f400180510bb2003657e802c800f005c005808f0072001c048800d015e003c035800b011e022c009808d00fe00a405080c900d9003e00b8039000e0244001800b011e0034057803300e2012404a85d9017e00b400a802312ba00c2006c007002e002c0478039001e01ac005808b001a004c03080ab00220fc403d400f8006002c047803700e2036c03c8095003e00bc0128573004e130425f8020800f005c005808f00560124003805702d60214005808f0006) (ReplayFast.packedGroup 1 0x5000e013c00b850f0056000c0004007802e000400380050016002400e80310a2600aa001c00b00be))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438093 : (runProg 6 (evenMask 217) (s2438093,get4 s2438093 0) p2438093).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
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
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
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
  intro h58 h60 h64 h122 h123 h173
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u173 := posOk (f:=f) (i:=173) ((endpointIff z 44 (by decide)).mpr h173)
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
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u62 := (R u60 (R u58 (R u57 Z2947 57) 58) 60)
  have u50 := (R u60 (R u58 (R u57 Z2948 57) 58) 60)
  have u42 := (R u60 (R u58 (R u57 Z2949 57) 58) 60)
  have u26 := (R u60 (R u58 (R u57 Z2950 57) 58) 60)
  have u124 := (R u60 Z3052 60)
  have u205 := (R u173 Z3733 173)
  have u207 := (R u173 Z3735 173)
  have u213 := (R u173 Z3739 173)
  have u214 := (R u213 Z3763 213)
  have u179 := (R Z3791 u214 214)
  have u184 := (R Z3831 u214 214)
  have u188 := (R Z3863 u214 214)
  have u208 := (R u207 Z3875 207)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u140 := (R Z3432 u206 206)
  have u143 := (R Z3462 u208 208)
  have u148 := (R Z3508 u206 206)
  have u155 := (R Z3574 u208 208)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
  have u171 := (R Z3718 u208 208)
  have u176 := (R Z3758 u206 206)
  have good : Claims4 f s2438093 := ⟨⟨⟨⟨⟨(R u65 Z21 65),Z1158,(R (R (R Z2191 u41 41) u59 59) u171 171),Z3247⟩,⟨(R (R Z417 u89 89) u105 105),Z1456,Z2388,(R Z3957 u42 42)⟩,⟨(R u70 Z668 70),Z1619,(R u60 Z2652 60),Z4031⟩,⟨Z947,Z1849,Z2819,Z4103⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1214,(R u60 Z2242 60),(R Z3311 u124 124)⟩,⟨Z481,Z1514,Z2424,(R Z3975 u62 62)⟩,⟨(R u71 Z729 71),(R u65 Z1673 65),Z2685,(R Z4048 u26 26)⟩,⟨Z989,(R u6 Z1918 6),Z2855,(R Z4122 u42 42)⟩⟩,⟨⟨(R u70 Z271 70),(R u123 Z1355 123),Z2306,Z3906⟩,⟨Z555,Z1534,Z2468,Z3991⟩,⟨Z790,Z1743,(R Z2750 u125 125),(R Z4066 u42 42)⟩,⟨Z1039,(R u71 Z2000 71),Z2903,(R Z4140 u50 50)⟩⟩,⟨⟨(R u71 Z310 71),(R u60 Z1394 60),Z2362,(R Z3936 u62 62)⟩,⟨Z609,Z1573,(R (R Z2588 u113 113) u122 122),(R Z4011 u62 62)⟩,⟨Z889,Z1798,Z2793,Z4084⟩,⟨(R u70 Z1097 70),Z2059,Z3199,(R Z4160 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1191,Z2201,Z3257⟩,⟨Z451,(R (R Z1476 u89 89) u125 125),Z2410,Z3961⟩,⟨(R u70 Z676 70),Z1623,(R u60 Z2656 60),Z4035⟩,⟨Z951,Z1880,Z2836,Z4107⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1309,Z2253,(R Z3316 u124 124)⟩,⟨Z504,Z1519,Z2432,Z3979⟩,⟨Z745,Z1720,(R Z2694 u124 124),(R (R Z4052 u26 26) u42 42)⟩,⟨Z996,(R u70 Z1941 70),Z2859,Z4126⟩⟩,⟨⟨(R u70 Z278 70),Z1365,(R Z2324 u105 105),Z3914⟩,⟨Z564,Z1541,Z2478,Z3995⟩,⟨(R u65 Z830 65),Z1752,Z2780,(R Z4070 u50 50)⟩,⟨Z1048,Z2005,Z2909,(R Z4145 u62 62)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1404,Z2367,Z3944⟩,⟨Z616,Z1582,(R Z2593 u122 122),Z4015⟩,⟨Z905,Z1827,Z2800,Z4089⟩,⟨(R u70 Z1103 70),Z2063,(R (R Z3207 u122 122) u125 125),(R Z4167 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1198,Z2223,Z3294⟩,⟨Z460,(R (R Z1480 u89 89) u125 125),Z2414,(R Z3965 u50 50)⟩,⟨(R Z709 u143 143),Z1632,Z2666,Z4039⟩,⟨(R Z977 u148 148),Z1886,Z2840,(R Z4113 u42 42)⟩⟩,⟨⟨Z187,(R (R Z1319 u89 89) u122 122),Z2260,Z3382⟩,⟨Z521,Z1525,(R (R Z2456 u64 64) u176 176),(R Z3983 u26 26)⟩,⟨Z775,Z1725,(R Z2699 u124 124),(R (R Z4056 u26 26) u50 50)⟩,⟨Z1001,(R u70 Z1949 70),(R (R Z2885 u64 64) u184 184),Z4131⟩⟩,⟨⟨(R u7 Z286 7),Z1380,(R (R Z2328 u105 105) u125 125),Z3922⟩,⟨Z569,Z1563,Z2484,Z4000⟩,⟨Z873,Z1775,Z2784,(R Z4075 u62 62)⟩,⟨(R Z1055 u69 69),Z2038,(R u123 (R u121 Z3037 121) 123),(R Z4149 u50 50)⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z1413,Z2372,(R Z3948 u26 26)⟩,⟨Z625,Z1586,(R (R (R Z2618 u49 49) u59 59) u179 179),Z4019⟩,⟨Z928,Z1834,Z2804,Z4094⟩,⟨(R u71 Z1144 71),Z2161,Z3231,(R u71 Z1144 71)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z1207,(R u60 Z2231 60),Z3304⟩,⟨Z469,Z1510,Z2419,Z3969⟩,⟨(R u71 Z721 71),Z1637,Z2677,Z4043⟩,⟨Z981,Z1895,Z2846,(R Z4117 u42 42)⟩⟩,⟨⟨(R u6 Z255 6),(R (R (R Z1344 u25 25) u59 59) u155 155),(R Z2274 u124 124),Z3696⟩,⟨Z527,Z1530,Z2464,Z3987⟩,⟨Z784,Z1733,Z2736,(R (R Z4061 u26 26) u62 62)⟩,⟨Z1032,(R u71 Z1988 71),Z2892,Z4135⟩⟩,⟨⟨(R u71 Z302 71),(R u60 Z1384 60),Z2358,Z3927⟩,⟨Z577,Z1569,Z2579,Z4004⟩,⟨Z880,Z1784,Z2788,Z4080⟩,⟨(R u70 Z1089 70),Z2048,(R u123 (R u121 Z3041 121) 123),Z4154⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z1425 u124 124),Z2381,Z3953⟩,⟨(R Z631 u69 69),(R (R Z1613 u64 64) u160 160),(R u123 Z2638 123),Z4023⟩,⟨Z935,Z1841,Z2808,Z4098⟩,⟨(R u71 Z1152 71),(R (R Z2167 u105 105) u122 122),(R u123 Z3242 123),(R u71 Z1152 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1181,(R (R (R Z2193 u41 41) u59 59) u171 171),(R u123 Z3254 123)⟩,⟨Z421,Z1457,Z2394,(R Z3958 u42 42)⟩,⟨(R u70 Z670 70),Z1620,Z2653,(R Z4032 u26 26)⟩,⟨Z948,Z1850,Z2833,Z4104⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1215,(R u60 Z2243 60),(R Z3312 u124 124)⟩,⟨Z484,Z1516,Z2429,(R Z3976 u62 62)⟩,⟨(R u71 Z730 71),(R u65 Z1679 65),Z2686,(R Z4049 u26 26)⟩,⟨Z990,(R u70 Z1935 70),Z2856,Z4123⟩⟩,⟨⟨(R u70 Z272 70),Z1356,Z2311,(R Z3908 u26 26)⟩,⟨Z557,Z1535,Z2469,Z3992⟩,⟨Z791,Z1744,(R (R Z2751 u113 113) u125 125),Z4067⟩,⟨Z1041,(R u71 Z2002 71),Z2906,Z4141⟩⟩,⟨⟨(R u71 Z311 71),(R u60 Z1395 60),Z2363,Z3938⟩,⟨Z610,Z1575,(R (R Z2589 u113 113) u122 122),(R Z4012 u62 62)⟩,⟨Z892,(R Z1820 u164 164),Z2794,Z4085⟩,⟨(R u70 Z1099 70),Z2060,Z3200,Z4161⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1193,(R u123 Z2202 123),(R Z3261 u125 125)⟩,⟨Z454,(R (R Z1477 u89 89) u125 125),Z2411,Z3962⟩,⟨(R u70 Z677 70),Z1628,Z2657,Z4036⟩,⟨(R Z973 u148 148),Z1881,Z2837,Z4109⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1312,Z2254,Z3320⟩,⟨Z506,Z1520,Z2433,Z3980⟩,⟨Z758,Z1721,(R Z2695 u124 124),(R Z4053 u26 26)⟩,⟨Z998,(R u70 Z1944 70),(R (R Z2880 u64 64) u184 184),Z4127⟩⟩,⟨⟨(R u70 Z279 70),(R u123 Z1366 123),(R (R Z2325 u105 105) u125 125),Z3916⟩,⟨Z565,Z1547,Z2479,Z3996⟩,⟨(R (R Z840 u89 89) u113 113),Z1754,Z2781,Z4071⟩,⟨(R Z1051 u69 69),Z2016,Z2910,Z4146⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1406,Z2368,Z3945⟩,⟨Z618,Z1583,Z2594,(R Z4016 u26 26)⟩,⟨Z907,Z1828,Z2801,(R Z4091 u42 42)⟩,⟨Z1105,Z2154,(R (R Z3209 u122 122) u125 125),Z1105⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1200,Z2228,Z3298⟩,⟨Z463,Z1481,Z2415,(R Z3966 u50 50)⟩,⟨(R u71 Z714 71),Z1634,(R u60 Z2667 60),Z4040⟩,⟨Z978,Z1889,Z2841,(R Z4114 u42 42)⟩⟩,⟨⟨Z188,(R (R Z1320 u89 89) u122 122),Z2262,Z3384⟩,⟨Z522,Z1526,(R (R Z2458 u64 64) u176 176),(R Z3984 u26 26)⟩,⟨Z777,Z1727,Z2700,(R Z4057 u26 26)⟩,⟨Z1002,(R u70 Z1950 70),Z2887,Z4132⟩⟩,⟨⟨(R u7 Z287 7),Z1381,Z2329,Z3924⟩,⟨Z574,Z1564,Z2485,(R Z4001 u50 50)⟩,⟨Z875,Z1777,Z2785,Z4076⟩,⟨(R Z1056 u69 69),Z2042,(R u123 (R u121 Z3038 121) 123),(R (R Z4151 u50 50) u62 62)⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z1415,Z2374,Z3949⟩,⟨(R Z627 u69 69),Z1587,(R u123 Z2625 123),Z4020⟩,⟨Z929,Z1836,Z2805,(R Z4095 u50 50)⟩,⟨(R u71 Z1146 71),(R (R Z2164 u105 105) u122 122),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u71 Z1146 71)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z1210,Z2232,Z3305⟩,⟨Z472,Z1511,Z2420,Z3970⟩,⟨(R u71 Z723 71),Z1638,Z2679,Z4044⟩,⟨Z982,(R Z1900 u69 69),Z2847,(R Z4118 u42 42)⟩⟩,⟨⟨(R u6 Z256 6),(R (R (R Z1345 u25 25) u59 59) u155 155),(R Z2275 u124 124),Z3866⟩,⟨(R Z550 u140 140),Z1531,Z2465,Z3988⟩,⟨Z786,Z1736,Z2742,(R Z4062 u26 26)⟩,⟨Z1034,(R u71 Z1994 71),Z2895,Z4136⟩⟩,⟨⟨(R u71 Z303 71),(R u60 Z1385 60),Z2359,Z3928⟩,⟨Z578,Z1570,Z2580,Z4006⟩,⟨Z882,Z1786,Z2790,Z4081⟩,⟨(R u70 Z1091 70),Z2049,(R (R u123 Z3050 123) u124 124),(R Z4156 u62 62)⟩⟩,⟨⟨(R u65 Z396 65),(R Z1426 u124 124),Z2382,Z3954⟩,⟨(R u70 Z661 70),Z1614,(R u123 Z2640 123),Z4024⟩,⟨Z937,Z1846,Z2811,(R Z4100 u62 62)⟩,⟨(R u71 Z1153 71),(R (R Z2168 u105 105) u122 122),(R u123 Z3243 123),(R u71 Z1153 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1187,(R (R (R Z2194 u41 41) u59 59) u171 171),(R u123 Z3255 123)⟩,⟨Z448,Z1462,Z2395,Z3959⟩,⟨(R u70 Z673 70),Z1621,Z2654,Z4033⟩,⟨Z949,Z1851,Z2834,Z4105⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1306,Z2250,(R Z3313 u124 124)⟩,⟨Z501,Z1517,Z2430,Z3977⟩,⟨(R u71 Z732 71),(R (R Z1687 u105 105) u113 113),Z2689,(R Z4050 u26 26)⟩,⟨Z991,(R u70 Z1938 70),Z2857,Z4124⟩⟩,⟨⟨(R u70 Z273 70),(R u123 Z1357 123),Z2317,Z3910⟩,⟨Z562,Z1537,Z2470,(R Z3993 u42 42)⟩,⟨(R u65 Z821 65),Z1745,(R (R Z2752 u113 113) u125 125),Z4068⟩,⟨Z1043,(R u71 Z2003 71),Z2907,Z4142⟩⟩,⟨⟨(R u71 Z312 71),Z1402,Z2365,Z3942⟩,⟨Z612,Z1576,(R (R Z2591 u113 113) u122 122),Z4013⟩,⟨Z894,(R Z1823 u164 164),Z2796,Z4086⟩,⟨(R u70 Z1100 70),Z2061,(R (R Z3205 u122 122) u125 125),(R Z4163 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1194,(R u123 Z2206 123),Z3292⟩,⟨Z457,(R Z1478 u125 125),Z2412,Z3963⟩,⟨(R u70 Z679 70),Z1629,(R u60 Z2664 60),(R Z4037 u42 42)⟩,⟨(R Z975 u148 148),Z1883,Z2838,(R Z4111 u62 62)⟩⟩,⟨⟨Z141,(R (R Z1317 u89 89) u122 122),Z2256,Z3328⟩,⟨Z507,Z1522,Z2434,Z3981⟩,⟨Z771,Z1722,(R Z2697 u124 124),(R Z4054 u26 26)⟩,⟨Z999,(R u70 Z1946 70),(R (R Z2881 u64 64) u184 184),Z4128⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R Z1369 u89 89),(R Z2326 u125 125),(R Z3918 u42 42)⟩,⟨Z566,Z1561,Z2482,Z3998⟩,⟨Z845,Z1773,Z2782,Z4072⟩,⟨(R Z1053 u69 69),Z2028,Z2911,(R Z4147 u50 50)⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z1407,Z2369,Z3946⟩,⟨Z619,Z1584,(R (R (R Z2615 u49 49) u59 59) u179 179),Z4017⟩,⟨Z925,Z1829,Z2802,Z4092⟩,⟨(R u71 Z1139 71),Z2156,(R Z3210 u122 122),(R u71 Z1139 71)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z1202,(R u60 Z2229 60),Z3299⟩,⟨Z466,Z1508,Z2416,Z3967⟩,⟨(R u71 Z717 71),Z1635,Z2674,(R Z4041 u50 50)⟩,⟨Z979,Z1890,Z2844,(R Z4115 u42 42)⟩⟩,⟨⟨Z189,(R Z1321 u122 122),Z2264,Z3390⟩,⟨Z525,Z1528,(R (R Z2460 u64 64) u176 176),Z3985⟩,⟨Z778,Z1730,Z2729,(R Z4058 u26 26)⟩,⟨Z1003,(R u70 Z1951 70),Z2890,(R Z4133 u50 50)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u60 Z1382 60),Z2356,(R Z3925 u50 50)⟩,⟨Z575,Z1565,Z2486,(R Z4002 u50 50)⟩,⟨Z876,Z1778,Z2786,Z4077⟩,⟨(R u6 Z1069 6),Z2043,(R u123 (R u121 Z3039 121) 123),(R Z4152 u50 50)⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1418,Z2377,Z3950⟩,⟨(R Z628 u69 69),(R (R Z1609 u64 64) u160 160),(R u123 Z2629 123),(R Z4021 u42 42)⟩,⟨Z931,Z1837,Z2806,Z4096⟩,⟨(R u71 Z1148 71),(R Z2165 u105 105),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u71 Z1148 71)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1212,(R u60 Z2233 60),Z3306⟩,⟨Z474,Z1512,Z2421,Z3971⟩,⟨(R u71 Z726 71),Z1639,Z2680,(R Z4046 u62 62)⟩,⟨Z984,(R Z1901 u69 69),Z2853,(R Z4119 u42 42)⟩⟩,⟨⟨(R u6 Z257 6),(R (R (R Z1346 u25 25) u59 59) u155 155),Z2276,Z3902⟩,⟨(R Z552 u140 140),Z1532,Z2466,Z3989⟩,⟨Z787,Z1741,(R (R Z2747 u113 113) u125 125),Z4063⟩,⟨Z1035,(R u71 Z1997 71),Z2896,(R Z4138 u62 62)⟩⟩,⟨⟨(R u71 Z308 71),Z1392,Z2360,Z3930⟩,⟨Z579,Z1571,Z2583,Z4007⟩,⟨Z884,Z1794,Z2791,Z4082⟩,⟨(R u70 Z1093 70),Z2051,(R (R (R u60 (R Z3077 u59 59) 60) u64 64) u188 188),Z4157⟩⟩,⟨⟨(R u65 Z399 65),(R Z1427 u124 124),Z2383,Z3955⟩,⟨(R u70 Z664 70),Z1617,(R Z2643 u113 113),(R Z4025 u50 50)⟩,⟨Z939,Z1847,Z2817,Z4101⟩,⟨(R u71 Z1155 71),(R Z2169 u122 122),(R u123 Z3244 123),(R u71 Z1155 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1190,(R (R Z2195 u59 59) u171 171),(R u123 Z3256 123)⟩,⟨Z450,Z1468,Z2409,Z3960⟩,⟨(R u70 Z674 70),Z1622,(R u60 Z2655 60),Z4034⟩,⟨Z950,Z1879,Z2835,(R Z4106 u50 50)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1307,Z2251,(R Z3315 u124 124)⟩,⟨Z503,Z1518,Z2431,Z3978⟩,⟨Z735,Z1693,Z2692,(R Z4051 u26 26)⟩,⟨Z995,(R u70 Z1940 70),Z2858,(R Z4125 u50 50)⟩⟩,⟨⟨(R u70 Z277 70),(R u123 Z1358 123),(R (R Z2323 u105 105) u125 125),Z3912⟩,⟨Z563,Z1538,Z2471,(R Z3994 u42 42)⟩,⟨(R u65 Z824 65),Z1746,Z2753,Z4069⟩,⟨Z1045,(R u71 Z2004 71),Z2908,Z4143⟩⟩,⟨⟨(R u71 Z313 71),Z1403,Z2366,Z3943⟩,⟨Z613,Z1581,(R (R Z2592 u113 113) u122 122),Z4014⟩,⟨Z897,(R Z1824 u164 164),Z2797,(R Z4088 u62 62)⟩,⟨(R u70 Z1102 70),Z2062,(R (R Z3206 u122 122) u125 125),Z4164⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1196,(R Z2218 u105 105),Z3293⟩,⟨Z459,(R (R Z1479 u89 89) u125 125),Z2413,Z3964⟩,⟨Z682,Z1631,(R u60 Z2665 60),Z4038⟩,⟨(R Z976 u148 148),Z1884,Z2839,Z4112⟩⟩,⟨⟨Z161,(R (R Z1318 u89 89) u122 122),Z2258,Z3373⟩,⟨Z510,Z1523,Z2435,Z3982⟩,⟨Z772,Z1724,(R Z2698 u124 124),(R Z4055 u26 26)⟩,⟨Z1000,(R u70 Z1947 70),(R (R Z2884 u64 64) u184 184),(R Z4130 u62 62)⟩⟩,⟨⟨(R u7 Z285 7),Z1375,(R (R Z2327 u105 105) u125 125),Z3920⟩,⟨Z567,Z1562,Z2483,Z3999⟩,⟨Z872,Z1774,Z2783,Z4073⟩,⟨(R Z1054 u69 69),Z2035,(R u123 (R u121 Z3036 121) 123),(R Z4148 u50 50)⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z1412,Z2371,(R Z3947 u26 26)⟩,⟨Z622,Z1585,(R (R (R Z2616 u49 49) u59 59) u179 179),Z4018⟩,⟨Z926,Z1833,Z2803,Z4093⟩,⟨(R u71 Z1142 71),Z2158,Z3211,(R u71 Z1142 71)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z1204,Z2230,Z3300⟩,⟨Z468,Z1509,Z2418,Z3968⟩,⟨(R u71 Z720 71),Z1636,Z2676,Z4042⟩,⟨Z980,Z1892,Z2845,(R (R Z4116 u42 42) u50 50)⟩⟩,⟨⟨Z190,Z1322,(R Z2270 u124 124),Z3545⟩,⟨Z526,Z1529,Z2463,Z3986⟩,⟨Z781,Z1731,Z2730,(R Z4059 u26 26)⟩,⟨Z1031,Z1952,Z2891,Z4134⟩⟩,⟨⟨(R u71 Z301 71),Z1383,Z2357,(R Z3926 u50 50)⟩,⟨Z576,Z1566,Z2487,Z4003⟩,⟨Z878,Z1783,Z2787,(R Z4079 u42 42)⟩,⟨(R u70 Z1086 70),Z2045,(R u123 (R u121 Z3040 121) 123),Z4153⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z1423 u124 124),Z2379,Z3952⟩,⟨(R Z630 u69 69),(R (R Z1612 u64 64) u160 160),(R u123 Z2637 123),Z4022⟩,⟨Z933,Z1839,Z2807,Z4097⟩,⟨(R u71 Z1150 71),(R (R Z2166 u105 105) u122 122),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u71 Z1150 71)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1213,(R u60 Z2240 60),Z3310⟩,⟨Z480,Z1513,Z2422,Z3972⟩,⟨(R u71 Z727 71),(R u65 Z1670 65),Z2683,Z4047⟩,⟨Z986,(R Z1902 u69 69),Z2854,(R (R Z4121 u42 42) u62 62)⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z1347 u59 59) u155 155),Z2304,Z3904⟩,⟨Z554,Z1533,Z2467,Z3990⟩,⟨Z789,Z1742,(R (R Z2748 u113 113) u125 125),Z4064⟩,⟨Z1037,(R u71 Z1999 71),Z2902,Z4139⟩⟩,⟨⟨(R u71 Z309 71),(R u60 Z1393 60),Z2361,Z3932⟩,⟨Z596,Z1572,Z2586,Z4008⟩,⟨Z886,Z1795,Z2792,(R Z4083 u50 50)⟩,⟨(R u70 Z1095 70),Z2054,Z3198,Z4158⟩⟩,⟨⟨(R u65 Z405 65),Z1428,Z2385,Z3956⟩,⟨(R u70 Z667 70),Z1618,Z2647,(R Z4030 u62 62)⟩,⟨Z945,Z1848,Z2818,(R Z4102 u42 42)⟩,⟨(R u71 Z1156 71),Z2170,Z3246,(R u71 Z1156 71)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438093 ok2438093)
