import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s1939563 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 119856968712216) (lf 155653) (lf 155653)) (lf 132504104607919) (lf 12544200349672429617172) (lf 141304358969569)) (node (node (lf 1319057) (lf 131954281152576) (lf 1319057) (lf 1319057)) (lf 136902151184565) (lf 68725987057749) (lf 3211569)) (node (lf 102815008776339) (lf 106115691405495) (lf 141302345490641) (lf 3285391)) (node (lf 10846928731713944436742) (lf 972891882211819716) (lf 140753663295664) (lf 17046683653))) (node (node (node (lf 73735) (lf 11275108392) (lf 73735) (lf 73735)) (lf 103366442524836) (lf 14899789974) (lf 9482770506746634698944)) (node (node (lf 83418980840616371454885892) (lf 14227947604) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 105016045559963) (lf 139103053717661) (lf 3440961)) (node (lf 12684861589) (lf 9371810785588751483038) (lf 16040648871) (lf 3416479)) (node (lf 828759099802173604) (lf 5436448837) (lf 1711438235534327868) (lf 14227767303))) (node (node (node (lf 237573) (lf 136351522422836) (lf 237573) (lf 237573)) (lf 104465886920854) (lf 15101272265) (lf 3178765)) (node (node (lf 100615985504407) (lf 138553498501216) (lf 100615985504407) (lf 100615985504407)) (lf 68723839311901) (lf 123710025195679) (lf 3195211)) (node (lf 12819095703) (lf 9445602264933595480224) (lf 7584178277) (lf 1089553)) (node (lf 11611234469) (lf 14966989007) (lf 140203773386943) (lf 17046683655))) (node (node (node (lf 9961593105864873607174) (lf 109963645616186) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 35737953443865) (lf 51133398212635) (lf 3277079)) (node (node (lf 119309428007061) (lf 139654889193596) (lf 119309428007061) (lf 119309428007061)) (lf 7084401006900703232156) (lf 53332690051105) (lf 3408225)) (node (lf 123708011454617) (lf 112163609419908) (lf 16175194287) (lf 14227767301)) (node (lf 11745452199) (lf 101553901350691461298487312) (lf 70927023611969) (lf 868369)))) (node (node (node (node (lf 1204357) (lf 131951596797976) (lf 1204357) (lf 1204357)) (lf 7084346957107568115856) (lf 120960776315028) (lf 141304358772929)) (node (node (lf 1543675923) (lf 116561655005256) (lf 1543675923) (lf 1543675923)) (lf 136902151184537) (lf 139103322218715) (lf 3424565)) (node (lf 981871590655615122) (lf 106115691372703) (lf 123709890896033) (lf 3482023)) (node (lf 12282306727) (lf 972891882211819656) (lf 2039929) (lf 10201653272))) (node (node (node (lf 1122439) (lf 138549740404776) (lf 1122439) (lf 1122439)) (lf 1499191) (lf 53332287332377) (lf 3187075)) (node (node (lf 117110136283283) (lf 139652204838996) (lf 117110136283283) (lf 117110136283283)) (lf 103366643761306) (lf 9298167940976811278492) (lf 3547567)) (node (lf 2214846491) (lf 96718788228421268288241696) (lf 62129454227497) (lf 3359103)) (node (lf 828759099802157192) (lf 761933) (lf 140754468700348) (lf 15033171975))) (node (node (node (lf 1286277) (lf 105565330604086) (lf 1286277) (lf 1286277)) (lf 31339772813337) (lf 14564270233) (lf 3293453)) (node (node (lf 12282159251) (lf 16643981412) (lf 12282159251) (lf 12282159251)) (lf 103916399665325) (lf 140202833862863) (lf 3391829)) (node (lf 1318945) (lf 5033730115) (lf 7181475917) (lf 11274616837)) (node (lf 12684992677) (lf 16040714443) (lf 1153061708313116862) (lf 12080783412))) (node (node (node (lf 1302663) (lf 12483067962) (lf 1302663) (lf 1302663)) (lf 94300641436780481776779288) (lf 1558297154224209946) (lf 3490073)) (node (lf 7969822186296669536392) (lf 9298023808193998979228) (lf 53332555735073) (lf 3514795)) (node (lf 1351717) (lf 1468216364241534982) (lf 17114718383) (lf 15033171973)) (node (lf 16040452263) (lf 132506252353741) (lf 70926889525345) (lf 16643981329)))) (node (node (node (node (lf 73733) (lf 98967321215016) (lf 73733) (lf 73733)) (lf 11363464596172608667668) (lf 14967054535) (lf 141304224686305)) (node (node (lf 84672462880915) (lf 13422641224) (lf 84672462880915) (lf 84672462880915)) (lf 1531963) (lf 121510733455517) (lf 3424567)) (node (lf 4093878293) (lf 105015911309487) (lf 9445746397715736690848) (lf 3449251)) (node (lf 26940786663461) (lf 58829979639883) (lf 13872528070709319761976) (lf 12080701492))) (node (node (node (lf 40134926082057) (lf 105565196386356) (lf 40134926082057) (lf 40134926082057)) (lf 11437260579666835849238) (lf 66526963769417) (lf 3350935)) (node (node (lf 7822230218758660702340) (lf 131956025983066) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 35738222026797) (lf 53332690034767) (lf 3260743)) (node (lf 6375596055) (lf 106115691421881) (lf 66528037642313) (lf 3506559)) (node (lf 102816082665643) (lf 14027432133) (lf 8658083951) (lf 868359))) (node (node (node (lf 1679517) (lf 123157516910646) (lf 1679517) (lf 1679517)) (lf 66524816023607) (lf 136903762026697) (lf 3244303)) (node (node (lf 31338296188951) (lf 16643981418) (lf 31338296188951) (lf 31338296188951)) (lf 139100906021021) (lf 14967070879) (lf 3539285)) (node (lf 53328528777241) (lf 55530236715075) (lf 1957999) (lf 12214255621)) (node (lf 3288719399) (lf 8781650092566125297862) (lf 70927023841393) (lf 12886089792))) (node (node (node (lf 1695903) (lf 138550948364346) (lf 1695903) (lf 1695903)) (lf 136901614297269) (lf 122060489179290) (lf 3211559)) (node (lf 50029859676187) (lf 69823350956091) (lf 106390194929471083827036192) (lf 3424613)) (node (lf 55528357437477) (lf 1646665) (lf 7583965233) (lf 868357)) (node (lf 62125695688745) (lf 8855446076609906966672) (lf 70926621089857) (lf 17046683665)))) (node (node (node (node (lf 1122437) (lf 109962437656616) (lf 1122437) (lf 1122437)) (lf 1387141674136010772) (lf 14899937478) (lf 141303956250817)) (node (node (lf 46731190542357) (lf 139651399532616) (lf 46731190542357) (lf 46731190542357)) (lf 1414164371881812010) (lf 123709890928797) (lf 3440955)) (node (lf 12684861595) (lf 140200551866527) (lf 1603338648727093284) (lf 3187075)) (node (lf 89464347826477860678582280) (lf 13826097355) (lf 140754200232120) (lf 12885426183))) (node (node (node (lf 7379454313395251101828) (lf 123157382692916) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 104465954168998) (lf 15101272277) (lf 3514795)) (node (node (lf 10256632912558071889926) (lf 15033204832) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 68723570860085) (lf 69825498701855) (lf 3457353)) (node (lf 14966595743) (lf 106115557171377) (lf 7449960523) (lf 1089543)) (node (lf 3288703013) (lf 1695823) (lf 14093889002892771967038) (lf 16643981319))) (node (node (node (lf 385041) (lf 136351656640566) (lf 385041) (lf 385041)) (lf 66524816023605) (lf 136903761928345) (lf 3277077)) (node (node (lf 84628054252196339615170568) (lf 138554572243056) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 139101174472877) (lf 17114587295) (lf 3490139)) (node (lf 123708011454623) (lf 55531042054213) (lf 69826438324303) (lf 12885426181)) (node (lf 11879702699) (lf 53331750395977) (lf 70927023808609) (lf 15033171985))) (node (node (node (lf 270353) (lf 119859653066816) (lf 270353) (lf 270353)) (lf 101717107875993) (lf 68725987057755) (lf 3457321)) (node (lf 10404224882845128286226) (lf 69823350956063) (lf 141302345490653) (lf 3359083)) (node (lf 94569275629700) (lf 99135754527523827993837576) (lf 140753663541424) (lf 16643981317)) (node (lf 91882494582086001678942224) (lf 12544200349672429617172) (lf 141304359002353) (lf 100065759117336))))) (node (node (node (node (node (lf 286725) (lf 123155503644696) (lf 286725) (lf 286725)) (lf 132503030833321) (lf 121510330671253) (lf 141304358969537)) (node (node (lf 1450129) (lf 136352327729216) (lf 1450129) (lf 1450129)) (lf 136901614280873) (lf 53332555767837) (lf 3309873)) (node (lf 120409073901723) (lf 106115691405471) (lf 123710025113761) (lf 3375473)) (node (lf 10846928735012479320070) (lf 7969930299079227113608) (lf 1040505) (lf 17046741118))) (node (node (node (lf 188423) (lf 11275157544) (lf 188423) (lf 188423)) (lf 103366442524820) (lf 1777753) (lf 9482770504547611443392)) (node (node (lf 99516071190675) (lf 131955623329876) (lf 99516071190675) (lf 99516071190675)) (lf 104466222637226) (lf 9298167940976811344076) (lf 3473729)) (node (lf 14832345237) (lf 9371810785588483047582) (lf 15973531814) (lf 3441021)) (node (lf 792726454291169416) (lf 6241787981) (lf 141304224522429) (lf 14228185172))) (node (node (node (lf 9887797121271134814212) (lf 138550545711156) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 1515577) (lf 16711950553) (lf 3195149)) (node (node (lf 10671562903) (lf 139653010145376) (lf 10671562903) (lf 10671562903)) (lf 106115557187757) (lf 15101321423) (lf 3211601)) (node (lf 14966579351) (lf 9445602264933327044768) (lf 8389533803) (lf 1187973)) (node (lf 12684992683) (lf 16040730831) (lf 140754603065566) (lf 17046757502))) (node (node (node (lf 1302673) (lf 116560715481146) (lf 1302673) (lf 1302673)) (lf 66524816023593) (lf 1558297154291458122) (lf 3408153)) (node (lf 6789122479188201341064) (lf 9298023808194401697964) (lf 70925010329681) (lf 3440993)) (node (lf 8264866511433774596240) (lf 116561924366468) (lf 140203907735759) (lf 14228168788)) (node (lf 12819226795) (lf 132505178595529) (lf 70926889590897) (lf 1187946)))) (node (node (node (node (lf 1204359) (lf 136349643374616) (lf 1204359) (lf 1204359)) (lf 8855234388183685070992) (lf 118761551593620) (lf 141304224751857)) (node (node (lf 10134659219) (lf 119860189937736) (lf 10134659219) (lf 10134659219)) (lf 136901614182553) (lf 123709890977949) (lf 3473717)) (node (lf 981886983952629915) (lf 140200686117047) (lf 8302034753247350751392) (lf 3252619)) (node (lf 12282355879) (lf 972891882211803272) (lf 8658034793) (lf 11274616839))) (node (node (node (lf 1237127) (lf 139649252048936) (lf 1237127) (lf 1237127)) (lf 3825655831) (lf 66526426865737) (lf 3219847)) (node (node (lf 117110136316053) (lf 123159932829786) (lf 117110136316053) (lf 117110136316053)) (lf 104466155389082) (lf 9298154428528259072156) (lf 3424579)) (node (lf 2214846487) (lf 96718788228421268288176160) (lf 66527500738633) (lf 3383707)) (node (lf 58827831877675) (lf 14027432139) (lf 16980345020) (lf 15033491552))) (node (node (node (lf 1417349) (lf 109963377180726) (lf 1417349) (lf 1417349)) (lf 66524279136309) (lf 16711884953) (lf 3326221)) (node (node (lf 12282224791) (lf 16912449636) (lf 12282224791) (lf 12282224791)) (lf 103916399665309) (lf 140202833862815) (lf 3424597)) (node (lf 53328528793625) (lf 1450199766641705027) (lf 7181475885) (lf 11275378728)) (node (lf 846773498580123812) (lf 14966972615) (lf 140203706269886) (lf 12214255633))) (node (node (node (lf 1433735) (lf 12483117114) (lf 1433735) (lf 1433735)) (lf 106115288719541) (lf 122060556427466) (lf 3522841)) (node (lf 7969822190145161576584) (lf 1564735) (lf 106390194929471084095537232) (lf 3539297)) (node (lf 55528088969251) (lf 13893181639) (lf 1144046262788145326) (lf 15033475168)) (node (lf 16040583343) (lf 132506252353737) (lf 70926889525313) (lf 16644186232)))) (node (node (node (node (lf 172037) (lf 100066832859176) (lf 172037) (lf 172037)) (lf 1387141674337476644) (lf 14967054487) (lf 141304224686273)) (node (node (lf 1220629) (lf 131954818023496) (lf 1220629) (lf 1220629)) (lf 34638710399019) (lf 139103053766861) (lf 3277113)) (node (lf 6241361941) (lf 105015911309471) (lf 9445746396616225063072) (lf 3473785)) (node (lf 89462576903014139050622984) (lf 58829979607107) (lf 141303956054201) (lf 12214255623))) (node (node (node (lf 79791760605864921497911300) (lf 109963242962996) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 105015777091751) (lf 53332287234073) (lf 3416479)) (node (node (lf 7822230220957683957892) (lf 136354072559706) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 35738222026781) (lf 69825498701915) (lf 3375433)) (node (lf 86441664369572614550798358) (lf 141300197744829) (lf 66528037642281) (lf 3539327)) (node (lf 11678351531) (lf 14832771277) (lf 8523735135) (lf 1106026))) (node (node (node (lf 1679533) (lf 12214632502) (lf 1679533) (lf 1679533)) (lf 66524279136281) (lf 136903762026649) (lf 3293455)) (node (node (lf 48930482233367) (lf 16912449642) (lf 48930482233367) (lf 48930482233367)) (lf 106115557138605) (lf 140202699612367) (lf 3359067)) (node (lf 53330676293661) (lf 55531042021443) (lf 69826572574827) (lf 12214902838)) (node (lf 4228259887) (lf 1712209) (lf 70927023841377) (lf 13422362641))) (node (node (node (lf 1695919) (lf 139650460008506) (lf 1695919) (lf 1695919)) (lf 106115288719529) (lf 1810525) (lf 3260711)) (node (lf 50031738724379) (lf 35738356211759) (lf 106390194929469984315408416) (lf 3457381)) (node (lf 55528894308389) (lf 48933703852101) (lf 111225898279995991730552880) (lf 1089642)) (node (lf 62126769446959) (lf 1744981) (lf 70926620958785) (lf 17046839422)))) (node (node (node (node (lf 1220741) (lf 116559507521576) (lf 1220741) (lf 1220741)) (lf 11363464596172608667668) (lf 14899937430) (lf 141303956119745)) (node (node (lf 46732801155093) (lf 119860995244116) (lf 46732801155093) (lf 46732801155093)) (lf 1414164371881811994) (lf 139103322218701) (lf 3506491)) (node (lf 14832345243) (lf 140200551833775) (lf 1958087) (lf 3219847)) (node (lf 89464347826477860678565896) (lf 14631403723) (lf 16711876792) (lf 12886007872))) (node (node (node (lf 237585) (lf 12080414772) (lf 237585) (lf 237585)) (lf 104465954168982) (lf 14564368585) (lf 3547567)) (node (node (lf 10256632915856606773254) (lf 15033253984) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 35738221977645) (lf 15101321435) (lf 3490121)) (node (lf 10671579287) (lf 106115557105825) (lf 7449960491) (lf 1106053)) (node (lf 4094009381) (lf 5436465227) (lf 141304358887647) (lf 16644104312))) (node (node (node (lf 647185) (lf 138550679928886) (lf 647185) (lf 647185)) (lf 31339638497305) (lf 9150593986187708924056) (lf 3162391)) (node (node (lf 84628054252200188107210760) (lf 139654083887216) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 139101174472861) (lf 9371954918371161129118) (lf 3539291)) (node (lf 106113677893785) (lf 55531042086981) (lf 69826438324271) (lf 12885991488)) (node (lf 11879702695) (lf 62128917192781) (lf 70927023808577) (lf 15033573472))) (node (node (node (lf 401425) (lf 123158187999296) (lf 401425) (lf 401425)) (lf 136901614297257) (lf 53332555816989) (lf 3506473)) (node (lf 10404368998033204142098) (lf 69823216705591) (lf 123710025212065) (lf 3391851)) (node (lf 98967322140804) (lf 99135754527527676485877768) (lf 132507124760752) (lf 16644087928)) (node (lf 91882494649641645491191824) (lf 1531274456747122708) (lf 141304359002337) (lf 105563317338136))))) (node (node (node (node (node (lf 548869) (lf 10201366552) (lf 548869) (lf 548869)) (lf 132504104607917) (lf 120960776315076) (lf 141304358904033)) (node (node (lf 1712273) (lf 138551351017536) (lf 1712273) (lf 1712273)) (lf 136901614280857) (lf 68725718556701) (lf 3375413)) (node (lf 120409073868947) (lf 140200686117051) (lf 123709890961617) (lf 3441009)) (node (lf 100617059377319) (lf 936859236700815496) (lf 991287) (lf 1187975))) (node (node (node (lf 319495) (lf 131952670539816) (lf 319495) (lf 319495)) (lf 101167217803412) (lf 53332287332425) (lf 9482761497348356702400)) (node (node (lf 117108257235091) (lf 136353669906516) (lf 117108257235091) (lf 117108257235091)) (lf 104466222637210) (lf 8265136760400524181660) (lf 3506497)) (node (lf 14832607389) (lf 1581121) (lf 66528037642341) (lf 3506557)) (node (lf 828755251310133384) (lf 663629) (lf 17181941980) (lf 14630469639))) (node (node (node (lf 1286289) (lf 139650057355316) (lf 1286289) (lf 1286289)) (lf 35737953558581) (lf 15101272217) (lf 3244301)) (node (node (lf 12282175639) (lf 868452) (lf 12282175639) (lf 12282175639)) (lf 106115557187741) (lf 17114603743) (lf 3342673)) (node (lf 14966841503) (lf 9445602263833815416992) (lf 7584178221) (lf 10200743941)) (node (lf 11879686309) (lf 13893198023) (lf 140754603065534) (lf 10201735192))) (node (node (node (lf 1433745) (lf 119859250413626) (lf 1433745) (lf 1433745)) (lf 66524816023577) (lf 1558297154291458074) (lf 3424537)) (node (lf 7969714099905612644488) (lf 9298023808194401697948) (lf 53332689952801) (lf 3473761)) (node (lf 8265006124671624773776) (lf 1630279) (lf 140203907735727) (lf 14630469637)) (node (lf 16040452267) (lf 132506252353743) (lf 70926889590881) (lf 16107044881)))) (node (node (node (node (lf 9798992004) (lf 138548666662936) (lf 9798992004) (lf 9798992004)) (lf 8855301943827497320592) (lf 120960574849172) (lf 141304224751841)) (node (node (lf 10403094675) (lf 123158724870216) (lf 10403094675) (lf 10403094675)) (lf 7084382990303170461848) (lf 121510733455565) (lf 3506485)) (node (lf 1286173) (lf 140200686117039) (lf 9445746397716005191840) (lf 3408249)) (node (lf 819750800968704134) (lf 1663051) (lf 8658034777) (lf 11275395112))) (node (node (node (lf 1368199) (lf 100067638165556) (lf 1368199) (lf 1368199)) (lf 4228309015) (lf 48933972287513) (lf 3252619)) (node (node (lf 6641530511650192507012) (lf 14630551642) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1548349) (lf 9298167940976408625308) (lf 3227973)) (node (lf 2080595991) (lf 96718788228421268019740704) (lf 66527500738601) (lf 3408255)) (node (lf 58827831894059) (lf 13758980293) (lf 140754468700348) (lf 819207))) (node (node (node (lf 1679493) (lf 116560447045686) (lf 1679493) (lf 1679493)) (lf 35737953558569) (lf 136904298930389) (lf 3162383)) (node (node (lf 6715326495144419672198) (lf 17046683748) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 139100906021045) (lf 14967070927) (lf 3473749)) (node (lf 53330676293663) (lf 1613893) (lf 8389533797) (lf 12080021509)) (node (lf 1433647) (lf 16040714439) (lf 2105473) (lf 12215001142))) (node (node (node (lf 1695879) (lf 131953878499386) (lf 1695879) (lf 1695879)) (lf 101717107974313) (lf 122060556427418) (lf 3195163)) (node (lf 7969822190145161560200) (lf 35738356244535) (lf 106390194929471084095537184) (lf 3375461)) (node (lf 55528894275619) (lf 1646791) (lf 1974385) (lf 819205)) (node (lf 1450033) (lf 8265082710607389065360) (lf 70926889394241) (lf 16912449553)))) (node (node (node (node (lf 303109) (lf 102265856147496) (lf 303109) (lf 303109)) (lf 1387141674337476628) (lf 14564253847) (lf 141304224555201)) (node (node (lf 46730922074131) (lf 136352864600136) (lf 46730922074131) (lf 46730922074131)) (lf 34638710399003) (lf 139103053766813) (lf 3359035)) (node (lf 6241624093) (lf 140200551866551) (lf 7047258181) (lf 3506553)) (node (lf 89464347826477860678582308) (lf 12175328513094859710530) (lf 17181909208) (lf 12214919222))) (node (node (node (lf 6198790635083801870468) (lf 116560312827956) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 101717107859607) (lf 66526963769369) (lf 3449251)) (node (node (lf 7822230220957885309060) (lf 138553095848026) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 68723839311931) (lf 53332690034719) (lf 3408201)) (node (lf 10805829783) (lf 106115691389105) (lf 62129453998121) (lf 57349)) (node (lf 3288703019) (lf 14832738501) (lf 8523735103) (lf 16107044871))) (node (node (node (lf 918828892453732484) (lf 12214681654) (lf 918828892453732484) (lf 918828892453732484)) (lf 35737953542185) (lf 136904298930377) (lf 3326223)) (node (node (lf 48932092846103) (lf 17046683754) (lf 48932092846103) (lf 48932092846103)) (lf 106115557138589) (lf 140202699612319) (lf 3391835)) (node (lf 53330676293657) (lf 46734412161093) (lf 69826572574799) (lf 12482723845)) (node (lf 3154468903) (lf 53331750412361) (lf 70927023841345) (lf 13422960712))) (node (node (node (lf 927837191354318982) (lf 109964048269376) (lf 927837191354318982) (lf 927837191354318982)) (lf 106115288719513) (lf 53332555817045) (lf 3408169)) (node (lf 50031738740763) (lf 69823350956087) (lf 123710025212121) (lf 3506533)) (node (lf 55528894341157) (lf 57730333810761) (lf 141303419363537) (lf 16107044869)) (node (lf 35737416605737) (lf 51132995510293) (lf 70926084087873) (lf 92369177608216)))) (node (node (node (node (lf 1351813) (lf 119858042454056) (lf 1351813) (lf 1351813)) (lf 103916265447573) (lf 14497136790) (lf 141303419248833)) (node (node (lf 46732801187861) (lf 123159530176596) (lf 46732801187861) (lf 46732801187861)) (lf 11584834534455803985946) (lf 139103322218653) (lf 3350935)) (node (lf 10805813397) (lf 140200551833759) (lf 1958055) (lf 3375485)) (node (lf 92919941079177) (lf 14631420107) (lf 140754200232120) (lf 13422362631))) (node (node (node (lf 368657) (lf 12080463924) (lf 368657) (lf 368657)) (lf 101167352037526) (lf 16711885013) (lf 3383707)) (node (node (lf 100615582834835) (lf 131956428636256) (lf 100615582834835) (lf 100615582834835)) (lf 35738221977629) (lf 123710025195727) (lf 3539273)) (node (lf 12819095707) (lf 9445602264933595545776) (lf 7181262891) (lf 139269)) (node (lf 499757) (lf 5302214727) (lf 141304358887615) (lf 16912449543))) (node (node (node (lf 647199) (lf 139650191573046) (lf 647199) (lf 647199)) (lf 66524279119913) (lf 1794139) (lf 3211543)) (node (node (lf 84628054252200188107194376) (lf 138555109113976) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 139100905971885) (lf 1843297) (lf 3318163)) (node (lf 123705863938201) (lf 97926681115943859833552900) (lf 17114734831) (lf 13422362629)) (node (lf 12819243183) (lf 62128917192777) (lf 70927023743073) (lf 819217))) (node (node (node (lf 663569) (lf 12885721152) (lf 663569) (lf 663569)) (lf 136901614297241) (lf 68725718605909) (lf 3522857)) (node (lf 120407194837147) (lf 69823216705583) (lf 123710025179345) (lf 3441003)) (node (lf 98967590576260) (lf 99135754527527676485861384) (lf 1153054011731607728) (lf 16912449541)) (node (lf 132503030849709) (lf 1531272257522401300) (lf 141304359002305) (lf 109961363914776))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 10201415704) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 132504104607913) (lf 990910679573102740) (lf 141304358904001)) (node (node (lf 1204243) (lf 139650862661696) (lf 1204243) (lf 1204243)) (lf 136902151184553) (lf 123709890977997) (lf 3391797)) (node (lf 837756402579759250) (lf 106115691372719) (lf 141302345474265) (lf 3457393)) (node (lf 11745435815) (lf 972888033719779464) (lf 1040439) (lf 10200743943))) (node (node (node (lf 581639) (lf 136350717116456) (lf 581639) (lf 581639)) (lf 103366241058964) (lf 66526963769429) (lf 3162371)) (node (node (lf 99516339626131) (lf 138552693194836) (lf 99516339626131) (lf 99516339626131)) (lf 855787295844155546) (lf 9298167940976811344028) (lf 3522881)) (node (lf 1302559) (lf 96718788228421268288241712) (lf 62129454227529) (lf 3539325)) (node (lf 828759099802173576) (lf 6241755205) (lf 17181941948) (lf 14630838362))) (node (node (node (lf 1679505) (lf 102266795671606) (lf 1679505) (lf 1679505)) (lf 31339772813353) (lf 16711885001) (lf 3260685)) (node (node (lf 10671546515) (lf 16107044964) (lf 10671546515) (lf 10671546515)) (lf 139101174472891) (lf 15101321375) (lf 3375445)) (node (lf 8191210140627843104918) (lf 4765294659) (lf 8389484645) (lf 10201636888)) (node (lf 12685025453) (lf 14966972619) (lf 140754602934462) (lf 11275477032))) (node (node (node (lf 1695889) (lf 123157785346106) (lf 1695889) (lf 1695889)) (lf 66524279021593) (lf 12765570287955624935450) (lf 3473689)) (node (lf 7969822190145161576596) (lf 9298023808194401632412) (lf 70925010313297) (lf 3490145)) (node (lf 2617548835) (lf 43435608825923) (lf 17114718415) (lf 14630821978)) (node (lf 12819226791) (lf 132505178579145) (lf 70926889590849) (lf 16107315312)))) (node (node (node (node (lf 1089541) (lf 139648178307096) (lf 1089541) (lf 1089541)) (lf 1482805) (lf 990910679573102740) (lf 141304224751809)) (node (node (lf 10403111059) (lf 13422592072) (lf 10403111059) (lf 10403111059)) (lf 9150449853405299277976) (lf 139103053766869) (lf 3522869)) (node (lf 1946378261) (lf 140200686117023) (lf 9445746397716005126304) (lf 3424633)) (node (lf 1384489) (lf 58829979623499) (lf 8658034745) (lf 12080021511))) (node (node (node (lf 1630343) (lf 102266661453876) (lf 1630343) (lf 1630343)) (lf 3691307031) (lf 66526426865689) (lf 3285391)) (node (node (lf 7822122132367603810436) (lf 14630600794) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 35738222026805) (lf 1826911) (lf 3211591)) (node (lf 4228112407) (lf 96718788228420168508112928) (lf 57731139051561) (lf 3441023)) (node (lf 58827831861283) (lf 14832738507) (lf 2089087) (lf 1106020))) (node (node (node (lf 1417373) (lf 119858981978166) (lf 1417373) (lf 1417373)) (lf 35737953558553) (lf 123709622493337) (lf 3211535)) (node (node (lf 1253401) (lf 16107044970) (lf 1253401) (lf 1253401)) (lf 139100906021037) (lf 17114587355) (lf 3490133)) (node (lf 35736342732825) (lf 46734143692867) (lf 13429788193593710182444) (lf 12080685108)) (node (lf 3288719403) (lf 16040845519) (lf 70927023841401) (lf 12483436602))) (node (node (node (lf 1433759) (lf 136351925076026) (lf 1433759) (lf 1433759)) (lf 101717107974297) (lf 120960977551514) (lf 3522847)) (node (lf 1269787) (lf 35738356244527) (lf 106390194929471084095471648) (lf 3391845)) (node (lf 29140078370853) (lf 1695943) (lf 7584211025) (lf 1089636)) (node (lf 35737416622121) (lf 8855378520966094717072) (lf 70926621089889) (lf 16912621692)))) (node (node (node (node (lf 565253) (lf 105564391079976) (lf 565253) (lf 565253)) (lf 1387139475112755220) (lf 14966907031) (lf 141303956250849)) (node (node (lf 46732801122323) (lf 138551887888456) (lf 46732801122323) (lf 46732801122323)) (lf 33539064422427) (lf 139103322218709) (lf 3391803)) (node (lf 10537361557) (lf 140200551866543) (lf 6778560549) (lf 3539321)) (node (lf 89464347826474012186542088) (lf 120410416455883) (lf 17181909176) (lf 12483354682))) (node (node (node (lf 7379382255801213173892) (lf 119858847760436) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 105015642742935) (lf 66526426767385) (lf 3482023)) (node (node (lf 1237015) (lf 139652607492186) (lf 1237015) (lf 1237015)) (lf 33539064504349) (lf 69825498701903) (lf 3424585)) (node (lf 12819112095) (lf 141300197744825) (lf 66527500509225) (lf 1105925)) (node (lf 368683) (lf 990906280989769924) (lf 69826438225983) (lf 16107233392))) (node (node (node (lf 253969) (lf 131953610063926) (lf 253969) (lf 253969)) (lf 35737953542169) (lf 136904298930329) (lf 3227925)) (node (node (lf 84628054252200188107210772) (lf 136355548954736) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 139101174472885) (lf 17114587343) (lf 3440987)) (node (lf 123705863954585) (lf 55530505183301) (lf 69826572574767) (lf 12483338298)) (node (lf 4228243495) (lf 62128917192783) (lf 70927023808625) (lf 14228267092))) (node (node (node (lf 139273) (lf 116561118134336) (lf 139273) (lf 139273)) (lf 136902151184567) (lf 53332555817037) (lf 3424553)) (node (lf 50031738707987) (lf 69823350956079) (lf 123710025212113) (lf 3539301)) (node (lf 99517413531813) (lf 99135164195684672269221896) (lf 140753663541456) (lf 16107217008)) (node (lf 62126769446953) (lf 1531274456747122756) (lf 141304359002361) (lf 98966247473176)))) (node (node (node (node (lf 1613957) (lf 123156577386536) (lf 1613957) (lf 1613957)) (lf 846777897163456660) (lf 122060287819926) (lf 9482770506747171569856)) (node (node (lf 83418980732527781374738436) (lf 14227898452) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1414164371814563866) (lf 139103053717709) (lf 3408193)) (node (lf 14832378013) (lf 7084410014100092207262) (lf 1630375) (lf 3391869)) (node (lf 101716168335497) (lf 1679437) (lf 2072701) (lf 13422878792))) (node (node (node (lf 630801) (lf 131953475846196) (lf 630801) (lf 630801)) (lf 855785096552431766) (lf 14564368537) (lf 3211529)) (node (node (lf 10268893331) (lf 136354475212896) (lf 10268893331) (lf 10268893331)) (lf 68723839311925) (lf 140202833862875) (lf 3162443)) (node (lf 14966579355) (lf 9445602264933595545760) (lf 1630363545428901930) (lf 1187845)) (node (lf 11879686315) (lf 14027448523) (lf 141304358756543) (lf 16912539772))) (node (node (node (lf 647215) (lf 105565599039546) (lf 647215) (lf 647215)) (lf 66524279119897) (lf 52233044189211) (lf 3227927)) (node (node (lf 101715094462601) (lf 139654620758136) (lf 101715094462601) (lf 101715094462601)) (lf 139100905971869) (lf 53332690051153) (lf 3375457)) (node (lf 123708011454621) (lf 117111747322053) (lf 16175194319) (lf 13422862408)) (node (lf 16040468655) (lf 101553901283135817486237712) (lf 70927023743041) (lf 1187940))) (node (node (node (lf 1187977) (lf 12885770304) (lf 1187977) (lf 1187977)) (lf 106115288703145) (lf 53332555767885) (lf 3178801)) (node (lf 102814874558611) (lf 69823216705567) (lf 141302345490649) (lf 3342701)) (node (lf 1368103) (lf 119311039013061) (lf 1153054011731607728) (lf 16912523388)) (node (lf 132503030849705) (lf 1531274456545656852) (lf 141304358969585) (lf 116558433779736))))))
set_option maxRecDepth 524288 in
private def p1939563 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x26c44d6875d0ec2248c48683cb09b60c2411d497b88461de44bd8594934709c42cc497b8eb2108c14885cd1346270c3a686bb055e1a244bd8328938724744c881e70642051420d49a38b9a193c4d1877d13220ad43a683290d7626ee4de869e845b1d4411689bb0eb108be1178769138325944c18760845f1cfc39b85ef0eea171c2e284d909ae08ba4dfc2810b3126f63908686937700144db822a927b0054009893c937312ec20d49a987d61602115c0b7002e00540098011045616142c387790f02269c06e86630c661a1c364821707fa1d343b08281130d269e21189a90846259420e876906da269a377c7210ddd26de2c285870ef2180c3c049b58e2a26ce3748668935b10bc21489ac936310cc21b89ad8ed2186c3bc422d816e08b43a889ad0b0e26c43c049a98ec210a421687690eba13144d449b192ba1de44d7c4230b2926b63a885850b0e1de43c0860113571da4499c433085224ca4d4c36d083d269e219875c934b18d438749a3884616fc20d49a18e1e25ee38886a092bb10bc21a89078ec225943b4464f8bf617dc3b484350ef108b63a8824f000a04b4009801101ba198c33286330c6a1b24350822d12f61df44ae82eb008200042e68329065a0ad43aa80f90cda18ac32785850ef2268c39f87370e7a1cd448385ff07721dd40f9806092f71d444d0895d802e004c2c283fd12f61de2116c6650c6a1b8c35086630c661a1c07789a50efa08b44d186650c6a1a8439f8737134e26a419482ed0eaa17142e382ab03ca25724d4c5ed133e1da2116c5cd01de269c1168328934f0ab415a82a50ea926964d089a301de1cfc39b8015002615c42e285c705da136426b875500ea079415382ad059a08443a649a19342268e2c38780934317dc4be499f898a171a2b8c73f0e6e17142e384af098a136426b876900ea15943ba85f5065a15c4278499d858e0a924cdc60f0b2d266616682a4932f09c42cb49958ace170a4c9c6110b492646138823a931f0ad42d046798c6e19e24c6c2c70b4d262e2fe85a693130a1c2cb4401890210024c0c12d0082000439a82f105ea03e405d866d0e36197211fc749031209cc11f497d8b0a1de24b9c55d0b8925c624f85a492db1c8438f49678886186c2ca400592ce1de400280d301a204b405b8041002a004c000873512fa1d4405d865d0c5619b407c891b0e92064c3ac827712da1d3410b868d0c721b3c4c1897092db25b44b986190eea166c29a84470eb9246e13d898483270a4400a801300220c940aa876912ee26043a682170d0e18cc33a891b03252606221891d04e208ec0c58980930f10f42cc4985831208f24c1c01700260ff24c0c32112ff131c20d497d802e005400985870f0225dc3b481550eb2180c4b6874d042e1a3431c86cf07fa25ee3b08979887a16524bbc44312eb18042ca4973802e00540098011032e19d431986c907fa25c63b0896f887a166a4b6c2810b2d25a6223859492cf001406980d1016e16143a880150026259c3a485830f0225a43ac830b12d61d3410b8017002a004c00886870d1a18cc31c86750d9e065c1fe8537126525ae135823a92d3052400b8015002600440aa8769098a25943b083fd0d9218cc33a8193032e07dc29b87750eba181422083eb0a21259e00b8015002606244a7874d042e1a3431c86cf0b060ff43c0876112ca1da40aa875904e60c2c11f49658872131420d496388821d724b0c2cd0b4d257e103834492bb135c26c807492b717342f8895992a61dd24abc60f0b4d1a3e31d868e92ab133c2e349538aba170a117c56500e9060616c8054800b0014096800300021cd411780bb0cc218bc339818092a31a1c10b494f84da08f24a6c6390d9d252e1fe86f38de61c243664949842e1b3c4a3c6e90d19251639086c892870a0c2cd469592021a2a0ebc72b0e510756267842080bf11e42d04005800a07540bf80d1025a02dc020873d00021cd44928779045e1d4405d891d0cba197c330874d0c5618b4317866d0ca219cc07c86bb0d0a18f434a805f00c2075c14c82b9055e1df43ac89418c1e24fe13b859680bf000c39a805f030524f62cb893b8502085c3a649398c7a1a5249ac935048124de39f873704ee08fc184830700e924d639f873706260c4403a46b18aba148a002c0d301a204b405b80010e6a08bc05d86610c5e19cc35880048d770054009821683a309dc2cc4005802e00540098011000a000c39a818300be07441b4819b0cea19ec31986390d921aec1fe837912671d84498c75d125f0db4491492d8c721aea495c4510b2924a614089278c32165a492c52d0ed90756096822f03a9247e135891e83ab075400180010e6a02ec330862f0ce6060a491c43b083924862ae857e923f0b5c1a2491d84e208f248dc15503ee1da43ba89198886245e30b8594922b0db4223841c92270ae4109491186b21462487c0a90811243621e841a92170f3448546f98e561be2485c1eb00e924262ff85c2920f0c6418b8074920b158c2fc85c29207041423649018c6e1bca47ac4230831001e003817511e923fe249805491fb193c47dc0430c8718ac32148f98a8222ea313c627000d23de00388f58086189c38c864091e70db420c48f186b22232477c64f00c123b60778093012123ae31a872291d3031420e48e78a3e0902472c2591091238e12582511061) (ReplayFast.packedGroup 6 0x90c2cd400181a6001405b80170026004400081cd088610f43b4876102560bac1bb875902aa064c06e821b0f010dde1bb801700260fe423984810b4a1df20c9c2eb002a004c008815505ea03743a88663132218cc4a8874c8257111c3ae843d0ec2110c3b4812b0eb2005c009819307f20dde36786390d1a24f20c9c015002611cc240877d0b520ab416b82c70e9a1d541088689053618d434c412b802e004c0088155025603742f086630cce1e0431986370d921ae41fc847509ce1d941bb84cf0325086e33186330d920fe423a89550ec9073600085948257005c009801102aa037433186650c6618d436486a107f20ca42398481055a16a43be400181a602dc00b8013002217340958001088610f422385930ed21d843ae821b0eb2183c30c877d039a1dd210dc2eb002e004c008815501ba198c31986c907f212043be85f70f020bd411d87508003034c05b8017002600043ac861b0c1e1da43be821b0ec212041fc86cf0c721a342cd8015002624ea10dc6190eea183c3be861b0ed2173439f8737002e0044486841d095e0d941e580030eba0f741bb86b70c6a1b8c27584790eca134403a89b70ea2062c49b40018b9a034c05b80170026004400087810c0217dc3b4877d02aa037433186650c6618d436486e3043624342008760843712bc26784ed08f21d92095c5cd01a602dc00b8013002204ac3ac861b0c1e180c30c87690efa1e043ba821b087a111c3b0875d039b12041ee83f90d9218cc35a86e106ee0734275421b802e004c008821b0eba0f74316876109020fe436486330d6a1b841bb84eb06ca12bc20f462d87ba005c008890d083a12bc1b283770d6618f439485b90aa61dc210dc017002a004c497876109020fe436786390d1a24ec2cd412b8b9a034c05b8017002600440958443087a111c3b487610eba055406e86630cca199c31986350c6e1b2437186b907f212043be860b0eea0f742788377039b12bc0c9c365084104ae2e680d30026004400087810c0217dc2ff87690efa1dd40aa80dd0cca18d4350832d065207dc15f874912861d32000c0d300021d8400a801313061b3c31c868d0c59000e1b6841c8003034c05b873f0e6e004c008800300021cd4486841d0796193c06e812b02aa1da42638075039a161c3a880bb1236086c3308749126a18bc3aa86730306064a327c0150026198c31986870c5b161c10b87510b3609c43a64571820a0aaa115c22b0e2d034e069895d0ef108ae0cb80d58c7619f2069c0d3084602dc06a87590ae2074411587508ae3186c4d540d581aa26ba10dc73f0e6e062c336412f8e2219da06ac5710ea2035406980b7002a004c00087350b9a1974175812f132202ec3a6865f0c5a194438f87810c02193c3b4877d08520afc3b0821b121a1a2426786350eca1c8c02f471f88461cfc39b873d0e6a0bdc17880610eaa0ee449a893303161da4336c97f00e919762e68015002619743a682170d0e246c49986330e921da434f8617065a07dc3ba41e783ce0c8232ec4230c5709c42cd4571816e161c4d345559296244214ac30b12d508b6475868881f723ac36540f9860208ea020c3150549001600280b7045a15544d880fb0ae20bac4e88001008204b439a822901761974315866d01f20a541758005016e004c00880dd124a26b4331874d0c6625ac3648759045e26043c045718e3e004c00880dd0cc6199431986350d0e1a8437186bb0e9a15c43ac897b92d60c2c4bd45718b061e0439f87370ae20c6c18e80750c13135c4ca40fb93621554020812d00021cd4116822901761974315866d01f603e400280b70b9a1824175892513a3090c11d4925800201040968735045202ec32e862b0cda03e414a82eb000a02dc009801101ba26b4334874d0c721c5411d859104da24943a446098c121c7e133825f0e92272c3a646098b9a004c00880dd0cc6199433486330c6a18e438f86a10e2a27443ac85830f02182418585fd0ed225ac3be874d0572017a4e8c5cd0b220ca415a82af0efa1d342c187810bf21dd44e7c533139b1d244e5c189129d26c62aa895d816e25744bdc5830f011556020812d00021cd4116822901761974315866d01f2001405b87790aaa0bac14a89910e9a25ec4d6825b138526b600a80130022037410889bd0cc525ee05b822d0ef21554211897b0b3209dc3ac8981134f269c3c0497b800201040968735045a08a405d865d0c5619b407c8555052a005405b877905d626443a6801301aa084434486350e4603ec22e85cd135a1d644c087810c9e18043be805f0ed115563bc8041025a000439a822d045202ec32e862b0cda03ec07c865f0c5a194400280b712f626c412185550b2d27260f38074938f090c2cb49c58d9613cc2abc6350dc515564d8873d0e6a17344e2861b0c1e180c30c87690efa1e043ba84b308f213b436f863d0e5216e42aa855700c127163ac82611387246c3a449b1802e004c00880dd0cc6199431986350d0e1b2435086e30d761d3448e899103ce26c44d18443087a1da43b0847507f126c62e689b10616186c30787810ed21df4259847909d926c62e682910eb20ca415a877d0bee18343c083210ed20514259890d09da11d43b0497b8ef2010409680010e6a08b411480bb0cba18ac33680fb08ba03e400280b7084603544bd82770b3226b613b861b0c06)) (q (ReplayFast.packedGroup 6 0x3ac3aa85c7088a1f1448f84390fae108c2d382ad00c61f2404d806587f61b3c4a3821480c7169c3f382eb08821f544e884450f8a247c211806500c60b5c16687d10f9e0c7c2f885910e1a1c3c39087110d0e1a843e349d58fd603ac2c185c30fe5274e15782148f8f15743f389d30f8e07dc273832693a7020c03f8189034e068c136816912361f22328c65100c1247e132825304be1f443e6891f0f9123ae2ae830b0b91092e0228047094a12a421f824b087a1faa125c7db01d6160c3f9824b0be623aa125c5830fe61f143ed80eb08e6274c3f3824b08461c3c38886e308761f541ee84f302aa23aa4e9c5830fe603ac4a9c5f912a5092e21d84230faa27441258590938b184c2be48eb8fa2273c475455782aa17cc27685570b21092e12589c50f9a273c3e849d18a62241c3f349cf8bfa18f2373c6e90dcd1f8e3f185410fbd270e082895892e315743124785855a16823a6c2b90b411ca62e685948c6b1c9c347821289eb1ca439587028497020403f82430496094c3e487c5087e02ac07640eb8c6a1d343f984f5095e11cc2c185870fd61f3421e89c30faa03ac3e289710fde1fcc3ed85d308661e142ca859b0c3209c43e887c902aa0afc27685a1126b25b437047858b2a166c13b862081d7020403f80c504fa03aa3a6c4f500ce018c247849709b518d627a8473010201fc0238045098a133c254893513a21f3431a87c5087e031407280a5130118d64e887cd0fce13143ed84af139a1fac2f784350f0a1f5429889cf0dc618d43878591048609943a687d093a316144e687ea8e9b020c04085fd0e991e163c28743125e032400649cf8bde0f7421884ea939b17dc4bc46c981261b224e3c0a9044d2716040807f0486094413287cd0f8a031421f80ea9307031431b4935808a011c26284cf120e12a2364c34d081513d6023804509ea131426784a489eb260c3f984f50fce02140418583126a1faa319c085010615ea27ac4f50fb61fcc3eb84af08e618cc3ea89c312b518ce2ee8425135a1b8431986c907ee0d643ef49c3810a01fc4e0c36d088e0e224dbc4470b3526c6214815509d926be04d8216935b10941ee84ea89eb13d427c87550b2a1faa348c7110d2126ae0b982130d2a24424d3c0c504ea03aa48fc0830102247a4c1c047008a12b425d84aa93031e143a1800c8aaf155c387497f82e608424bec1f7033125ee2fb859492e313e42ca496586b20fda4b1c27b0479257e15685aa92bb0a0c2cb495b8b061faa4acc39908e125562fc85a692a317e42d246a78e660ca431dc63b0d4d06460c88326927b11cc1a6840c926f1f8c2a385410fde24dc3f3493b8c16165a49bc085010624d630585809267123c2d2493182a623f647e8060924b06ec0dc832e92430abc194491b84b20abc10947698fbe1da43f14907810a020c2fc89208c83190402148ff82e62442475c5850f991da62a087e68ebb168439186350d1208521c9c3930fc51d6604d83fa8c530bac15146278c52189a3aac5830fe51d3618583428e930afc2f385a08e7f026c10a43938a8e1f7a0d5c1ab035e119423180f301ee0e4c1c788f68e7b177c17885b88e6f026c0b9825b042d1afe38c86be85cb0eb41b142e385ca013c17147358c26169c4b881808e3f0fa42c046b984e60b6e0c481a683030b6c0c046b3876a0d8a32ec65d0cfa2064294888e8cfb14d429388208cef15842bf4673810202143ed84430a21197632e88c68cdb1d7c297876e85b316942d382d90c9d19a612d803101b91976449852f10491956238846b0842023c24a81068c9f125447f463d8616171a31cc2d7044518de21f841c8c6315742bb462d840e0cf2200c7090d71073628f842080031de40008243080100063bc81cd0001139e15685a6800300043a2844b0b2907363bc81cd080300040688744839b00043a2844b0b9a07343a680b7002a004c13e828905161d443ac8749042e1a1c34486330c6a1a7c39184010ed2183430b86010efa1dd43c082bf03ee0bd41934401883617342c387810bee133c3be8765057e017a11fc2850b2d08be0fb819a839b00043a280d3850a0346225859a800300043bc80d3016e034412f81cd0ea218b43ac84e70f020c2c11f85cd045e1b3c31c868d0d7508fe00b80150026085c343868d0c6618e438686cf0b220ff43b08401047d18b612f85830f02005c00a80130022085c343868d0c6618e433186cf01ba0ff40aa890681a300043bc81cd0ea203443ac80b712f61d32200c53712610346000877904ca07343a8874d01a602dc00b8013002218c427387810c5a03740aa8769098a2594200876112b616441fe86c90c661ad44ac80d10a62258c20f462d8c5a17cc3b484c512b518c6000877904ca07343a8874d01a602dc00980110b9a139c3c0862d01ba05543b489650c0a1d843ba8631139e1642318c01700261c34317c6330d920ff2316c0170026198c33486330c721b2438a83fd0b221d84497875d0a6e2732273c0010b061de2200c70d0c661b244e0437784fe257a10dc4970b490736000897c81a3005c008836506da1d742988378800b018431886548003034c05b800101a2271c0028443087a111c3b487610eba073410d8758839b173400b80130c1e18640e6421b849e09844e18750839b1df43ba848107ba064e4e283f882571b2439086e0800b) (q (ReplayFast.packedGroup 6 0xbc451d46ad8c761baa322c09308190d1e32286ad068d296621f84088e9b123c204422d845a1d3249ac25b0e7d0f5e3a6893509d501f603e83d69453095c5144a5788b2166a4c6c2af1319291e523846a949b11ec5264a558a822342529c2f114a30abc4f94a4f8796136a526c0f308c9292e0188378949329142374a47827e11ba1d1c4f1074613b2522c117011a02b2521c66f0d3d1c2615b870894830bc451e4a3f8756021251ec2b51477055419447c98f92002c36a470789021c1a51cc29b042a1a2434c46578cde0a6a04fc657013d28de3928a358dce13b2519c0c501d128c634689b301b128be04e8218945b20f42a9883e945722f42a988ba89d31a344d9894d0d16100404d842900620d644b2866909d20df2514c2af1431289e44382ed10b9289606280029447288421084cd1425000e224800294430dbc5094a1f8dc226b2462c8c70aa6231250ec87f0aa6220250dc74709070a242414a19813627cc50bc9bb0429285604e82149427002c0164a1180620df2507c3c713e9120e225859888ff120c23f88fa941b0d6403383f69417026c4a48a02941314bc4884a0787ba10cc2754a05818a039a501c4290eb11b2637789bd0a321b2410b4a01887e27fe062841a93fb07dc19349fb818a08ea4fcc1f70e5527de46783dd1121275e09583f693571a6436b81ab0531267609284a4931b07dc12a832692b709f42cc40f781ee23da3e1c4530f85195e32b864480f301f403c84f08f870a242cc47bf8a8223623ddc47f06b60fda3dbc0670dad1ece3d9826304b220423d9c81704ba20c23d7c2af0ecd0f6e1e083cb07110f5e1ed83d711f90dfe1bf857a8f5721542a388528f4f04fc08447a3919a14b4415479f805e00ac20e479b85e20bec424479791aa151c46647918f22233c2a388c68f2b007400d822480ff01fc3ca8431086e200a3cac88d086a1ff203fc8bf101610cc44a402980fe00a23c8c5430a9a23123c6c0c904751e26054877f844a088c0e481788ecf09540b98212849b0bb412683268e7711442cd472b82aa0984197400d8eee0032390c7630e411c6e3ad871a8e331d4c38c47118efe1c42385c76b0e151c063bd87008dd31e0c37446dd8ee61b7236cc75f0db11b563a786d48da71d1c36946c18ede1b02359c74b0d651aae3ab86aa8d3b1d9c34e40778602267203ac74300e900a600c8028806b006401a4037803200da019c077004200ca03ac73b00e9002e0058074801b1edc00647218f46003238dc79b00191c663ca800c8e231efc006470b8f560032380c7bb00191ba63e1800c8dbb1ecc00646d98f3e003236ac79100191b4e3c4800c8d831ebc00646b38f1a0032355c79700191a763d3800c80d701ac006406980d20032017c02f001900b6016800c80db01b4006402b80560032021c69d0085018636e80608c8f1c04323465f8e16197a32bc70b0cad1aa638d86c08cb71c6432d434b8e220d2a34bc7210da919be39086968cd71cac36941338d5204ca329c6a90cd5192e37486d886971aac1a541338cde04ca030c65300c1010e32580428c8b191402146478c8e010a1f8c52f13550fbe01789d683f709d44ad40b9804602e203dc07b03f507e603d81f8813f004c04f40a18026028205dc0230175060e012818286d3009c1b443e180fa0f821efc07d07bd00ce008803287db183c4c64039803e1aca014c0290071021604283ec841702141f84209810a0fba056c01b015902c600d80b0815f006c05740b3803602ca041c0830415058e0418208806b00a401a4037805200da040c08102c5242e017890a819b00ac066418d805a063205ac01b01690836041820c82cb02040b24363803e0d8a1b0c01f06c105f600e817c82f300740bc417b803a05ea4f3c01b13cd27d61d6839885cb007c17249f382aa095c19449f1824a12b44f7c05305d127b61e7857f878215fa1e1c579078616021c0c36d08820e02344c7110d111bee39086fa93d704fc15249e987d2143a326c36f07a10d763268060868f0dec1be834706b91c2608982148c93010c36e86488e0f11e444d46e58e0e1c2437246438086190c34046ad8e161ab24f3c08d022e02ca4f2c5871099278e2a388a093c3133c2e549df840e15e24eec3e30709276e0c4823893b305040a2890c93af0c4c48544a18942127c02a449d8936127402a49d580a2014c17049d1828a0c824e4c5ff0b2926061128221024202ba4adc309018208ea4acc86b056a21fa483c5ed0ce51fce3f989070bfe15744a985950b8a13642088523128f00b44e4491f8aca0c5c2e247f389ae24123ebc01b003e102a3eac42512c91f461ac824a8f9f071c17047c783ba15f23b4c43d08111bce26c85c68de31eec03a46cb82821082326c7190c9912ae00d801f0819092e1fb86f30a3103ae2fb85c280cf1c4436540478e221bc2022c0eb008a12ac2108067008e092c4c044ab89561da2332c7110cc91ade30c85948c671c4435b4507887623ca255c51b0c65092e047895880c7023c152404581d602140408045008e018c3e384a50956092c283895b0fe51f1e07580630e86011c20d88f306c2102c04589808e1f144435146cf934a1642343c4370b2119ce15f85a08a231c2438345078c1a1442125c5fb0a21018e0758045008e092c26e85070ce610e43f584ab13aa1d542ae850708e6) (ReplayFast.packedGroup 6 0x6924dccaab009a002413189b90e352aae02682430012276c11d86b304ce03143a34aa38e9601342c187830616276a51ac04d13730c2c55a47a783ba08323a9c0c5088a26e239cc31b063a01d22ebc04d001217c42eb85ef0e361e0c3b584c5139d1a960aa809b01ad19b64b6869e889f0ab43ad804d00960124175831506360c7419482e700ea0554558876a8323083c38b863b0e1a26f43ad80090d661624026817f089e0bac0c8444f809a08e412080c5051d064618a8757055e064448d404d8ea6002455e873908462b84026874f089e1d6c3a9801b00120074112822705060a142c982ad0d661b4c3d3800d03ee19b417582ed05ea2b5435587830ed62b9c0aa85f50e22171c1978743095e28d4352466d80121e9c006804d0e9e006c00e8225050a1b4c14186b3044e0ab439c842315c2113c3ad8ad30886111c3b1876b0ebe19b40aa85f500620f7419486a10d4a199431986e701ba2aac1be47a78f4e2a8c3c147a7801201343a7801b003a089414286d3044e0ab439c859315c2113c3ad84430fe61dac38881550bda1e9c4b982eb06511ce63a985850b0e1dec3c1873913921dda39cc7530b0a1dec00485870f0601343a7801b003a089414186b3050a1b4c4ba876b044e0ab4227875b0bea07dc395869f12da2b742fb87390e212b763a9858515b92b8e571800c95cf006c00e8ae5859a089a571c5430db92b563a9844f0eb60bd43c1860115a92abe2648aae82af10bc3a38157098a2aa42e14ae1809a1d3c121879495bf11f42d04aab87ea13ca553c60b0b291e9e34f896d0e731d0c2d0469188fa0fea0dcc1f707ba15ca09cc1b9064d03a62fb85a6809b01343a3875300121a44074804d0e8e030c00c801b01ca01242278aab027108c607281398272106a074c753154e01343a380090ea61a440268747089e2aac024823109ae01d400484cf0d3a1e9c257876b0ea6083c3ad87410e72007c00d800f01d2102c3b184750b0a1dec1458ac30d661dcc3b78adf0eae0bb415789ab0d121eba56fc04b00920c5c2e282a50bee0ba256cc5f50be61ddc3f9877a846308c43a985850ef62b0c0754231889e2aac0248165009a1d1c3a9820f0096002438882e915b208c4348c44b157908c62278aab009a1d1c3a9801b0032002407480e5016e2af4227875b057e2aac3b585ed009a1d1c3a9800915a60a2c3b186b30902241c12287230e4e1a24348863b042606441184add8b2a1dea56cc44f0eb61d4c025800905d60bb435582a315b2172a0abc445003600640ab80c301c92aae3a98aab154d2b6e0f58322955701343a3800915b62aac3804ad5889e1d6c3a9804900120bac17685c70b8a1aac26484cb097e2b5256dc45712e9299e3068a66942b0af450a4921848a0bb44904ad983ca06ca026c7530012013455e4ad1834a1d2a0b3c16711ed01363a9844f0eb609140048ad10ed601343888ab915af2b4c3904ab9857e026c240842900c91d0e55c876a809b2b443b580cf0ea6113c3ad82450e860124026800915a61d8c56b8ad90f0617dc3f9800d0bea286451482ad0d5616a425284cf0b86171c18c890b019a108256ccad9088e1d7c56b8ad10ed62b4c3b184290136113c3ad81550ea609142f08a19055a169c3ad80090c16164c0068aa10d6607dc334832d13661a9256cc7530b2a17dc5534ad7889e1d6c3a9804900120bac17682f50d561e0c2fb85c50b8e133c26b84d915ab1e9c03a81e505552b4e21e87d695a3110c3a985950c022a9a567c443159b18342ca44e9813613a2565c6190b392b260b98a08958f15641ae4ac5803e00641f5844107152a5e00f801b0de7123c206462d8c2618b2227c7530de62a9a207c0090e42113c20746f3958a2a5c00486f30ea62af430185c4953317f454c4ac58de61d4c2e180090c062af2379c75300122b0c55e830f0c061bca53ac09b14e92b0e2b4856700e92b0600d801d05ae089a55fc3c500e92af62c28700957712fc2e34ab9801211cc24084ab0e412ade2a38772956b160c3c14ab38ac6135c2e141a9803200740d44ab189922412557c4cb00e92ab62c18700955716143a941a9840e06a2554c5650ac601d2553c5870f052a9601883590d4218cc1be40e98092006c00c80e89547161c3a944e982e613a410b4aa18096006400e81a50352076c1064a9f88962a7614585989537002430b8a889533171454bc4d909ae0c3403a4a33803600645194a95888e0db41c34a938a9a1c42126c1f704992a4630d893e81db18342cb40e981da03a409a8164951f15040064a8d82aa1d64545c12b09d92a262a6800c950f0d6c1a988f6950b0f1c2374a83827a0c7a540c6ad065129fe07181398272059253ec0ab04450b7e16e82df00a929ee15281c3055529e618a82a28fb71f6c005870a800f05b40034a7784e208e253ac2b908fa0192539c603090528c609d80cc8e8b062413d81a48d77186449f4013840a15f2000c0130022000435d8a310e8929c62a188d0940b058413a8a048e7f095c39f4a6f8a822152536c2ad042529ae26384c3142529a62a08822832f008401287ad02e6065a533c4890b49103e00d801f0ec6125c2074a65892e10224d3c161088a269a517c2b7145d298e12e8255110527f615789fc91e711044794a6184c2290252fc47312bd297613081550659296e1d683609477)))) (q (q (ReplayFast.packedGroup 6 0x9bc36a82790d6605cc13a875b04fa1c044dc852d0b221c4c33c81f703220652007c76f0012003c3c1801d009303b4006400f80ea0134007874f001209c4556401d8092003c3a7801b003a089c4dc800900ea013413887010ede09b4359852d0b221c5c31d826b0aba113c025c5f90b890126004821f0e21003e004800f0e421dbc4dc8049134a012c38085910a560302025c00915ad0126004800f0e420e2c56980090b520ab415786ab0012033c007872115d61c4439186a1152e0c94107804d00ea0124380828f031210ec3b581550096169c31183150082090409d8108809701340c489b90096006400e81a303da07fc19681b30c5110ee21d85aa8b531c8c3508009001e1c840678325041e013403a89b9003e006c00c801d0e020a3c0c481a303da0cbc0aa876b087610321c5c0090ede013403a89b90e3609dc13987010d6614b40b985910e1a26f410982ad001201d4026871b04ee1c04575871113162ad210fcae90edd003e3b7807513720134004800f0e3609dc13987010d6614b4019c5910e1a26f439b400f81361dbc10780cf00ea26e400f801900120c9400782bb02ea26f434f870d00661acc14781f50e5618bc3b586d908aa0e2c1f5821e801f026c3b789b9001e05cc4a4809b0b520ff2317c35912962b222d4c76f001e0c9403a820f019e063c147800906b21b643ac84730b5211542c987430b4a1c422d4c76f1372003c1928075041e033c0c7828f00120d6436c801f00320e2c255877707d61dac55c8aa70e2112ae255876e8a4b007c00c8a94801f26e43a580330e1a1c544d9800e80670024026807504f61c040c489b90ede1644292852b0b061ddc36c836d0d621e0a007c09b0ede1d0400f8019001e00244de8a150c5e0d6c1ac88fb0db218fc019836d01ba0e1c0aa84410ed505d615d8175042110ee0048473092e1d221b5c0cb0481030636c843b0fad01d6060804d06d601d43c1830b047616a42e285c702862b0a2d4c76f0012181c544407586d61dbc0048a8900ea03040048aad088e2b2a1b5c0c100121c441b5878313362ab21b5c04d0616273c1b5814304750dae026830b139e17f411c85c503d22b521a1c76b0ede00243ca86d506b22af4359817306861bd437b894d0d1e0fdc23984810e22183c53685a886872b243b74075818201d43bd8927001203040068a930b2d01d60608aa300ea1e543a740758ebe0dac4dc876f0a561644389867901821dbc0b9875f0a56013400487730a8e1c443098a35047608e40bf818b032a07b41e18343026a01d2255c5410955137e1a885188957002436e40c181820dae004821f801a1dbc076c5410db9030610f87570eb600243ca86d5055e03b4380876f09561d8c4dc804d09be1b641b5866515da08ec11c870d137a1ebc10a874b0136061406087468ccb00240768701156a149e39c804c86d7007c00c836a843f007c00d801900120074293821f0daa137c36c8ac50ed61a74332836b87c60dac1c2469d801203b438084ab0ec61d6c4dc804d15da08ec38a89b30d3919960268313062201d226fc00901da1c04255876313721dbc0268019003a14ac2c8870d0dde137c5554527809a149c3328783062a17e411d85c50b8e050c55446a387ca15da34ec04d001202dc06286a50da5199e0aa80d68a4f149c33287828a4f002438880ed0e0212ac3b1804d062a149c576876b0e1a12044b687848ccb00240768aac8183030403a45278c0a149a26fc8ff0edd03b600484df0ed6199407687108ccb137c3b580090cca185c571466589be1dac221859c8a4f013418a85c50472171c0f48aae89bf137c570874689bf137c3c180090f2a1b5402684ab0ec61d6c4dc852704762ae438885f70b32104c2e34527809a0bac18a8a290ead137e2cb800915ce1c44305800d0f2a1b5402684ab0ec61d6c4dc8ae10da6026c0aa84df0dc61bac332863b01ae02dc11d82eb065a07dc56e44df8eb6002457086d302aa2b9c388860b001a007c00c8af309be2bc427844df809a0024573871109561d8c23a869d08e61d6c57086d302aa1e5436a809b0c1626e425784df08da11ac29386670d46035c52980b70d5608ec210810306222afa293c00915c21b4c006876f0802166c223875f15420d642938a110d652bce00f8019001213cc578c3d307ba1b64223838a95cf00243ca86d509561d8c3ad89b915c22ae43694a9b95361c42255cad3003e006c255843908152b4617c88fc895700243808ae70da61d6c3b58ad100121e5436a89b90ede013411d823d05d612ac38882bf13e61a844d285910a5a06243a54ad18ed6002457386d30f2a1b543ad89b90ede013400c801d15e20bac11b84ab0e220afc4f986a1134a16442968ad089570bac4dc876f009a002454b87d709561a7421d84730ebe14ac2c885570e2e12cc31d878314a20c543554af180122b9c3b586d30eb6055457687150dce2bac3888a970fae12ac34e843b082611cc3af84ed09e612cc1ee87830eee2bbe2fc85c695db26e43b7804d0b2214b44ed874a95d72adc3b74ae98a8e1b72573c43f146601323a4c7490e212a4e3b780090c1e2a4a4dcc243001226e43bd87950daa2b9c369825b15b92b9e4dc877b04862b86026844b14652b7655e874a95ab0f3c03a4abd809a006400e87449373090c0268019003a26e4555c74b0312) (ReplayFast.packedGroup 6 0x28c5128091005204f407181710642056e0ad810a81ff160c4ad86e90bae09bc4fd8313031606441808189018a028c512841d08420244014844501fe29fa4adc26f062a27ea4a5c0bd0055252628d841c928f156c563493784ea03e216ac30f0b890b4e16a82d300a924c613e827b0069244e21e841884a711441e8425184a61fec12887f884a709941298848921711444e448ff8b4e169424f800891ef17d40fb8a5c858b15a42e242c3858a0b0c02a42d185a20b3c02a438f871e23f2475c2cf02d50116308804491570c0411c4139837604e21c1c3eb088210741c480bf0069011602283828013011400441a9808a06a20c8c045032105c6022817080170114005416b808a05aa1f7c04507dd055e0228156823f011408f40ed808a03b2067c045019d030602280c0806b011401a4037808a00da3f7c045121501560228054892301140c0800b005e148a246c0450922123402a46f1808a134c26a86f08fd7011438084d909ae002a165c04505951f9e1e487e388e2075423587df823604ea066c08b01991f5e0a289ea8f9b2474138808b0efd1aae022800b0d551f161438aca8f7f0324120475f8ad2172a09dc13b0ebd1e7e18e831b0f911e562a0883a8f0b07b40d345638ac6170a27dc4fb0681004e022801302ad1e0e02285790aee08141f48157019e16b23bdc3bf147d1dde22184188ee7151c41e476f875e0e623b5c47108d6046c0834763809e12b23afc08f020d1d6e12782ed0e691d66022800b00551c1e383889d08fa22aa061c0c308351d5e2148a8c830b061411c46678136095c333475582420ba23a7c14303d11d2e15788848e930114005871086c70e1c1c483b106c507a60f481808e8f032c20d4181808a060232cc6591195155e02284d900160b7c01684e98056090200dc25b0035129e21a85568947128c02884a6803714bc2744015802a006a003c015000d1d0e2f08a608e83178451d47398bda290239ac5ed1479155e13285568e57178452946a58872299234ec08f14611996022800b0e3519663df88d28c9f06244134643808a251a31fc6530da118d615f8245042518a60a689308c4700c4130819a8baf0314137823c8b9f026c12482148b530afc31a459d8ed2022c486459988a614b6145859a865f024c4d980dc815702ac11341d386520cbc0e981f88a4f0c142e240a18c8e19640504525855a088a285c52f006209840aa81f707ba13c4371812f0c66066c28b8a108a07114c2cd44ab84e225ba250c2571571121632181f887a309ec2cd42c1858212142d0422f806209841174393859a16aa022c3d10fd60e4c3f780450fc61f9c4a88754893b0894045810889330414154444f81c202d221dc6c307bd103e26d841a87a324dc3ef438b820a11ba1c0c27b0b2d0b2e16482cb00a90b9621e840483b70db44978523017e00b201cc3eb06da11041c0803907160b940ed83d105be131c2858135083d0f462af84c307a1076e2b0852303b615ea1c5c441007224bc38c808b081100e63e683eb07020ed401c8499125e141c02a814309f2130c16f81fd0ced0e0e2d28157059e169a1adc8550a86215a1a1c5fd0ad20c342e242df8f9a002c38c42d98a0e24bc0a180cc845b08b444285db11c108b62e785e7110d087e542846c83a31f1400586d28013002416f41a9801229aa0c8c009144106060048a1282e30024511406b801201aa034c00900d100ae004802a80db0024036402d801200b20b6c0090f3d00be004802e82d7002425041578012127208fc00905b10426004898081db002439a40cf80120602060c0090c9d015600480548103125c4c9404d8b82108200fc11f010100761118227050605e2003c35b06a6001a00dc17102d623da00cc16d042d003e04d862e8013003c2e6804d0012006c3b584ab0eee006438885e50bda174c3bd871b0f0609dc185801f1552171200cc01b0ed6003c00c875b0bc22b643c14019801212ac3bb801b0ed6003c02680190e0217643c189cf09b22aa454c401980122b0436a84ab0eee006c00c800f0b9a013456982770ec625a450d81a90ebe0d0c12d86b28037002400785cd0036003400e800f0012178c2eb8710803f013418480cb0475006e004801f0e022ad4004801b0e36003c2e6804d098a23aa00fc009009a006c38d800f0b9a110c0e8401b809a003c2e6876f0012006c38885e70ef62b4c2218ac50ec6268c3af86d5057e007c359825507e1007e00785cd009a09ec2ce401b801e173400d87830bb600763bd84430b29006e00785cd133e2ac42934019801e17340268009084600643a3801b0e0228cc13a875b0bce17c42f985db0e221ddc3b5878302ae103a00dc0190e8e108c00785cd12b6013200cc009003a1d8c216842f0db214943bd400f801e108c026801f0036006400480c1019e1c04215842f084e1b643a3876b018a03941b6841f0a060e0a067c0c1001e03b4067876a81db0134214874704fa2b82067c00f0846033c3b780090b32183454d40cf8182003c026800904fa1b4c21685250db10306004800f003a1c8203ac22d1225007621187d6801f01340048075001e1d1c13e8701156a00243b7804d00ea003c3a3826f0daa09e4359817304ea1d6c13e8701137214b42c8870d137a246c3558315003a1ddc4b985f9156e1c4200ec0090ede013403a800f0e8e)) (q (ReplayFast.packedGroup 6 0x2c2044c9e7012622a442280c90216073440780b51056097c21781230a66164438689450d2222dc25d846c808b160c02e85cd008a02240ae88db0bde17c44618887010702cc064810b039a02d4027811d0242058404183410612002c2eb84c3146505860c583070f7d02ce05880b3018a2894222816100a2048c20d8513098608220aec089008a16342e6858300ba0574470822d0bca230c0dd80b10166289413a8161134e04841a28207005106ee04980c9039a06ec1b68382839b09cc4c241bb913222a4422882b0c5e23320cdc3010549042e064810a82bb160c04488a9008a024c2c7858d00ba21140ae847302460fec05980b50da203243478217119a05cc4158279130905762c1808911520114049858f0b9a0174422815d105616b41568121042a02d43458a251202226456488cc82bb160c04480450b9a01740c480bd04f202d409085ac811317342c18089110e08b42f9821b118502262c18089118617bc2f288db01da238208dc9b50479044e062810b944a09d44d38985005102f611e80c90dd102262c185cd0f2e086c47040458b0602244158045017a042c47085e50bc6230c46d8439040e1ae45028037022326d4497410b817a1a9446185ef01da236a05ec887045a17cc35288c2808b160c044882b0312163c02e884511521ba406480910f7e261407782eb04f209cc4078887045a026c2f885f311b6230c0228873055e28e2044c9b50b06022437440bb8b061ba2044c18f0b0602440448a25005202ec44385f3118611143a9841b083a039409f85d702ba062c08583110f7d02ee13a80bd047902260c785cd0b06017404481110f7e08f409e830106620c1c00585d71466130c26688c30216179408d80ba8223160c0e6818b0b9a04fc0d4800b11860f041e785ef0aee236a05ec18b0b9a08ec07c813d02e2284c08581a90236046446185e5017716b447040898b12221c14785f3047608f4461813d031606a4509405d8b0602f414a880f017612bc044836506de104420b836d02da272c44c882b0a6e00c4133811305d6051447f85d7110e0c440cd88c3097601742e6822d02220244085811b023216b2088c58306da226429b8437015222a435a88cc80bb160c45b887304ce00c429b8437010e1f043f887810b0a1a1c38687130e2a1c5c33786970cf210044d9863b06f20dec08883a10376024404980a913020374454814f069e01720ddc3a101de042c14f8469021a0d241dd86410d7e189c0d78394833710dc2f98155094e1a1c23987130e2a10044d9837901ba0d3404983f5080e22a2089c417139620ac133836d113200c429b8437082205b4120896b031606a44438191118617cc0aa813f0d0e024419787148113160c14a80bb095e02f4407820f02261f6c41586e901921efc20e896b02fe062c0d48423110e230c2f98155011224bc454819b001604fc2688091116e024c23a8a8b07f5066e25784cd116e11d43d184a6814328d446d4089901e230c0aa85f30846099c44c853700621a1c11587150e2e26cc31d80dd01b6249404480a08227160c05e8295101e02ec0a281130c86130c4618435046e062c0b888b7031200d41e0823305d612bc3e087f10f02162420e86e90efe1e2446a88cd0f46024c454845b08ea0e141fd84a7069a019c443824b060205a44398221055a26aa089c583052a02ec0b385228143226440786870e2a1b9c4d984230fe21e042c488c308b6055425383f301ba0e8c08980a0833313fc27e857c82cf05141e781eb0273002c3744111827207d40cd40bb8b0602f414a880f143628ec1b788ff110e09941b68899086e0d942c582eb0dd203244e5841b105614dc01885910e261c5438b840113661b9c31d837906f60d341d0811111520d64466405d8062017419381990c4606ec0b3405d83ee07d432080430cb61b1405d805d07c1044601887c10fe21e0421c80a9118610340aa8a5d07aa11cc06d80dd09da0ca40fa81ef0262044447e4a3b8b060a5451986e8946b28c446a4a3381921082518c5411199162e2c182950b1620ac511c9b51395162e2c589da91ff0c24518458b852a160c05e880f0b9a162c2c68a1b1446233435a88ff11511ad62c1836d113200c41b2835906f21ad44a283f708e61692518c64304d60c1c3ac823c944708b418483070bae276a50dc9cf13b726d421049cf936a239a14ac295063a032c12084d90b96253e26c80cb0a4210823edc26d13b50a5614a8a1b063626d426284210baf0dbc005802e852b286c18d89b5052a16f42df849106de108214ac9b5052a286c18d8a2305d602f42eb823d129e090c51885c30ace15743ed800b0cca1acc0e889cf001928c650d831b0b82135c2484a238b9a288c2e184d70fb617cc3324a238ace15743ed800b0bde003250dc9b50482286c0c58a2189ae060250dc9b50482062c0c085670b95284e0c58191084127ae04480ba939f10d429980ff11ed017e15a87350d3e25b402f49b9834e06940e2820c936b03240154109821202bc02781789343151c448498184ce00c42c889b501b108ae133803104561642292c96d0a4a168205ec0bd005626024c9c18b063608e24c5c5670ad21d624c0c0bd04de256e016823c81ff26842c840bd84de02f411e823b01fe0c742ebc6430636064426b842081ff03fc13789fb0bae03140c58189005a) (q (ReplayFast.packedGroup 6 0x239212fc86b10d2150443642598a8e1b02083c08d020d094646c88850bea23020b3c16711b908de028805305cd08b647088d90bbe2212115c1f710f9045608a821b800e161c42c42178ba206a2104c8d714aa23220fdc61d0af907d600381c283b7151c4354107822e041a0e7c86d110220fc45e8a2910110736135822082cb059444f41c391a223242a388dc83771e5c47041b5850608820d4c8db0baa22020b3ca7111ad059624088b882c3227c45085411145057640385411009056e2f585e910f505463c88658829f20fc3ca883c8297001c3804131829613b409880da82930b742d3411d843e27d42374115800e237a089ca6f10ad03de2a08856810703cc07b40078b0a001c041810b90ae21542a0885281cf0db429140838b061614003885d0aba020c42486070c12171416a830d05bd020e2c18585000e2174041811309b2135c05d86430096042a05dc4d91441027e283892f09b2135c3ac4083800e1614429858310ba1574041852b0a460db442540838b0a001c08a882d0b0621742ae80e710b617e42e2871912a6135c26c800b062e211c15782eb099e213c2628851095e021c42a80bb10a6020c08e884d013e164421884351096076c3fc409f855e04742c280070f261f2c3a8870d0e2e26944de863b1356152c10a870914a211dc04f411d8b0a001c3c987cb0ea211d421386cf1355045608a80070b0a1c6208dc7ab10b504562c280070b0621742ae8523000e02ec2c288530b062174041836d109614ac08984af098a133c20b841110a2213c21885910e1a1a5c08a84a708ca1fe407780a3012104562398475121e2132089c0070b0a160c42e89530217216c073c0070b0a1eaa05dc3250b061614003885d0aba090c12c826304a220b440980bb0a4600bc05180bf0122089411181770232039c4a985cb05420b9a073c4c509b210440b280e68177001c2c2826310260964416832504a2160c42e81870a3e1c6405180bf0122108409f8a208107179c2f9885b10a201762628952809b04fc15587d7038606ca003c04d000e01742c2808309ae02ec2df855701ff062c05940e58016062c3df40bb8106135c26c80bb0b8a0c6c24840bb8106135c2b485c10aad020e07280830b86157405d40e59466039418d831d0bad039651985cb0a421efa041c0e50b96020c017842081cb0c6c18e85bd00da124205dc0bb0c1218f42e385c30f660bac18a831b063a1e7c04187ef0d56002c332841f0d6600344fe84230a6603fa05dc5cd0c1218f42e385c306360c742ae800b0175038e23a8a0280971594025404d809a001a05ec9e3113d01360c4803301660c6c2eb85230636175c041804c817719942f8800c8107032c4c54045885e10ac3fe4033863a0daa003c9b5006601742c188450106221c12c8045083a0db444c8007047a090417580bd137a1a7c38680bb0b221a1c2158431101e22a446180e3014a1ba2071c0e30d4a052447082bf065102f62c18033083610740038241028a0bac11e836d06de01744228083110e096402285890bae1ba418881dd017a21cc33782af12361a7c10a81690652024c0a480e3006e068c14740e384f200a407240bd85d6002c1888873055e0854476829a800f160c019841d06da226420d805d108a020c4438259008a16240c58189032206a441586e9028a04fc4618537010e08ec04884310b220a3c049870d014a25144de8007115100ce02e85830106011401980bd0a3e108c422888704b20db444c882b0a6e164438689bd082a090405888730f5e233205ec58300660db444c8415084601744228083110e096402287f10f02063c0c48985048209e4175880f016221cc15780bd064e294419488c3029e10e4454809b042a1a1434689bd12722534386829907fa16440da81cf06aa14c424240bd84b2160c35089a50b2202ee29588cc81630dbc1f7831106261242019c9b5084601742c188450106221c12c8045084223340588899089224bc40788a9017620ac3d180328163160c4668421084602c441580bb8312148c0b38240816301742c188450106221c12c80450a56164438686ef0b12063c0b980b1122205fc4548637051e08f2058c05d0b0621140b9825d0b2208ac386880f0dde031431b89111151020e02e8583108a02ec0c4882b04ba05fc02280830162147446a86e9119a1e8c0648173083a108c2c887130cf2151c0ca88e103da184c2bc40bb8106160c05d80bd02720c1c0b084e8817b02c408d855f00da1efc5198335066e15fa05dc0cb06120902058c0b1139d02ce12087bf005502c618483070bad020e04180bb019205840e680b10bae0c2447340b180ba160c422882b04ba236c064892f113214c41f980450fe21e045198637083a12bc407842308721a1c01888c30e1a1c4c38a83dd137a1004373837d09e213ac1a6815108e60e9c0588645042d02c60b78173068d020e2c188db1152020c05d80450b060174422808701920734415825d0a6602c4407809b085e16443868945137a001a058c0c9039a05840488a2504ea24dc0fd8029017a038c0b8815a800f1f043f880068107160c45488db008a1f043f8805d108a024c04188c3084e02ec04380c9039a20ac12e85330b221c344a289bd000f0fec1fe8217042a045400388cc811303144c240838b06236c022805d0106185447080890226) (ReplayFast.packedGroup 6 0x1d72374c60d0dd1278e10085788fc3026c10c444f820a002c04881e30242113a3b8c7710f621f8447e46d98eda1eb43ee88fc8dab00bc01584208d6705b422587210d661b64360870b0da6006c36a49cf850e249a487c0c504fa243c4fd41e383c60aa20efc5810aee077c0b149a78b0e212a4d2c60b0dd10cde19b84709343201c2a388048763182c1c04387870e222421487fc870f109421987fe84170e241c383b104152606439854311521f9c461495b851603424acc8770ffe093c426457f8afe2182278c4f110fd24de48e864313211eae45487ab11851dbe238876f08d9042e2c3810a89e322ec3a889f709e1246e45d88cf1122201c2858822830b0c440c240f781ee214a487c64304792406015895a91ff17fc4ae47178892238226ac4d50e2d1ab635684f285e729ec0d941f385e607cc196486b89aa0c642e34713862e1c4a374c5a509261ba2378c60711fe158c378876310d523fe30385c70ac61d8a476c6190aed23960aa8a3682ff05fc53b48e390fa1cfc402445985121164565486b8aca1712433c00b0db1217e40185e1101d1756157873f0f5e1fd2160c5d50581142e219850a905f0c6c07f404d828a013202fc5ed00bd163612b8a188a1717d4285404d80de0132009c61d00250b2e02982ca8807100c2c64347828a0d1a007c42d001d199e21486668fc7133c3f147838c3a1e0a0b8c18b02e106460c581908c8b0a443224719864a1c622f8c48f080917be2f885ee84cb083c132463984d618e23f8c1f9065515fe2bf888d10ea20cc51487fc8fdf0bc40e747e7901e211451488868fbf0d2446d47d9918e20fc4048893003620923d5c7ab11990f0e2f08756810b16041e180848e7320e441885e1108919b64c7866d0e711cd64548887108a1f644704719846e093c3fb407d80fa13ca28ec2e70b9509261458a56846f091412487fa844b21dc28e87351099045e0578223044a08dc38c40af811a045c05747d9918612844074735849e1cd23e5c3b30b011ece4f288a8839f073c45147ab908a2264415801b101d1e8e43e88691076233444f88b9100a0bc4514419387ba026c0aa81928f3f230c2c388508f37182c0a480c10b491e5e43888a711c223044068885108610c4514479586b222622aac00b0d8108861ac82230442024c0b485548be70abc1f845f18be217cc45e45ef8bde21ea3c4c905090d1dce23587df08e11d8e186830f090d1d4e1e483988ea322ec0aa880685cf01c417347198392046402a43cd879a1f9a38bc319045a01a238ac3af08e1163e18d85c482cb101c0b285470b1d1afe44b86650d7d1c4e18c870d80161c8205fc0bf00551c2643d898f10cd1c0615685ac886b1504403442f886a10bc44e46e985a2169a367c54110d5078e0f182a48c5b06c415142fb85d60bc417d888310b2033c139862c8d8701b41cc46bf90c2263c43a46b984c21d02355c6c30d550b0617b82c08d6b0c4c18884868d5723bc1ef814d09dd0f9e00586b2876f0f9c1db46a5801216aa21bc1c102f10b061608ad0808b01143ff843711111a76054840c8ba3174446f46658cca225a343c3990715199644484811119158e2698562845b04144818a7b054a11c4246822d024a0ebc256448780161c02116c4870459196e02987628cb30a9415481e3036519163cd85428597089c0e082ca8c6f18dc45c441f805e00ac20f4075904a2364463886d107e20240b9825b00e9047e307811e8c7b22e447c88bc8bdf17bc44046378a8e22ea2f5c3cf0ad517a644b88a71052232c460801b1019179e4d0888e8bcb2144240884c8b1f163c45d437d86fa238446185ed110d176e43e887f0a8222022ecc5d911be220c2f088be8bb317942ed85d910f5179646185f3110d178e00382088baf20d40b9881a85970b2c15145d190b20bd444145c18b0e21522dfc5ff123d0b7e3b9883a82730b7c09c4415882a20a214ac2950db916f643e854710fd164643e854110fd163e24088a08b1b129c08e89f5020f01c4083458b84e21dfa128c15b04a116163008aba874316841d08867105e241c42f457f90c20bc443a4557811e00aa2a1ca2710e514de43888670902218a299c7ff103627e443b407980f21f62298c88105da215a28ec51d109908ae11588208a57022c015451d85da21da289c3c913e913fe42f82f5108d13a620e808b02d90b7e2c382de894f11ac237848b827e041a242c561040207ea23bc8bf101610a445244498b0e216a218c87105e22212215c86b05e221fa20ac1731085101e1c285a10a8e25621fac9ad10e9072e0f181dd03950fbe1f788c111ba17cc44243ef87de220c2f688be87df17942f3887a87c30f841f788bd0bbe21ea1f7c5dd0bc222021f0c8c311b617d444343bb918622a442288870eae203a116c48b00a906a60d4822c874f22fc46b85f511050e8e451889d0bea21da1d0c2b9056a20c21c2c869131e21f21c1c1eb0f8d0df61be88c10bc222121bec5d50ba621ea1b5c2051389089e16582268693161c42b4347827a11b219bc4210832112c34e4335945a211210bc29b10dd06a60d482170bd6221a198c54311ad0cbe43f854311010c7e003816685cf01cc18f42d5800e21bc44188bf10160a6c52187408543002c0b6415b82b622042f688bc852b2a3c360414b8016052a132c26510b20914441426591c6))))) (q (q (q (ReplayFast.packedGroup 6 0xd84205852b09d224341b784af09b61f5c25f88db110e230c44c880f108a2174439815508660f74356892080a3256c4bc85f7087a166c13d860d018e00dc4a1860f05b20b943b48a5b085e121c066836f06c2014402980ad0b3a136c037820d0a3e068a25fc4ad0e6612ee31d84578b0e115a256c5c10b0e215c42488470aa61cf2066c41d0832050c066448786c2014c0be447d855e285c490445790a220b43fc88490e56211a217c74d091e2922066c0cd0812127c1b042d98c1625e2063c2d9125e141c04580c70e9a136c1ed83cf033e039a213c44d1599105e44f88ad08ea22e21e6c707116a230423a88a6875f0e1c446842d10050e5e41d88ad117211d43ab43318c4e0af4320431f83de0bbc52e430585ae255a15fc59b04130a2c143827b05060afc0168209050e0afc016888705062114454828b101e21cc157873f0d1a253404d84bb11e62264216813d07f90afe1418845115209ec42e828b101e026c1438887048622dc18288c3159a238415f847d0e522792182c1d50b2908264c08735154e0f820eac5cd108a221c40788a90f821e0426e8155094211d4071842911c20eec50586d1128a182c25a868f0c761b8446d8a1503e6249403e413d91521e5446641218a362292084c121021212fc533841702a1042609e81d5021104f60038209024212fc24381d5027a267a14ac3150b8d082609084bf03aa15a42e141d5824218142fd831e824304842e683af099e170c2e381eb027a172c1e68563001a0c141d341678aca163a090c1d5099e048422b85c282430754090816683ab059c26785f70b8e04f40b384cf0bee26544a984d3001600ba0b3c00703aa237446884cf066210bc0b387e3072e01c4104829482cf133c2178331079a278400381d509a60f140b384710de2109c5414331899e134c0038487027a23440ea88dd0b0a08262df833083ab10bc2678209079a170c2fe81d48413001c26784d3090e04f45778208885f001c0e1800709a6133c2b88208884f133c1e689e1061601c41b78295072e1f8a0eac07106de0a541cb8654828310bc3ff8427100504f60a0813d095a07522e5c00b0da916fe2ae86070b8516162e589710b8d15c62fc886b0f1115ae0aa87fc8aab0d5447e451d8a82224228dc89506b2232226ac89d11e222e2269c4d30ad2133c075890902a1134e00384d309aa1bc40b344d5800e220c1d784d3114a22fc46e8481099e135418b886f131e1c7449c82b505d60a6c07780730edd13562e385cb0aca1892269c007099e254c10444c1856223ea25ec27113250f8e1f18576895b11c41e2876e89230c5c316445593aa16aa1d3c5ef074d0a56267836f08aa28cc14a43af8922054426783af12a6178a248c3af03ea17e449943af899e2434489836f075e04ee3b983990ede014409d43af899e244c1b7843d075e05b222bc55d02a1061e0c38522844f054c19441c1844e0b240e082a888ab159c28e444f8bfe165a20bc55d12110a56361876a84b306244dc422d84aa1fd20f1c2bf13c9076622982850b3506fe2538408824317fc0a8410989a62652081c1090efd0036016800d10d617dc26a400d805a00342ff85bf0ac602d62ae849080c7246c43f404990ee206c444889f0a161ffa006c02d001a134c024800b062e0b142fb8150809300b400684d302a217dc0178317058900be0248554801b00bc006802d00c60414481800b08e2159c1cb80eb0959018e18b875e801b1b74006806b00da15042aa402f805a180425f8585132a1ba418b84c10e9100b6031802d0206051432d402d805e02d435d85eb016a00bc4d28063099a243c016800b06220392016c02b0e1600b4390806b0e361c44369891d09421f2205ac02f00c6048405a8619139e24a42cb8595037e1334209844e837f00ac48a86b2816b048401789a500c6096408280b500e615840f181bf03b2148c32189f683b3105c2088091043a166a0dfc29513e21a1a06fc36d088e0d8c20e859b01be00d2090c02f00c6185c2ca845508ae04844e78929045a06fa090c063005e13f430b84bd0f8e0484005857103b219da090c02f134a096205ac32305e500be031856b0a360f2c0178491020a0db420b841103c602442cd82ad043a048412180b5121e0a2c08588a9108a226441583f1119915ae03184cd0ad517ae25d80628ad717ac321856b0a4517ae2f584910a4601ac4fbc1e10ae117ae2f581e50ae201aa32dc06f05e70bcc15544fd89fa14042ca406380c6196c37489f7075e09624fbc61713df157c35149c3918e2024412800f1125238e4fb88a28e2b238c44f465b80c61ba40a844999126154c448406380c6269412c810512060ebc238865b00e60e5c24c43af820a1c54481429580a227ba031c29500e601b4082890308e20ebc03184ad8cb6126625681b3024a1262031c29500da041423883c500e601c403183ed14660c8a14ac29513f2041438ac715138515ae0f5856a84b31b7412c8710845b08042b0857880c7018c11686d480c727f424982d1140a0dbc21080630da9281624989c30da927f648186d493f3240c14a47d98fb222f24fbc5531141279e51588c2830b09ec0c247c795b61f1c19144c180162b8a0dfc4bd098206fa386c8a71196225c4218829001e20320dfc1d107ce1554433870d001e1f220b1c163037e071c15149e5848a) (ReplayFast.packedGroup 6 0xacc15a89610c1a0a1416682c1003a02bc053865900a612941c9401d856a258430682cd003a014c02784a50d490b0616082b3056a25842fb860f0c1a0b3405489c7087a01444ec858b086e0c8c1548073011e103a15ac2b312c217dc01682b512060e2c507869c85830acc1668999011a0b2c00e42b5891e00b2142c2cd0b4e0b3430685f705090ace036806b00d2002a142c2850446028c53e800d089601b403484db083d0a0e14189ac856310f41b6850704170f6c10542a188ea281c141c12b0fa908960aa843309e507b628e888e829711d450540b58016052a017c6150b59002e00580b5005d060607186d10d1e04e627385ce816b02d40c0813883a3114435b41818016060421e816c8303089413d87590302247414183e70f9207440058721013607b43ac89150d8218bc433428384fa0896005890083db108c150417f850601e2097c9c90e2d03ee43a883307e6173426e87fd013204242fb888b112e199407180fb120d026644c883310ea0fcc26e87fd0afe00b4445847509661d5a00ac475047e25a41c3895d0ada197400a876d0fba223c466880510420f742ee84b30062281c37186e100ce18cc34b8a1106f6118c1aa834f077a0da435786a9072a151447d809907f5005623a823f12d20e1c00a835903da0fdc40789450bba12cc50f40158ada25a432e8475047e0e1c3fe889910321774259801509da13ac0aa88750502161c425812f05d605fc397872d00ce25b41fd8093044905fe2ee856f0b7104be1408095811625aa00ac5dd0f3a1f4c23a86e30dc21bac033812f12da18ec1fb83fb0f760d4c0498099012a00540bf88750502269c112c6390446225c1568ade82ff07dc130858711ee065442582eb02fd07b621484750cfa0d641ee83f70d9a251420086e1142220ac2ee84b3135906f61ee85290a16284435e86330c761c1447b85b70371045e02784a880f3089448c89290b36165c227893b084617344b78079037a0b0408b838501a6111c01b82b10966200443c81ed10c90ac6443880f10e605542a1898e822f113c49d81bb12520894227893b0b2e17344b781bd1232166c03c82c101a6111c01b84d3095e12e425b82b5110a232c4068897090e234c21881550b66045c15986d1056218ec21742b388462592158c6d10c76161c19583b510b5045e08b8871112e1ef43f68423055a0ac447781ad0446024c1fc86c70df214fc1c68470856321c444282b1056620340aa877d0fda108c47d83d9095613ca203c2b309810ad649485bd127625bc49482250b2e17340de84070e46019c22789190b360b040698447006e134c21182b510c2259443442b5927606f44948919044a166c227896f0582165c2e680d3088e00dc2698423131e1c8c03381ed100a25943fe41ed927625bc2cb85cd044a263c393863b0e46019c15a82f11252113c0de89190b360b040698447006e134c21181550e861d6c19581ed09aa214c4b2884a89ab0b6c40c89651041134e43b88a9114e218c27f87ff131e0bc415a866d02aa1c9c130863b10360cac1dac1890f090b062cb85cd11821c24391806701a6111c26941bd80f225bc49d844f1232003416081bd11810e1647084b311690b060dd84b3097501e649d896f00f202f445340799276165c2e6859b044a246449484d500f206f648c863680f324a4112859b089e165c2e6896f084601e444380d3088e203c09e8155076901e64948919044a166c49d85970b9a13542118385128a019c370872309da13ac1d2840712522464112859b1276165c2e6896f09aa019c39185a1037a108c4a286e100f21b1c33581d7001a034c25d851b08c60e442a385390f5a1db443e82c10b71146e3a8887e870b24a448c82250b3624ec2cb85cd12de135421180d3088e0fdc1c2800d0a4a0d6443e88050a3622b2292c8750ffa222c28dc1550d2213b404985250dc10e161c2835910ea1ff447286be870b21f440288e50709135621188c1110a232c0698447101a225c0aa84ed095728343714225844a12ac112862b08962464112827112760f3431584d5082613440b8823c89ab2464239822504e224ec1e6800d1252045c236408b8efe022c08144cf930a104c2364225923224a4267828312ba23fc4a1893b0b9a256c21e83cd09aa003429b851b02ca1c9c31d8587044a230a28dc919099e0a0c49d8943087a135447f84e889ab179442d44cf88e6133c26a8769015205b226ac43d099f11cc48c892909aa158c28d80d30f3624ec553860b099e105c1218423088e16b415682dd03be0f4c3d98475116e200443c8865103a222c3a0852f1549158e239810912a20f3226ac91909aa04243f983cc8a37146c0dd454391521c8c39280670dce0fdc279813d07a6270228dc587023513fe43b87ff11522564336886289d3161c4704225890208943ff44d592321e7a269c89d09aa0ebc1fb44cf8c16258225fc5430c8a13fa25dc8ad116a151c4574487912e0d6446542f5909e0bd443c44578abe15da217c80d1052221435c8870876b275c27643a1898e110c20d436194f61d5415242e58b0e0b6642884b3109d02b621e80ad0126102423983a1041b12ec39340cd88160ed41b040c78b0e2122056c4570d42161c344882d1092274c4234051887a0b644bc85cd0bee183c306859b12b6250c13d80c700a211cc24f848f0b46)) (q (ReplayFast.packedGroup 6 0x214007811f02da1224239807d021200b425784d1099a02d404c827103161f34081409981420f8425687310dce18f41c384f109da03dc44081551011003e08f816d010a1224239811d001e073c03e8109005a059c1f082bf1152221c461880f01322264422813d0846064a0e7c11f010a12240b6810900fa0f8408e802d0f46059c36781e7023e0214244816d021201f41f0811d005a1e8c0b381cf0a8222ec40388a1145220f20f3c07d023e176a0e7c2f10bb5059e1f0888111b61fbc436400f823e0214244816d021201f41f0811d005a1e8c08580a102ce003c3ec401f868a0cf409b801e810b02140b6c16d02e309f4068416d821201f40b687df01ef28c42c380f682db04240b6410b823a037a072ca430655023e0508349014207b42c3841b10a6212440987f910a212bc2854085823a01f4034811f010a0424047810b0141023e084802d04e20394045808f099e250a072c109132224741a381e6810b169430685cd023e01a403e811d021200b43d1821f08de291c235808f05c22454266817101ca258c17581cf0f56003e0b3857f075e10d41ac88f9010a06f400742e1895e01f408e8109005a12fc170891506610b8645482e111850cc625f81cf0f4612b439886e70c7a0e1c2a084f0843f047c084811d005a01a422a8399078e0f14236808f0841047624785ab066217c4229848f023a1bcc499860f043e1a74034421f891e129c52289d5043e0e62198c11d091e100c3b4416d8b82235208ec43d091e101408e810502d90c5e0b984250fa107c60f885551421013e1c38a0307ee013c402422d861e1fec11687f6861f0c3c12d8257102d0c3e418826110210bd643b887b14061fea095c12b044908de38c823710610b962fb831685c31f9c43942d987220e3a15dc7b708c50a9624d80ce851708044e242498b4e275412441d5869e05cc0a5888c82cf20d443b889d1036218c3ff87af13761caa025cab10096059c142400f8ff620c4007887681230244034404b8096075457742838b8a05142e14085902e204440a87f510360bc42f08a2880fb182c2d285a7024a165403e8055038e16042828447010901f63058597024a014c3e5849b093e0ecc19c81df00fa2574170424f8c06149a108c5c7061e02d20bac8230a8e208200cc01902ea0cc4108404f809e1ffa0f9c155049e07ca105c20b083109662b58874849316944ce85a684131bfc2a741d5899207520dcc535037107ce540822483ab132c05a419d8c961a6a0c2c9b5130906062268916826b04dc09a82408273003c44e40fb8b86171448f81450169031e03880730641026604c8051115102661f989b7088e082203ec00d08e6128c00e819d0272173430585f70b4601f441a883f107220dc41888450966026437086df0d2e075c23280ef054a0bac19a85b8813326b4419824913621fda03ec00d094604e42fb860b033a01f4461895b0b0e0604428407d830a003425181390bee182c2e6819d003a11cc4ad81d500fa02644408757101102660068473094600740ce81390c1606144ad85f703aa01f40638a030ff603ec1c3809881f7111c1e881f2818f17344a286e1135a03ec22383d1018e07ce2c3828283ab221c45b88db101e095c07181d5128a2174370827b044a26dc07d407d8b9a12cc4588801013612cc43c825702aa10a43d2876509720964445844707a20b6417a858d057a0aec1fd86d1128a18ec37081f300f9096611286e300ce280a0cfc8930faa231a0c2c95b001a128c09c85f71152182c0ce8587109a060613d8185136e00dc12c4139833a0034251801d08e604e40cf83b10fe61ecc3f98a9f07621e7c145883110f221240c087fa85170a0c1bd873910be17840c088b6850720b43fc83c310b9067e09c819d001a128c00e847305ca0a2c54f819f0b2e09ec42b8849105a0e043fc409987c20d8c141809886c720141cb887c85070a0c1b1883f054220da1b1c35905060d8c43c82a111010a0e141880886c7026c0aa8a8b07f1067e00684a3153e0b940cf819d003a11cc43d883910060d8c368868f0b4e0ab439f438594062514370875707e90e062fa8756851700342518597051604e40ce801d08e60c5c1f0837b8b0e0eea18bc609058a0c6418b80b4858b182416242e58b2e09ec42685871152182438982c58b8e0b1426c80b4827300342578139113a226c25988a90b8e18243894139895e04e40f5c5c30b8e07ac18c8567016908962fa82248273067400684a3003a0b9445b88c3108a2a7c40780e3128a1b84368868f12d22264239880f06f60ec409c885c86f7230c44383e111b608961ee822485cb00341c082e486c70fec04d8a9f1005067e4b48423153a0eba0cec00d07da128a073c80f0aa6201a015c37b08461074073802a8283050423b40e788460dec0228419083a050c0648363006a067c0ce80e6833f0dec0228423083210740a18363006a032424e819f01cf039c4c5811486f70db4022c04510162294216889486d32234259889886ab233445c84b311590d4e210841b06da116a036c1450d9501ae10381a080d301a4036806b01690c0e161830306810d3e0b98247135e1a5456443238ac20c762af80b48597232c2948828858309bc4fd42b58c0a13142e442b389b2135c05a4285863a02d2053c20f055e084c38a85d50bad013e1ac87fc803b) (q (ReplayFast.packedGroup 6 0x29141b04075818e25dc45e820f0b3e02fc12180fb1162034c23c827b00e903ee2cf81a912ee056a068c92f06da0e2411a85750a4502f64bc860d02a102ee2a088ae80db16bc063405f898e1d1a016c59f00da046c3c8802d0aba07c2016c59f00da046c0f887910b3e001c0e181090bfe12ec2bb80bb0c6e02f40dc802d05be113c11f805f134102f62ff81eb078203ea02fc2430f22167c00381c300da046c01682df1252017c2de40bb8b3e001c4bb81c2816707e4196406d80da02ec05980cb11cd02ce05d806d032202ca05dc06d0b3e0dbc05e80b5062602ea05ec59f062202ee3c880bb0c6e24640fa40bb8f22167c00381c3041606e401682de80db0344291879101a2058c4da81930c6e1074210806d02f616f42cf818b0c8602ec1e085770c3e05c4105843d13420b7c25080bc832701b4210841d098606640ee80b482eb130c26380b482c71e44068859f02c618dc15a81bb123205d20b1c79101a206f40bd859f000e070c10582df0a4600b44da823b0326062c20e81630b2615e20dec1890a4505ee4da80d10f22167c210817b03e60c2c1e081bb0b0623b40e1417b8b3e08ec13b81f482eb160c0e140d18b3e07d43c88323019605c410589a105be0e8431b802d038a0c4c11d824104ee14842de841d094210f405e40ad8646013e3218522805b1374016820f009d00b63c8859f052205d40dd85d3005a16f406884bb010a10f41e880ac805b167c0ba81bb0ba61e4410386190f8a120c2c0897908460f4c05e802d090212ec25983d682eb1e440ba89cf0b7905d62cf8109097603464ad80d104ae2682068c7910b3e0a4406885e712b626842198a75017a25e421e89c90b3617340dd827b0159034623c82b90522111c06885bd0bda1d740ba80bd013614b44d041758f22167c4858253015a06ea068c79108b207444d080bd085229d2027c79100fa013c4658843082a01f44608829119606f40ba88970a5e05ec45385e907e20344144874a82f701f446581bd052225e421e86c90bfe186434f81bb110a11241578171085d05d603e896901be17fc49789b50e2d013e0bd807d037a0a440ba82df0572013c2ff81bb0b0e046c4da81bf125e037a0dfc171136a01f416f804f0c320b8c2ff85cd0bce083421e890d083a25241b7851f048227644e884db03ba072c2bd848d0ef606fa106c2df017a0fc43d1404f8c6e16544bc8969089602f44d08481126a1a344a6804e841709c403c41f18b0e06ea0f3c61d06461a8c19189e30169022613c8088837b07d40de824300f205420dec1bd02ea079c121815105be097449381c2837b079c0f881511052082c421825d037a070a105c24302a201e40fa41f3860e0c2405a41e7848605440f98829110a098c12a81e683e7090c0a88175041607cc43e420b82ea090c0a8854710fe07ce1318255038601e416f41f183e205d44d082610b7a07c44d0817504ce070c121892702a107c612181511052203412d826703cf210c03c81c282bf1874169833f067a057c102805483b713ac27683a50c51073e223896906da186c1058035050e166a0e2c1b904bd06f61448926837301f40c98870836b183c4bc40d987fa18fc06c40ad887a256c4a189cf011a2464056419383b621a20c6c447128600d44b489c106da082c280877682fb11144ff416d8bee17120b3c42d03e100561f98014814f0c9405341658bba06f20a4c5f503e504f6122847c827701f417d411f8202196a054c5f5037101a605480688203040403440a5814a01a2051c0a300d104160828068810f021c034411d82e202665118098821723644148885045e225a081c0bf101103de460888502aa203202fc2ed00bd034e46c88bd10da2024440853100be22c2064c81f0966207205fc0d3107e031c08488b10896256c2cd8a730b2a25d44638825048622042e685f7117a05cc46c84790191000e05f8002819316a433940c7800e235c46d858710ae05c407b81030192228c0638893101210b446d858710ae001c46b82711446042c463865d132e0ccc110410b91b6161c42b800711ae0474085807300de26d449b411d91b6161c42b800711ae110c315410b91b6161c42b800711ae040c08583210196247428f806c8217236c2c38857000e235c138801d0c42165a081c8db0b0e215c00388d701ee09c43c6806881ef001c46b88db018e20fc06488a30b0e215c04c89c28193236c00388d7087a161c42b80c70c56166c41f824304f609dc13e88251102202403480c9121a10741e5851f118e19743df81730d92051434f80b5062221b439588bd159e0542063c00711ae03dc46d858710ae111c1b680c7136a248a063c00711ae161c06383d110ad03de00388d701ee17dc3c888d881ef001c4b488d6818f001c06f88d6818310f44bc859b050e1882057c3230a45023e13d808e811b08dc3fc882d04ae2122042c95b005b02344e78109005a021404c808d001e24641be87350f2e08340b2409984f626dc01b808f8e8a0b6c0e2817c811b003c0a84085801e05fc0a8400f810a030400782dd011a05dc0da408d815e0264046807306de063419b83c90a45023603e811d00d202bc04c810b010a030400784890212047c0b6802d02761dbc047808d0292164c3bf40af81320474007811f02da042401682710b16040c3c680af018e1dba04cc10b023a) (ReplayFast.packedGroup 6 0xca2095c26b07d20f940f9815e8217028c3bf40e9905e0aca019c5670ad202d44a78032811712f415980e904e20474045899081d307441b789da81b7040c4d8888081ab14bc18b40d183ae16e2066c83301361ff2060c24f0c0609dc14a88ab01f20f3c3a740ad85da11d40a482ad0b0e03a40504085907220fc3fb8833106a20ec23a812b0fa90096163819a80472b3c00cc023088e0834011801901bd008e011882901b605c404c80da8047232c0c78023015a1052011c8cb112e14bc00c88d3004a1bdc06a818f010a036c0b8870d0046082c1e68a910215021606d88970032229c46580ad1086021441484150a5e234c01286f70d1e05c40fb880c815b036c1058150803303340608035119620a400c852f112e02b4228812f1256034439d40f78372015a060c0ad019a05fc04780da803302b40c088c1019a2034465877d031e00d40c3885b0d76082c44280f710860c3c20a843d12f225bc06888970866030426f8519069a0d5c20580930cd2021c33189bd00310306066880d015a0604460818710b610f44b7818f006a25e406888970866082c42186bb01ee1bd44d98669017b024c03640ad815a05dc05e80c082ef0334056803503f6083c0bb8716841f0ac428384fd138105de44288d9059620a421e80cd101a232c0568897017a2304310817713461052066c0cd01b5083605688e107a211220fdc96f04ee036a0c3c0ad09d1036e0568716813f0db42ff89771226027c15885bb030e00d2056c1510bfe15742ca80db12122acc26c84110159036e2ff897280df01bc18c82f281b300c418f80d901b506962e685a707dd036632f80d88177069445681fb017622c20fdc07d0975064e0fd83e507d2064c05a419b84ee03e42ab819a83ef096c4d7417783ee05dc311416588520d640b242098bee07d62c380a083e318243f587630b8d00be067802e81b7055413080db13d60372085c10b1019045e029811683d7223c43e85f5049a1c3c05441a9835225dc128408f811e094c01b41db83b6205a0eec49f06be0eda0edc8750a6a22020eac2350121074618d82848087010c10441cf816a0c4c179408d857a089a01dc08d00ad006e00d803b03b5073601d801b05b1059e01d801b02cd072e01d8406803300ec00d8018837f006c01d8a868377006c01d86aa8107006c01d80828373006c01d8946835700ec23f41998076006c4d54197803600ec47740d9803600ec328408d8076006c1ae4005803600ec0024061803600ec03040798076191a02dc03b0c91010e01d804280b300ec47d405780761902013c01b007606aa012c5471196229c24385188047232c44b880d114e121c216824a804309cc0c2401b80b200940108023004e1eb402b89690f3a016c3c3801b0f3201e43c5852f04c202343d0842d06b20de435e865301aa036c4be87a912321ed2046c05712f101e600d805b0f0e015c4b4879d0f5a0084011895d01321e3c4bc808d0f4210b41ac809b01b1006e02b898900b61e1c02b89690f3a1eb43c58197088610f43d487a100361e3c14080790f6a15043d8419780ae25a43ce87ad0a5e016c3c389bf0f1e096c0cb86750dde06643c98277130e2b243d0419980ae25a43ce87ad0a5e016c3c3825b032e19d40b9834f0d921e8202dc05712d21e743d68171089608fc3c9878f153a1e2c02d82470a5e065c0b987990cea1f0c37789110f41016e02b823f0f1e05c43c9824512d21e743d6878b0a5e065c0b98675137a161c31a87af01421ef417281c480af066402b800f0f49015e0cc85f70f8201f402b81b900b61e744db85870f260f4449882b101bd016e0cc85f70f8206ec3c3817100b506ee0cc85f70f82015c3d484b30c1e1e6403e87b50b9a1eb428582a10f1601443d041b9833217dc3e080570f5212cc03e87b50b9a1eb421e844b088e1e843c382a10f39066601687bc80af1eb430b860d00ad016e2c3879280b3001c3dc40578f7a15343da403f84da272c2958222802300ec008802111f900f616b81cc8077066401e803f00ae016402d803b0db200f402d803f00b200ec02b87710a8e1fb403e85410fc906d628b83fc80d70454139818900d5069e4da8090834b001c4594199800e1fa2050c199014105de0bb867a833f0df403e83e0833301f40dd40db82aa098406d419382b20c0a0bdc2a306260c4405a40e781d605b42fb831b028a165c07380b482ef0984018853502aa10cc1ee89b3125a1b9c06e8a11044a024c49e40cd84fa140a027c04f02a101b621e80cd0ed1013e0368551014225ec2fb80eb02da0a0c3048411009d058e310859482b703bc04840e7879608cc291406d80da154c07388d30a9a2312073c55302c6039c0bd85c102b609ec1298189006e06940d38239011e05dc3d3415b801e058c07384270b5e279c0bd815b096600d41588553143a246c462417b81ce154c281827d0b81039e073855302e21702073c00f02b6238c0b18a1d0bbe154c2d780e702f618344f38751096611d421484ed0eae1bac19a863b003a17042158a2311ee208a0bdc5af01ce238c2ca8163143a177c007815b0b5e110c4b489e7093212cc15088c482c7003c0ad85530b5e183c4cd8305127e26241218289066a215441180e7036a238c4b381cf03aa23120adc8b10aa622ba07dc475033d018e2a0806280eb01d4138883e81a7)))) (q (q (ReplayFast.packedGroup 6 0x2be0c480ae8213117426d410588ba1292081c45d073503f622e839c817711bc05d40fb88d602ea075c46d017503a608280ba81cf125405d40e581fa02ea06fc48f0175036e24980ba81b3134405d40d3891202ea066c4cd0175032613f8136802f005c0df40c780a60702060c55f07c502fe23a87d48073054401c404b8bf2012a05ec471017500060008186815b00040bf40a980020602035c00100d5029e000835280570004015404580020112050c0010281027e00081208133000435a408f80021742045c00104350216000811480ff0004132407d8002085a03ac00105a901be000864e80db00045314063800201fa028c001051d013e0008826809b000445f404980021de2020c001110500ce00088d08063000442c402d8002235a012c00111b9008e0008894803b000445240198002210200ac0011015003e00088c8801b00040e1400b859206c415440018192000400580a112820072005c0c9000206940cd40018002044c0fa80c90212002c00680df001e0cbc00c400f939a008a006c00d002a037c0a7400d804a00340078a691041003e0928025001a17d40008113001e162402880190b0e064408480bb08f202f40f1400d801e000408980df024a00340e28103104a01b40aa8051012606a409e4025801e000408980df002a049400681c5031e009405f8103051a01b40aa89870126173409e40258002044c00681c5055e0bb400780df024a17d44c686a10d121ebc02781ea801f008c007808f1255003e0118109005a003a011c0010045003e00c800b802a034a000c02d0032046c000819f01d200cc075400180160fcc012811d02e2037c00a8125023616243ec8001106220cc408883b0fee02140b280bb02120642000c00d038a00540058171023a0fcc012822d00021fec40287f50be61ff2000c02d0032000400780ba8003046c00a80df001605c408e83f3004a1f640168019024a162423a8001070a154425980e7032100060928475002a08b41f9838701be046c00681c50b12000401887fb05ea21d440b81db0136052c1c286cd07ba01940b784b1096a14442008573056e059a018c3f3070e0abc02080650e0a026c06680a90fe9002e06f8015024a046c00681c5001600c441a83a310ee0abc0b8811d045a14cc02086a0806300c407481168063002c08d843d01be058c06f8171006200d4107811b033e0284092800d038a003c02780bb0966018c38181d70e7a1642005c0df1146031c06f800d021203a40198913121a03ac1b780cb0032002c03a899280831a240534031809a0056064801500fa013a00ac0c900fa005405f803100fa01ba018c0c900fa005405f8099019201f446380bf031a224c45183590206049421987751102046c00681c50cba0304412800f017611d407d80310d9a019c2e6819f0802022c50885a70a62233c271815e8063040c018812508661dd4440800d038a1b3436889450802194c31d86e1142204c418f80db07aa065c06c82ed025d00560648015047e05c404f40158272032403e8125023600340e28589031a003c05d816102d600540c8808b058a169c08982eb055a00241cf816d0bb6010402480e503da003c05d800d038a02b40ae40e58ffe05244444049817612d4258847508f6105c22f84e10ec2206c07288a0808305b41c3804908ea01020b6c5f50bb5010603186e500810056064807d031a04942d7801482d7003c05d807d024a046c00681c50b9a17dc2ed80a105e212cc2dc84f500c50586064809992ba026404f4015802a12cc02440638cba07b41ee857300c608aa09cc0c900fa0764037c18d00dd049608d80df0c79045e4da890c81bf01f406440d38bee046c00682488183040c1308824813f0824089408f8006027a037c06900d9010627584ed07ba0962006c00d005a0b9400c4023803a0282006c0a1001a00762c38112801b003400780c8801b008c18a800d011e01040b6801d02d60f3c03782cf0922002a020c08f00460c540608977022e01040698a771322155c15581e105e5010618a8a790082155c12081e10365034e09282e8811f26d4011800d011e0c540608991047609f40698768811f2734006404d8b32023a011c02d001a008c21e89b5121a10740268a4e801b0034064c02d003100762fb8294801b01f400682e5014205841f9801d004b047406f401d87e600b400c807d03aa009400e80230176176c08e8171010a270c0ae81f109660d541b48139019107c6016801900fa270c01185db07e607c420b8541123507c6016801900fa008c1c2863c83ab167c0118025033d07460e2886e8323028446f40e581ca065c2a5805881cb0bbc0d681ef01ca0a72080c0590875038608f89b514260902058c0c513fe108405889fb048203840ea8101032106961a182b2833717f41a18995042102be1b780ae80df04fc037402f8c3a27a401740138c3a004c2d64199821202ea09bc207067a0ddc4ef81370645046e01680228227044c42d811b06b5044e429807d0225046e03e811a830f060418685cd03e106062e683ef074e17640bf81a5028b16944b9816b038e06040a281d113da24120a2c2e7030e02d40a28952830f15942bc418191d625420bfc5d90b9a0e9c08483ef12a2255409284a5076618c20bbc36d0d61057e156819882a311041b689b5083904be1ec84e50396) (ReplayFast.packedGroup 6 0xb04020826b0129005e0428191002e00a42ad85590aa2152c2a48541009a012402b805b00d6184c028804f02e628bc02c8197024e01c43768a09004603040f980ff016901c649c82990e6e0ab400a85ad08e6018202dc55b0ab2154402486850d1a24e43738299053e16c415682af056e010402c861300a2065c2d6804f025211cc27780d5020100a600b80850322015c0c8802908e601c43768685004301ac010805b011228940278a0900450086010801480e3075c49c85b9053217343804029809a018400a8a030d8e075c49c85b90b9a00a2010c7370042013a02bc54b009a012417e82ff00d211d4030801500ae038c0e682ba80af11d402b86d7149901a61788063808200c6309801f8b4e169406d80ce802f064400b82f100820a4c17581af035a021402d801f04ea27ea00fc2f1008208a41f9854b0a82013402480150142026c3f0868b0d1a018c33c894d08ea06ac1fe80310ce21a0428a804f030601ec12d8194802f06bc29d80850a9615240268017055a0abc020861300b616b4239806300c2005439b89af009e090c103801e802f08a4148804900d203bc03e8699008e1a24035832500b628bc10987e1043201e400a80970d26289400b8269004614bc28c4069832201a4035805b0fc2086400a8093018a0242035c3f3009a02b40208a290f5e0054044804e80d3013434281d70b721734054806308e611d42d680cf017603ac1e383ab01b20c8c14580b480c71a344a68a03002a01860448a25009e0354011405b82d205cc035804e80af0274033868907fe145c51740518c26277a018c6130276036c2d2402989ce0a62008c4af022626d40534005805a003400280ed00390016006801d000200b4002801101be00a402b8031080a0144075843f00d22912028c191078e036419180b5087e104c208808b031606f411e806900a1015e07d848b017500c650789f5020e03aa014c1910082074417880df0b560ab42068409005203ec05d80ef027e0c8c042843f0822005403a81bd04c2013a014ca0f075a296c28980eb0d4a0dfc08c87ce8023037c2d582ad0726004400a80df014a2962008c0a900820044175808f004f038407f80cd01d2073a008c019009a27cc3508689010a00a43b38071015e013a002c0a9008200740008191005a0134259802703a2004400282f70b721ccc31d819105ee0214014807106de02bc4c1804f002a07bc52e4005803a009c0e88001000a0ee4014c085013203fc08f80b4800b004400e800d004e07440268001032212cc05480410066152c2a48541009200a4018800505d6023c02b801b0dc21a5c23280ef055629ec07f81b280af108c02b811100c50016020804d02a6064425980a9009216e4397872d0e621ccc02386970dce18ec00d84ef00b6018400286830d8a0f7c1b8837306ea018c28c81690106006415e81730fe1016e0268191096603c42324031805212cc020804900b60164341819705f205342dc872f0e621ccc02386e70c76006c0dd84ef08660dcc1ba80150a3205a40188083859a02aa018c041003201fc0b980b2805312cc020804908e611ec2d5839300b20ab40cb82f9029a16e403f86a68023003400e802703a201340008191096600cc2a585490ab2156c29c8011010611a402684b30152010402486db0d2e18ec3708587006226d4043892f004600a403c80590cc2065c0a68133017210cc00d84730b560e4c156807f065100a64da892f021a11ec00d842300c6022405280290461020e2da819080af23a406288e6802300cc29c80010322156c2ac800d003a009c0e8804d096602a4020854b0a92150402480ef00220bac17c89990372006403f867f00ae11ec0a982bd021e118c36b86db0d1218ec4bf81d28023004400e407f8032090c03f806d030a013a008c0ef009a064425980a9008202144da892f0122024c03480a5003200540318257002226f434b821514be118a008c15504ae198c34f80d701ba02340968010804f01340008191096602a402080330a96152402482f1004e1cb42dc85590ab614ec29c811705320a7c0e58108804f00040c8804105e20134259800d006619bc34b80270a7a161c018808308ca03bc14c82af003201a40d3408388e611842d582ad0539009e000819100820bc402684b30152012401985490a9600ec2dc872f0df61a5c3378291001a00b429f8463035a11cc23d84690b56016407a8297032e009c04183b90012008c07e81dc80771a5c25985590ab614e401d847b022900ee2ac855b0a72119c07a80f30075045e34d864b149a04562348059021303d40cb40838a92152c02c8299053614f40d681af01ea020c0cb835106ce0d2a013c1910082074417880a90a9615242a0804d00920064013847b00b6015c3418109137a19bc3d78299009e06b429d81f90b721ccc042863b030a090c1934109832201040e882f10152013434f872d0e56022c2dc8015140206e44c1812706de0422013c2f1004e1cb42dc853b0a720a640ce8462804f19bc34b802705310006016800d0bf2000400e80ed028a169a000c00d005a17e40268001084a2acc011855d0b8a0a0c321817680030034016855d0bf2000425785c2800317e402685c50b860a0c000819908ea17e455982b30c860e0c0bb83d3004612ac275402d806600b42a0800e822709bc4a589850215)) (q (ReplayFast.packedGroup 5 0x27c00280b5064607f42bc400581960544011801d08e605f402f8421000a0054282836507ee1b342008013009e080c2c040138a5e292a008c001092e0032005c0030002002c00e843900be079a005c01100021874001801b002616b401280170a1e143409583e907ca108c00c81f306820cfc1028201048609d402a80b5002a002c0e880cb14ea03940a34017800205640f3401380360004006801702b214241918012802f00040068157040a000c00d861d0682005c0f9401b80360004152800c80370044000800d005e05641918782802f00041f2861d08ad00460008003001a18740ba83070402004427d85ac8023033c1f484848017000c000801105860fa424282c307d2187400b850f02b20cec00540178586187438f833901f2050c0f340118002000c18082a30022081410081b280230c0430e834102b2002c2bc807303d207941208557054d002e30e831d0325001621180c30089000e016800d000201740424001801e0034008800507e600cc000802d009a000c00580a1084a008c51280848017013423a8191096607441f9854b0092002c363894503ae19ac370846308ca021429c839101de01dc05680410b720bdc00d400b88ea074405f83fb07ee008c1a6808506da024c5128015013600641668ae5007e10dc01a89dd02f5000e006801103a200141f98001005a002c00182eb004e00c4047400b8726039c06d805501d2031c00580a30a5601440534003805a0014006801103a20fcc000804d0032000c35086e3006202b4020801708e6007c00a895f13e5007e04280b100a20c440134017809a007c00a89b1095e280c31f8016803f01840424003803e019c3448003002a018c04d8257036a26ba001c0470006008c04280891592013a00fc3f3009a028421280030045005e1f9804d002a029c05b8666802300140198001032200b4006854b0a92013400b84af096612e425b8011003201a400f80470d120084042401f803200cc02486990dfa00a414c801f056e03da014c019052201340198049035a065c0d58059021a027415b807d01de03ac05e80db00aa0e643a983bf06de0dac47a807f00c9007e14f853f01de0e3405e401187e600440424017806615242a5800d005a000400283f3010a005c00c801f144601041f980ad032200a40268049009e00f4015801504c200ec4da80a700a2062c11e805308e616ac156821d0e82024434f80ef0cad014e4d886e30dc21b7c033866f03ae16e429d83fb053e024c0ad403b88ea26c437086df00760342028c0d9019a02d201ec26f0215007e30982d7007a18e400f80c90b5a048c082805302f100a617582f10fb6) (q (ReplayFast.packedGroup 3 0xc00582290012072416e81c70032003c008804f00de26a40d081a304f200da008c06d07e200e40114009800a0004308800b0b5a000c0258191055a167c020801107d60fa4011805505a2002408681d100320bc4009804f00da0fc40074013803215b40c2802307e601241218279002a011404d873f00ca1a1434683a91272253414c83fd036e0d640214011800218442c080010c2200144f78003002207fc05a818902ea04d428740118002002c30881de800b000400283e5001a034c24d855f00e605d4081864c800b000400284f709f205d4263800d02ae07f4191857c800b00440018001001a055c308800f02a2) (ReplayFast.packedGroup 0 0xe00b400680010006020400e4003800a000430885ad055a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1939563 : (runProg 6 (evenMask 217) (s1939563,get4 s1939563 0) p1939563).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z922 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1332 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1341 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1342 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1816 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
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
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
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
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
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
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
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
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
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
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h54 h59 h107 h113 h115 h116 h122
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u49 := (R u113 Z2488 113)
  have u51 := (R u115 Z2594 115)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u114 := (R u121 (R u115 (R u113 Z2516 113) 115) 121)
  have u117 := (R u121 (R u115 (R u113 Z2525 113) 115) 121)
  have u97 := (R u121 (R u115 (R u113 Z2528 113) 115) 121)
  have u81 := (R u121 (R u115 (R u113 Z2529 113) 115) 121)
  have good : Claims4 f s1939563 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4023,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1198,(R Z2143 u58 58),Z3296⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4098,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1414,Z2341,Z3546⟩,⟨Z618,Z1561,Z2469,Z3823⟩,⟨(R Z922 u51 51),(R Z1846 u116 116),(R (R Z2911 u116 116) u118 118),Z3937⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4041 u114 114),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R Z1317 u89 89) u122 122),(R (R u107 (R Z2222 u105 105) 107) u123 123),Z3314⟩,⟨⟨Z446,(R Z4118 u117 117),Z446,Z446⟩,Z1457,Z2374,Z3616⟩,⟨(R u70 Z676 70),Z1584,(R u115 Z2639 115),Z3875⟩,⟨(R Z999 u116 116),(R u6 Z1918 6),(R (R Z3181 u58 58) u61 61),Z3957⟩⟩,⟨⟨⟨(R u6 Z258 6),Z4060,(R u6 Z258 6),(R u6 Z258 6)⟩,(R (R Z1374 u89 89) u123 123),(R u107 Z2254 107),Z3372⟩,⟨⟨Z506,Z4145,Z506,Z506⟩,Z1497,Z2412,Z3663⟩,⟨(R u71 Z729 71),Z1637,(R u54 Z2754 54),Z3901⟩,⟨(R u70 Z1089 70),(R u71 Z1993 71),Z3257,Z3977⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4078,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1392,Z2285,Z3427⟩,⟨⟨Z569,Z4167,Z569,Z569⟩,Z1528,Z2439,Z3759⟩,⟨Z784,(R (R Z1742 u97 97) u114 114),(R u115 Z2839 115),Z3917⟩,⟨(R u71 Z1148 71),Z2035,Z3274,(R Z4005 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4028,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1210,(R (R Z2166 u105 105) u122 122),Z3300⟩,⟨⟨(R u1 Z370 1),Z4102,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1420,Z2358,Z3566⟩,⟨(R Z628 u69 69),Z1566,Z2476,Z3830⟩,⟨(R u115 Z933 115),(R Z1850 u116 116),Z3052,Z3944⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4046,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1322,Z2236,Z3318⟩,⟨⟨Z457,Z4122,Z457,Z457⟩,(R (R Z1479 u89 89) u125 125),Z2379,Z3620⟩,⟨(R u7 Z688 7),Z1610,Z2660,Z3880⟩,⟨(R Z1003 u116 116),(R u54 (R u6 Z1925 6) 54),(R (R Z3207 u122 122) u125 125),Z3963⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4064,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1378,(R u107 Z2258 107),Z3378⟩,⟨⟨(R u107 Z516 107),(R Z4150 u114 114),(R u107 Z516 107),(R u107 Z516 107)⟩,Z1512,Z2416,Z3708⟩,⟨Z739,(R u1 Z1647 1),(R u54 Z2759 54),Z3905⟩,⟨(R u70 Z1100 70),(R u71 Z2000 71),(R Z3262 u123 123),Z3984⟩⟩,⟨⟨⟨(R u71 Z308 71),(R Z4083 u114 114),(R u71 Z308 71),(R u71 Z308 71)⟩,Z1400,(R (R Z2302 u41 41) u61 61),Z3437⟩,⟨Z577,Z1533,Z2450,Z3763⟩,⟨Z845,(R (R Z1772 u43 43) u51 51),(R u115 Z2850 115),Z3923⟩,⟨(R u71 Z1155 71),Z2051,Z3278,Z4009⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4032,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R Z1290 u25 25),(R u107 Z2201 107),Z3304⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R Z4108 u117 117),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1428,Z2362,Z3575⟩,⟨(R u6 Z650 6),Z1571,Z2486,Z3861⟩,⟨Z952,Z1866,(R Z3078 u58 58),Z3948⟩⟩,⟨⟨⟨Z161,Z4050,Z161,Z161⟩,(R Z1343 u25 25),Z2240,Z3328⟩,⟨⟨Z471,Z4136,Z471,Z471⟩,Z1483,Z2384,Z3647⟩,⟨(R u7 Z704 7),Z1614,Z2664,Z3885⟩,⟨Z1032,(R u70 Z1944 70),(R u59 Z3216 59),(R Z3969 u117 117)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4069,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1382,Z2263,Z3385⟩,⟨⟨Z533,(R Z4159 u117 117),Z533,Z533⟩,Z1517,(R u107 Z2421 107),Z3715⟩,⟨Z752,Z1696,Z2806,Z3909⟩,⟨(R u7 Z1116 7),Z2005,Z3266,Z3990⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4088,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1405,(R (R Z2328 u105 105) u125 125),Z3500⟩,⟨Z584,Z1538,Z2460,Z3778⟩,⟨Z858,Z1799,(R u54 Z2875 54),(R Z3929 u117 117)⟩,⟨Z1170,Z2061,Z3282,Z4013⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4036,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R (R Z1294 u25 25) u58 58),(R (R u107 (R Z2217 u105 105) 107) u123 123),Z3308⟩,⟨⟨Z434,Z4112,Z434,Z434⟩,(R (R Z1450 u25 25) u61 61),Z2368,Z3593⟩,⟨(R u70 Z667 70),Z1576,(R (R Z2565 u49 49) u58 58),Z3866⟩,⟨Z976,(R (R (R Z1901 u69 69) u97 97) u117 117),(R (R Z3101 u122 122) u123 123),Z3953⟩⟩,⟨⟨⟨Z190,Z4055,Z190,Z190⟩,(R (R Z1370 u89 89) u123 123),(R u107 Z2250 107),Z3337⟩,⟨⟨(R Z498 u43 43),(R Z4140 u114 114),(R Z498 u43 43),(R Z498 u43 43)⟩,Z1488,Z2392,Z3656⟩,⟨(R u71 Z721 71),Z1624,(R u54 Z2703 54),Z3897⟩,⟨(R u6 Z1069 6),Z1958,(R Z3235 u61 61),Z3973⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4074,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1388,Z2269,Z3417⟩,⟨⟨Z551,Z4163,Z551,Z551⟩,Z1522,(R u107 Z2427 107),Z3739⟩,⟨Z775,Z1707,Z2820,Z3913⟩,⟨(R u71 Z1139 71),Z2022,Z3270,Z3999⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4093,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1409,Z2332,Z3512⟩,⟨(R Z601 u5 5),Z1544,Z2464,Z3801⟩,⟨(R (R Z894 u81 81) u114 114),Z1823,(R (R Z2907 u116 116) u118 118),Z3933⟩,⟨Z1186,(R Z2139 u41 41),Z3292,Z4017⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4024,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1202,Z2161,Z3297⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4099,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1416,Z2342,Z3550⟩,⟨Z622,Z1563,Z2470,Z3826⟩,⟨(R Z924 u51 51),Z1847,(R u59 (R u57 Z3000 57) 59),Z3938⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4043 u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R Z1318 u89 89) u122 122),Z2223,Z3315⟩,⟨⟨Z450,Z4119,Z450,Z450⟩,(R (R Z1476 u89 89) u125 125),Z2376,Z3617⟩,⟨(R u70 Z677 70),Z1585,(R (R (R u115 Z2645 115) u116 116) u123 123),Z3876⟩,⟨(R Z1000 u116 116),(R u6 Z1920 6),Z3200,Z3958⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4061,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1375,(R u107 Z2255 107),Z3373⟩,⟨⟨(R u107 Z507 107),Z4146,(R u107 Z507 107),(R u107 Z507 107)⟩,Z1509,(R u107 Z2413 107),Z3690⟩,⟨(R u71 Z730 71),Z1638,(R u54 Z2755 54),Z3902⟩,⟨(R u70 Z1091 70),(R u71 Z1994 71),(R (R Z3258 u123 123) u125 125),Z3978⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4079,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1393,(R (R Z2297 u41 41) u61 61),Z3433⟩,⟨Z574,Z1529,Z2443,Z3760⟩,⟨Z787,(R (R Z1744 u97 97) u114 114),Z2840,Z3918⟩,⟨(R u71 Z1150 71),Z2043,Z3275,(R Z4006 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4029,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1212,(R (R Z2167 u105 105) u122 122),Z3301⟩,⟨⟨(R u65 Z396 65),Z4104,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1421,Z2359,Z3568⟩,⟨(R Z630 u69 69),Z1567,Z2483,Z3854⟩,⟨(R u115 Z942 115),(R Z1851 u116 116),(R u59 Z3057 59),Z3945⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4047,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u59 Z1332 59),Z2237,Z3320⟩,⟨⟨Z463,Z4132,Z463,Z463⟩,(R (R Z1480 u89 89) u125 125),Z2380,Z3625⟩,⟨(R u7 Z691 7),Z1611,Z2661,Z3881⟩,⟨Z1013,(R u70 Z1935 70),(R (R (R Z3209 u118 118) u122 122) u125 125),Z3964⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4065,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1379,(R u107 Z2259 107),Z3380⟩,⟨⟨(R u107 Z519 107),(R Z4151 u114 114),(R u107 Z519 107),(R u107 Z519 107)⟩,Z1513,Z2418,Z3710⟩,⟨Z746,(R (R Z1661 u41 41) u49 49),(R u54 Z2760 54),Z3906⟩,⟨(R Z1105 u118 118),(R u71 Z2002 71),(R (R Z3263 u123 123) u125 125),Z3985⟩⟩,⟨⟨⟨(R u71 Z309 71),(R Z4085 u117 117),(R u71 Z309 71),(R u71 Z309 71)⟩,Z1402,(R (R Z2323 u105 105) u125 125),Z3439⟩,⟨Z578,Z1534,Z2456,Z3764⟩,⟨Z849,(R u107 Z1777 107),(R Z2856 u117 117),Z3924⟩,⟨(R u71 Z1156 71),Z2054,Z3279,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4033,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R (R Z1291 u25 25) u58 58),(R u107 Z2203 107),Z3305⟩,⟨⟨Z421,Z4109,Z421,Z421⟩,Z1430,Z2363,Z3585⟩,⟨(R u6 Z651 6),Z1572,Z2487,Z3862⟩,⟨Z972,Z1869,Z3097,Z3949⟩⟩,⟨⟨⟨Z164,Z4051,Z164,Z164⟩,Z1353,Z2241,Z3331⟩,⟨⟨Z472,Z4137,Z472,Z472⟩,Z1484,Z2385,Z3652⟩,⟨Z709,Z1617,Z2665,Z3886⟩,⟨(R (R (R Z1053 u69 69) u81 81) u117 117),(R u70 Z1946 70),(R u59 Z3228 59),(R Z3970 u117 117)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z4070 u114 114),(R u70 Z279 70),(R u70 Z279 70)⟩,Z1385,Z2265,Z3388⟩,⟨⟨Z534,(R Z4160 u117 117),Z534,Z534⟩,Z1518,Z2422,Z3733⟩,⟨Z755,Z1701,Z2808,Z3910⟩,⟨(R u7 Z1118 7),Z2011,Z3267,Z3991⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4089,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1406,Z2329,Z3503⟩,⟨Z590,Z1539,Z2461,Z3780⟩,⟨Z860,Z1810,Z2884,(R Z3930 u117 117)⟩,⟨Z1172,Z2117,Z3283,Z4014⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4037,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R Z1295 u58 58),(R (R u107 (R Z2219 u105 105) 107) u123 123),Z3309⟩,⟨⟨Z437,Z4114,Z437,Z437⟩,(R (R Z1451 u25 25) u61 61),Z2369,Z3595⟩,⟨(R u70 Z668 70),Z1578,(R u115 (R u113 Z2632 113) 115),Z3868⟩,⟨Z977,(R (R (R Z1903 u69 69) u97 97) u117 117),(R (R (R Z3102 u116 116) u122 122) u123 123),Z3954⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z4056 u114 114),(R u6 Z255 6),(R u6 Z255 6)⟩,(R (R Z1371 u89 89) u123 123),(R u107 Z2251 107),Z3339⟩,⟨⟨(R Z500 u43 43),(R Z4142 u117 117),(R Z500 u43 43),(R Z500 u43 43)⟩,Z1492,(R u107 Z2409 107),Z3658⟩,⟨(R u71 Z723 71),Z1627,(R u54 Z2704 54),Z3898⟩,⟨(R u6 Z1074 6),(R u7 Z1962 7),Z3245,Z3974⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4075,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1389,Z2275,Z3422⟩,⟨⟨Z552,Z4164,Z552,Z552⟩,Z1523,Z2432,Z3741⟩,⟨Z777,Z1710,Z2821,Z3914⟩,⟨(R u71 Z1142 71),Z2025,Z3271,Z4000⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4094,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1410,Z2333,Z3514⟩,⟨(R Z602 u5 5),Z1547,Z2465,Z3803⟩,⟨(R (R Z895 u81 81) u114 114),Z1824,(R (R Z2908 u116 116) u118 118),Z3934⟩,⟨Z1187,(R (R Z2140 u41 41) u58 58),Z3293,Z4019⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4025 u114 114),(R u1 Z7 1),(R u1 Z7 1)⟩,Z1204,(R (R Z2164 u105 105) u122 122),Z3298⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4100,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1417,Z2348,Z3563⟩,⟨Z625,Z1564,Z2472,Z3828⟩,⟨Z929,(R Z1848 u116 116),(R u59 (R u57 Z3003 57) 59),Z3942⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4044,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R Z1319 u89 89) u122 122),Z2234,Z3316⟩,⟨⟨Z451,Z4120,Z451,Z451⟩,(R (R Z1477 u89 89) u125 125),Z2377,Z3618⟩,⟨(R u70 Z679 70),Z1587,Z2658,Z3878⟩,⟨(R Z1001 u116 116),(R u54 (R u6 Z1921 6) 54),(R (R (R Z3205 u118 118) u122 122) u125 125),Z3961⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4062,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1376,(R u107 Z2256 107),Z3375⟩,⟨⟨(R u107 Z510 107),(R (R Z4148 u114 114) u117 117),(R u107 Z510 107),(R u107 Z510 107)⟩,Z1510,(R u107 Z2414 107),Z3696⟩,⟨(R u71 Z732 71),Z1639,(R u54 Z2757 54),Z3903⟩,⟨(R u70 Z1095 70),(R u71 Z1997 71),(R (R Z3259 u123 123) u125 125),Z3980⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4081,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1394,(R (R Z2299 u41 41) u61 61),Z3434⟩,⟨Z575,Z1530,Z2444,Z3761⟩,⟨Z789,Z1746,Z2841,Z3921⟩,⟨(R u71 Z1152 71),Z2045,Z3276,Z4007⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4030,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z1213,(R (R Z2168 u105 105) u122 122),Z3302⟩,⟨⟨(R u65 Z399 65),Z4105,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1422,Z2360,Z3569⟩,⟨Z633,Z1569,Z2484,Z3859⟩,⟨(R Z945 u81 81),Z1852,(R u59 Z3058 59),Z3946⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4048,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u59 Z1341 59),Z2238,Z3322⟩,⟨⟨Z468,(R Z4133 u114 114),Z468,Z468⟩,Z1481,Z2381,Z3635⟩,⟨(R u7 Z697 7),Z1612,Z2662,Z3882⟩,⟨Z1019,(R u70 Z1938 70),(R (R Z3210 u118 118) u122 122),(R Z3965 u114 114)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4066,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1380,Z2261,Z3382⟩,⟨⟨Z521,(R Z4152 u114 114),Z521,Z521⟩,Z1514,(R u107 Z2419 107),Z3712⟩,⟨Z749,Z1693,(R u54 Z2764 54),Z3907⟩,⟨Z1110,(R u71 Z2003 71),Z3264,Z3986⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4086,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1403,(R (R Z2325 u105 105) u125 125),Z3443⟩,⟨Z579,Z1535,Z2458,Z3775⟩,⟨Z854,(R u115 (R u107 Z1780 107) 115),Z2859,(R Z3925 u114 114)⟩,⟨Z1163,Z2059,Z3280,Z4011⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4034,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R (R Z1292 u25 25) u58 58),(R u107 Z2205 107),Z3306⟩,⟨⟨Z425,Z4110,Z425,Z425⟩,Z1431,Z2365,Z3589⟩,⟨(R u6 Z653 6),Z1573,(R u54 Z2553 54),Z3863⟩,⟨Z973,(R Z1875 u5 5),(R (R (R Z3099 u116 116) u122 122) u123 123),Z3950⟩⟩,⟨⟨⟨Z188,Z4052,Z188,Z188⟩,Z1356,Z2242,Z3333⟩,⟨⟨Z473,Z4138,Z473,Z473⟩,Z1485,Z2386,Z3653⟩,⟨(R u71 Z717 71),Z1618,Z2666,Z3895⟩,⟨(R u6 Z1060 6),(R u70 Z1949 70),(R u59 Z3229 59),Z3971⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z4072 u117 117),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1386,Z2266,Z3390⟩,⟨⟨Z537,(R Z4161 u117 117),Z537,Z537⟩,Z1519,Z2424,Z3735⟩,⟨Z758,Z1704,Z2814,Z3911⟩,⟨(R u7 Z1122 7),Z2016,Z3268,Z3992⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4090,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1407,Z2330,Z3509⟩,⟨Z596,Z1541,Z2462,Z3782⟩,⟨Z863,Z1816,Z2893,Z3931⟩,⟨Z1174,Z2135,Z3284,Z4015⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4039,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1307,(R (R u107 (R Z2220 u105 105) 107) u123 123),Z3310⟩,⟨⟨Z440,Z4115,Z440,Z440⟩,(R Z1452 u61 61),Z2371,Z3613⟩,⟨(R u70 Z670 70),Z1579,(R u115 (R u113 Z2633 113) 115),Z3873⟩,⟨Z980,(R (R (R Z1904 u69 69) u97 97) u117 117),(R (R Z3103 u116 116) u123 123),Z3955⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z4058 u117 117),(R u6 Z256 6),(R u6 Z256 6)⟩,(R (R Z1372 u89 89) u123 123),(R u107 Z2252 107),Z3341⟩,⟨⟨Z503,Z4143,Z503,Z503⟩,Z1493,Z2410,Z3660⟩,⟨(R u71 Z726 71),Z1635,(R u54 Z2710 54),Z3899⟩,⟨(R u54 (R u6 Z1077 6) 54),(R u7 Z1971 7),Z3246,Z3975⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4076,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1390,Z2276,Z3424⟩,⟨⟨Z553,Z4165,Z553,Z553⟩,Z1525,Z2435,Z3756⟩,⟨Z778,Z1718,(R u115 Z2837 115),Z3915⟩,⟨(R u71 Z1144 71),Z2028,Z3272,(R Z4001 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),(R Z4095 u114 114),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1411,Z2335,Z3515⟩,⟨Z610,Z1549,Z2466,Z3805⟩,⟨(R (R Z896 u81 81) u114 114),Z1825,(R Z2909 u118 118),Z3935⟩,⟨Z1193,(R (R Z2141 u41 41) u58 58),Z3294,Z4020⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4027 u117 117),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1207,(R Z2165 u105 105),Z3299⟩,⟨⟨Z368,Z4101,Z368,Z368⟩,Z1419,Z2357,Z3564⟩,⟨(R Z627 u69 69),Z1565,Z2473,Z3829⟩,⟨(R u115 Z931 115),(R Z1849 u116 116),(R u59 (R u57 Z3012 57) 59),Z3943⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4045,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R Z1320 u89 89) u122 122),Z2235,Z3317⟩,⟨⟨Z453,Z4121,Z453,Z453⟩,(R Z1478 u125 125),Z2378,Z3619⟩,⟨Z686,Z1609,Z2659,Z3879⟩,⟨(R Z1002 u116 116),(R u6 Z1923 6),(R (R (R Z3206 u118 118) u122 122) u125 125),Z3962⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4063,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1377,(R u107 Z2257 107),Z3376⟩,⟨⟨(R u107 Z513 107),(R Z4149 u114 114),(R u107 Z513 107),(R u107 Z513 107)⟩,Z1511,(R u107 Z2415 107),Z3707⟩,⟨Z735,(R u1 Z1644 1),(R u54 Z2758 54),Z3904⟩,⟨(R u70 Z1097 70),(R u71 Z1999 71),(R (R Z3260 u123 123) u125 125),Z3982⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4082,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1395,(R Z2300 u61 61),Z3436⟩,⟨Z576,Z1531,Z2449,Z3762⟩,⟨(R u1 Z795 1),Z1747,(R u115 Z2849 115),Z3922⟩,⟨(R u71 Z1153 71),Z2049,Z3277,Z4008⟩⟩⟩,⟨⟨⟨⟨Z35,Z4031,Z35,Z35⟩,Z1269,(R Z2169 u122 122),Z3303⟩,⟨⟨(R u65 Z405 65),(R Z4106 u114 114),(R u65 Z405 65),(R u65 Z405 65)⟩,Z1427,Z2361,Z3570⟩,⟨(R u6 Z638 6),Z1570,Z2485,Z3860⟩,⟨Z951,Z1860,(R u59 Z3059 59),Z3947⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4049,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u59 Z1342 59),Z2239,Z3324⟩,⟨⟨Z469,(R Z4135 u117 117),Z469,Z469⟩,Z1482,Z2382,Z3644⟩,⟨(R u7 Z703 7),Z1613,Z2663,Z3883⟩,⟨Z1022,(R u70 Z1940 70),Z3211,(R Z3966 u114 114)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4068,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1381,Z2262,Z3384⟩,⟨⟨Z527,(R Z4158 u117 117),Z527,Z527⟩,Z1516,(R u107 Z2420 107),Z3713⟩,⟨Z751,Z1695,(R u54 Z2779 54),Z3908⟩,⟨(R u7 Z1113 7),(R u71 Z2004 71),Z3265,Z3988⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4087,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1404,(R (R Z2327 u105 105) u125 125),Z3467⟩,⟨Z580,Z1536,Z2459,Z3776⟩,⟨Z856,(R u115 (R u107 Z1789 107) 115),(R u54 Z2862 54),(R Z3926 u114 114)⟩,⟨Z1168,Z2060,Z3281,Z4012⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4035,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R (R Z1293 u25 25) u58 58),(R u107 Z2214 107),Z3307⟩,⟨⟨Z431,Z4111,Z431,Z431⟩,Z1436,Z2367,Z3591⟩,⟨(R u70 Z664 70),Z1575,(R u54 Z2560 54),Z3864⟩,⟨Z975,Z1880,(R (R (R Z3100 u116 116) u122 122) u123 123),Z3952⟩⟩,⟨⟨⟨Z189,Z4054,Z189,Z189⟩,Z1365,Z2243,Z3335⟩,⟨⟨Z474,Z4139,Z474,Z474⟩,Z1487,Z2390,Z3654⟩,⟨(R u71 Z720 71),Z1620,Z2667,Z3896⟩,⟨(R u54 (R u6 Z1067 6) 54),(R Z1952 u118 118),Z3231,Z3972⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4073,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1387,Z2268,Z3415⟩,⟨⟨Z550,Z4162,Z550,Z550⟩,Z1520,(R u107 Z2425 107),Z3737⟩,⟨Z772,Z1705,Z2815,Z3912⟩,⟨(R u7 Z1127 7),Z2019,Z3269,Z3994⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4091,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1408,Z2331,Z3510⟩,⟨Z599,Z1543,Z2463,Z3783⟩,⟨Z882,Z1821,(R (R Z2906 u116 116) u118 118),Z3932⟩,⟨Z1181,(R (R Z2138 u41 41) u58 58),Z3291,Z4016⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4040,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R Z1316 u89 89),(R (R u107 Z2221 107) u123 123),Z3313⟩,⟨⟨Z443,(R Z4116 u114 114),Z443,Z443⟩,(R (R Z1454 u25 25) u61 61),Z2372,Z3615⟩,⟨(R u70 Z674 70),Z1581,(R u115 (R u113 Z2636 113) 115),Z3874⟩,⟨Z985,Z1905,Z3158,Z3956⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4059,(R u6 Z257 6),(R u6 Z257 6)⟩,(R Z1373 u123 123),(R u107 Z2253 107),Z3352⟩,⟨⟨(R u107 Z504 107),Z4144,(R u107 Z504 107),(R u107 Z504 107)⟩,Z1494,Z2411,Z3661⟩,⟨(R u71 Z727 71),Z1636,(R (R Z2726 u49 49) u61 61),Z3900⟩,⟨(R u70 Z1086 70),(R u71 Z1988 71),Z3247,Z3976⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4077,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1391,Z2280,Z3425⟩,⟨⟨Z561,Z4166,Z561,Z561⟩,Z1526,Z2437,Z3758⟩,⟨Z781,Z1730,(R u115 Z2838 115),Z3916⟩,⟨(R u71 Z1146 71),Z2034,Z3273,(R Z4002 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),(R Z4097 u117 117),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1412,Z2340,Z3545⟩,⟨Z612,Z1550,Z2467,Z3817⟩,⟨Z898,Z1836,(R Z2910 u116 116),Z3936⟩,⟨Z1196,(R (R Z2142 u41 41) u58 58),Z3295,Z4021⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1939563 ok1939563)
