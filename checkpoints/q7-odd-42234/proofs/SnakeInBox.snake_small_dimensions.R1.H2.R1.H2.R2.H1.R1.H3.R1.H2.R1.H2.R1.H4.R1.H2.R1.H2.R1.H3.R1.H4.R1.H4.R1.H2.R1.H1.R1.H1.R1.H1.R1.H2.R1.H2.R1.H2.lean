import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2437602 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3293463) (lf 155655) (lf 155655)) (node (lf 101716168335525) (lf 105565599039546) (lf 101716168335525) (lf 101716168335525)) (lf 5033730115) (lf 53332690018337)) (node (node (lf 927837191354318982) (lf 3424599) (lf 927837191354318982) (lf 927837191354318982)) (lf 12819226791) (lf 1486230763086635074) (lf 128108608659625)) (node (node (lf 7969822190145161576596) (lf 14362001413) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 4362543129) (lf 8855378520966094717072) (lf 140203773452495)) (node (node (lf 53330676293661) (lf 14630469649) (lf 53330676293661) (lf 53330676293661)) (lf 35738356244535) (lf 122060556427466) (lf 16980353213))) (node (node (node (lf 303109) (lf 3162411) (lf 303109) (lf 303109)) (node (lf 8560118009301034107016) (lf 131954281152576) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 8412634141899923931268) (lf 141302345375905)) (node (node (lf 10403111059) (lf 3539303) (lf 10403111059) (lf 10403111059)) (lf 132504104607913) (lf 7315529805) (lf 16040681643)) (node (node (lf 120409073901723) (lf 1187847) (lf 120409073901723) (lf 120409073901723)) (lf 864792845361676440) (lf 1531274456344330260) (lf 132507192074417)) (node (node (lf 8265006124671624741008) (lf 100065759117336) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 106115691372719) (lf 8389369933) (lf 1153061708313116862))) (node (node (node (lf 7379382255801213173892) (lf 3178809) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 7315234859) (lf 138552827412566) (lf 7315234859) (lf 7315234859)) (lf 127007486173379) (lf 15369543845)) (node (node (lf 47832447000599) (lf 3187075) (lf 47832447000599) (lf 47832447000599)) (lf 11363464596172608782356) (lf 5436465227) (lf 15906676909)) (node (node (lf 12684861595) (lf 14362001415) (lf 12684861595) (lf 12684861595)) (lf 35738222026805) (lf 1777753) (lf 9445818463007429755056)) (node (node (lf 99517413531813) (lf 109962437656616) (lf 99517413531813) (lf 99517413531813)) (lf 9371810785588483047582) (lf 69825498701903) (lf 3162371))) (node (node (node (lf 918828892453732484) (lf 3195205) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 3288719403) (lf 17047519358) (lf 3288719403) (lf 3288719403)) (lf 119311039013063) (lf 130857454854342)) (node (node (lf 7895918115861830975622) (lf 57349) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 104465954168998) (lf 16040845519) (lf 69826438291503)) (node (node (lf 6375596059) (lf 10200743953) (lf 6375596059) (lf 6375596059)) (lf 103916399665325) (lf 123709622509721) (lf 6980042808)) (node (node (lf 127005338443943) (lf 15302295604) (lf 127005338443943) (lf 127005338443943)) (lf 106115691323553) (lf 140202833862815) (lf 3244301)))) (node (node (node (node (lf 9518817198302440767492) (lf 3277083) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 97318121824393) (lf 123157785346106) (lf 97318121824393) (lf 97318121824393)) (lf 13356277955) (lf 12986944728738332016672)) (node (node (lf 1187977) (lf 3440987) (lf 1187977) (lf 1187977)) (lf 1450033) (lf 120410282221763) (lf 132506789388489)) (node (node (lf 1269787) (lf 15033171973) (lf 1269787) (lf 1269787)) (lf 101717107974313) (lf 680003) (lf 62129856946281)) (node (node (lf 106113677910173) (lf 1867793) (lf 106113677910173) (lf 106113677910173)) (lf 69823350956087) (lf 122060489179290) (lf 1720444884832075870))) (node (node (node (lf 1351813) (lf 3309867) (lf 1351813) (lf 1351813)) (node (lf 11745468587) (lf 119860189937736) (lf 11745468587) (lf 11745468587)) (lf 1630279) (lf 9445746397716005126304)) (node (node (lf 3556941843) (lf 3285391) (lf 3556941843) (lf 3556941843)) (lf 3691421747) (lf 14027432139) (lf 15839346858)) (node (node (lf 981886983952629915) (lf 11274616839) (lf 981886983952629915) (lf 981886983952629915)) (lf 94905178124558541550665754) (lf 12617996333166656897094) (lf 132507057856721)) (node (node (lf 3422871587) (lf 117657945423896) (lf 3422871587) (lf 3422871587)) (lf 140200686117023) (lf 123709890977949) (lf 141304359002305))) (node (node (node (lf 630801) (lf 3522875) (lf 630801) (lf 630801)) (node (lf 7315365933) (lf 126458467762266) (lf 7315365933) (lf 7315365933)) (lf 8486430125394151096454) (lf 57731273482311)) (node (node (lf 84023517438318590189256710) (lf 3416479) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12148056213) (lf 7449731147) (lf 132507057823949)) (node (node (lf 14832378013) (lf 15033171975) (lf 14832378013) (lf 14832378013)) (lf 68723570860085) (lf 5973401625) (lf 811091)) (node (node (lf 8412490009117514285188) (lf 15302197288) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 35738356228129) (lf 69825364451359) (lf 3227907))) (node (node (node (lf 253959) (lf 3342663) (lf 253959) (lf 253959)) (node (lf 4228243499) (lf 138554572243056) (lf 4228243499) (lf 4228243499)) (lf 128106595147913) (lf 1071984270166769830)) (node (node (lf 31337759301653) (lf 10200743941) (lf 31337759301653) (lf 31337759301653)) (lf 104465886920854) (lf 101553310987325458780586000) (lf 16175194319)) (node (node (lf 10805829787) (lf 12080021521) (lf 10805829787) (lf 10805829787)) (lf 139100906021021) (lf 123159866687640) (lf 8523833435)) (node (node (lf 127005875298467) (lf 139650057355316) (lf 127005875298467) (lf 127005875298467)) (lf 106115557105825) (lf 140202699612367) (lf 3162383)))) (node (node (node (node (lf 1204359) (lf 3326241) (lf 1204359) (lf 1204359)) (node (lf 101716168319113) (lf 138550948364346) (lf 101716168319113) (lf 101716168319113)) (lf 1613893) (lf 141302345490641)) (node (node (lf 1543675923) (lf 3375457) (lf 1543675923) (lf 1543675923)) (lf 91882494649641645356941328) (lf 13893198019) (lf 1080992019110461640)) (node (node (lf 87421711769747) (lf 15435874309) (lf 87421711769747) (lf 87421711769747)) (lf 101717107875993) (lf 6107586627) (lf 13577312605488510992464)) (node (node (lf 123708011454623) (lf 16107044881) (lf 123708011454623) (lf 123708011454623)) (lf 69823216705567) (lf 8389369947) (lf 141304358887647))) (node (node (node (lf 319495) (lf 3424565) (lf 319495) (lf 319495)) (node (lf 102816082649251) (lf 131954818023496) (lf 102816082649251) (lf 102816082649251)) (lf 98531217785703672605851654) (lf 6913024035)) (node (node (lf 86321931657363) (lf 3457393) (lf 86321931657363) (lf 86321931657363)) (lf 3959840803) (lf 14027432133) (lf 68727060930605)) (node (node (lf 6241361947) (lf 12214255623) (lf 6241361947) (lf 6241361947)) (lf 103916399583387) (lf 12617996332616565440534) (lf 141303419314385)) (node (node (lf 11476967587) (lf 126454038577176) (lf 11476967587) (lf 11476967587)) (lf 140200551866543) (lf 139103322218653) (lf 141304224686305))) (node (node (node (lf 9887797121271134814212) (lf 3309887) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 15906218155) (lf 15302656096) (lf 15906218155) (lf 15906218155)) (lf 44535120453701) (lf 61029808365607)) (node (node (lf 100615985504407) (lf 3539325) (lf 100615985504407) (lf 100615985504407)) (lf 30239992635415) (lf 14027448519) (lf 139104127590605)) (node (node (lf 8117414157133615939732) (lf 15435874311) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 68723839311925) (lf 794713) (lf 2072805)) (node (node (lf 56628540137507) (lf 139649252048936) (lf 56628540137507) (lf 56628540137507)) (lf 11806208975238779568160) (lf 123710025195735) (lf 3350935))) (node (node (node (lf 1433745) (lf 3211601) (lf 1433745) (lf 1433745)) (lf 7449600047) (lf 128107668971721) (lf 7047274569)) (node (node (lf 88520954929301) (lf 12080021509) (lf 88520954929301) (lf 88520954929301)) (lf 4362543159) (lf 123709085573321) (lf 132507192058031)) (node (node (lf 10671579287) (lf 12482723857) (lf 10671579287) (lf 10671579287)) (lf 139101174472877) (lf 52233044189211) (lf 1711436586065690716)) (node (node (lf 8486322024707362447494) (lf 117659958689846) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 7121298999747529801888) (lf 9371954918371161194702) (lf 3293455)))) (node (node (node (node (lf 1597587) (lf 3309861) (lf 1597587) (lf 1597587)) (node (lf 8560118009301034123428) (lf 119859653066816) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 125907571876035) (lf 141302345474257)) (node (node (lf 5570256915) (lf 3514795) (lf 5570256915) (lf 5570256915)) (lf 132504104607919) (lf 5167996997) (lf 1080992018976014504)) (node (node (lf 120407060603027) (lf 16912449541) (lf 120407060603027) (lf 120407060603027)) (lf 106115288604825) (lf 6241853461) (lf 141303419363565)) (node (node (lf 123708011454617) (lf 17046683665) (lf 123708011454617) (lf 123708011454617)) (lf 106115691405495) (lf 8389402717) (lf 140754603065566))) (node (node (node (lf 1368199) (lf 3408183) (lf 1368199) (lf 1368199)) (node (lf 837765199746654370) (lf 123159664394326) (lf 837765199746654370) (lf 837765199746654370)) (lf 118211393167559) (lf 15638241445)) (node (node (lf 702645114753925252) (lf 3424627) (lf 702645114753925252) (lf 702645114753925252)) (lf 31339638579221) (lf 15906480325) (lf 16175177933)) (node (node (lf 4093878293) (lf 12885426183) (lf 4093878293) (lf 4093878293)) (lf 855787295844155546) (lf 122060287959190) (lf 9445818464107210014896)) (node (node (lf 29140078370853) (lf 98967321215016) (lf 29140078370853) (lf 29140078370853)) (lf 7084410014100092207262) (lf 1826911) (lf 1157564759124345056))) (node (node (node (lf 1417349) (lf 3440961) (lf 1417349) (lf 1417349)) (node (lf 12684992677) (lf 139653010145376) (lf 12684992677) (lf 12684992677)) (lf 99135754527527676485877768) (lf 13208337187768711561254)) (node (node (lf 118208171532435) (lf 3441023) (lf 118208171532435) (lf 118208171532435)) (lf 11437260579666835849238) (lf 14966972619) (lf 69826572574823)) (node (node (lf 4228128799) (lf 16912449543) (lf 4228128799) (lf 4228128799)) (lf 106115557187765) (lf 6510288969) (lf 852056)) (node (node (lf 96218610196643) (lf 109963242962996) (lf 96218610196643) (lf 96218610196643)) (lf 106115691421873) (lf 123710025162959) (lf 3547567))) (node (node (node (lf 1695879) (lf 3424597) (lf 1695879) (lf 1695879)) (lf 16040468655) (lf 8560262138234951729288) (lf 7047028777)) (node (node (lf 119307817394325) (lf 12483338298) (lf 119307817394325) (lf 119307817394325)) (lf 4362543157) (lf 132505178579145) (lf 16040911055)) (node (node (lf 14966579351) (lf 13422362641) (lf 14966579351) (lf 14966579351)) (lf 9298023808194401632412) (lf 122610379350219) (lf 17249050861)) (node (node (lf 57727649128487) (lf 126456051843126) (lf 57727649128487) (lf 57727649128487)) (lf 9445602264933327044768) (lf 9371950412022486253726) (lf 3162391))))) (node (node (node (node (node (lf 286727) (lf 3162395) (lf 286727) (lf 286727)) (node (lf 92919941079177) (lf 109963645616186) (lf 92919941079177) (lf 92919941079177)) (lf 6644342851) (lf 12986944728738600517712)) (node (node (lf 270353) (lf 3473751) (lf 270353) (lf 270353)) (lf 16040452263) (lf 113813212455107) (lf 132506789404873)) (node (node (lf 7969822186296669536392) (lf 14362386518) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 3825541145) (lf 8855446076609906966672) (lf 140203773452463)) (node (node (lf 53330676293657) (lf 14630920282) (lf 53330676293657) (lf 53330676293657)) (lf 35738356244511) (lf 122060556427418) (lf 1153060608667254972))) (node (node (node (lf 565253) (lf 3195179) (lf 565253) (lf 565253)) (node (lf 1400875) (lf 138551351017536) (lf 1400875) (lf 1400875)) (lf 1026930679425286276) (lf 9445746397716005191888)) (node (node (lf 84672462880915) (lf 3178857) (lf 84672462880915) (lf 84672462880915)) (lf 7084346957107568115856) (lf 6241755205) (lf 15973843146)) (node (node (lf 120409073868947) (lf 1187975) (lf 120409073868947) (lf 120409073868947)) (lf 1531963) (lf 1761367) (lf 141303419363537)) (node (node (lf 2617548835) (lf 102264782405656) (lf 2617548835) (lf 2617548835)) (lf 106115691372703) (lf 8389369885) (lf 140203706269886))) (node (node (node (lf 7379454313395251101828) (lf 3359035) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 3288703013) (lf 139652339056726) (lf 3288703013) (lf 3288703013)) (lf 127008023044291) (lf 1062977070777794724)) (node (node (lf 47832446984211) (lf 3219847) (lf 47832446984211) (lf 47832446984211)) (lf 11363446580124630417428) (lf 5436465223) (lf 16980484301)) (node (node (lf 14832345243) (lf 14362402902) (lf 14832345243) (lf 14832345243)) (lf 68723839311931) (lf 6510288983) (lf 1007715)) (node (node (lf 125905692598437) (lf 117659019165736) (lf 125905692598437) (lf 125905692598437)) (lf 9371806279240076607646) (lf 69825498701855) (lf 3187075))) (node (node (node (lf 253969) (lf 3227973) (lf 253969) (lf 253969)) (node (lf 3288719399) (lf 131956831289446) (lf 3288719399) (lf 3288719399)) (lf 128107132035271) (lf 130857454854310)) (node (node (lf 7896026205551489900678) (lf 139269) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 104465954168982) (lf 8781650092566125297862) (lf 13503521126143398363182)) (node (node (lf 4228112407) (lf 10201735192) (lf 4228112407) (lf 4228112407)) (lf 103916399665309) (lf 119311441666201) (lf 8523849851)) (node (node (lf 127005875314855) (lf 126455917625396) (lf 127005875314855) (lf 127005875314855)) (lf 141300197744817) (lf 122610245099727) (lf 3260685)))) (node (node (node (node (lf 1204357) (lf 3178785) (lf 1204357) (lf 1204357)) (node (lf 128104984289447) (lf 15302344762) (lf 128104984289447) (lf 128104984289447)) (lf 13624713411) (lf 12986944727638820388896)) (node (node (lf 1319057) (lf 3490139) (lf 1319057) (lf 1319057)) (lf 62126769446953) (lf 13758980291) (lf 132506789388457)) (node (node (lf 50031738724379) (lf 15033475168) (lf 50031738724379) (lf 50031738724379)) (lf 101717107974297) (lf 679955) (lf 62129856913489)) (node (node (lf 123705863954589) (lf 1867921) (lf 123705863954589) (lf 123705863954589)) (lf 69823350956063) (lf 1810525) (lf 1720444884832075838))) (node (node (node (lf 1613957) (lf 3178801) (lf 1613957) (lf 1613957)) (node (lf 102815948431523) (lf 123158724870216) (lf 102815948431523) (lf 102815948431523)) (lf 56630687899719) (lf 9445746397715736690848)) (node (node (lf 3556974613) (lf 3309935) (lf 3556974613) (lf 3556974613)) (lf 3959857203) (lf 13758980293) (lf 15973564586)) (node (node (lf 1286173) (lf 11275395112) (lf 1286173) (lf 1286173)) (lf 94905178124558541550600218) (lf 12617996333166656897046) (lf 141303419347153)) (node (node (lf 6644097059) (lf 119856968712216) (lf 6644097059) (lf 6644097059)) (lf 105015911309487) (lf 139103053766861) (lf 141304358904033))) (node (node (node (lf 368669) (lf 3277117) (lf 368669) (lf 368669)) (node (lf 11879686315) (lf 131956025983066) (lf 11879686315) (lf 11879686315)) (lf 8486466157489772093574) (lf 57731273482279)) (node (node (lf 87421443301523) (lf 3441021) (lf 87421443301523) (lf 87421443301523)) (lf 846777897163456660) (lf 7449731143) (lf 132507057823917)) (node (node (lf 12684861589) (lf 15033491552) (lf 12684861589) (lf 12684861589)) (lf 68723570860077) (lf 6510288983) (lf 811059)) (node (node (lf 8412526040113556504708) (lf 126455112319016) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 35738222010401) (lf 69825364418639) (lf 3260675))) (node (node (node (lf 385055) (lf 3457353) (lf 385055) (lf 385055)) (node (lf 7449468971) (lf 139654083887216) (lf 7449468971) (lf 7449468971)) (lf 128107132035269) (lf 130857387475110)) (node (node (lf 48930482233367) (lf 10201636888) (lf 48930482233367) (lf 48930482233367)) (lf 1515577) (lf 101553901283135817486237712) (lf 16175194287)) (node (node (lf 10805829783) (lf 12080783412) (lf 10805829783) (lf 10805829783)) (lf 106115557138605) (lf 119311374549144) (lf 8523833403)) (node (node (lf 127005875364007) (lf 102266795671606) (lf 127005875364007) (lf 127005875364007)) (lf 141300197728433) (lf 140202699612319) (lf 3211535)))) (node (node (node (node (lf 1335431) (lf 3178789) (lf 1335431) (lf 1335431)) (node (lf 128105521160357) (lf 139650460008506) (lf 128105521160357) (lf 128105521160357)) (lf 5167980613) (lf 123710025113761)) (node (node (lf 1812111379) (lf 3408225) (lf 1812111379) (lf 1812111379)) (lf 132503030849709) (lf 14698537163) (lf 1080992019110461608)) (node (node (lf 102815008792731) (lf 15436128358) (lf 102815008792731) (lf 102815008792731)) (lf 106115288703145) (lf 6107586579) (lf 13577312605488510992432)) (node (node (lf 106113677893785) (lf 16107315312) (lf 106113677893785) (lf 106113677893785)) (lf 69823216672815) (lf 68725718605901) (lf 141304358887615))) (node (node (node (lf 581639) (lf 3506485) (lf 581639) (lf 581639)) (node (lf 11745452195) (lf 138551887888456) (lf 11745452195) (lf 11745452195)) (lf 113812943986883) (lf 15906709733)) (node (node (lf 99516071190675) (lf 3482023) (lf 99516071190675) (lf 99516071190675)) (lf 3959840787) (lf 14832771277) (lf 1639371844329504812)) (node (node (lf 2214830101) (lf 12214919222) (lf 2214830101) (lf 2214830101)) (lf 105015911211163) (lf 122610110881943) (lf 132506789224625)) (node (node (lf 11476983971) (lf 131951596797976) (lf 11476983971) (lf 11476983971)) (lf 140200551866527) (lf 1008927827197264028) (lf 141304224686273))) (node (node (node (lf 1286289) (lf 3350935) (lf 1286289) (lf 1286289)) (node (lf 11879686309) (lf 126458870415456) (lf 11879686309) (lf 11879686309)) (lf 57729259987013) (lf 61029808136231)) (node (node (lf 118208171548823) (lf 3359103) (lf 118208171548823) (lf 118208171548823)) (lf 11437260579666835947558) (lf 14966989007) (lf 139104127590573)) (node (node (lf 1302559) (lf 15436144742) (lf 1302559) (lf 1302559)) (lf 68723570810925) (lf 6510288921) (lf 2072757)) (node (node (lf 56628540203047) (lf 100067638165556) (lf 56628540203047) (lf 56628540203047)) (lf 11806208975238779502624) (lf 123710025195727) (lf 3449251))) (node (node (node (lf 1695889) (lf 3342673) (lf 1695889) (lf 1695889)) (lf 11879702699) (lf 8560262142083443769540) (lf 7047274537)) (node (node (lf 119307280507029) (lf 12080685108) (lf 119307280507029) (lf 119307280507029)) (lf 3825655849) (lf 132505178595529) (lf 140203907735759)) (node (node (lf 12819095707) (lf 12483436602) (lf 12819095707) (lf 12819095707)) (lf 139101174472861) (lf 51133398278171) (lf 1711436586065690684)) (node (node (lf 8486322024707295297670) (lf 119858981978166) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 9445602264933595545776) (lf 8265145767599913156766) (lf 3326223)))) (node (node (node (node (lf 1597603) (lf 3162407) (lf 1597603) (lf 1597603)) (node (lf 8560081976655523119240) (lf 123158187999296) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 125907840311491) (lf 123709890896033)) (node (node (lf 82814444134824463330082835) (lf 3359079) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 106114751766697) (lf 7315497035) (lf 16040960203)) (node (node (lf 120409073885339) (lf 16912523388) (lf 120409073885339) (lf 120409073885339)) (lf 864792845495992488) (lf 1531274456747098180) (lf 132507192107217)) (node (node (lf 7084274890716363292816) (lf 17046839422) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 106115691405487) (lf 6510321693) (lf 140754603065534))) (node (node (node (lf 1630343) (lf 3424567) (lf 1630343) (lf 1630343)) (node (lf 1417261) (lf 15302574166) (lf 1417261) (lf 1417261)) (lf 127007486189767) (lf 15906676933)) (node (node (lf 810733704834072708) (lf 3539315) (lf 810733704834072708) (lf 810733704834072708)) (lf 33538930286613) (lf 15906611405) (lf 16175177901)) (node (node (lf 6241361941) (lf 12886007872) (lf 6241361941) (lf 6241361941)) (lf 103366643761306) (lf 118761685827734) (lf 8892402629997261095088)) (node (node (lf 10773096719422698307588) (lf 100066832859176) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 9371810785588751548590) (lf 53332690034775) (lf 1157564759124345024))) (node (node (node (lf 1417373) (lf 3522881) (lf 1417373) (lf 1417373)) (node (lf 15906218149) (lf 15436906598) (lf 15906218149) (lf 15906218149)) (lf 114912455614661) (lf 13208364209916567142438)) (node (node (lf 118209782145171) (lf 3473791) (lf 118209782145171) (lf 118209782145171)) (lf 11437260579116744491030) (lf 16040714443) (lf 69826572574799)) (node (node (lf 6375612447) (lf 16912539772) (lf 6375612447) (lf 6375612447)) (lf 106115557187757) (lf 6510288921) (lf 852024)) (node (node (lf 100616656707747) (lf 117659824472116) (lf 100616656707747) (lf 100616656707747)) (lf 106115691421857) (lf 140202833862871) (lf 3383707))) (node (node (node (lf 1433759) (lf 3490133) (lf 1433759) (lf 1433759)) (lf 11745452199) (lf 8560262142083443769480) (lf 13282160193960348811304)) (node (node (lf 119307280490633) (lf 12885991488) (lf 119307280490633) (lf 119307280490633)) (lf 3825639465) (lf 132506252353741) (lf 16040911023)) (node (node (lf 14966841503) (lf 13422960712) (lf 14966841503) (lf 14966841503)) (lf 9298010295745849426076) (lf 122610379350171) (lf 17249050845)) (node (node (lf 57727649128485) (lf 131953610063926) (lf 57727649128485) (lf 57727649128485)) (lf 9445602263833815416992) (lf 1843297) (lf 3211543))))) (node (node (node (node (node (lf 286739) (lf 3195163) (lf 286739) (lf 286739)) (node (lf 128104447402149) (lf 117660227125306) (lf 128104447402149) (lf 128104447402149)) (lf 6644359235) (lf 12986944728738600517664)) (node (node (lf 401425) (lf 3359067) (lf 401425) (lf 401425)) (lf 16040583343) (lf 120410416455883) (lf 132506789404841)) (node (node (lf 7969822190145161576584) (lf 14630469637) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 94298575369917379513745432) (lf 712787) (lf 9372026984762097385646)) (node (node (lf 87045020344130017658339344) (lf 15033171985) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 69823350956091) (lf 999920078253801626) (lf 2089087))) (node (node (node (lf 1122437) (lf 3244331) (lf 1122437) (lf 1122437)) (node (lf 1342097980676988962) (lf 139650862661696) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 1026932878448541828) (lf 8302034753247350751392)) (node (node (lf 1220629) (lf 3309933) (lf 1220629) (lf 1220629)) (lf 8855234388183685070992) (lf 7315497029) (lf 15973843114)) (node (node (lf 837756402579759250) (lf 10200743943) (lf 837756402579759250) (lf 837756402579759250)) (lf 33539064487963) (lf 52232775721031) (lf 141303419363505)) (node (node (lf 2885984291) (lf 105563317338136) (lf 2885984291) (lf 2885984291)) (lf 140200686117047) (lf 123709890977997) (lf 141304359002353))) (node (node (node (lf 237585) (lf 3391803) (lf 237585) (lf 237585)) (node (lf 7315267629) (lf 123159932829786) (lf 7315267629) (lf 7315267629)) (lf 127008023109831) (lf 1892455)) (node (node (lf 47832447049751) (lf 3375485) (lf 47832447049751) (lf 47832447049751)) (lf 11363464594523139899412) (lf 6376005711) (lf 16980484269)) (node (node (lf 10805813397) (lf 14630469639) (lf 10805813397) (lf 10805813397)) (lf 33539064504365) (lf 5973401673) (lf 1007699)) (node (node (lf 125906229469349) (lf 119858042454056) (lf 125906229469349) (lf 125906229469349)) (lf 1581121) (lf 69825364451415) (lf 3195139))) (node (node (node (lf 385041) (lf 3342661) (lf 385041) (lf 385041)) (node (lf 4228259887) (lf 138553901154406) (lf 4228259887) (lf 4228259887)) (lf 114912455614601) (lf 1071984270166769830)) (node (node (lf 7896026205551422750854) (lf 1187845) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 101167352037526) (lf 1712209) (lf 16175194343)) (node (node (lf 6375596055) (lf 11274616849) (lf 6375596055) (lf 6375596055)) (lf 139100906021045) (lf 123709622395033) (lf 8389615707)) (node (node (lf 100617059360931) (lf 131953475846196) (lf 100617059360931) (lf 100617059360931)) (lf 141300197744801) (lf 140202699612375) (lf 3293453)))) (node (node (node (node (lf 1335429) (lf 3277089) (lf 1335429) (lf 1335429)) (node (lf 101716168335497) (lf 126456320278586) (lf 101716168335497) (lf 101716168335497)) (lf 13624729795) (lf 123710025212121)) (node (node (lf 1450129) (lf 3318163) (lf 1450129) (lf 1450129)) (lf 91880723694654925561987088) (lf 14698520779) (lf 128108474212521)) (node (node (lf 50031738707987) (lf 1867781) (lf 50031738707987) (lf 50031738707987)) (lf 106115288719529) (lf 6107619411) (lf 62129856913457)) (node (node (lf 106113677910169) (lf 15435874321) (lf 106113677910169) (lf 106113677910169)) (lf 69823216705591) (lf 6510321755) (lf 1720444884831944766))) (node (node (node (lf 73735) (lf 3375413) (lf 73735) (lf 73735)) (node (lf 11611234467) (lf 15302459464) (lf 11611234467) (lf 11611234467)) (lf 56630687883331) (lf 9445746396616225063072)) (node (node (lf 3557007381) (lf 3375473) (lf 3557007381) (lf 3557007381)) (lf 3557187619) (lf 14832738507) (lf 1941613)) (node (node (lf 2214830107) (lf 12080021511) (lf 2214830107) (lf 2214830107)) (lf 94905178115550791936065562) (lf 12617969311018801217558) (lf 141303419347121)) (node (node (lf 6644129827) (lf 123155503644696) (lf 6644129827) (lf 6644129827)) (lf 105015911309471) (lf 139103053766813) (lf 141304358904001))) (node (node (node (lf 630813) (lf 3162431) (lf 630813) (lf 630813)) (node (lf 11611234469) (lf 138553095848026) (lf 11611234469) (lf 11611234469)) (lf 8486466157489704943750) (lf 61029942616135)) (node (node (lf 100615582834835) (lf 3473789) (lf 100615582834835) (lf 100615582834835)) (lf 1499191) (lf 7449862223) (lf 139104396091597)) (node (node (lf 14832345237) (lf 1867783) (lf 14832345237) (lf 14832345237)) (lf 68723570860061) (lf 5973401673) (lf 679987)) (node (node (lf 1368103) (lf 131952670539816) (lf 1368103) (lf 1368103)) (lf 35738221944865) (lf 69825364418591) (lf 3293443))) (node (node (node (lf 9961593105864873607174) (lf 3162443) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 4228243495) (lf 139654889193596) (lf 4228243495) (lf 4228243495)) (lf 128107668906181) (lf 1908841)) (node (node (lf 31338296188949) (lf 11274616837) (lf 31338296188949) (lf 31338296188949)) (lf 35737953558581) (lf 114912858317001) (lf 140203907735783)) (node (node (lf 12819112095) (lf 12214255633) (lf 12819112095) (lf 12819112095)) (lf 106115557138589) (lf 123159866572952) (lf 8255135803)) (node (node (lf 6715398561535624495238) (lf 105565330604086) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 141300197728417) (lf 140202699579599) (lf 3244303)))) (node (node (node (node (lf 1597575) (lf 3195173) (lf 1597575) (lf 1597575)) (node (lf 128105521225897) (lf 109964048269376) (lf 128105521225897) (lf 128105521225897)) (lf 11953832472922519257092) (lf 141302345490593)) (node (node (lf 1812127763) (lf 3440993) (lf 1812127763) (lf 1812127763)) (lf 106114751783081) (lf 14698504387) (lf 1049465172316979368)) (node (node (lf 120407194837147) (lf 16107044869) (lf 120407194837147) (lf 120407194837147)) (lf 106115288703129) (lf 5973368853) (lf 13577312605488510795824)) (node (node (lf 123705863938201) (lf 16912449553) (lf 123705863938201) (lf 123705863938201)) (lf 69823216672799) (lf 68725718605853) (lf 141304358756543))) (node (node (node (lf 1122439) (lf 3522869) (lf 1122439) (lf 1122439)) (node (lf 12550791339) (lf 139651399532616) (lf 12550791339) (lf 12550791339)) (lf 118210990497987) (lf 130307766132933)) (node (node (lf 99516339626131) (lf 3359091) (lf 99516339626131) (lf 99516339626131)) (lf 1482805) (lf 15906513101) (lf 16175177957)) (node (node (lf 4093911069) (lf 12482723847) (lf 4093911069) (lf 4093911069)) (lf 104466222637226) (lf 122609976533143) (lf 141303419117745)) (node (node (lf 93469629776035) (lf 138548666662936) (lf 93469629776035) (lf 93469629776035)) (lf 140200551833775) (lf 1135028616763637916) (lf 141304224555201))) (node (node (node (lf 1417361) (lf 3375425) (lf 1417361) (lf 1417361)) (node (lf 12685025453) (lf 131956428636256) (lf 12685025453) (lf 12685025453)) (lf 48933703852103) (lf 13208364209916567371846)) (node (node (lf 118209782161559) (lf 3383707) (lf 118209782161559) (lf 118209782161559)) (lf 11437260579666835947542) (lf 16040730831) (lf 9298240007367613317292)) (node (node (lf 2214846491) (lf 16107044871) (lf 2214846491) (lf 2214846491)) (lf 68723570810909) (lf 729161) (lf 1876149)) (node (node (lf 88858040197222780681601030) (lf 102266661453876) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 11806208975238511067168) (lf 140202833862875) (lf 3482023))) (node (node (node (lf 1302663) (lf 3375445) (lf 1302663) (lf 1302663)) (lf 11879702695) (lf 7969930299079227113608) (lf 7584161865)) (node (node (lf 119307817394327) (lf 12214902838) (lf 119307817394327) (lf 119307817394327)) (lf 3825655833) (lf 132506252353743) (lf 140203907735727)) (node (node (lf 14966579355) (lf 12885426193) (lf 14966579355) (lf 14966579355)) (lf 9298023808194401697964) (lf 104576584825608357357961290) (lf 1711436586065559612)) (node (node (lf 1384489) (lf 123157516910646) (lf 1384489) (lf 1384489)) (lf 9445602264933595545760) (lf 9371954918371161194654) (lf 3490067)))) (node (node (node (node (lf 873787397950718084) (lf 3227943) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8560118005452542083208) (lf 15302393920) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 125907840344261) (lf 141302345474209)) (node (node (lf 10134659219) (lf 3408231) (lf 10134659219) (lf 10134659219)) (lf 132503030833321) (lf 5436448837) (lf 16040960171)) (node (node (lf 102815008776339) (lf 17046741118) (lf 102815008776339) (lf 102815008776339)) (lf 833265998702641304) (lf 1531274456747098132) (lf 132507192107185)) (node (node (lf 8264866511433774596240) (lf 92369177608216) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 106115691405471) (lf 68725987057741) (lf 140754602934462))) (node (node (node (lf 110512261243017) (lf 3473719) (lf 110512261243017) (lf 110512261243017)) (node (lf 3288703019) (lf 126458199326806) (lf 3288703019) (lf 3288703019)) (lf 127008023060679) (lf 15906676901)) (node (node (lf 810733705035423876) (lf 3252619) (lf 810733705035423876) (lf 810733705035423876)) (lf 31339638464533) (lf 8707854109071898132676) (lf 16980484325)) (node (node (lf 10805813403) (lf 13422362631) (lf 10805813403) (lf 10805813403)) (lf 104466155389082) (lf 999917878962077846) (lf 9445818464107209818288)) (node (node (lf 99517145063587) (lf 102265856147496) (lf 99517145063587) (lf 99517145063587)) (lf 9371810785588751548574) (lf 69825498701915) (lf 1157564759124213952))) (node (node (node (lf 1679517) (lf 3547567) (lf 1679517) (lf 1679517)) (node (lf 15906349229) (lf 16107995248) (lf 15906349229) (lf 15906349229)) (lf 119310502125765) (lf 13208364209366475784230)) (node (node (lf 118209782210711) (lf 3506559) (lf 118209782210711) (lf 118209782210711)) (lf 105015777091751) (lf 14966972615) (lf 69826572574767)) (node (node (lf 2080595991) (lf 17046683655) (lf 2080595991) (lf 2080595991)) (lf 106115557187741) (lf 5973286937) (lf 720952)) (node (node (lf 127004935774371) (lf 119858847760436) (lf 127004935774371) (lf 127004935774371)) (lf 141300197744829) (lf 123710025162911) (lf 3178765))) (node (node (node (lf 1695903) (lf 3359063) (lf 1695903) (lf 1695903)) (lf 12819226795) (lf 8560262142083443753096) (lf 132506789404901)) (node (node (lf 6789122479188201341064) (lf 13422362629) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3825639449) (lf 132506252353737) (lf 17114718415)) (node (node (lf 8191210140627843104918) (lf 14362001425) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 9298023808193998979228) (lf 121510733373595) (lf 141304224653533)) (node (node (lf 89464347826477860678582280) (lf 138550679928886) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 1597507) (lf 53332690051161) (lf 3227927))))) (node (node (node (node (node (lf 548883) (lf 3244315) (lf 548883) (lf 548883)) (node (lf 101716705222823) (lf 119859250413626) (lf 101716705222823) (lf 101716705222823)) (lf 6644392003) (lf 12986944728738600452128)) (node (node (lf 663569) (lf 3391835) (lf 663569) (lf 663569)) (lf 8781505959783715651750) (lf 13893214411) (lf 128108608430249)) (node (node (lf 7969822190145161560200) (lf 14630821978) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 106115288719541) (lf 745555) (lf 1974385)) (node (node (lf 88521357631641) (lf 15033573472) (lf 88521357631641) (lf 88521357631641)) (lf 35738356211743) (lf 120960977551514) (lf 69826438225983))) (node (node (node (lf 1220741) (lf 3260715) (lf 1220741) (lf 1220741)) (node (lf 102816082665643) (lf 117661166649416) (lf 102816082665643) (lf 102816082665643)) (lf 1026932878649892996) (lf 9445746397716005191840)) (node (node (lf 1677893651) (lf 3162479) (lf 1677893651) (lf 1677893651)) (lf 8855301943827497320592) (lf 7315628109) (lf 130857723052202)) (node (node (lf 981871590655615122) (lf 10201653272) (lf 981871590655615122) (lf 981871590655615122)) (lf 94905178124558541550665770) (lf 52232775720983) (lf 141303419347177)) (node (node (lf 6644080675) (lf 109961363914776) (lf 6644080675) (lf 6644080675)) (lf 140200686117039) (lf 139103322218715) (lf 141304359002337))) (node (node (node (lf 368657) (lf 3440955) (lf 368657) (lf 368657)) (node (lf 7315234853) (lf 15302606938) (lf 7315234853) (lf 7315234853)) (lf 7896134315035445444742) (lf 61029942616163)) (node (node (lf 84022336846697872777953286) (lf 3391869) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 103915996881045) (lf 7449747535) (lf 139104396091621)) (node (node (lf 12684894365) (lf 14630838362) (lf 12684894365) (lf 12684894365)) (lf 33539064504349) (lf 729175) (lf 1007667)) (node (node (lf 6641602578041397330052) (lf 123156577386536) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 35738356260921) (lf 69825364451407) (lf 3219847))) (node (node (node (lf 647185) (lf 3162439) (lf 647185) (lf 647185)) (node (lf 7449485359) (lf 139653412798566) (lf 7449485359) (lf 7449485359)) (lf 128107668906183) (lf 127558852591782)) (node (node (lf 1253401) (lf 1187973) (lf 1253401) (lf 1253401)) (lf 855785096552431766) (lf 62128917192781) (lf 17114734831)) (node (node (lf 6375858207) (lf 11275477032) (lf 6375858207) (lf 6375858207)) (lf 139100906021037) (lf 123159866687688) (lf 8389615675)) (node (node (lf 127005338427555) (lf 138550545711156) (lf 127005338427555) (lf 127005338427555)) (lf 141300197728441) (lf 122610245099679) (lf 3326221)))) (node (node (node (node (lf 1597573) (lf 3293473) (lf 1597573) (lf 1597573)) (node (lf 128105521160359) (lf 131953878499386) (lf 128105521160359) (lf 128105521160359)) (lf 111063963566275) (lf 141302345490649)) (node (node (lf 1712273) (lf 3342687) (lf 1712273) (lf 1712273)) (lf 91882494582086001678942224) (lf 120410416439491) (lf 132506789159081)) (node (node (lf 10404368998033204142098) (lf 1867909) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 106115288719513) (lf 5839151171) (lf 62129722695761)) (node (node (lf 123705863954585) (lf 15436226662) (lf 123705863954585) (lf 123705863954585)) (lf 69823216705583) (lf 68725987057755) (lf 1720444884026638398))) (node (node (node (lf 188423) (lf 3391797) (lf 188423) (lf 188423)) (node (lf 12550774955) (lf 126457259802696) (lf 12550774955) (lf 12550774955)) (lf 56630687948871) (lf 6913024067)) (node (node (lf 83417800140907063963435012) (lf 3408241) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 3959873587) (lf 15906480331) (lf 68727060930637)) (node (node (lf 1946378261) (lf 12080701492) (lf 1946378261) (lf 1946378261)) (lf 105016045559979) (lf 12617996333166656798742) (lf 132507057660081)) (node (node (lf 11208532131) (lf 15302066200) (lf 11208532131) (lf 11208532131)) (lf 140200551866551) (lf 139103322218701) (lf 141304358772929))) (node (node (node (lf 630829) (lf 3277119) (lf 630829) (lf 630829)) (node (lf 12684992683) (lf 139652607492186) (lf 12684992683) (lf 12684992683)) (lf 1646665) (lf 61029942616103)) (node (node (lf 118207768879251) (lf 3506557) (lf 118207768879251) (lf 118207768879251)) (lf 34638441930775) (lf 14027448523) (lf 139104396091565)) (node (node (lf 14832607389) (lf 1867911) (lf 14832607389) (lf 14832607389)) (lf 35738221977645) (lf 5973401625) (lf 1666398938913718322)) (node (node (lf 56628540153895) (lf 138549740404776) (lf 56628540153895) (lf 56628540153895)) (lf 11806208975238779568176) (lf 105784551419033653416149022) (lf 3326211))) (node (node (node (lf 1302673) (lf 3178833) (lf 1302673) (lf 1302673)) (lf 7449468967) (lf 128106595131529) (lf 7584161895)) (node (node (lf 48930482233365) (lf 11275378728) (lf 48930482233365) (lf 48930482233365)) (lf 3825655861) (lf 123709085573325) (lf 132507192058063)) (node (node (lf 14966595743) (lf 12215001142) (lf 14966595743) (lf 14966595743)) (lf 139101174472885) (lf 1794139) (lf 2072701)) (node (node (lf 8486285992611741450374) (lf 109963377180726) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 141300197695649) (lf 140202699579551) (lf 3260687)))) (node (node (node (node (lf 1335443) (lf 3227941) (lf 1335443) (lf 1335443)) (node (lf 6789194545579406164104) (lf 117660629778496) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 112713432342723) (lf 141302345474265)) (node (node (lf 5570224147) (lf 3490145) (lf 5570224147) (lf 5570224147)) (lf 132503030849705) (lf 981897982156300482) (lf 1080992019110232232)) (node (node (lf 102814874558611) (lf 16107217008) (lf 102814874558611) (lf 102814874558611)) (lf 101716973658265) (lf 6241804309) (lf 13577312605488242360368)) (node (node (lf 123708011454621) (lf 16912621692) (lf 123708011454621) (lf 123708011454621)) (lf 96111964126363120197550110) (lf 6510321741) (lf 140203773386943))) (node (node (node (lf 1237127) (lf 3359031) (lf 1237127) (lf 1237127)) (node (lf 12550758563) (lf 119861129461846) (lf 12550758563) (lf 12550758563)) (lf 127007083520195) (lf 15638241477)) (node (node (lf 99516339658901) (lf 3391859) (lf 99516339658901) (lf 99516339658901)) (lf 33538930286643) (lf 14832738501) (lf 16980517101)) (node (node (lf 6241394717) (lf 12483354682) (lf 6241394717) (lf 6241394717)) (lf 104466222637210) (lf 122060287959238) (lf 9445818464107210014928)) (node (node (lf 1351717) (lf 139648178307096) (lf 1351717) (lf 1351717)) (lf 140200551833759) (lf 1135030266232406172) (lf 141303419248833))) (node (node (node (lf 1679505) (lf 3408193) (lf 1679505) (lf 1679505)) (node (lf 15906250925) (lf 138553498501216) (lf 15906250925) (lf 15906250925)) (lf 57729796874311) (lf 13208364209916567371814)) (node (node (lf 100615985488019) (lf 3408255) (lf 100615985488019) (lf 100615985488019)) (lf 11437233557518980268054) (lf 13893198023) (lf 1957999)) (node (node (lf 2214846487) (lf 16107233392) (lf 2214846487) (lf 2214846487)) (lf 95507501207548606221221916) (lf 729113) (lf 16913301684)) (node (node (lf 88859811084653856798556166) (lf 105565196386356) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 11806208974138999439392) (lf 123710025195679) (lf 3514795))) (node (node (node (lf 1433735) (lf 3391829) (lf 1433735) (lf 1433735)) (lf 12819243183) (lf 8560226109437932765320) (lf 7584161833)) (node (node (lf 101715094462601) (lf 12482723845) (lf 101715094462601) (lf 101715094462601)) (lf 35737953542185) (lf 123709085556937) (lf 17114718439)) (node (node (lf 12819095703) (lf 12886089792) (lf 12819095703) (lf 12819095703)) (lf 9298023808194401697948) (lf 104576584825608357357961242) (lf 1711436585126035516)) (node (node (lf 26940786663461) (lf 15302311990) (lf 26940786663461) (lf 26940786663461)) (lf 9445602264933595480224) (lf 9371954918370892693662) (lf 3178773)))) (node (node (node (node (lf 172037) (lf 3457321) (lf 172037) (lf 172037)) (node (lf 8560118009301034123400) (lf 126456722931776) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 918844288368394372) (lf 141302345441441)) (node (node (lf 10403094675) (lf 3457383) (lf 10403094675) (lf 10403094675)) (lf 132504104607917) (lf 6241787981) (lf 15906463915)) (node (node (lf 120407194820755) (lf 139271) (lf 120407194820755) (lf 120407194820755)) (lf 864792845495894168) (lf 1531272257321074708) (lf 141303419363561)) (node (node (lf 8265006124671624773776) (lf 98966247473176) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 140200686117051) (lf 68725987057693) (lf 1153061708313116862))) (node (node (node (lf 6198790635083801870468) (lf 3522871) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3020251173) (lf 131955757547606) (lf 3020251173) (lf 3020251173)) (lf 118211393151171) (lf 130307497435301)) (node (node (lf 1237015) (lf 3449251) (lf 1237015) (lf 1237015)) (lf 11363464596172608782372) (lf 1695823) (lf 15906676941)) (node (node (lf 10537361557) (lf 13422878792) (lf 10537361557) (lf 10537361557)) (lf 1548349) (lf 122060220711062) (lf 9445818464106941382832)) (node (node (lf 125905424130211) (lf 105564391079976) (lf 125905424130211) (lf 125905424130211)) (lf 9371810785588751483038) (lf 69825498701911) (lf 1157563658807279808))) (node (node (node (lf 1679533) (lf 3178821) (lf 1679533) (lf 1679533)) (node (lf 8707709976289488486564) (lf 16913301628) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 128106595147973) (lf 131407143297191)) (node (node (lf 6715326495144419672198) (lf 3539327) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 105015642742935) (lf 16040714439) (lf 69826438291535)) (node (node (lf 4228112411) (lf 17046757502) (lf 4228112411) (lf 4228112411)) (lf 139101174472891) (lf 123709622509769) (lf 6980042808)) (node (node (lf 100617059377319) (lf 123157382692916) (lf 100617059377319) (lf 100617059377319)) (lf 141300197744825) (lf 140202833862863) (lf 3195149))) (node (node (node (lf 1695919) (lf 3408215) (lf 1695919) (lf 1695919)) (lf 16040452267) (lf 1663051) (lf 128108608659657)) (node (node (lf 7969714099905612644488) (lf 13422862408) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 4362543145) (lf 8265082710607389065360) (lf 17114718383)) (node (node (lf 1318945) (lf 14362484822) (lf 1318945) (lf 1318945)) (lf 1564735) (lf 122610245001371) (lf 16980484317)) (node (node (lf 97318121824421) (lf 139650191573046) (lf 97318121824421) (lf 97318121824421)) (lf 4765294659) (lf 53332690018385) (lf 3277079))))))
set_option maxRecDepth 524288 in
private def p2437602 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d7e1c4878c96bb2b642944881917e22022d5c5ab0a512d6e46a887c909f01b41cb87ef1152213a5acc6ad04461a92595c2fd0eb91fe63fc88c1101513162628b2a96af0c4c5874b55887a11ea447c31315e91fce44787d180da1f443f94b5386920ca243bc8771192224a364c6c900c12d46339875a969f1ad439d46df8dbe1e225a6c7d30ee92d2e21e853a96931b343a04b478d921d02367c6cd0d9d2d161d28afa96870c043ae47d38fa620c25a0c7d310f12cfe1cc82e2967b078c3314b3b875e0cda59cc5bf0f192cde2f687010f312cd621e86609667078c5754b318f1213065728890890313042404b2f850202023ebc87b0eea1f5c4674b2d8aae1d72595c4c70f1120be464882e9653157c29c4b278ce21d7a592c5d10a711b3e367806096470bd43ae4b218bb61e7258fc43d0a792c7619f833696371e2c327875a963320ac401c8c110052c5e0bd83c0962b1e34266878a900b230c40243e785c60f9c19b4b138a52132c3c44b118db61e22587c2a107f12c2e011801f16152c3637e87989617141428f481f86861dd23eac7d5103d2c262f184930b112c1e1af83368da71b4c0304b05888614fa463c8c9118d2c0e0f182e496030e7c5514aff8b7a1e3257ec5b90a712bee18382e295f319cc3af4af78bce14fa57ac2a107f52bce373879895e312542c448358fb220d2577c2a1043d2bb61b8806095d70c241724833913220ca574c8c910ed2b9e18981c504312b9646a88d295c7179429f4ae18b1e1dd240ec8bd10392b7e372866290871f6c4214add874a0ba256dc021003e0b0a56cc881117e236256bc43d0ccd2b56183836f07f5209e454882695a70aac1a482be9137235444d4a8989be2a22568c70309be0202567c2370d552afe37286aa95130a14040489f895e161a0e8c6f3018b1e943cc40c3818a030c0e847919166227a1b4c113066d0d9655f8a57151229641b28369159e1e4451c4acf8d4208d411b822f130e252c4858ab10102135c24884d90a7e00743d18799019e0e7c243809d01420cbc0d0877b02a20182558c3b30bde1e8a544cabf14ae0da41b28235046e08bc4c3894b12161da45588a45092a124c246801d0102018409185ad15951e4655f8a570f220d7c5444791957e295c1b283690d3e1e4455f8a57159e0e7c544ca8914352b3e1b28369045e261c48584ad00c2050c19b4abf86d20d9411a8237045e261c4a5890b0ec61d9452c8a45092a124c246801d0102018455f81230766053c19b4acb866e05ec2c14abf86d20d9411a8237130e252c48587630eca296452284951596007455ec1230b052ade1ce83368fd714ac28e85ab957e21f21b4c365046a08bc4c3894b12162adc1b48a590ec61da452b8a450242046c0408aa900c21a8c2d584e10b010da655b8365046a08bc4c3894b12160da452b8765148a048408d8acb0fd601842c0869d89761a8a1b4c365156e0ccc1b48abd0f350da6567836506d21a743c8c7910f052b3e1b28ab70666261c4a58acf0fd605d40e94acf930e242c0a18aa90d452ade4a5898706d22adc2c48a450ed229643b28a57066e0ecc3f58799157b1de43514ab786d20d9411a822f156e29143b4876514b2295c5668abd0d452b363cb8336956f261c4a5890b0b0e2b2c52c876314ae2adc2d6806086d30d9411a898712960cc41b48a591592295c3b28a450b122b2e2f585e901012b263a88a50958f0be43ad4ac58f4a2b0e373879a957f1f6c43a436986ca0cc4117898712161d8c3b48a57148a0da40308ab78b56161a55ac5ab00c10d961b2833b1296261c55a8a59157e1fac35586a506ca242c55b8a570eca2914249808115830ec419e4abf956a29641b283b306792ade1b48aa8956b0d944c3890b0ec6295c55a833b15631d8c52b836915612ad63548aa906d20cea1b2c9871296242c55a814106ca048455787eb14b21d8c5588a5715521aa2557c6a50d560974257806086cb2ad40a08987121629141b28765155d2ad64c3894b12162afc090811b066a2ad435286ab1552124c52b80810ec62ada55fca450eca295c19a8ab50d4a2af635e8a509577158c29d4ab9850206d255bc3b114b12ad60b989871296242c14280810dfa136c52c86a90ec61da452b8a4502362aa21b2ca450eca295c3b48a5906be0d9450d89df0d4a1b9c37b8a5514a62ace17c8a8c9563261c48587630ed2295c5228367091a01823f5c6ff0dfa02023efc7eb0f8f01443e387de955f2aa452b47c18f820022556c4950d512aae00480510f8223043ee483791aa20da554c6c50d860182553c493154b17a42c04aa386b20cda550c38d0f152a7e1a88772953b10f429b47918ea6277c3d4879105f2286a54dc433091e103a0e9c77b0f3907460e881d31533002403687c511861faa54bc7eb00d91f4e3e988ca952b102c3514a938eb21d7433782f114412a4618881048f231e9c3d28a55151a294c3d48a1b15121e4451c4a8f81aa14ea546c66f0eb51e463ad875d0cda19d42a08a2b087a14dc3c886609517078c3334a8995120be43a989de9513148c543ca6f0eb92a16178875c950719bc3ac4a8193c619bc4f24a7f85f227b253ec9ed14f70bfc4dd4a7994f228e42ac8a2694f3152c2a68a2a94ef29d44f682f913a529d617782f113ad29ce52d866f14b929c651d854b14a129be2a885471471) (ReplayFast.packedGroup 6 0x22de45b874e965f00e45974c4f8dea0ec43cd4c4d852e1bd439f4c4b876e1e72624c2ab055227aa623c3b70bde1e723f4c8c10fd13116013814b0d9d1f6e3a787db0a51310e2a3875898831e8c3cc839f0f7d30fe2a58758914f23044534c39885230e23ffc06d018e1fbc45487fe987b0aac15f4c39817e14b25eac3af05d12f263b18bbe969f1d8c3b84b1b8b16207a473c08f011a1b945a748d39682146a43cc8bf10f121ee1548ba505da30f20e7c97f00a6015c43d81cf11a61d642db866d0c1a023c046808b0112239c315855f0ac225ec4b186710cf22f5c4c78967174225da473c8e71326183430b87b70a7225dc06a8bd712c5234e30685410a7203545ea41cf8c1a023c045805300ae073c46981cf12de1834047808b00a6015c17a85b712c6158431548d38b6e20fe60f862a839f25bc306805300ae20fc0e785b70c2e14dc21e897b107715543ae41cf92de2f244cd88e71326014c02b81cf071220ea41fc8e71326014c02b82f1107716dc3db8976839f073c05f860d00a6015c29c86170b6d073e4c7896f1792266c4cb876311ce264c306807100de162c469897707821ef417886170a7220ec4b782f1187e25cc3b1808f011a1dc43ba8ba50d5a0cfc4b58c39039e0b6441f885d11be1d6c3c5866d178d073e4c7808d011602240e681cf12ce0c5c10b82c9020d234e473899300a6015c3db85b69077232c46288bf11aa20ec4698b1b05b130fe40f82af187b232c5f282d49877217441f4be38cda2fb243dc97f11ce264c43d866d0ef62f8a43dc87b0b4e2fb44c34bc991ce264c5e48c3b11ce264c30687ab15e530ee02980570b6d2b564b180d512dd239e473854115aa158c61d4ad5987a1dec4738c3d12c6150456a875c987b239c2a0805300ae16dc2af8c3b97e225ea61bc5410eb1239e3068c3711ce14e406a89630aae1d62473cc3b186e183429b88e712dd248e18c83f091cf023404488e712461d643ad82eb05e60bd4177896712c625ac2aa80cf12f610d400e81bd04421a344c54c3b8c1a14e261cc06f1246037c0508336986f19d4459897a986b14a432a8791110530ce372873a97d707743314bd386fe0e145e948b3811e0224336866f17d611ea458c8b3116130c60838962985f19d4616c5550eb130ae3d8862a9853259c18b896a90f7014c02b87eb0b6920ce43d88330581309e1c2878a984b1a243a040c385aa030c16947ed8fda01b2611c6e70f3d3086229875895ab0c0417a82fd12ee25bc56a896a983f15043ae4c1d8dee1e6260dc7a515e530663368758982f1b5c39e4c15898218125d7c303175e259a609c671131d30463d48b86912f226444b4c0f846e0cf2606c5890d420cf2605c6e70f7d30263b383490ee9301e05f852a903f1d9c40f4c01811e02346004c05875e1e6a601c54f0eb93006373873e97ff19b43ad48ad8e22234c46a88ac97fb2d843ba4bfb96c21e225fcc6750eb52fde302877517eb231c4494bf38ab22fc633a875897931e945e44b438ab62d0a5f7c41108e92fb62a887588c1b1fac3064beb887a263a5f4c55115052f462a98bd097cf0b4c46c8be5917e20ea5f1c08f011a2f8635b874097bf0354187810497bb155c3af4bdb8dae1a8a5ecc0d502092f5e2ab8b4297ab155c4b14bcb80a6239c06a80db01712b56046808b15a91836306805700a616dc2e885b48c1b01cc037897f179618342fb4bd3866e25ca5e5c05700a61fac2db85d50b691fae3a8898a8fb721fc46488b68c1b18343f587db17a625da43ec08b01120bac180810512c51f6e4bf87eb0b72162c3ed896312fe151c04680890eb21d7433682eb05fa0c0c4b58967044207144c547db8a8e1414047808b0112041407f831905d602944b38bc310ea1f6c43e85290ebe10a4336867917952f4e2a3808b01122d0c4b18bbb020916ae2d58bc297a3060c30247eb817e25fc2dc858b011602245e6896b0a8e1fac05280ab12c62eec0834bcf8dee1e6a5e6c75513151fae28287ea818303042954bcb88f625ea5e4c08f011a1b9c35b873c978f1b5c39d4bc58a0a146a5e1c5050a392ebe046808905d60bd45d74bc183d219aa42dc1e90ccd1f663ec885a977f16fc3c44bbd860e0fea5ddc2eb0eb92ee61c082d48f8b230c3e247df8fbe01b25dbc2a905a92ed61a083d097670be41558341057d1f763ee80509763023404582eb05de0fc41cc896e975f087c0f1896e975b14143e1c0ab0a391f063e187c097571d544b54ba9885614a25d3c3a507f12e961a88774915701b437187f1111a22aa436c8c110d90dde20584ab08490dd61bb805b06e92e8e3b18775118a1f6c4698aa0968f13ec5a34ba1861a2e7e0f1821e95db0dcc5764b9d8de2079c3314b9b861a0b825ccc1970b62189a5b3c44516cd2e5e25b841e972b110c5c986610a7e1bc437780dd01012e4e00d84430cc2199c37881ec972312dc2124b8f8de21cfa5c6c53908c214fa5c5c16b02ee0fda55ac5ad15691e861d386f50f412e2637984f30e7d2e1e1d2879c970b0c640cc8104970715943154b81887619825bfc5d90c452df6372866096f71a0c3314af583322bd25bcc2a107e52dde17c875c96eb151c5854b73837a2dc60ec821c96df10e429d4b6d83b60b92435c8b310d52dae2ec8b69887214f25b3c6ef0cc12d960e6866296c71dc45b0cae51189)) (q (ReplayFast.packedGroup 6 0x1f7a690c0bf05c5260e04380830c11219e5288a3b0b76291a429c983002a0044009885288a3225c29484050c05002620a800910c9101620284c30a3a146c0548451093a219a68fc2ab110934763b5876d149d219e20a885f10ce1f0431884309a370e3c3ff47f98ffa1fb2085c157021604340c287f9018d34660c28d178f9e203268ac9dd0b76276a689c80b03093446286852a9a1f1d74686cd0d05fe0be44dc4d0d937e0bec4eb4d0b9a160bcc17d89d29a1726e417789ba9a130bec3ae4d078ed61da45034d059a0a341c52285c51471341e2de85bf146d341652c8a430b76293a681c2af05a534062f685ef002933fe26984dd08f533f61c08343079d33ee11b8c6a99f333e44dd8303134133e617a82f3133933de13f8283036933d60f3866a99e732bc3514cf180fe136435588d5047133be341866099db137426c840e99d705e40714ce989ba1132673c385071a27b2583c175024917d61c6878c8be317d403e85f092bf1c7c39386a292b71d9c3b18a1292af255c2ac855d1359255e515855b134d254e0448042929f29442ad89ae927724ec51c854f1359252e06d82e2928f1d943b38a0692870a9412b893f84961a9249dc54b0ab626a249bc8bb0a96230a499c9df0a96276a497c05d024924ae01d80390cd5249e35188d50da923260d888c8923719dc3ad4907892a103a46ac6a304a21aaa464c24d038d007648b801c9187240c46148c191f6230245fc8f5117d22f648d88bc9177242c45d48b9923a22e245bc8ff116d22d647988b4915323ac454489992262262446c90f1119222e477888a910f23e44434853920e214a040c399160d00d6012803480870094021403f804a00fa020c0250081005600a80808027004c04040118022020200ec9570039230e4a1801c918324ec00e48bf9266007245ec95b003922ee4a5801c9173257c00e48b7927e007245ac92f003922a6493801c9133254c00e488d929e0072445c92b0039221e49b801c90a7251c00e407780ee007203ac075003900ee01d801c807300e400e4035806a007203cc079003900de01b801c80a3214c028400990a60022408c853102101b6446806c8f9b22343e6480f911a203a400c88d10011f8e45487e28f9f22a43e747cb91521f2a3e4c8bd0f91205e45e88168ffb22f43fe48239186208a40ac8c310292136460884c90432304410481b9182206a3f7c8bf0fdd221646488b690bb23244434845919221123f3c8d50fcd212646a88848feb2174424409b9132026a3f8c89911151d3e45d874e8fdf22e43a747e7916a1d3a04dc7f5013501b63f8806c8fc71fbc03640518fce01423f0c7e100a11f3e3f1805080131f3c00447cd8f9a00223e5c7cb00111f263e4800899cb0bd46014ce38a9a318a5cac01517292e4e00a8b9297bb0bf45ee43e7875e0f9a62ec03b18b931561878c548f431eb43d04b998f6a2e62670c2ef0eb9337e2a58b7695a300ec56840c9805e0322147c085051d0a460428290830b020c0c24aa18ed62a82146c085051906ee01081ba818f00bc06341d78062075a0eac03103a910c60198430882b008c20a44e9810e13a2275c08709d502be00f80ae99bb1d8c54f4cdb8ec61e2a473c67d11cd2e5e0158b96972300ac5c8444d80761132223c03b088d112e01d844a889300ec22444238056108a021c035008513fe04784fe8a07023c2814501811e140205cc027017102ee01380ba854b023415242a3811a0a8a0cdc08b0335068604581a0807f00d401f4041806a01020cec08b03392a2601d8a8881bf00dc06f40e1806e0382071c03701c507c601c81f083db00e40f640e5806e039220fc02b083d02f601380bc854f0234153419f8116067a0f9c03903e507be01c81ee884b00ac212442180561082213c02b084d072e01481ca839300a40e441c78052071a63ac08b18e932360138c8c86ef00ac1bb4cd9829e16dc66bc05f06f9335601e810499a713b423a4cd189a21982667c4450cd533363148623033215aa665c4930d4533260c983fa998f1384269873e998b1ce426a87409987124c37c86a2998319c43ad4cbf807a11ea65ec49309c532ee5e484c10c1132e601e8106906322fc4184cb78ab61d7265ac13d07e932ce2a78b2a996305d419b4caf8d721aec0304cad845e0cd23f4c7e900d932ae24386a284df09c413782d299530e54653c5c30f1932962ae8b2a994704ec16047e580a222343f24ca18a9a1d6264fc5c50a1a14a264ec14d0c49326e2ac875899331ce425a873e992f231c43f4c6d98da1c4264ac19707ed324e3b187729923156c3ac47c58f8a0022647c2eb0eb5218e45e886290e308d419a486190e2230c4304c8d813e04fc05d4c8b807a03f2644c17f07e1321e3b2858f0ee1321621d86f90cc1320e01e847c99031bdc3d14c7f94de1d6263ec237066931ee25a847498f30bbc3ad4c778bca1e8a63ac169027a0672639c7b709fa1cfa638c433083211e2637c71318db1dcc46388ae98d70cf419a8141155d1b2636586c890cf23044334c6983c60b82633c2af071a0ca2632caa10f160e144f643bd83d20ba21ddc3bd00f60eea631c6710eb104d646588950b3e1dd409a860498c30e542e6878c98bf137c39d4c5d875a2a2262dc5af0b62018262cc17b077d315e2a18bc498ab0e8c629c0d105c53146157838105a5) (q (ReplayFast.packedGroup 6 0xc0c4cf866319de07ac21d8c551b091c964ef89b906fe0e344e987250b7216fc4ed885b191125ae123877290b725ac4dc866d0cf219cc4ec89e3087a2e5442d853f01b622d2392c9df137235fc1c689d306fe26e44ec872519131d6c3ac82eb060634dc4cf472586fe1dac4ef8dbf0dae1c943c488d711ba231c44b85990aa2351c3ba860505d60cfc6444dbf871a274c4dc867313c619b41bf88f3166a198c677893303d207ac21b843b1256361406b8bbb05c5031e063852a9b4b0e8c6d24dbd9b2a277c4f389b902ba36f468687b313ca19dc5f64dbd9b2a344a6ddc5631a7136e620584ab084136562638d9497eb2fd43034d979b2e30226dbc75114d9089604880c8835b06b41124db590620b0241ac3490ed620b441a8ae511a21e2460487730db616842d186b11a4536ce4638d908fa71f4c6044db18fa60b026c8c5991811143e2878528914b30245fa86028d671f9445286b29a9b040c0828145033d2e4e282852895331a8c3be8580901b0e143c645c3901a1602263cb9302ba35343b787bd078a0d243b582ab1a8e0bec17e8965125226742cc85511812232c46288cf1062210c5728897153216f44e284c70f160ca42e1832695331dac3c6838f07220aac6b386051532369c3f482c5102a202c0c2804b025a36441964d35868234d2406c1750b0d1f8e0c287e3101936be0f5866a9b5b07941704ca38556328a6d5c67f1669328e1a38ca2898f0e3426389ba9b43129c3e34d5b8aa23682263c5bf13860dfc1c28d31137d05761918d5b12b6057426389e89b530d2c3b98241064d369e1c8838f152d345e3028603030a128468b4d2b855e34aa6d2c3a11b09368e3c6838f07221dd43b886031ace0d2c25087de86570c9c19582b3021d3686685875c9a6f0d1449944c79a260bac4ef859912d223c44dc8d0d1a160bfc2a88303133e131c6d088d911ae237443c8881118e225c3ac87750ee219cc33c834b069a278c4ec8d7113b616fc2828d369b43267c4ef8b390f1a276c2dc80d50a72158c4ec8d7f8cf22fb22cec4a909fd131e4cf85510b3225a4496876f06460dfc1c8838f0b3a23144678ae5112e1d6426386730cf216fc4f189d91ae2276a2cec38f07220dfc4cf85510b3225a449688f10eea1dc41a5834d1afe225446c859c9aff15444408d7e9b0f0d0c0c183d09b0b25ac0088015002622d269bcc570a56181425287cf101a055c0c24d139a8e277a2cecd670fd2167440584a11a6d05760ae8d948f87152c521415d9b0e0c8c6ad895b0ede057468989c712ca24a44e2858f080e30241bf8391071e0e1446588c5119e26fc43c8ae5112e16f417585070f8615442634d1385f605766c382ab1ab60d24191895b1a26271c4b288ed125227142c785bd080e30241c8838f11962314418884915ca30f416087890a0e02a43f78575034e0572689cd871ab6351c6898a450646256c2c88c09118a2b94543875d0eb61e2c2aa866d0ce61b5c5158b3514a5344e522838d13ea0aac1a485911812232c41882c1150e1d743ad80ab1b092a664c18d670c0a1fa40998d12880f163c2de8c0916c21e320aec4c9080e2a6204ac15d012a043a6cfc2690449367641888469b37004c4454d99800a024c0dd82c49b2f233c44b86049a33069411f8224812f14bc2948097018d16763e38a970b82359c262859d1a3218226c3cd871b2b29646a489d09b0f356c191895b1b0e36545c9c9c705f6271c4c3890b0eb61d74543866d0ce619e433b855714a628ac52a89ad16962d9c6b88b3501a6033c5c986f1002600da6cac2ab0692166460488c510862b9419483270f161e342e1c26b0b85364e05682c48b8717042e185991812232c41888790ade0aac1a48d4912ca24a43f48a970aa2204c402850b021e012c05682c51b2306940dd4d8f8152043a285c50b015214726c3c3231ab6256c6c34b138b962c4a6c6c4cb0a51362e2e58b5d0dbd361e1c2838f071a0e441bf876f0646361c4e38965125226ec4df85990aa2302446288cf15ca225c3ae8b2b05d6267426385bf1b130d144e14d87871a35244fa82fb0eba1d6c54385571b0b155433989ad145635c452944c78c0a1e24301817f098e0fd41fc87e904aa202c1bd812b0309359e2e08d669b07279436c89e29b031a0c59a4d7f861e0b8c05f80d513b635f62df8d609af71a2439c45538aa62caa6bcc1b30471346e1c88d1a9aef20e446b82d50f1a02fc57e4d758a0a290a6b9ca25070227fa6b8c0d51697158c5a54d6f83d211146ae4d6d8212160a6b5c751129935a63a889888ff30b5413787f90191359e26286029acb1b6450f4d63845a1a926b0c5050a55357e0b783f69abb005400880389ab735346acc9e71aaf1d444f04d4d9a9a2b265648a569aab10f43418b7c9aa7104428f4d51881214fa6a7c751148d06e617d82ab037135366a48d449a971d445264d4985f6351e2a8875c8a13142428587c09a8b273c3a889c89a87035408047c38aa61f0a289c5130f91350617f875a9a7f342c3ad4d3d931a25443ef4d3b8cf228b269cc0d50a7134de0c2860a9a6b2ecc0fd83ce85170a2c1e74d3385f61d6a698c30f068b035417141b9868a06e415f44518a86141446c88dd10f2220422887ee9a5f2b643c44d2d8fb2237a695c38d05a934a646b87889a4f1b5c39b4d2589a213fa691c391071e) (ReplayFast.packedGroup 6 0x11e421e89129bdb05ec0ba83389bd7177c0e84de9854208826f3c059004a00a410e822104ea0a9a637c7630db231ba6f0c6610cce1bec0f64ddd8d6e1a8a6eac7e71189374e0b885829b8713642c34dbf8dfe1e6a6ccc6c10d7e01826adc5050a92356a6c7c4090899349e2a48bac9a470cdc127833c9a371d2c15f4bfb875e0cd245dc9870026004445d4b7f8b0616240a784ad00c121ce3d78b20904705c406f44038d1a00f423c40439bb6010a07bc013002a00da021c823012a057419184030ede03dc1ba87b70c1a0e341bf89f71bc6010c4d748239bc602540ae832308061dbc07b83750f6e0e341bf887312a637144f78823134d21ce17d809502ba0c8c3b783750f6e18343b584fd0d122dfc4628ae50eb61d74339854710e60664316862b029e16e41bd87890d96349a439c03f13622d544d448478332041a411c30f03320fe4083825502960dea2b8c5c70dbd03de6ed8385071a0dfc04a815d01ee378c50e87b70ae103de6f18385071a0dfc04a815d01ee371450a87b7104503de1c280f719ce269417d875b0eba19cc2a38a1f1ae2285a07bc2fb08060e341bf809502ba1edc3ad875d0ce6151c43981991b860fd447a89f913e2211c07b8b4a90e71edc306887296ff057404a87b70c1a13f4604858b0c5a0664439c8eb007e211e3db860d0ed613f4344847d0c76107439b87410dae0a7c03081970c5a18ac2c585b917f6302241ac8cb1811208e4f78dc3134d1c5627a8b7e8807376c04a815d070a0e341bf83230806378c38a899713fa288c4da87b70087066418783f904aa0dec0a7814b0c5a041c27e80428e2b378c1c2838d0ea21ec43068a1d121e26bc1b887150332316c40ac4fb0c591c565768025004e23d44758199061e041a201c385071a0dfc6f184030f621d442b8ca1d13ee370c4d7440393fa288c4da87b71b850d1e14f873c818f1adc3c1409582ba36fc2c989cd018e02542a08b2b0eba267468688351a150256494896506921dac15580950ae2232c462883110862b9419383291b8e2c540b08a97100a205441184031a32343468582fd058a0d1c4ce80a5015206643f9810f0b8a270a2b8c5b9125223b44b283490ed60aac604834b0ae216842d187cf0fca1f1c40488190e2a20c44238d0b05fa267469c89c30b9a172c54b8dc711ae21141948d99021d211e16085190eb91c563b5884711b20ca46e38b1502c22a5a04ac8ed12ca0d243b582ab0f1a236446b88311102231c4228c0906960c9c19485910b42168c4e287cf0fca202440c80950806342c17e899d1bc213a62a38d6088070afc0d2823f0375031e1c289bf071a26ec4e680c71baa1e1c2dc8385137e0e344dd838f0722273449488ed12ca1dac15585fb1bce0bf44ce8d391386172c2e287d110d2151c2828dd3119621e444087ef1bba1d64227866f09d2142c5e28d1b080610c429644e99ba6231442188cd1162232c418838f07221f444398da7100a0d243b582ab0b42168c69184e90d621c54121823d058a363c1964de78b720e344dd83490556379c465883105821d740558547133a34e44e14de78b720e344dd892911da25946e985cb138634e46f2c99d1bc7155c59540c7870a26fc1c689bb139a031c6eac5410eba0bf44ce88358aca3772063c385137e0e344dd89cd0ed6375417e899d018e232c462888115ca37743c486d70db2272c4e4867f1b5619844e184290a8e2e4a063c92912ca23b441a899d071a26ec1c883490ed60aac604834b1ba616442d085a30db627143e387e50f121fec40c88d9018e37864e185d11a71031e4408505018e1fbc1628ddf834e06ea6eec9531382350433a8ca1138537561c289bf071a26ec49488ed12ca0d24155883505820294055899d03321fcc4e18d358a8e1d723fac62f0fdd164e69a8c891ba915c62e485c706921dac1558c09069615c42c9859506521f1c3fa8a9711be371a6eacddb05f616e4684875b0cf219cc5188a630a8e2a7451f4d359baa34d26edc5411a11376625386b29bab36fc6448dd49baf06643f94dd586921dac15582fb1baa1e3446c88d71062231c1608d090a3230226eac37f071a27ec68485470aae28fc69889b2818f14140548519018d374e3b58c090696348e2d185a11a45374646385911811373e46288490ae9350e3fa88d08fe70c3c6a1442188be102421045cf8fe6173a6e6c40d09ae111a6e5c675194136fe6df8d449b9317742ec8d5c9b8f1dac1c786d38dba1e2a368c6d10da5370e0cc830f07e918366e1808b011e18343164dc585f636526a0c1990ac22f7a69ac2fb12360bec3b58a21070a35043c688d911be20c469a410d892e249a04dc507055602a4086809a9b87022c047862a9b8300cc017852c9b7f32246bf4d938b4e1744313405180a221ca1a3c2ab068e364a6bfcd7f14d136f62b08d389b2b19e43ad4d2d9a5a1e326bfc75114b934d63ec8d349ab702ac28f4d378abe2a7269acd351441322617d891a90b7167c1a6877486970d2c392c6b10ee505766de876f1b2a27a44ef815d0f7a1ee439285b90b7e276c4ef8d1710b6356a392c7250ed626e43c688d711ba231c44b8d170cf232244ec4d1797da277a644c3c512d223c44ef89b90ce6278c64486f10dde36140a985990aa2351c3ba877106060d2c1a68d16991326e433989e30cda2cd4499875d1a16)))) (q (q (ReplayFast.packedGroup 6 0x22c4bf81cf0bb61892600cbab0c1a15944bd8c01185e264a73fc5b90f3139e623f8e78980318342a08c19180139f6372873e87271b741c98cda9cf70c346344d8d899a3632589cb5b15ca2c4a73cc6ad0d452eae4c589630aae2eac3ae4e778ece0d0c3b94bab92c60bf45d54e75892a1602545c68115152b56047808b0c4a174402b897e90fb0bc443e830115a9083e174820f05c539ce091833a9ce3151c0e74e6f81da1812736c1230b0d015e2a380569cd7023404481e30622087a618c107020a0274072405780ae25ec735898f188619d44c588e71325015e02b8baf8cda310a02bcbaf011e022402b847b08fa10242124baf9cd6263c047808b011219fc23d847d085210442828e6d10fe2ba428f875d014a0bac5d78c309cdb1414735898f0116022429680bf0eba0bac0828baf12c539ae2a385230eb21914047808900e619b4338897b1b1f11ec6c7847c9cd31afc20d86a309be103a733c3991cce04fc5514e678eaa016c1cc830705960b8419a8337036604f40e481ff07e1399615087389c8b1a047224e6386e62aa2730c2e51c360b8a72fc2370d5139761b0836300c12ae634d825b157231aa369c3b10dfe1e8a132c2650da50d363b887750d5e0d343ee45138976053c03045118a22144a72dc13d024d39662aa875e9caf1a1472ac1e10cc521361a48353072e21343ee4e53886e199a728c3a90f39393e3d48e4d8e06392e1d3879a9c9325bc0098011002a22fa300c7b305421d022fec6010eea17f43ae460191a21f643ae860107a1391e3c58b1500b2099c54b4e458d0a1b52719c4fd0f6e18b26e1c4a50d652dfe6e185828a1f0aa417682d289cf139c2cb8e32830306042cd860487ff0ffc287400b80162dfa6e4c00b1b9103de00580f68da3002c3684d99801636626b7c00b1add35760058d5c99f7002c67d4077801601da679c00b19e501d60058074806f002c01b4079801601e201cc00b007100ee005803a9257002c49546c980161b2262dc00b18b531ae0058c6a995f002c65746cf80161b3a576c00b15d92ad60058ab480c3002c0304aaf80162aba554c00b1551390e3a889969c831da42e287889c7f12ac24b4e3d8282049271dc24f0d5138e633b888b038a223271bc24d047138d60a283f69c6716fc3014e31861a0e646344e2f861a0b9a716c6b70e6d1f4e3e98ad2921f1bec6fa400b8016243a715c7a50f3538a637286a29c4f05c40704e258e3618a2705c685167937c6224853e975b17545d64de781aa34e429f85630891247606e82e892170e9443948ef8a1a23ba481c2890e7523be2e2852a91d705fc645484b8ed217143c6426d8f4a1e720acc50d0b7614aa013c5991789009624986e90d45003e06a85610a750036282852c8017212c007800d00161d5445a826d003a00940ac890305d60be417d82fd05c6230447788eb01aa078c0138a831131240e007800d001609b400e884b0eba15542ab8547116e23ac4618d711c1523ee31786310f9122a62c082dd89c21a8a0adc6fd0bd21e8a0acc02510960b84175890300160034007802510960b8417582e901aa2cb4454405982b2056c3c6402b8dee19aa014c2df0a7d0096007800d001609b400e8755116a242c01588fb05f2009448d888a804b016447c884b004a00a46f382dd043523e613b82a6805700a4015890b0c861ab41bf800f001a002c3a888bd04da00743aa88b5109600941d28399123a23e44ad8349012a1dcc18688c5043a2b940f1878b0db22262485c00f001a002c1368755116a212c336890b11820e941cc891d11f202543468df10eb1242e336800f001a002c3aa8ac7116909b6136890b120734d44814e1583de0a0c70a471f8f461c7c3ce490b921609b6007800d00161d5445a82f905f6230413688ee9217242c3ae4e23861e388606a8b3e9c3f03542b08b249c3b0ebc3d1490b801e0034005890a9c370a040f74de9918e215a489c7670ee5242e2aa8551116e242c344891284c71eb4131426d90960c343458de884c70e943cd40278a82003c006800b120624dc2a7802711d506a61368262834706a40d182be84c7098c1e74aab81222aaa70cc5910eca1dd21a7c5070b221472121c34f057e090c1e7466983c219a270bc6850cc5385613d86a49c27158429c4e11850a0f02560c2351581383e0fb8e0d86a20f3a5dac5df175b1eac3cc491785da0e045da48ff8f1a2c542e748f5846a0cf2419c17f0c4d1526055854910662eb2425c84b0056003c006800b005223fc445890f11ea19b433b89170c8523d663c88f4922f1ad448b4395872a0b540b2878c8e4b0d4c3924e0b951a2262013c319004d244e015802509fa157c23e48ff91ea382c177800f001a002c00e891317f223fa489c00f001a002c00e890f00560094346875d151a15042a389129c17243c35a802b00521a2c3214e098b7a1da43c6857706fe042419b4b79887611da423c7b316f1009e0138025108d381e1758d4691e70bbc6a3484b91e61d5448743578f9e212c1ab4c0d82423032702c35f0669380e1ac8334994f1dac1c88ca69c03151c5e14dff8f4e1e6224fc49d093e2f126fec5630a7137ee36d85c10f1137e614a82869bef077c1d082e684df0e4c137878a9beb08d43524df387120b4a613c76b184d37c62aa88fe9bdf1d8c5d24de9804a00a46f449139186) (ReplayFast.packedGroup 6 0x19b43cc87ad13ae1eac4ef83af13aa3b5c4f186710ce627644dc84f30aa2166440f88cb10f222043ae8bd705d6267c01e819f08f611dc2b18411178a276a0cfc9df0aa210a421c84d713b6141470085290a5a02942dd80bf191627740cf81490b013b5e3368661167a10ec4dc867913b13b4e3cc87ad13ae1eac76989d30eb61d641808541126634e44cf4ed58b16163c55389dc9da71e643d68a750eb53b4637987989d9f1a3c3a04ecd807a11d2765c3a9074e3612764c29f07f53b1e2ec85dd1b093b16029877f068e316a761c0530e721cdc14f84fb18b62bb43c14ec181b201d275fc17701453af60c7862a9d77160c4ee459d899e167275cc8d715413ade1c682af05b53ad606580749d6705744ea4eb182f205ec1714eaf84960a8a756c0530c26065c657873c9d57077c5cd4ea983ba0872753c0d9023e028a752c1eb0cc53a8e26d858302e63612750c17b0cc6198474fc4dd00e13a7659e89d29d3719844f14ab980a61254246811b0246018455c80769d33174c6c244c995ca21243c687890aea09c426488aa9d2f1b944f24e958dd23612749c3a90dfa3612748c9d5055e274a747c5430b76180a746cdd50ee13a2e0bb83b89d1316242c0814302493a1e02d85b69d0b02840924e8380a61e7468087989d03014c00880f69ce316642c88a449cd7033c05d81069cd3395c2c48581028612cc2db4e57899e12a42814e4386ee16242c08143096e16da71bc0d30a71389e0ef82e08343067c0d08145007a040a3a7c053046a31aa216c14b06f9030e28285430fb61d3c217842d1876030a6fbc3b51b7d36a62f68b0c9af317b46aec4390a6d22f60298013002a004445e4d49889a34f623c847b09621092680c177151133c601e822098cf00f410f4c65850601ba5e6c0dd0a7101be029806e9703014c2f78d01002600447248039006e0ba2202c749080921361a8884c80870ad4021459383ea164a04ac7850129131e15a84c6909b0d54426404383ea010a04ac2b501292cbe3b38da8880f1d9c20344c78f0a131a4cdc4831cd11f8e04187e29327244469e498f8ed63192406c76b1019216e3b3885a86971d9c1a5498b89c233c24c3c7671ce125fe3788e568ae31da42b845f58ed617d24bdc76b18cd25de1868df6835b09040d6496f84f635e20e7c4d7039d259e0d88e3690470284411496389b21aaa495c47909a211f2490c0530026004400a889891cf014c0098011002a2302472cb8100e502260508e2680e7014c0088015002624aa038c053165d01be0098d5c80a701cc037807100a6261c5e68d850112023e2a88b76811b1d0c3c4408992ee262c6a489670112390a045c1b70822190a044c08b0d5a014c4c385990aa2262c473897b0d1a01cc038806f179a3614490808f011a0224472875d05d60bbc17e821f12de258c0f18e6b131e158c5f4897f132614143a0873b0f5a1b5c4cd8bc90ec616fc46c845110f20ae428e4d4980e601c40378bcd1b0a014c6a4898698730e346814bb18b32315a4b9c5bd0b1e180a473c98b12e619d4338899311ce263a4b9c0531936261a36fc3af05c1183606a830b05c9022e4c58053130e1d546a382eb00e601c40378d8500a6261c2cc808f011602242a882fd05f2258c4bb8e6b0dbe25cc4658879110218344bd856312fe14145e18c57014a104407e8c3908ed25ce17c897700a6261c2cc8c090eee25cc19f8bb08dbf014c5f189868b83170436f4e7186921dca6bec54b02b130a60d881c8982703545a24c01846e1a925f7c1db05c12f4e00b80ba979715fc19b4bab8dce1eb45bdc39f0f352d5600d842485af0aa416b4ad5874a39ea4cbc3a5173522ce3768b7a90fb2ff43c548538b322d3a290c5431af9073e206844880af0d4415482c080a7014c5d5808f011601c403780730a0a141c4bf81cf10a615842e8862480a7148402989771756015c2b2860d12f51fae3c681630a551836046808900e201bc03987590eba19b4338867905d6263c4c58967174208844b781c505de361202bc52100a625dc600899b17561fac4cb808f01160224038806f00e618343db899300ae073c3128ad50b72214c2c887090a3a02940838319191e19dc4b347098ec621d443c8ae511961e243ac8709169d148602989770fd6265c600899b0ec62eac047808b00e201bc03985410c1a1edc4c980571ce215544bf862515aa25ec2dc8853116616442838c8f0a4221d457287890dae1b644c58dab131d1486047808b0112041c08280a50a6a2fbc29044138b461dd2029cbab00a615944bd854116aa304c3ac40558b42104c28d40539802266c3f58997078a1d8c5d5808f01160224038806f00aa014c039805712fe073c56a862510a616e42c88507179621f45af878d12de035418580ff06fa32345e9487d8fd6265c5d58c0113361d8c045808f00ae073c312806f00e201cc56a88530b22141c5e5897f10fa235c4638b550eb62e944c7867318512f2e2dc805712fe21f4047808b0112041c08280a5179614d43ae896f0aaa2d7c4bd88d908ea21e420885209cd7022c0448053020e041404e80ba96ab2eac5aa897f0a8e1d743ac8a8505fe19b44b78e6b12cd2d565d5808f0112158443e883b0eb625ec3368b5498033a0460087af12ee1eac4c98bab0eb219b43378677131e259c5428e6b12dd3a062a08547011e)) (q (ReplayFast.packedGroup 6 0x189c314855f0a01218e0b88e848f2f0a1413e86a48c7719f433144c38b222d3a07bc11b0675014602880f707fb155c4cf40f780a20ff43ad8541098603dc4ec85590cea19c433c854d13be27944f189b913b625fc43140f7898601441fe875b0cda15043cb80f713c62a0433989b913c200f42a889df09fa11f431d8863050a09dc39d48639b0a3b1c0bb853881ef014c59a8a9d16960a140bd80f68f2f3aec02844c380a20ff43ad8541098627643cb8d5d1d751e5e02883fd0eb6130c4ec866d0a82138467f8ea1007a278c33989b8898719b433a86710a9a27944f18b6713b50ff61fe84c300fa01fc0cf879712e60f023cbc4c310c6267c03f807d05d615045b78d0b0f2e15544ec84390a6e3b1c2a889de96df0ff4261897390c6267c2a08ebb10ef03545b748638a82156c2a7855d13be276c4ec86b18bb23572261c6b105d61504261817b02ee05b429c810513b615344ec803d1a1a315468544c385d6361403884c305ca035475d44c384ee130c685481b8d1e319a3cbc54113b624cc2a6819913b21c3e01e8c3089870bac26183fd0d5f1a344f044c3843e00f41fec55513b1014602987590eba19b402889db07fa0a1426189e5150219dc33a89b913b210f433381e313a60bd44cf8b4b0df205dc07bc0cf01ed130e1fe828500a2276c3ac875d1d2a0bac336817b02ee05cc29c853f0986267c2b189d90ce219e44f189e11372110c32f82e513a629d4150821f043203ec0df870e89870c0417a89d70746274a1fec3fd00a2276c3ac866d0eba130c4f18a810ce219cc74689d91372206c27986af0d63267c18082f513ae36944e946af85d6158c01e86af14ea274c69c80d502f6068408246af9cca0a841f2821f020a05dc03844c380a60ff44ef805113b6067c4f487590cda1d7459a87971d42198c33089d91d3a0a04222844317e2274c6858d8513ca278417a81dd02ee05cc3a8899f116a279c05180a501621b2440d84e509fe12cc2c189dd12e621dc1a743fd80a2276c3ac866d0eba0ff44f284c30d5e278c3cb8b671d42198c74e807113a605dc17a85390ac2267a357c7590eba01444ed84c307fa279433686710ce627844ec89b909fa157c40d863b08fa00f44cf830113ae0a8463944c380a60ff44f282851d8e130c4f1867113b2157c29b8d010a71130e1428ec705d61bbc6c281770a7214fc2b0865f133e0b94260c2f513a50ff633687070cea2a044ec8b350abe0a147638a9c80a3067c4f487590cda0dfc4b488f109821b5c1428ed313c601444ef8d5713ce1d8c66d88d911ae21e446384c30cee19d44f089b91d321dc45e18bc50eea1ab435786b1014a104409c87e10c861be443181bf1b0a10540bb817307fa1c3e05188b489873a5c4f140519ab2067c4f4837f0dae16fc3c788dd112e235c46388d9110221e44b488f10ec60142252c17b02e6160a028c5050b3214a43b8851d0a36180c3ba84a508a61c3c26184eb049204e40284ed389821b5c0cf89e90eb20dfc4b488f10cde27843a889e70a0a1d8c66d88d911ae231c76985991d32277a769c8790ee2147428d87751d47129412481390d653a663a889e7050a162c2c889dd1d323a8c2c04e9982f63a6274ec66d0cc60e8c76b80708f2f29d474e8d0c898313043ac875d0f2e3a3635a89e08983067c4f487590eba1e5c1bf881b09ca3a344ef85bf13c21d444f385990ec6180c2608b389d1b19b427e89d90ce219e44f189b9167a274c53a8c078f6e399240dc053033e1d7417587590cda1cdc39d83e313ae29d4686830113a60a744cf8b3d13c619c44f089d90ea200f43de856508fa10743208061043a065416f81048f2f0bac336819f13d2279454086770cea198c3308edd13c226e44ec81dd00e21d4459e8437116a05dc0b9816d13ce274c051850505ea02944cf803d020a15944ef85bf0b321c2428e419f833e206c2f685df12661e5c6038c191d41301e0cf881b09b21e5c35186ad11aa1aac2f689db0bd2277428685df126616e474689d3075e0e944ea896f13ae301c76989e6980f39dc3ae88cb05d6220460382e49d1b278c0cf881b09b21e5c35186ad0bda276c2f489dd0a1a177c49989df0b721d7453a839f13aa0abc3b68ed313ce3b546438e8d1196220429486490eb13b4e3a886b71d2729cc3ac481b833e1e5c0bd8e931d9636144e98a7504fa1a943ad866d1d42278435a8a809027206c4094e93876e0ed46c2419f9aae3a4c1db83a5076a36140cf87011dae275c3ac875b0a8234341808b3d133e1a1c69c89d90a9a276a0cfce93074a275c0cf89e513c62a045468759060215044cf8d391d77151c4ed4e9393a63a4c3cc819f13ca3b644f18ebb13ae29d45428ed30eb53aee3cc87af07520e9c6c28ebb0eb23b7633686750cc210ec4ec4ed98cde2a343ac8a750f5e0e9c75d4e93850a3a4c76c4edb833218aa76cc19f13ca275c53a8a8d150a1d6c4f18ed38a8219d44ec8a9d1a2734d44ed419f8dce279c3cc87ab0f5a344c75d819f076e274c53a875c833f279c3cc87ab0f5a344c0cf8d849d77277c2a0855b1266156429c899f0a6e276406984391b09344e4eb89df06fe0ed41d889d313aa29d41578d1310720b543ae80bf0a8214e44994d1386861d9c4638845103e0ca42c5858f02123aea0cfc9e71da6067c3cc87ad13a629d43d58d12833f) (q (ReplayFast.packedGroup 6 0x15545134fd19a8e2822497c015002224bc2124fcf8f661cf27dac09f1f693f3605088231f6a041a7e5cbed14ad11ae6218a4088bf11ac25884268847117c20484229f6f3edc252879700253f2611881b49f8f0ec41d980129f8b3c143ad4fc392b61dac5084fc18f1a1e2c7d386d91f513efe14286a29f7b1edc39e4fbb82f605cc2c24fb9876e0ed40094fb789261a8c79e85809f6b04fc0924fb389b20b725a9c2ab16a505160818105028a02ea7d8c505147227c447989da9f5f141451f4f13874a3c4a7d6c46d08be14da7d5ca6d148216fc52b4fa39f4628ea7d4ca530b7e28f27d3ca6b147e16fc52a4fa594862ec452c47c38f8629627d1c5bf14a13e862cc8a509f3f12c420f4f9d85d60bbc1728e489f3701842468cf281ef397407b4f9982ee05c419e4f9782e202840724f9580ba017c1bd4edb8f6e3b6a7c9c5510a8e29642e88a429f230bf45934f3f80263cfa40ac7b710293e3e25884b70c593e3614a8f8b87420fe27c4c2a10d0a087a0cecab506e216b42d38081073204841f983f7061e06727c3c73d0e6e09cc125868b05453e165e2851b0a0e28da7c1c41708ee3e06254840e9eff06f47544b8389fa2e0a7bec50d0b76152c2944f7b85661f9a7a5c1dd1e953de6330866b0d0207b27bbc6f716693dd637b8daa9ee707041654f7181a63a0273cce790ae93dbe340866285170bfc1454f6d86ee11da7b5c3b70bc21e8a7a8c1eb05d23d4429a8cf49ed30b7c3354f6781aa158429e8b210f320edc5444f6581aa0c3c1734e2b8dea38aa7b1c1df05d13d861da83b700293d7e0ef82e69eaf0c447ab4f5d8bbe37fa7adc295042d3bb63808eec9eb3078c56b4f57876e3d5606882e69c2f1bb470b4f53888600ea7a8c91d05d2319c78a8f47006d3d3e2ab8555134d24761db891c9e9b31943334f4b8d02199a7a4c0dd07460ba279cc44507460e8479c4f47888619aa7a2c399066d3d0e0f1830d0d0a340473d4f4184ee1cf279fc011002a22e279ec4e102f60a140094f379e6e0b9279dc3a300e20c1c1d08e8105c93ce60098f249e6f19ac79ac6fb0df23a02799c6ef0de23a02798c4e50e7d3cbe40b87e09e5b17bc06e865f0a7d3cae364873a9e53125474a4f27861231a2792c443088a3c8e008803a91870054008801311853c863798c648907120c27184b1081d3c0e1b6819c9adb207c194858b1ad9361e1a18d871e06215a153c21f043a094c1534f1f8dfa1e8a78ec3091c4d3c6e4638c869e33198c0f588e49e2f094c1524f158e021c0c7404f138f7e1e62788c9530ace040a787c95302093c364f48f0b8eaa29826d2c5d71b492cc637582970e75181e59886068fb714143ed4f0984ea0a9260ac30f167d0f261d4879a878f152c3b1859907921dd469a85bf078e0f2c60a8b38879316643b185bf118a233c57288971a6a2ce41e486049b4315946d04cdd8eb61d646218bed05d615042aa8a3b14a228b466e89c905e60bfc4fb8a1d1b43183406a834518aa2dac0384cdd85d600f466e8a1d05e227dc5ec860d01aa063c0ef8b6b00dd337601e8b850332034c65c80b719ba0a5414d8e8100c210e42ec84f108ea12dc3124cdd807a2e140678199197202dc6d08d4113ee02fc10b81cd19ba0fc41ac8eb7141536860e081bd00c2223427b8435082e11d266ec03d170a034c358807090271d6c6218bed05de0bf451d8a5113ee0dae70f89ae83ef0db41b5806083af160c2c0811b091a01820d4c35103520f3c15f824303ee075c40981ba95571d8c1c486510c5e2aaa09bc3510ec6216446588d91c1a0f4466e8ba5048a391c09b8da09e0f23544b74cad86ce32b2782cf05134a0bc44d04f0586020bd44f64aab86a20bb4154878b11b2235c46f883117ca231c3ec82d305aa2e9454f82430582068c09d84a715553c0e4638ae09e0308cc0094eff8cd6198c33f84469dfb0d741ad80609df719fc4724ef9846e06d277bc39905c13bd64e182ff142d22ae3c58b1511553bce1998e8c95c315bc4a38ae09cc727243398a5a80a7014c731451380a6144a005c053001537260298dc88da3014c3684d9980a636626b7c0531add33ee0298cfa99e7014c679401380a6004a008c0530021005602980148d93014c3644c5d80a6317262dc05318b531ae0298c6a995f014c6574c4580a631125cac05317291b3e02986ce95db014c5764ab580a62ad2568c05315a100fe029803e8083014c0204a8980a62a22030c05300c12abe0298aae9553014c554435784920d5a778c053066a0cdc117811b00c13bbe34186ef1ddb10ec3324eeb80a601bc0088015002600ec3324bd986222f62774c31106893b9e3d58b209dcb0bc43ad4e5d80a63972771c25d04b60b2a6f4cde91ced3b860298aa90d49389629b853f0ac6037a38cc7191c49366e02980151b35340602982e50cce34043314edf8a822a0c3838a1f0eba0be43ac8a810eaa29ca76ec4db1db3162457185811daf050c4314ed593f227d45f489fa9da7027406f4cb182f632c2763c019002e109402f81ca9d770e243c74ea19d3a29b43b28a4e9d3b1d8c3b48a4c9d3329a43b18a6a9d2f2d0c4d74e958d521a8c13f8238910f014c0098011002a221a746c27d04713a1626b840d092d3696029848d00c216a408a858295af1a1c56b4c6781b60ba25b7c1bf19ed25ce38187a28a03) (ReplayFast.packedGroup 6 0x37c46dc81210b12073c29b853f01a615b26f8c7971be13a1e0e7853e9be31bac3a74db9802a3a046f84bcb8736429a583c05f1d0d2bde2a8909c92bf0d1c030489994ca273c511863785fe2d42237c25906f9108645f8899201a222a199c1d3202a0ccc640842088bf0054090858888432f2c21085a708be2c1c20485ad202a102c2c488630032049457b846d8cda31fa22fcbcb08422ad485e8bcb08422ad40e9867f217110860e99015179612dc1998637084242fc5838019081616240a18863024a01840b48af7155a36e4127824b0cda117c2138e4308da1a1c3158fe50f760fc418a90010eb1074e5e5901508de0ccc0e9863706ee2f2c25b8425202a11bc2c485ad0032257c092807d210218dc1bb8bcb096e109480a846f0b1200642d6895f024a05a403d8863156a006c1998a95155a1c8412790b092bf18dc1bb8bcb08de406455a446f8c6e2f2c25b84250032109c237846d06ee108480a83330cda390c2c485a912be42ec85f8863024a05a43ac875b20c640024afcbcb096e18dc21290151c8616a41bb85890032109c236845f217e049403e81690c56257c84050bf979612dc31b90151c8616a403090bd86ee4062673cce71ae542ee5908617202d42e67f49018a16f186c1fb50b5807600dc29e50b39dfa0ce281ec27f207942be2aa8a2ea02b40545e585790cda40fc85690af18fd42c674a805b0cda257c37287510ea60fdc21380bb08da11bc34780ff03de0ba47e25015a02a2f2a857c5e30bce0052856c5d30bae0052855c59913e942a619a827307e5429e14c83f6a14b0a8418683f097972f2c205907ca14702fc274428783be0a1a850cfd50eb1427e3ac8bed213b15545154ba98a0a2ea284dca7d21330bc417989bea12f134c270873ca0fb170c454903f00292f2e5e58b0720fa41fa5e5cb0706662f2c84b858097970ccc5838c7d0c6e2f2c736888ca12f12ac7785093a0fe15fc607833d045e08d4030814b212e424c7f65097916a42443ad50959796420283fd07f0b0d424e0bc80a29f7f1bd43d68fbea12300dc01c82eb05de0b9c45f4db98d0636e2847cf9d0eb54236699888aa1171374270866a845708ac0da4ccd8f6e3332844ca1f071227e26dcc6851b713f267e481d920613f267e48012a10f28bc2a68a3ca10b1b9c7cd50839cbe01e4840c6a3207e1c1283fc3310d5141f631b8376a0f7148451e507983d60b8283bc6d90cb541d650f838113f141ce534859914a941068208a64960f18dc583507195d22f12837c81f16c2309a836c95b0eea3ff450989d51bde2802835cc43140941863ad82ff20c141a66218a16a0cf1dd47fe89d5174a2802825cffd20962752832c0d11d01418e1758104a0c3310c4e1505f8ba2160280fd01f0aba153c513505d80de3a04173505b941e02544f25059814200da6b9cd731425415e5088599141141565068385143d403e1c48a009f6f3edc45b4f879f0e1a925dfcbbf184e28448078a089153124c45450039e02400a717c037007238ba829c9e905f228926b2cd651441414612a837aa09f124c2e98580a0071a9463290030e09009e5118a1b004e285a826c32702be043a122c717048a1c426cfc32d1b3e0ca2812c767204908a600881190451412e1a88a00996b050465a4e35829638d2824c05b023201dc11c504793062612822c5991471410e510838113f5027604e8036960f2e441bb8b070b0141062cc8a52a07f1a8c13f86a8a07b09ec335503b85de0bf44d0503994162a844fb42298452018281bca0d0bea27e281aca770eb52c1e5c8842506ee017402f8b06926f004c49b503393f6279417782c0a0630044009888ca05f1dd43b38a0a84531bfc11486a4823f047c03a502d930e277a815ca01071227aa814c1911c65409e4de8d3313a940961a4832ca0473c04352422d845a1aa2583c587160e005c74a4d63822a047c6b180609c5334343ad4bbf944a285c50d8fc3177d36e66dc8e290d29358e6b180749d233124748502185c60b8401b81e51d01407e4d4854d134d4076508838d13f93fee508838514453efe14c873c925f004409243339f7e24bc20586a90f2e2a54199858902f63fea80dc9f705de278280cc22f0d51405e2f28536925f24bc80ac6371721404e3cb822f0d4a1aa42498704a02305dc7404fbf8c6e3efa7f2cc431fca290a807cbc91409350e3b38ffd1a863022806c2f316a13fbe00c84951fdd402e0ae8a12a01316a403050078a0a29027fbc07d1fed40161428798a00706d403b50018aae151c4d44ffb89c200527dfc92f1ff615e47df817b1722006c4c580149ff73fec4974fff82ee05cc05180749a87350c1934ffd86920d0c4eb4ffb86ee2e4400c8fee9ff3282c40f8a1c9e830a147a04ff780fe0f0a7faca570a9629027f7c589028605cc092492f8c6e24bc1bb86a90666161a497c637125d3ede0088fee925f3edc4974ff394ce3fc65468a6a9f7727dc17a89ae925f0ddc7dd8fbf125e262c2c0492f86ee24bc2c34fef80f21d642a685591186174445d4fed8022136473641a3834606a27f5cfd90eb53fa6255840b083d3f9e5088a6d139e164c4f34fe5940a3f8e04a89da9fc30aac1a083289fbf27a47eecde3136d3f6e03f83b8926f24dc3ac4fd993fe0bbc4f44fd79d02036c21f803a94ff004400e4a7594ea29fa7eacc431fa7))))) (q (q (q (ReplayFast.packedGroup 6 0x3de5d6866d01ee427a18fc0cf006d03de5d68b0706d61b9c347903901ee44dc0a6814f004a1a943518c290af20b2c18f871f1f723a3207bc68f160e0dac07b913700ba050c0a790fd16760c7a89bcb07210a0daa871c56908e940e63478bad06d619b40738ff38eb21d6c5f68a6f213217948714ef38f2a3bcc2c44d938bca158c85a80cf219d2eb61b586e71759051601e83190ac605125f1c22f226e2ab445c48638cda2f72209d0531fe50dae43184130d261a441b58be30cda1d4c4f0903914ba296c3a989e11b262acc50e513f8aae2fb44d6513d86021d6a89dc9df0ab6267a89cc9d505fa268a89bc22f1ce544d64d9855314a934a63b58d1f1a5144ce09180789a3f1dac68f4d93863200f42d387b5033215945c290b11b26174c2eb8c311f1a3a02898c23506753aee2df8ebaa25f44bc5599068a25f310c4ed512d943e0be44f150bd85c240d2244c485091211327dac553136d33766218a4286d7218c530836b10c62f8e5f18a509027295c2ad89b486d7218c20986930d22204c1b588c1975e28ea1b5ca5f0ec6296c52e86d90cda23043c4875b11b22f943ac8cdd13c2406c17e836a99bb19b466e894a918319b446089e11f6a40e65ee89ae9f6b387c80d875a918319b446088d917ca33747bdc7591297155c4d748c18626157c2e88a5b14ba1b6452f83c519b60dfc7da8f7b207214dc4a58439086a2fbc4604f7b862617441ac8f7b066e42e485e82ca9f6b336c0b3837f0626157c291894d131217ec2b78199007a387c08289f72072034c1c98359066e173c7da84bf1d013ed614a8199007a041c1f8839b1f693d6e0ec8f5aa2570bbc5db481390c6104c40990e994b629745f48a5090e30964438481390c619b487488129f93310c51d48139f92218c336881313c144a617c899e9f93218c52d84130f76218c348866d1f92297452f8a1d14161b648378c430b1628ec2af862308c614da7e4c4130f76218c34886930cda310c51d855f1ef614dc6ae8463086a433c311862b02d616a40cd8fc9221542f608d80b89ef707040de9009217a2af444641b18a123dec3e040f7839206c407b512797da29626afc17b1abd3ab614c86eb1d5922ee00a88baa24b3bf41cd83f6a2470c4c0e082169c5f0c345f7894b1c5d44861a082f9079d447e4ea880d13ad44761cc90eea23743143ac511985420c4c3db81f707e52ad635d8ab4a22f155450a50578ee2261c82b5115804a44540094f2980363ca288ac6eb204530b63db888e8827218c61684128b431684359511385de277a888c68f213d443e18c819907f5443624a88d4a21742d40678538a213283440f8a1ea20f280c40f8a14985b1a3c516866d185944162468e5ea2071234880c14d00c13afe85c8ebf002143fe24a80251be2117a87ec0611cba43ee0a682caa1f31b5c66d40f781ee123435440f781ee018255ac361053a08bc0e0825e833b2ad414f819ca1ef397c63e90f5891a3bf2879c495218143c671189d4a1df3bf477850ed810602141ea4d9b8022366a25ec48d09f212f2209c8630cda104c875cbed14a1104e4e4866d082643a662185d1147521be43784eaa08f411c873c5511309257e657895ea1cb32b455a50e393ea36ec4d64fe5860e10e421a8f3b1fc942fe85f89eca1c300cc018865883af2ad40eb44138eb21d6c62185410aae0bcc51d89af1a7227da1aac3550825437e1268c28a1bb1edc86dc199170543661af8782a1af13f42af8622a1ab0e6419a50d3886a00ea863cf3b05c543162aa8a02a04f0bfc180899c851727ec4dd828b13d9400e2a68a828b47168c2d087dc9fcb252c8104d3f8b12050c6cc48b5819a00da431c755116a43140e9866d10c61a3469f902702ba3f942e886330c72431c80150278cda1a348135003a006433e29f84670a71218e45a866d219e1d6457b8fd50ba2218a801c0db01ba00dc80184931f663a22868c1430b11433e33687590eb6155486648638a8214dc69c8539039e255c2c085890b52218a866c9d905de27ba862c7552189230603a88c100ee0c1c82e50cb8232160a6ecc13b1bb1431645a86890d1619b486290a0a1930d241558326a18b34fc813815d1c3e43146f289b8a18b1d6c853c2fb0606267a84ac55513dd424e4de82f313d5074e31a81d2916b18cc45a508d9dfa3d12128c35b04a20cd2841c7b907f542068408a32992f325c5d250818b3228aa80ac5e91da1404e519842b14813fb6379873c916b1d4445a4fb7875a0eac00948b58eaa405433688b51f6642042bc849520261e5c0bd8fed002642343468fb6a0273ecc84084950af212348499094916b4054336875b0666431c80986392106124c86288b500ea01dc01b80391f39404e09190b9157a16248098797091a124c03090a70021431e24a840f0d46137c84050c59cbe08dc0da84930d4a0a0c38250c396c61e2a860c435081d42fe70f89a4a17b160c2c0811b0912018285cc123157a348c19b85892012053c25685b6a16318a4238862695372a6c03c5015a02a1a24345866d0eaa42c42f390a0a16300946f88015211b004c008908d1b09429e0bb814d01454056344866d202a428245bc013002a0044461854d116d427680481d6a02b1a2460c8541213a08bc0eb9009202942760128aad089214da438c79710e140262d29008a0c7158476d5015804a) (ReplayFast.packedGroup 6 0x38fe2058e3e8a2709742895085855616643b38dd5181133c618c8cf0815b02b42cd8e00a0fb0be469a50499506288281aca8313c9009635a8024a0431e8c17186f50de641927edcde313693eb66f189ac9ee330245a08d269daf40fc76b48d391a6419a7b5c42909ca11ca76ec7ef026d36d66da8136827f0bb46bb40b98dae2f2204fc09f027e02e276bc9670d513b3625d84b30e8139a60ae8a0c9ca3416c5354e3d850207ca6ffca690db229b2369c6d31369374e25d86d49b73004c53f4ccb835e00e2497c50513851e4e79d90208d2714e429b81cf08951a462d284850b0118e62a387608af7417c76e844b8b023b5c2c443df8f521e72116c0b300e908a669a8a16841701f47ed41f1876a1e8a092c301133d036606c80f7024a1d44349412581b21d4406c80f706d61a4409287a70b4e42c46ff86fd0dfe24bc2c1412581b20dac33681250f5215ea092c36b024a1bfc37e80d90ea607c42c185810d36082c53b8bfe8417082c63280111d0238f417487930f05082e2528171041d07c606c836b0cda1dec2bd41d38f521e62092c0d906d61e643d1877b0ef22a642c18e75154e1294352848d0452408c092419f8f5e2e1a06cc1f107be074c07b836b0cda082c34b822d0c721d540cf86ff01b21bfc2258e2908e31ebc728444b9886230a1bacd990d3616a46dc422d8dfa124c23490090b0108566178a328417067c1b583df0c6619b40f8868d0eaa332c37f8ecd1cd2074c238844b120e08b435086391ba61e743d7837504be085410590bc845b1624116811e9ba70ea41db903488e311c45908dd3039e16242c081711dbb185c5924dd38a7e42ec6e94ecd98ca3a048478d84833f0dac1ef863319961d540f887a30d461e5c0cf849506d61e643d780f70cda3b347b590349d9b248481188e700222acc00e4ccb8dfa332a734d0091b4a16026dcc1150b0934fe0ca86248c3b137c76e41f18c3a0f7c0e9836b0cda1bf437f89270d1a18e463f80d9a1e6433c740817101b2037401b858903e21a840da4cbd960e125473a8d3f1e51187649380f70cda31fc30e84391cd232f2493c66d213d18761b587990f7e31dc7668471074e433c6dc4469892623521efc36b01ee1a441ef861d0d2619b449384690dfa1d643ad854120020bac01e8fad0f3a0a146c98f7103320ee2818c3a9202f00548184fad8f3a0a1453ccf61076e40c2234c4690f39249e1ef879906d5188624989268c3b0f7c1b5866d0af715ec3ac4469850a11c48678a891dba3a021efc36b07be1ebc53c80f70d2619b423486ff0f261d643ad854105d61874800862120d23b9462189f09277392477288e68c434174068820e8c3b14e474080dd06f3034c7e2424f955e093c1bc446986d60f7c3d78a7901ee1a4c348866d0f4611a43ac875b0a824004175803d1ee218743108e750b0211341bb893a9ee3364c0828c31076a3a026c9c16d02ee0412234c0f70d221a4c1b5866d1f5a157c8798471219e405c0388e8108d209dc1da875b1f8a0bac53b8d93037a085a1efc0f714f21a441b583df0dfe19b43ac873114de3dc486743df81ee29e41ef469d891a1a721efc7bf0d221a4c1b5866d0f460e9c1d483df1d02433a7c3c3a7075222f2789c29b07e11c3e0b582e287bf1efc1d487931e260f7c1f2870f0eb13b361d384711d0124ee2a08ecd20011c3e2a0870f127529e607b836b0dfa124c53c8927175b12ec2c04a7989260dac37e86a28da7290469389e681ef03dc344836b0cda1d4436985e50baa22de53c87588da703dc5d6836b0d1219b437386b50da643fc3528025046e3e1c7df88b70eb13efe1d990b900e93e1e5588db8975b0dac83e85d501ee1a242f585e92092257e37386b512be2eb435290231f0e0d1c7df8238a1034104884492f82d204f4497507d86d62bcc824c0f70d120dac33687ab213d40e63b390c89ffb124c7fe90d1154d405635b87969ffb32bc0124b5986861d9c46388451cee2d641934e4b86fe1e7a32cc54714810b4632c82d10fcd1ca61da879a8af7150453790170bca3a0c29c44718bca05dc0b98589219e3a1a07bc36b0dce03dc3938729195e15ec23885d50b5224de0cb862888e30dac23884bd0cda1e642f48e4b126d3fce18c83f8926f004400a893698530ec467d807692273ff44894b19821e2c641474125a09204925d6caf30bd213fa4afc05d00be4212210c49520f903de07b868f06d6257c3d2866d213e1b9c2ea879881ef0dac34a80f7175a1b9c3d68471222a30a47948263202a1e6c1d3842098531b9c3d68471222a0d1c27982630f360e9c00a8420975b2eac1b540f781ee19b4714495f81ee1d5a210c011084103de1b586e70cda2eb407b8727097a31fa38fca332102441a25ec5e50f3103de5d6836b0dce19b42bd87ad08e2445488880f688e30ea42f5879e81ef0dac5d6857b066603dc34a84bd03ee11c44af803f1756016c79486e70e3e1a924afc05b062a02dc0c9903888e315ec19980f70d2a12f41b587ad175a1b9c336895f08c611c480b8c7e8e3f3a3438f457b8cda2eb42bd8731a27e1d6238fc36b0e3e1e6c63b8ce90e62438a2bdcbad0cda44441b5869501ce2eb43368ff281ef2eb41b587530dce03dc58387ad0af61a9435185790f3e30a474650398f5a223c16583f5039230a61d491148af70e7c3cf857b1545)) (q (ReplayFast.packedGroup 6 0x1c7c3ac875d0ce6192417c8a7723ba46b238fcb930eb21d745eb887f0ce219cc17888c70e3e478c8ed51e5950a27e28ceca8513d5030e53787bf1bee46743ac866f1322255448a8a55147e288450789fb208629a404882f1055e1d9c06151e3a156207a80ad01514fa478c3a88a72a3c7179463f4f5f85d63d7c6864d0f82ae1ffa53ec5e514de343c4bf86ff0eb21d7433690990cc607ac53e51e185fe1d72687c5e514de17ac2f48d0f0f7e2f3c60c91709a1f179453787590cda39543a98d0e828f0fcc1fc8efd03ee09740a3837aa3bf28744df8297038a088410c803d03be46528eecd3517ae0bc48ec91db030626f44d191c513d5476e4e789b5238a27f28ecc9c7135a47144fa51d7943e2f5c17882ff136227e48e289caa0cf166483351d594a619c451551d3a342296a334c6870cd147468d28a2f0cea298a8e7c4e91471473603d807f22e232028e5ca710eb946be39691aea393398c3ad51c783c63bb210dc03d04354716188803d22850a1e14b8286a38700f46c751c180fa124c7445193a3261e8a260d03b0982267a8dfca83124146f60e18218a3770c6466a519ba33628328dcc2ef13f1128e251849d0c0546de21b840e8f3f0e9c37f879e9ac739d42c08583091a04546578d62a36b31dc3cc83a90f7d46ce73a8583089205c457151b1a34a1d628d7c2730d4946b63aa91a0a35744b43ae51a98d5a1e5a8cec921233a37dc4fc51a786160b8a8d2c66f0ce228c28d1c29d038208825e3c4e5178d46863388a2ca33319bc8cc519f853a088412d873aa33b2a1450f519b93c60d2453251998cea28ba8cbc3a900e54656782875c8c6b19d4516425f85360fc4100825e866718d419951938f320e9c3df519193920bcc4fb4e4d8f5a3932816d02d1411248e0c68922a31f07847b7518d886e11ca8c5c1e3054d45362f485eb002944261a8914ca1fb442463290fca3131ab47a04e558df639528c3c6f90c4146166808c68a307125474451818df61aaa8bfc06f007600aa5cecb9d00252ff63b18bfd0f1145f6511838913f945ee26e84e10cc145e613c82750cc509fe13d827f0cc545de11786bb0d4945d632f873a99af017466b517389261be45675171a2d201c45448662a2df05348988ebea2db00e401d8666a2d7005400991469d7716fc5ae8eba9f4728ec5308fa3172545a63338c650cc1459e37c88e4a2cb136c26b8660a2c7198c26f8666a2c31b5c43e4a9b9536106403c515f992a1b228aec33f22b71d8c3c68b61192521f63b1887ca2b30a8c12582550669455e12d81caa2ab1ad46f85153845e366435451518a0a27c2861c7632185453e02c83d0a29b0aa41768db088bf117c09090b9181e01d222fc07b00fa117a8a5c39f0f39452605582c48fbf24344a689890fbd451e01d80370a7d4516632874ea2870a5c8a0c1df043d42068408a64a27f03747405137852e087a891c2a906a20e241768d77118e20bc44290b10ee9444613d82810669403e23d84790962140a695c2d51a56403a884c06f054d389e1d58e26976f0bb45db51078386190a87fc537039e160287ec279043d43ce12e837c96db03545b644278972109a871c03700720b925f3cbe70f1536c66d88774a1a31b5c7324fbf8c9a2f22736c3af17dd16ae28285aa913f2b040098fc71f7d1b5636a8dd3113d22e673688b8a1772b040ad8fbf12410ab6156800897ab01bc7408bd51c913bce77986aa8f830aa417690bb0f8130a61d98fbe958330a40918ac09f7f0484607807b0bd6117c7df50c987620ecc473445f892a117a614c6ff046a30a424a86aa9dbb2c1c6e94dc187621bfc3a747c18ec60aa41c482ed1db9151624a823700e9127e3b3876b14d90ace110821d04ea07ca048c5430c6218bc3a48743068616643ba88cb119e21e4440889717622c2c5e185451b8235843018091093e00220c1c5430b3214143b3881f1196233c43c88810fde225c5858bb1178637041ff82b30562060430287c103061fdc0574d7b8f6e0a6435a86eb0e71257e37f87ad05321ad46bd895ea17b0c447af50bb955637ca469c7490e860ad42a1859920ce234c45288cb004621e444084050a512d065a087709b7f0e9c6df40c1936e03044ff50b18a2e0b02854c6b50f2d405680a8e2a9ffb12d42814d5b8536070c678408b8156356c04582c49f8310740304cbf8aca13f465f4b4989f22d221a6c34b06993e763c28fc09b0f0c8c6c34d43856a350a7a8ce811f39399e17f891a9b470ed47a84b3786c6399a25ec6f7097a2f3c59b87990bde01c4335807304fa1aac3cb84af1d09260e4c18da289931da4264434d8ece0d324afc02512bd3afe0918ebe977f1e145df4aab80622aaa723c0851c8d101601984049a870aac6a14f9d80de3e726c5c7531aad010e3c28042885f10bc6c54793860e1e4a7e6c39b21513e460b88fcc9ea31c0c7a84ab98d3e2ae2762c7b71d892e062f68b8089cf150c2734ead8c2a3ab21bac5d706e93b662f48ffc97370e8c5cd455d8aba3e4257fc76915fd36861858da09d1f16347474ec38bca3b625d4c7b71d8515162a28ba898531bfc61444718bc211c2847c29b2245409615590249fdf3fbc73a4b538ece2d4a7c6c30d1f19375e2b08dd69ecf176c7b348778ac621da6b7c1eb1add339e1918ce694eb0ad453a4fc38f0a3f0a72dc1691cb5) (q (ReplayFast.packedGroup 6 0x16dc0a68ea71ea60f7c57b8953177603f21efc1dd1c2d074e061807301ee0d9c0e983df1fde11a40bb8ae30892168c29c8541076e0ea48ca43df8ea201cc0618469183603dc1b38a7307be037461b853887bf11a40618c1b14e601cc1ef80f706ce12947e285a381a637f2252c46900e6030c3ce80f706ce1dec8d94469818603dc03983671902129425e4367802245aa0e9c1d70d8a08bc1b38e73155a074c63e914683a70ecc7e38015228d01ce0618aa500e61bf40ad849308d21aac7468017238101ce0e98aa514de03dc06180730b463b642fe83a51532314c51e8e07950628fa629ca6f1c9a42e47888a7d1c0e1d542cc8a6f0eb22a0c5408f7118a626ca703ce0720b9314e1878c529c9b14145329041141a248453187670eba1d6461782eb0cee28bc4e587552336278c3ba8f71119626c443c80d1031a14740528c8a9c93043c0d2832c8bfb030c07b85a31db2074c552822d06fe3fbc7dc83b7118622f44438011117624844738767068602442fe82eb21c529e63aa89da8b4703dc53c80730b460ea445d8e4911e61d5476545a394de01cc53c80c301ee40c41a6ca991e223b5454c88f31c9a1d621a5c34b0b460d3285cca8314d140c664086f7232d302e54289fc94f329bc039875517a901ce07b80c300e63b6453c83a515322b7253cc0c301ee01cc0e98a79045b1e8c605879c80e703dc116903100e608b453780c318473a4c54cc7ad184508b65378f6c80e7074c5528a6f01ee030c64086f700e61e641d48fef1d1605b43df8a9916fa198c2238a1d17aa1d748ca82eb14f607741168c8a97ab29dc3ae4a998dee1a0c3428727088e1a9401581b303d9074e0e986fd0186124c54c879883a71d440e980c301ee2f5476ccc810dee0edc03941d38ea2074c37b80c317ab306c56e41d397aa030c0e980f7154a0ee43cc84a58ef612925eac0c30f452a9607b80c3154a3b6416683af02b6117c5ea4ed9954a030c85c8c418dfa3b6462050b9a1720ecc1cf80f714de392454290c8a1771a742db50b9954a030c85c845f01ee3bcc85d815b0f46005400988bb0dce2fa400e477d8dfa1df43cc4aa58ea2030c5378c1b01ee3bcc749477d89262a940eb877d045e1a9a779cc810dee0ecc3cc8073092645cc2348ef2a34f33c40d781f2a33b27c417789daa32727ec17789e4a3070bbc69a517f821e0cb28a6c6ed0f5a1e627b0c3b71ad93d5e50f892117ae0edc6b689b094ff0edc7dc8f6114fd2b4654581e3202a3d5c568501583c63dba6b6c0d1234d0036019802f001a2502575cc4312811e8633a8677138118d652e8677139117a631a8a5c83e3006457540f78bd2030c37f81f101ee1e846b68c7721524054865c55114a11de61578778a02f1544504501581ee1bfc2f480c303e21e846b68c7721523db2712c8c7108a1de26b6ca6f23bd03de06186ff01ee464a3bcc3431ad903de0618ac10dfe1e6407b807b00fe1de481140f79c4a1bfc3d1879904fa03dc3cb4e2580f6460c03b4aeb886a38922f4c0c30bd22bac37a86b50f2e1e8a4b9c2ef0e3f1d544f345e98bd2030c56080d90a4625cc5378aeb0dea1e840f8871f14be282c52889f7143a1d9c1a182f1070217f27b6c75d1e3b27dc6cdc2f114392bae4b980c30dfe464a573ca530cde295253dc2f114f525ce3a8852314de17a406189731d252b765378e9292e71bd406248d39cae3db236ac6ff03e117a6061897300fe01ec5d791708bcb27dc0c1c2f11a8d03de770877d2195030e2f585e90186004c8a680111176179446185b90daa248446988bd01ee39245ea88870122239c3c983a51b0a42446a340918122337c0c140f79242150c009801100de2b744738be9003a03dc80b87590eba19cc1778d9b1b0a0a845734add8a862a12469c0c30bd217ac45d8e8100de179446188d30ea6361466f8add11cd257e6c28aeb1b35234e2f485eb0bca230c2a18e490ea633846c246d5818617a42f58013229a00448bf457f805e1ffa061c6ff0bca030c2bf895f04c61b5451e8a3917d228fa36ac0c30dfe257c1318ac10bca15fc53785b90a0a3c7436a85990eb229cc3aa8a8114fa302484288a5119621e44408b0b080a2e4a36ac5e514de030c469857f12be3c7437f82630da93c7637f82631e23294c5418a5492bf2b042f2857f0186234c1d38a6f0dfe17ac78887ad053203dc4af8c990e72051c17591ca9e231d643ae8ed514e60bbc726c755150129f65078be914191b565348be914c915fe2f28a6f0dfe15fc0f58c190cc515fe0618e4d11a6179453786ff0bd617a43ac875d0cda0bac8b48e5504fe198c6858cf90d4a1aac0f384950afe00ec3aa80b31dc61b52469c7a91b7d030e2f28a6f158217ac2f485b914fa405406180f71e22286c50b8a011446287c282919d13ae234c8424f118bca29bc53e90150b7217a42f58ac1018603dc38f83b51e2228f45bb875913b619cc78e89c29e2317945378a7d202a16e42f485eb1582030c07b871f076a0b3478891d70eb21d74338867305f247648d689d8a3b32f5c8ec91db012247728ebca0919be4206505875513a93c465378a53210241044658b4316ee21e444089b113c62f0c274875d23ae0c2c78e80a5017e3c4238fc71f23bf285c54289f08e3f1c7c50d89ed143e23cc4eb919d8eb21d7433991ad05d6477a38fd19d23ca) (ReplayFast.packedGroup 6 0x30a678a88e498373bb474080cb1ca601d25ddce71205d2b063aa8563152603d418c803d05421a3c40d8cf1035e2dcc0fb81bd038a158c5dd8037082e2a4c01e868f09f22b0423b4bbb838a158c18c803d019a2a4c34784f9158206f40e2847709722a4c150873b043e0a0c0f94bb99ce216345264b73961a087c1f882df03e52c3603f807b052a087c03883f095e70c6401e8cb908f611e40c984b115c707dc7b9806095830c6401e8ac1019e10e421a80d3006e2dcc7404ac1863200f4560821f19e206bc44f8c55019a077c740843314fd227e0f9807f00f6227a560c2a10eaa2a4e5398fc894ff00dc072893f837a076c10e479f86ee1e7a44fc44d003203923cfc4b91d291a4e0bb83c28bab032c0c68c8a8af731a40f18d00894b1354270862a87bf14e40698366842b0d441c48def026e23444188be50fb20afc7078df2833f2f9409b415b93d6261c4e940d98a8e285a039c0730baa036458680d9033e01cc2ea815b15e601cc2ea879f08e20de20adc0d9033e056c03985d51bee12943cc86e706f1056e03985d5183a056c579821485171aec49f8738842b28fc53189fb0a8e2a4a0cfc0d900e6175460e815b042a067c5608dbf177611c42a391be833f37dc0cf415b80e61754590869306ce05dc0b9815a842b0f1403985d5183a2b046fb84a5113e24820adcb2515c616242af81ce81b301cc3d587af0f4e085403e807f09260a2c0ad83b90af603645108a3f0a8e0f7c69a875905f229cc310c75513c90f7e03985d500fe1bf41ef901523c2273206cc21509260a2c039857b0f4e1ebc3d580d9142e151c3108a83143d188603f828b00fa01cc2ea86fd02b60ee41ef90151df61e84850457b80e617542bd40d980e61e9c10a87af0f5629fc310866f051601cc2ea80d902b63fbc3488a831dbe44bc83090010eaa10947ea8aad89e2320a310c21500e61eac3d787a714fe28f410a80730baa1ebc37e86910f4e1eac69a8621225929fe03f828b00fa01cc2ea86fd02b60ee41ef90151df61e8483046218eaa188230bca8314c90a2e24986fd00e61754567909d0b124434899421580e61ebc3d585d5042a1b5430b828b147e288453f83791a6a0be418089e51ada26ca1bcc0151b710a2e10a861700e6175414587af06f2306a30bc0730baa1b54145861701ba0d9a1bcc073042a1ebc44f837892bf3a04037895e913f01cc2ea86d5151a0be41808b591186276c7b089a88bfb1d544b4444b821e367a1bcc0730baa1b541458a3d1a6a3d5c896428b99020ed476c421580e61e9c3d787ab113e08542fe80730f561ebc3d3889f0baa036456086170896125455689fd13da27ac4fc83430cde0de474086ff18ee0dfc03882770516231c40f8e770b161ab42c19023014222fa145c85717720a2a556c0730baa1eac3d787a7113e03645608617089612545568a1f0cde0de474086ff18ee01c413b900d137e2ee654682eb14ee3c1410f8219019e06f401a4aad80e61ebc3d38ac10c2e02fc1788c2918821d9c157838117722ab441c4c4180e61eac3d787a7113e0bc45468a0c98530bc45468a648c2f01cc2ea8b2515c6157c30b8e7508912b065608c2393e22d644fc4ac19582306e50b8a1f16b3151c5414ac185e22a9249dca650cb22a0a10ac0730f561ebc3d3889f042a17f65078a6913f628843b382f10bfa1df669a8a3e842b01cc2ea877d1a6e085461789ee842b01cc3d587af0f4e227c2ea8d37042a30bc50a421580e6175469b8215055e24ea10ac2f1042a01cc2ea8c8106fe1bdc56080730baa34dc49dd0c51509085603985d51a6e1e9c10a477d80e61ebc49d89f113da1ebc3be8d34927701cc3d787a70f56227c2ea893b16b2285c11482eb1e0a42646218c810cda19d48e69171142a3a2c0b6856519a92d661788b59055e2d9669a8a0496b30bc403985d519020dfc37b8aa7140a2b065ac8ee5107219b45b28d02927727f45208aa71445227e03985d515823bcc44f8c29002a0044490801d0cde24ea0cfc0730baa067c25288e69777230c2388a16955b01cc2ea8e24954f151c5424aa59a6a2a3451e4a99937e0c0c4d2477d85e229dc3bcc75513ed1a4e8028b208bfb01cc5078a2113f60abc17885fd10722ee454280bf0c3b150459245fd941e410c463884500e617545078a210ef227ea2f5c18d1fe512962f58c4a87df1bd439443df9db2124c6618bad230d08b6206844681ef3cb448e40c38d961cea039c0c301ee01cc1ef861d045a2c2455391c1023242ea1efc22d01ee030c620434d8cfa1982116c75101ee01cc06181d109261df47618439088a074e57b8e9281ef01cc07b80c306ce074c61483df01b20d341db80dd0f3a08b45a28ae30a721d5c34985fd08ba0b8c174830d07de07bc0be81af022a11a66cc8642869b0f7c0e980c301ee01cc1b384a50d261b1403980c301ee0d9c1ef84a508d20ea41a6477b94ca30244f146939852034c2d18ae3236632f422444a587be074c06180f700e60d9c23483a91532129434986c58aae15444d6469380e6030c07b836707be11a41d48c228bfb15b434944a59852034c2d18ae3236611245838dd31e5111a61ef80c301ee01cc1b381d3185208b47f7817715c614e422485410b4646521efc0c301ee01cc1b381d319021bdc0bb816d02e646d46c08ae30a7216242c1856d091a)))) (q (q (ReplayFast.packedGroup 6 0x96412f8d9316fa197c230919e81e300f406582a106323e2467881dd01e206345d08c5300c2072c0798ccb086e106423b80f50bd60fec0bb814b01f903d63918f7881e70c6405885d481e3017402f84f903961074364917508ed032e18c803d019612d4079868718a63dfc07c806101e20a847c48cf1025201bc0c680fd016603d421b8cca825313e45dd86ef09721cea078c03d01e61a1c18c8c5301e202cc2ea8c85002103c625a80f900c203cc18c803d0d0e3dfc094875501e210dc4464129883a105c44640f181e60c6401e86871efe1d5444680f1007a03cc34385650eaa234c8db40f981e61a1c46040f38ea603c42b184b50aca15040658319007a03cc052875515c6322c0bf818d01f230640e082a110360b1c1ed80a314be11740948b3f22220aca22ec4f9003211742dc8e4308ee113424484df175a1cea22ec75914a228ec52d8a611f42181444a889111022b947df8fa283831d540788a73186d03e6078854118320c6407980a5007a1d540788541038206f422e80f9043d1176065831901e60294645818d096a2b8c01e8039082e119c038843308b9119e078856501960c6407980a5191606340e081ff058e0f6c25a8ae315f60fcc15987b9050613e435c873a87b703c42b1856501962d14159807f05060a0407287a2858f03cc05281c103fe032c18c8c8b096a2b8c3aa80f10a820f6c1f68afb05660a0c64c8e928383032c18c8c8b05960fa467840f985423a4a079c0f10ac615942a080cb01e610a423384610eaa43a415080f9168a1eb462682b281f328ec52885051f4621fc574851d0b32297a079c75501e217cc07c80b3096a12c4079807f0aca15040658319007a0704236821f056633c40d78b45058e03d43dc8bbc8be712d425880f300fe03c42b2854101960c6401e875515c60704236805f09da087c1598cf108ee30540d7879e896b032c18c80b70326322a258c755019600f418c818d01fa01ec07885650a8207042368cf105660b1c1d1892288db0a8487442b3863200f48d3821e81e703c42a08319007a03cc05980110eaa2b8c14a81c1043e319474984f90e7612e423b40f381e21504079868d03831a3c74940f3807a0c6407980f10a8203d43aa8e9281eb0c6401e91a300c20c6401e82a109f2206c23b8417007103c60658319007a040c5c280f5237602cc0c680f10be603cc53f81c1056607042f980cb2376063401e83190d0e1d5462980151a790ace1598d8f08f2403c25891a300c10ace346868f15b90706065803d0632040c05980f1237606342f980f314fe2e1423680cb237600f418c8103016603d407885f3031a03cc53f803b086e103400a8977052a363c159821f0382319413d8061096a1a9a53fc53d086a42d22f9c0f101962da42f980f5007a1a1c21d847b09da0184460c1c1053633c22f9c0cb007a0c6408180b3170a11b42f9875515b917ce18c803d054213cc10f8cf108f606bc219803881e3032c01e8b8501e233fc336868d21d503c606591bb031a00f418c810301662e1407280f321a600f406591bb031a2e1407840f3837a3d6c00940f18a7603962f980730bed032e07888c101a6033c06580e506d603cc07a812701aa0c6401e8a7f15e60a541408217211e06f40308037082e122c8604af39d020f0c21c8359067608bc11b8061006e105c6694a7f874e35e474042c98bda14da07ac319016e064c65c40f19182034c06780f3063200f41648a7f086a11d47c080f3063203c465c819315c503c618c80b701e203d253fc037037a3d6c740843908ea134c6ae42c981ca1a3433682c9033243aa211d08f00c10b2646080e50d1a108c069866d01e60c6401e8cb9016e03d420b809d037a3d6c74090eb0bb20b221b5c07306d52306072868d1181227e1bb8bb90a390dde2838505146d0b2627b847517221892072c0cb01e600f4072807d01a61d54164801b1a910b2607280f30632063465c803d0196034416482b281cb032c0798319007a0394579875506ee3a0421c843314fe005c06681f3043e0a84549437781e62bcc0658319007a0a54678821f037a077c44f80cf086a14d48a340e5819603cc18c803d016602dc0788ac1013a0ddc23c8433086a3a04072829522812b0600d81bd0eaa2dc40098a7f087234f21bbc09d082e07dc030829b16e5032e0798319007a1a1c62980cb1d0210ec579847b0166135459e8b3501c9032e3438319007a3dfc07980cb02ee063403a8cb9086e02dc23d8479096203d60fb8f1300c103ce18c803d15821a1c7bf80f300fa310462581f681e700f418c8ac10d0e314c60d80f301ea158c2b28e8108760ddc0fb8c7718520b2a63bc1f70d0e314c740843b0eaa2e8407280190ea610941fd847709e61ee21bbcac10d0e00f41bb8bba98a7078414a821e9897032c03a84371f0531060798ac10d0e0c6401e8f7f01ea0b2c5868e81019605dc03a83f1086e30a60ff8666977710ec22ec4ed08ed0dde0798ac10eaa306c3438319007a3dfc07a85630aca105c22e84b7006e1754050875306ee0b2c5868e8122c619840ff86ef21050dde1bb8541067e0d6405f85871775306e560868701e60c6460d82cb19e20f641f58bce97772eec52f4c1b95821a1c18c803d1efe30a414a81ff183530a6343821f03c230a41d4817919012eee5dd88cb1102291c52881591475) (ReplayFast.packedGroup 6 0x72655cc2f1469300e2f487588b6701842d9829b221d2d764db82f513fd253e4a7861e8e6b14fc29c843d0ad9187e7dd875c80f314345ae40778d0a0a8410c407580ea01e403b801c89ff407c3ac418b8d3619820c1cdb90dca1a140c18d5d13fe3994512873703161a8c2ce8d810f862a120c1c18b14b235744ff84ff0f66060c51244ff83161ef46dc8685054217540c58d5d13fe1b9439d866109a213fc0788d81136e339452145d58dca1ae439d84a90d45062e34286e51ba6062c2ea86b909f61cea2eacdd303161a144bf8db90ba9185608a85868bab1b9439d86190c2213d400e8d630ba9062e6ae89ff0f6e289417886850e6a1cb414e82971956185430f8d7500c2062c0ca801d136e2d9c6018a429aeb0a5c34286e515be198410486a30956122c8b2847d003a111c0b5853899570a5c14e86e51aea01846f48cab003937a637286850cc601f414e86e51aea018414b8d5d13fe2894178868503ba082435184ad0956122c330875d0a82189423e8dc9088d35d614e86850dca01746f48d750d4537a614b801d1986017434285d49ba735744ff86851ba60a8414b8a2505e237a400e8b671bfb34d45214de98dca1a146f486629be71ae427d87369bd335746e982a1052e0a7434281dd040e08244ff8a25150a1b946f486a30e6e12a46ba4de98a8232bc397818b0c5618b46e48179029a03f48004d759aea2df26e9c6850dca1ce46dcc6b514c136d677e839d07ed0da66ba8abf12de3bf41ce83689aeb36947424d73833215948dd4d5d83c61a1456f48358ede296453f8fa510f220d26a4c6f10dde007269ec6290c4e13f42b54d2f9b9214fa681c7b515da0fd2673c07f00fa1be477d4cd58dde1eb460e8bab09b2422c7838abe99a710ec6774ccb8d0a07b265ec3f507f232d48284c8584960a92641c30b06891e4e2b2803d0f252b664258ad911dd2d762e28b5d109531de0c78624819f10d40674c67944a01cc50c4c4b876a0edc8e3801c97b326943aa82fd13ad068601e8d3901aa2f640b781a0988305ec2d14c29a02a0ef40f18a8b151205dc1724c1b80e6306c35286a31d1a017c7424c1b80e61afc3608e851d1a1aaa2f7c5ef0bda00725dcc02f00620b5c4984bad8f1209c43c64b8f8b220dfc0af83f50aee0cfc3f888cf1c312c3e18c8b0e96e7152c3024b6f93fe39044f84b69876e007258fc20b0f3613843ce4af380fe0f02577cae51092382256ec5bd10192486251851a91872bec0ae48bf85f204da445c7e30c091e4e27e868f08f50de6150868f18e50076008801c83ff23bc2e28d2e80770e2417682a903fd00462a08013002a004401d8e810a76151c461403589fa11d200ec75d003a2b74473401d8eb219b417580150026004401a806f003a2484541867306f22bbc445401d8cda0bac00a8013002200d4740806f0f26222c7c4821d003a38e46c282ef160622fa3c9c0150026004468482f31b0a1e4c45f4add802a004c008875d150a0bfc17c895f117d2b062af8b1e819f158c01e831701a6033c560803a94ff1664536498f81a6033c5ce803691a714d40bc9168918314dc8bd916902f214ea45ecde919f922ee5a58d8101a63cca1deca8b0886078c3409163202a319c8b683bd16de44fa45cc55b0a0e16343ae8e6f0a39066e311862b0292066a446c4df08f5102e289814f096e102c71d806090d3108445c47d180e627cc50c8a4b0dce098a3cfc98100e62662391c8c715d21d942838e190ee23a8c28d465f8b7e16ec4ff807313e517ce2ac87608bab2df43728e850d4516167778e80896b13640e044b1a15627f2244c5bf16722b645c9446d9aea01cc1bb44698dca1ce2233cd7319ce40aa230c34f14bd11764f98389143110c62c88a22885b45e45c743e59d4229b46ff878887b7077c4cb42c79a4610b419b42c3931e40ac3c5425f9ce229342c68a5684b734e417282e30bba176403841ff86a236d20e0c17901c9001e3e888690a0a358429487ff000e10c207acd5b1f8100e601e831918a603d42a085630aca00e207ac47b1b2610dc791403981ea00f418c8c53019607fc12d806f031a00e414d8cf104b20fea01cc0cb03fe072c67883d9007a0c64629825b00de0e7411c8177031a03f4052817302f60ea407a81e301e2097c01c814d086e198446984770dae16142088d0506fe01440e08ae90eba0bbc8a8851e84bf02940b9817b06fe018405d801904be3b843ab425f8dae197c469847709722e443c1858514a234140e08ae9113d096e10f821d0536072a0ffc1ff075245c20ffcd5b049a00f4094831918a6096c775839d00ea07fc0798061083a11a212dcd5b049a00f409480f10632314c12d8477082210740308039043a07fc3a8839d117a22ec46183791e7e16645d885bf0e1100e603780f30071096e1268319007a197c544821f043a0e7414d81fe849b2cf454583a3151107fe0db80f5007a04a41bf831918a6032c74883c3031a05dc07e80a500ea02c4030875106f60fec0ff863d00a23dbc36b8e95091a34140e08ae9105e0b0c177889f13e9070646b878f1fb21d7207ac0f1007a0c6462980cb07c60f9410f8cf100de364c0bb839d0752159407e89670f7203d43a881ca825310dc07cc41908ed03d602d81c301763b1c23b865f1dc103c601e831918a60a847c48cf100de0634078825b049a)) (q (ReplayFast.packedGroup 6 0x26f40ae83a51b120e944e385230a96042c4e78f071821042e28685bb0eda163c6cb8c0911962314440884902b2042c2bb419d80da27141a389c713720bf44ce8d0d1a160bac1cc83451386152c2dd850d033a38144e7858f066221fc25c43318eca231c42e87750aee0cfc0848338833b0d1c4e38d0b1a1a0e6417589b905fa26741a289c30a960334610819d20f23154170801d1a9207a48488441183219820cec2eb1a1626e417e899d1a1a0e646108235046e3434685839900da03341a389b905fa267417590911396271c4e283451386152c0f782e70dbe02fc06889d10be2338c00e8769138213cc21981ff0dae1244271406d868e26e417e899d1a1a342c175807302ba26f41cc8c21068e01cc6858d0d137205744de8399019a06740368f45023632bc1ec406d833a0d1c4e3807313a2342c68689b902ba26f41cc82eb05fa26741a289c30b7e152c066833f06ba3bf41af89cf00da0cc464988c5119e2b9444b87591792182433686d709ca0fac36489c887d71cec1f587368663123435680730b02161c2e185f709c20cc4353406d93720bf41778347138e01cc4e88d0b1a1a05744de839905d626741a289c30a960d7c4e78efd033a0be44b2892900da235c463833f00e6274464986ad091a41fa036c7630b7e2f2459c8bad00b20e5c4288801101e01b40c284cb026a220404b419d868e271c03989d11a1634344dc815d137a0e6417582fd133a0d144e185bf0a96033417789651252162c0ce89cf0ec623b419f877511962314467892f10f222045728b13112e142c6b08bad1a1e1812476cd0d068e01cc0ae89bd1a160e6412880cd033a271c19a88c911da12dc5f6866d0c861d5a476cd0d1a160d1c039815d223a26f2128c4bb0a2609420cec7b303390f6663e8421212103361a389c705d6342c68689b905fa2674476807307b205744de83451386152c4e68a83139641e462a8c1505c2007406681e917e6270454d89c891db26e41ec8345138e27144e185bb0a9626e41ec88ed15b2273c690815d137a0d7c64f4d218f52304462a8ced9d961e6a64fc081109a396c610c0cd05c52b6646588950b1e1d943028775181205fc19f884d137923b62a58881097334840ac4347937234341758d0b05fa0bbc1a387b70f5e274404a89bd07b226740cc884d06b63bf41ae8c55182a0b8406684b9024e402482782e1228a007225cc33d036609ec0f79091003a3cd4220848709de382427184b919d921361f8849b04960cd224dcf0905c10d1e4ce819913720d1c1ec83f907ea095478482e107b30e941cc89d106f702544de4347933a066424d85df139e162c78a884d003a13d41ec80bf01aa270c1bd805f00b60a7c2da83fb07f201cc19f851306fe27448b0834686f7151c2ef89cf2012271447683f5067e053c70c837b1196220447784e913a216e43798e1c91db0dfc1d28ad913a1177e7648c5a87b326740cc8f15109a007427a849b0b1626e44e783d907ea0fec1bf83a507320a7c4e889bd1f86402460489c5118a2b94425878d138616e483143d9939e26740cc8f15109a007427a849b0b160cfc28985df06fe0e941ec89d122c23ef22efc14f133a06642ef83f8909b267424d81990746034479183f507f2053c2efc2551099126e0cc8f1513723ca424d801d074603441fa83f904aa177c2b2895301fa052c426cc1506f5177e0cc8e331e1d126e4e7819911da259427a8ef30c5a18a44e085410ac216e42e985df138624bc4e289d11d4216446108889119623642bb85750eea2d3c4258bad0936057c4264c2190f2220428d8c21193d3ca60cc8f151e46007427a862909b213847948d030d9a1a8a764c3711d913ca635b878307b2425a791c1990746340c2d784fb1d6218a278ac2991f153bae5c384711dd53c1e13186f303820b8a779c1990aca18b2776c7b50f053bae2ef801c988f36a46fb8c47003934564ed8d150b7e01cc4f44ee1943629646138a089dbf05ec0724ed985461cea05ac0b500e9116e22d8f9e8bc3177c2f04ecb89c203922f0c5e100393b1e26e8ec382f2007275fc1e30d0a4612753c3111ea93a8e37486eb00393a366d285c29b9f373c3b84af380fa2bca745c6a509b61aa2667c6f9199d39de35286ab095e125a739c17b003939c61868b3e91eb0eac47a4e6f80fa01fc1df4e5386760cd40b983c09c9b1b647204e4387660ec400e4e3b8dfa0072128c33704a2050c0304abd9cea2af403a43e587ca299271ccc8d058d151611b833a83af009435a915522ee1a8c352801d1f36151455e81d7029a3afa712c6e1071e1e2a49bc7b7126d385e1d483a70039383e153807b21f9374e2218c7b8a6e1764469c53b11a614da460c5571365043636290011ba6150429d853702f217442ec810d003a037c37d8dae821b3d3c4608687200215046e9853b01b614dc0bc8c7b021a005c707903d1e6a1a92707c01d03da422a704cf350d46243c243801c918315046e988c1200131ee3418de88cd719fc6f4410da00215046e9853b0a6e05e47a7866b007e37a433f810d097231ea086c01902f210943a9847509a63cd40864de9a2f645a2335c017200215046e9853b0a6e05e479a86610cd61a1c0f08dc912ad374e800843d1e9d062e2578e85031536e651585bd146936060bc8c309aeb1be437d801c9ac73a3413e8ce5873a) (q (ReplayFast.packedGroup 6 0x28bc2858dc71bf6329c01e87ff0a4228f42b18bde86eb19bc89383750cde1ee40da86ad0892127c1bf844705d60c640ae8fd0893f1b643c588d7118e2a0c2a8902c88931b64337904b0ee631b44628ae515061e242ff8ee0888f1ab40c9814707ea0a2419f8c6e86eb19bc7e5423394a6154c4d8415ba0123a32009c01300e6056c35e86b50eee06d46cc86ad04660dd45348a63141e28fc7d785470eaa39444f2898705f20bf415588cb144226cc44087ef032e1d6432491a50a5a159405f91ba86eb08cc175801302b61af435a87771b321b043568375141a299451e85050a8e1d646178677145e272c3aa8a812356261c17e8197119626c443c88810aca46ec65c80bf014a14b428f84290822100a1bac073201206d4337837500e633721bac66f0d5a111c1ba846a888f1b6433788cd118a22c45728a830e221e242a0900109ca16e469f43758cde41ac35689870cde310c53c42338026056c35a8aa50ef9004e36090091b32417c2e880130b06125408cc11900e9079e3aa89e8836b127c4ad8a108027056c36090090eee01cc6cc86bf0d7a1ad482f85d1209e369434f8583002604f428087bb036a17442c1801b00e61d540f288230ac243fc29b862508ca3e4417583191ca2079c5468a6683cf079c48d89bc83cf02544e989b9201a278a0f2c5390a7e157c22441b583ca18f40da415b82b608cc249869b06ea004c0f386330cc50dd611986c11b4908ce0ad80170d8240243bb905f04660dd4355896f088e01f42e98e88888f006c77f437582b61be41ba8012846708cc8c0415b8d8240240ad80751cea42b424a91810c6609fa0adc6bd00e61b0480487771b321ab400c81190b06413c2c385b90ba2175c34d801d0eaa18cc8b48ea50852111c0ad89e7163b29048c189fc82b72c742a38d3517260bac7ec8a771a1621fc4408c53118e236401e815b0bea44e258ec9db148627c4502838d0692456a3bbcc9f0eaa366408d80730eee17442eb85d3003a23d458e8a431fb234d258ecc9f0eee175c2e98d9902361b04804801d0b0e1afc8988efd11ea17443aa86bd0b7236244f38a751a1d1dde69080730d7a1ad43aa8c9f0b72366435f86ad0eee2c748ad8a6b1f2629645f6866f0cee1d7453389d11fb238c48294b1d80e616e43568b1d196a3f643b1878d11ae231c5a78853222612c265ac5b9023601cc356908d196a414c5bf8b638ec61e342c58b62963b046c6b28b1c9c132dfc898801c9acb05ec19f9131003a2c2454347779b32046c1bf8b1d0d6a1d5464f85b90d7a01cc69086ad0eee23144678ae5112e35944f289e913be1d8c2cc855117da38ac3c447778ee6324c3bb8a7f06c9359635a86bf1b321d5464f85b90d7a01cc690812b0d5a38246b28a6b14b22fa45334d658ec6324c4628ae50f1235943ad8d4715cd359617c82ef1aca447476a4e0986fe16e472d87631926232c46288cf11022b9444b87890dae382272dc0731f261d7468482eb1fb231a44e84e099bc61d8c3c48bad1c12255452a90730aa22ddc3028d6700b21f8a704d047185e1b6c70485990aa22fb4715c70b0c0538263228de3129228ac6d58a6f150e28e48e782ef02c6001a6f5cc0f1e7a2b3a6c4c6ad0d3e0cf419d837f22b934863aa86bd193e366435f8a571a42279a670cce113f9348608d88f313fa423465a8a2316120be4687cd35148132d608d88f5003a32c41d6814f067a1a7c30a4c9f9b32046c3608c9f0016151264fcd9902362bc436086bd157a327c03a851322dd327e55e84930b12050c0918061133601d2589c5050a8e2c4a085c5650ac629540858a3e987f10648c64bbd833215943124b6ba2ce00723a6c55f16d51b0e3a685510a3902861cc8e0501020d7c7e683f307ea32d4642824b00c22cfc5f780a100ea396c36190e508412d3617082751dd5095e25d83f507e6052412b8060913f148c2fd85bb169a3e9a310cf4b1ef1042e310854b0bf6148c1e280e714d22ef40398a4b113e16ec43f8d610eba02fc1758c3f13f62d1459f810b13c92ef62fd862120e6318453485231f5e113c2a580e7132225545358fa70f722fb43ae82eb187e27ec64f8875118a224428e877516e6029415d833f02fe27945de82cb07ea032c13b8f16993f2b945ad8b1317921e345d68b930a42058c3268006987f0bcc17789cd01962792310c6211462273433c8c3e8c43327c31089fb1cf6152c3ac866d049a17a2310c54b0eb21d742f482ef0c41327e5188a630ce230fa12dc0d504b5318653487651d322d360398a4a8217042c507419f833e143a445c5bf10ea2ba443c8ae51626224c09a8c61175a222a44fca4b14d229542c78991122a2ba4391889e857f2d3415f4c458886234a610c36d07e130460bd91708cbf27d432f89f09673110c3304b1f8766007217bc5db0f31085615482f704292b66142801c953717b476846fd8dfa1bfc00e492f84fa36bc116918091db2f3c37b8c1d02f6039458f898b09ba2f02407c5af15d917de62283fa899737ac26583ef16d117c650c8385140d028e0518074899738ac2f0826c89731e6c0bd879881af284c15589e8806f035c01b43d9884a11ca1d3c28304ea1ce21a3c4e111a50cc60cc87b707f506761f78eea82b3144c1fd40cd85320e9c1fc406d868e26e417e899d05de0be46868d0b05d6033403689c5033a) (ReplayFast.packedGroup 6 0x27ac505855f153a28343aa8b6b13a93386187825a96d71d6c6f18673134626f4188825a910f0d4470c46d596d635e465e85db0a6e14e474187ab141e19bc67089eb01ba1b544434ce18f5e3b945004cbd8c7a3f4464fc2f1197a28025b5c5410abe158c31e8b2313452cd670b85ef0f392a765b58c9f068f2cd421e83471539327e64f8a0f16d6257c31e856313460bd45ab4c9f9aaa2daa4afc43d12bd2dae5b58c9f16ca32f616682ef05ea424c4ea80cb134532d650587552306275264fca050a8e2a145004b6b940a2dac4f58a050a8e31bc4de8d09210131be0f18e7b061a3402588c4d91dbd03860bb80e08b97172c5884c6d942627ac47b8971126a2804233819e98bf27ac12d863c97c7066418783f8958b1a3c6264997932e132e50881b500e6251a1dcc4cb0dce1adc562879709720ee2266c4cd04ce1fa25abc75d151a2f8c50648618c1a36f40ef8dc8827304e41e582bb06ad13ae20a886109d505ae15087ad074a2d146108b5702d63c0a610c3a5061a0fca5f0c2a109fa1a3c5f04be3a02e155c4d18b8f087a34dc2ec8de9002219b434386fb1b5e424c3ad4b8f8bba034c5604369814a028a005c785036a151c2828b6b0c7a27ac1bf800b097e172c2178789141a1b5c36d875d0eb2283c175866d05162df46f982e120f201841b488868017002c5b583c512e224d45f1884e80171e140da850516d6173469a8b2705d6054c1bf8a110c7a27ac4ea913905f606644de8b8f07ea0fe465e8f8d003a281c12a85d300152f8e1bf8785036a2dac31e8bad0b7217145038d3505d6282c3aa913903320fd41fc8cbd04aa002a5eccf2703c61a146804b6b940234d417c90808c7b2a4450489eb16d618f459385511656275231ed08113461dbc15a863d0ead19063408b9a8c7b15443ae875905f219b45008c551736283453e86710542280c67891c5007a18f43208f5109e6317c23b4b9b849a39ea5b5c9bd1fa20bec8404b278eaa282a391cae90e460d3a548ca11132f1d44505426384c63154790899694ff0c442b181a094f300f418889838d0e39548c549738bc21e724afc55f18f5044601b81110145256e3b18982833f0bb40cf44898a861222434c07310d124ee0398be291b7153459348cd8ed63892458cf5f14ed22b637b88e490e709e48d748658dca33ca091c0731f25045e37b86a280eb045c03a4111822201d208ec11d00e9036e06d8074816302c403a40b3816601d205dc12300e9006600c80ba824f00640934017802e049a06fc01701bd038600b80e0908326ac70c89b48fe710c450c47138872158c29e4711837e085c10c868d00811c2e546875b0ce627320acc6bd0d6a29a4532866f02b20a96511875b05f21c7a0acc6b50d7a29a4532866f1f961af435a870b14d2299433782a70d82366435f819702b21ebc85c85570aaa26d41528a3287cb0c4c61042a5854a1d6c4b989fc854b15845ef80d51b42305401e8fe682b3065c5348a650cde210475081591506155c4da8a65108237fc536819714d21ab42b082a50c4e18b42dc84e5115a0f92152c37f0a26050c0a683f707ea1fcc18c82a5203905666ff8a6d14d219bc35690b90f16155c2aa88db136a28cc458875b0e221c4c17584e505120564779484190e636a47c3481180fe01ec07286d48e171af435a870a8fff1ebc6fb8eea8e1724ec5344633807a2a422ffca4d14ae16ec520452d830a2044432450193ba025450342a5854a09cc859449fa2fa29b2226c01b0899112637f85e0888f251c3b84375814a16aa182ca7f14b10a9e3aa80f2828b39545b540f386ea01cc35e86b500261ddc0da8d9902561b0435f86ad01e627944f489e713be2754496896902ba214c2cc85511a8e391446288cf15ca225c5f68c2f1b8e329c6fd89d90fd221040a2899f007a0a9c4e98a8515421f8c385860a854f0bac0fa82cd03c60c1472a83c5054d05160fa8bd705ea275c4e98ce703c639545cd895e81e701cc00986bd0d6a0dd43bb81b50d821afc0798a6d14ae3f9c2a88e4519c22a2c59e8e5509be00747ed8a8b0852078c1888c29148212241bf8ea681e7004c1ba877701e6282480b8b771a8e2fb46848a0105d60bbc33689bd089227aa079c6bd00e6004c1ba86c10d7e0574722844701e61b143ae8759165640ec17c867503c62f644d38e5517362daa079c6bf0d821af41ba80730026057472286b501e6150457b8a6f007a36ac21e86f9201d03ce1ba80730d7a004c0ae84470d7e1b0472286ad0eee06d435a9057119e225c4628ae51b321d743ac82eb05de0be433a8145089227fc17782eb089227d48558dc71ace03ca0a2c9ed142a2cf40f1803d22c6383a079cca705f20bbc17580e702561124866893119ce00f43f18c531b2e007432f80f301a60512224c24d18d1111e35f86c10d7a391400986b514aa154c479855116ee26cc4fd8a21049a078c8b18e551d4e00721bac0730d7a1ad40098777036a366435f86ad06ea25544c88a6914d629545318a0f13ca41cc728898711e615445bb8bed119623144678de313f628848d2887911022b9444b89b30326042c01e850b1c4a329c6b38bdf0ffe148451f437586ea1b1454189b11656278a1bac1b50d5a039c1ba8a0d14ca299c4a8898d2082294c4f18e6910a615444798bed119623148d589f90cea21e44408ae50326)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xaac6f189610086141428b897d0582387c177896c8087010c4b282ab069216446f18961118e261c35689810b3226144178ae90d9602a416082c505de06dc4b689891c3e2c9c4be86430a8e354a365c76705562214463898700ca018c02288450d96201c412810f035a4092365c767055622144b2891f11c6011c4178349102e377c61e8bb305de25d44b686cb0f9218c42bc46cb8c5e15e64c486411319010e46385910f3e261c0328063008a2114417876706920aac17d8043058240e45a980a90a2e043c4428809104e06b2234c2990f6e066419883f90a263d02199c60d1c360d120f3ca6101bf079c06f833300e634d45218e1f165a26da0f3c073066603ca06fc07301be0dac6db807301be299c1998ff100e6079c03989ff01be299c199858b1bc6351c4db8a5920121b2c23481b70c8634d452185d10ac214dc5928409063e034c88a44698d9601cc3e98c7914261d743388df1004a45dc0918547146a00746068c411485037e039833301be03ce6a38a5881bf01cc07983330eaa11a44e88d95146a037c6fe446980e61d544f48de3136e169480483330d02070c15386431a6a290c4af85611ba6107a079c75500e63f7c0398cab13a23ccc78b8469201603cc37281d70af21a8a234d0090f6e0a7c36584689e6701cc199891b14d532ae34080731e6629ac5cd90091ab632aa799c07303053c8e05e8019116a0b8a199c0730eaa27a479082eb0ea22c9c8298fd905fa26dc62a82a706660a847918f330e7612cc2db814f0292050c1f88cbd099e134c2c44f338eaa01cc82989e906663f6417e89b71e5331547514f23854240243db91bd1cca33146324333854e01cc3aa89e905fa26dc7ec90531e422c9c3a882eb1736402419991069e430bec4e84d5193fe0bcc4e84333866601cc6a890091c3e070c6ad829b1486086451a8c4303c619c45334d51896e10440398a6d173616dc150814f02920fc465e8399142620d406a8bdf0bc635445cb4f178cfa0daa787c02522aa00741ce8cb108bd3c26342836a9e0f0e6c81f8f03891a43ba5cdca611e0629ac52c8bed1a8e2fa4336867714ce27443aa8b9b1fb13c0e5128f030eba0be47864f038aa22962158c2b10fcd3c060f182188c2b053c0a58615092a028a77fd07920ca0b8a775c5d70b053b862b08bcc9d93006c7644d89861a25dc1718d77197a362429f4edf96c2130a62bc4f7083a11f2273cc570a8610443018f6b17250ab646e889711b2220443c8c570a862c2c27383ff0a160ab42284ed591a61a92768c1911b693b3e55785449d931a9435484db092d0cd619a83ad07560072757c07f00f617e2625cc4b1e4d3a665c9907110fd3a3605980a2967f2cfc0448f449c1328642c78a2292c703541a28e61046e3edc3898f3d12c5346e37286a4959702d4051496b9c120484565435386a625ac68d4e898a9a46c273ac687173d126e1d2830f03322f8c1fa8255093539162278c678aaa300a5a5c5bb0b7e319a215c42b1429234e13f8eaf0e75037e21e8dab0cfe199c6f081b31696234c69b853f1046037c0bb86f702ba0cf400548d3969619fc8bd88d30a8246525a5cb4b0ac6391272dcb4b0ac610f4722cdab0cfe034c29b84e11e9938ae2f087229c4b267c5eb89d69c1f2db44304dff8b2a1f826fbc285202137ce3cc87290bc12dc60c8801c963f03546a08b4b12a51c8e58f879c819f16443914011886a10e401e8541019e040c08280b3031e06f45b88010927f00f449f84fd0aca32fc23e8409016622d40814bcd8bba2f321c5c38b229d2f7e2b1803d238a2f7c0c68d3919fe00726f4c7b70542371e27e8ece9b5f1eac6278da58bc21e626c4c4dd09ae1602332cbc11672036c33281eb1a5d325e286858f192e14a26bcc7ad1fd935de2f385e3003901de0de80769acb0c446794d3f8a7614dc0698de8931f110c222898e9a43352439d4cf381aa2c0a673c5651c651fae2e687ea997b0e841d1801c996b3cec6414c9f8f6e07dc1fa83f3032e2dee14f80608ddb1eb43768b7a98db31b40b8801698db41640b88126974f1ebc5d34c5f9a020b825abc56119c12c9e340836a801742040058a03164e19b43388679141a26f40058a030aaa1d745bb82ef140231bc4f54b278016446a1cac2ef05520e5254ec7ad0dce1e6c3cc86a309b2385a507cf0101b5265e3728adf051625ba45fc6850542399439d87b70b391b561c488be8017002c336875b0eb20bac64f85411886155c5028c5f134518f62e4838b0f19002e8408a91056a1dbc3ab8a9d141a1b544cb863d164e283c3b782b51426281483e8a010f6e2d5c462800b1a6a16e486d913896af2a7450686d5140a18f4593907d1402151c15a8a131a6a1d6489c856519cd002e572878d2306002a507ca0516b2283a593c63d0daa28145058cb50eaa27ac4ea854716ee1ffc5004aab8f5e0f6c775463d8daa2814504863d0a96327c3ae46d5997a2a7450686d5132e157c5938b571416284c50082cd11ee25c43aa875113aa28446368aab22452d5e5938c9f059a157c54e8a0d0daa284c50587550ea227547488a1116ae231c3ad8ce78cde19cc50789bd0f6e13f415087410d5a1b245a781970b1638ca5abcc9f0abe265c36a8a131aee1d6c6f18b5706fe19cc4d18a0f137a2dae0cc87b7161d2c9e2af8b6b05d6317c593913896d7) (ReplayFast.packedGroup 6 0x20bc1a482ab1e420b0408589d1037200841a58043118e1d9c4c38dd90ee900161c18003056a07d4002806900aa414c3594069800a07d41c18003021600840218845118e1d9c1a482ab0646296457089870eea091c253826880ab0e0c1a5800314d60a8415a87b700aa0bac17e8fd9136e1f3465e8069047501561c18003105e0d2415582c100d60e0c1a5800314d629843458349021606dc41782ab0582026451a80a50f6e0a8400281f50042010c4228ae903320c645b5823b04320dfc038903902ee069411f8101037615042b0881908da01543f240ab8a821d7a04cc2a10d1e33c4035c0ab136d01a63458a60800b0e0c1a5800314d6211441788c70ece0d2415582b50eea216c0988ca314b20ca417e90531fb20dfc3e689b68007231c3b3800503ea0d540014005918e1d9c1a480010eea20bc15a8d0d0a2e1c62001c8c70002261c3b383490eea129c08582470042010c42282ab0f9e209c404888500d20e441c28939058a000c0028e4880d3231c3b383490eea042c422903916a606942b98002800306b41e2810b036e211441788c70ece0d2415582b50eea0af4000859f0b2a04c4651851706520bac036837f05421f843e58a451e120d146788241147228ac8ea8ca08003231c4c3876706921dd4253810b048e0084021884505561f3c3f288091052142426381f5104e221400082c5000600140d28327065a0e4408740038216231c4c382470ece0d243ba84a7008600843f288290f9e202442282ab1b3e0264087806b02be3462000c76706460004034800312922b8422545098216008446389870ece0d243ba84a7048e010c3e788090fba0af40d6884505560ad43db81990a2e209c359888500da2c3c1bf903916a6069404c8573021e01a428442bd918e261c3b383490eea129c0d6810b00420d2c021882f05560ad44aa8593058a292c6d98a5506aa1acc41382bd110a40cc70f8fae835b0d2c0d6836b9bc626ca0d6c8c70ece0d240d687750b323eb2120c30d1e0106b61b58241105e231c3b383490ede0c8c3ba8517035a1c6665186b2835b1edc15a82eb207606b403646b38ece0aac021810b0042231c1a48775130e129c4138885105e42c228bc10b118e261c123876706921dd425380210696010c417851686d7042c010834b008620bc46387670692261c3ba84a7048e0dac28bc2fb19461aca1b5c863124a26741628f0913550b1608588c7130e091c3b383490eea129c010804311c637fa120c241021600841a58043118e1d9c1a489870eea129c12382c510c626ac2ca86b2858b1ab4661836a848313d43db88c7130e1ab437487368477066409d8330835b0a8465e83f9188206446f4801d0082450a09dc4f5198a1cfc66385130e31042e41782ab06920b1400f834b0086231c3b389870eea129c09d86b3105e0aac1a482c5118e1d9c3ba813b108a261c120832d01262cbc0af8591021e201428c91490b320dfc11d8517035a042c61e838300861dbc15a82fb17660bbc036868b0fc21fcc4d68841134a00946bd815b00391fce1bf87670ede0c8c40187cd144a1fcc49c90bf1aba369c50b842f20a9200e2cc837f0ece1dbc52c89491aba369c8208ee9085e41123f0c2b505f601b417789f513da2dac81d47cd85421f2e3db8be28e4b00dc00e4517905e0aac1a482c5118e1d9c28b8774835b20bc1558349058a231c3b387750a2e1d9c1558885118e261c4178349058a1dd409d84a70216007c61e834b0706010c42282b5129a298435982fb20360904597806d1aba0cb452d80930c6218bc3e587cd101220a470c81ac82170d2c52e834b069220bc61e82fd13660bbc4fd8bb314420aac16288c70ece0e0c3b7877506460ad472880a505d641cc74181991bae2c9c51f810b146231bc7448a628217042c65c434b9ba20d2a134c7cf0fca209c4048819105222140dd8269013223ea1a5c7e10042231c4c3876706921dd425387250086211441782ab06aa0d2c3f2880310422064134881705820bec0dd800511f706948264817918e1d9c1aa83490eea261c42282ab0a2e02a4442810f02be205a3f0c8c70ece0d241c18775130e129c3928043108a20bc15582b5187a0b1417582fb003e04ec03687cf0fca1f8440488290a2e02a4442881706fe06b44ae8fd918d223ec53341ad871e0e440d6917e902f40e45a988170359238e463876706921dd42ca8987094e010c42282ab123e38ea1c1c043108a20bc463876706921dbc15580731aa6238c4c38775094e392c56d8ad30582328c12387cf0fca202440c88290fe63a0c13480930706377c087438380d60e0c68ccd1920713a0e70c8a4a9bbf15cc442891b1bbd09a63b3834905560ca481282691a31392e3b383490eea1dbc17c87f29c77209c4424e1b8f5e36fc70d4db78f5e1bdc3e948e391c636dc70dc7af0fa611c471d4db791c61ebc6df4d53918e1d9c1a489870d5a238c3d5884505561b9c35282231aa6392c1934d5391c61eac46389870dce17848d4879a99573a0c29b4c4187e63e540a34c118dce1a92403c7ab100d303635a8cc4964b1a2c732495f8d160a841868220923f15cc28881a52049238e463876700e61dbc1a4825f0ee9209e1238f2f1bbd20968bd8c10902f01ac087480788e23a8c3e9cdbf1b491b2e3428e648087231c6048591130216644c2882f0692)) (q (ReplayFast.packedGroup 6 0x26342ab89611cb606ea04cc0010eb5025e04180cc810f307c3164083834a02644b2868b010e025c000806700ca018c0248045008e34d43ae897d0aaa155c4bc8961197e10f44c98083057b0a841bc82830565021e0438979000220ea043c09912ca021c4c68ad712fa000469a4269817e2b02043c2bd034a020e04c896504d21a3c4ba84fd0106021a162c7b1010a0ee2041c00101322594041885910ae21545f288c715ca1d743ad8541058a26643d58c4d010a17844b88b1b0c450b164c4809712da0e2466d864f0a1e17f2042c7ab1b5e313c3798e2a8107025c4b68001010a020c1ea8cfd06fe0e244b889990f56313c4b94269932219bc13442bd80020af45468990857b02644b281cb12c2000459641cb8542072a066c0cd132109a61348974851b1b345764269812e3b944b641cb8632206a066c001151901d603a8060812f00043ae81bb019a072c04b8975000202644b280d51c3e26047708dbd0b72176c2ec8999003a1da485e837f1a5a43b20e5c097013225944c281cb0a82156c2ac854b12c225e44be83110341025e04b81ca84cb066418685650d1a35cc01e8cb91ab6034462b806102960534586801d09e233fc5de40978376025c0d2c1a51309025e0318065008e019c022804904ca02644b2830d1852264c134809912ca2fbc04b896905c60b8477480db01ba077c6e48961003a10fc29b855f0aba25e2134c265000202644b28cbd151a264434582a10f6e3032132c0470092018c0328067008a1f7a11fc4dd1979025e04b81cb80021d720dcc30903c63c9c3438d00834b00046a34097812e03362ab8960812f06ec04c89650612383c8734001800225d417c8264800300044c880cd130a06944b482ef12da08fc5f640018002021e6b48994800306944b482ef12da0bf44b080cd130a0bac0dc89990ec600042df897d1c4216644b88349039500060668985034a25a417e896105de25b40dc8999012e020c04380010c11025e04c89650ab209a4347897880031d8c066898505de25b417e8961078a0bac04c896500ce01940318049008a011c44a8893112222040008ae512e21e343c48e311c420e5c4c9897d10a2152c40087590c9a025a134c09912ca152c2ac897d17be25e20e5c083010e1dd446788970aa2182a0dcc09912ca0a8404180870f0a1eb45c38c210f3e16e419f858f0eca2fd43ba40cd85d602644b281b9039625b417782f505e225a44b08975033209a415087b716d6042c1bf833f03ee0dbc1ac84fb132a03344cc828b0c5216e40bd915b23120f0a145c58b0976305c43e40cd89f61edc06683a90bc2007431484bb1af109a604c8965019625e45f889908397072c4b082fd04cb06944b4424783223a8a120c68b168d072e0dc81a512d20be44ba81cb13221d6411fc09912ca19bc2bc41cb85d606e40d2896905f225d404c896505421edc5b58cbd183208ea0dcc2eb013225940dc897506020bc417c896112da25a470781bb8a8e25f20dcc1b90aaa25e20dcc09912ca06e44b682ef05ea25a406589608373151c4be809912ca155c4b0803d1a8102660318065008e019c02280490132264c339875903760c0c4b082ff12ea0bcc4b682fb037225a20ddc06300ca011c0338045009202645a88992837315444c285470aaa25f46d08978813302640d2c7551311026604c81a5132102660dc8d69013207d437281bb0396262435a86430c762df413f86a3152a06cc255845b1d0a1cec4698f0f053e08e20e5c1bb037202640fa806700ca018c0248045008e1f7c37286b50c862df454a845b07d6234a0ddc06700ca018c0248045008e06b43ef41b980ce01940318049008a011c3ef81f5119206944c881ad8d6a346a0d2cc8912d1056e37286b70d4a1a8c39c8737051609cc26784a90546007457680610f06050c55b89968133011c024806300ca019c02287df0cfe25e433685fd05f63962021c265051900860d2806903ce3c2c4f4802114c206fc5938643115206e46f185c3136e3fa46788d5b0542056c5cd40219e1627a47ee806903ce10840108a43063e3c2c4f481a51b1227fc7ec88f30eba187452c40218132010c5098f0b13d2001443f81a500d2079c2108523035a06ec3368a610c86104407a8835004228d20ddc5230eb23fac65087c3116a35cc51a41ad8842046411f85830b72428c051409983ce01a445480431e1627a40d284211dae123404c8b9b035a3cfc3cb82950482072c0308119037608fc2c185d1148632cc4db831907f200843078cb91469026603480431dae123478581a5013209060e18a60813327a403481e70842018408c823f1bc626dc04c875d1fb222d4051423f81623f720ddc19703263ed452c41b9a04633dc79f41a593a2069453586771a663c320d6c11f1dd506964e880690086284c0d286e50d4a3c2c4f4815d1a661edc3368996834b2744533867301321d62098c1910c363a8c7de410b862a0cc204cc1230aa215542ab8a59146a43744db4043808601a61538a608087010c87b8e5f1e0e0e742498f3e8087010c0348b9a8087026403590090176010c87a896a81330d6c49d406b892a108480c900880d3298406f802522aa010c79f848d073a43ba02ac29b00c1010e72f88688043290c2a68b27056a1d643ae8b2b185e19c48298fd9136e29ac533824d0f9900161c18003000a) (q (ReplayFast.packedGroup 6 0x352478c427585f607120ebcaeb001a25443ad82f306060bec17f8931124a24b449c80d5196a183403f844503d234bc6b8909e837710f46d5867f0e02199c796916880671a1c21e85631a7d00be3d7819d093500b63cd87990f2e17ba006c1bb001a2504016895d006609240174031861e0e941a2402f80622494016895d001a25040dd8939005e0bc417f893112523d9c4a48a7f127a066e3388c9a805f00bc6a38948805f24e40188925006600344a0802d12ba06ec2ed8f67010a24c449a8381005d00c6019802d12ba06ec0eb8cb7129200344a0802d12ba00cc7738275127206ec016895d0066075c0738073128a00344a0837f006224c41db83af076a24d42f7801d03a225646c3894909ea307c0cd403184ea039c16680311292156c8ca4031837600b44ae803303ae09d400689410bb6021449a802f805e0ee44ac402f805e00c416c8be510b220e44638939103e2a141a1858b0a8220cc1e84275837600b44ae8033001a2504124c6e704e9075e07382f505fa0c041818931125a24e4494819d02d500ce016895d001a25044aa866f006624940d089390eb62a0c17a855b1262242c4a441a186022a32019c02d12ba00344a0803312521c2c17d82ff05e624b449c8c13126100ce4aa8033127a19bc00689410ac600b44ae81bb0eb60bac0eb893101aa3d9c29c81a112ee17ba0ebc75b1dca0bbc49c80cb125900ce4aa802d12ba06ec006894117e625247b38931151a0bac4aa866f001a2504016895d037600c401982ef05e224b449c81d7126a0abc124865b0dae09d66d48e170f3509264aa802d12ba06ec0068941006200bc4508c3b05b60dfc5f98b211291075e1ac914b1f9a17ba016c275126200b44aa8a8d05de0bc417982f5125a24e44948925019630bc49e402d805a075a11fc755049100b613a8931005a25246a382ef047d00b613a8931037600c4017834b005a19b43398929129a07f41a982d917ca236435a87510e6e43e44ac435386fe0e245b5893883fb24c417781c4805b06ec018802f005a20f475b89350eb60bac17782f105e624b449c892906b22bd2016c1bb006200b401987d50f22196c4a686d70d6a1cf439b82890d1624a417981fc869709d40dd84e509f613f449e8671069624c4018802f107a3adc49a8ee50eb624e417782f303323bf4496888f12510d2e338802d006621ac2aa8458865317646de427584ea24f433883290eb109d6194800d1282075c06a856306a61d3413a8af9125218cc0c7834b00390d561888b6c86a7075c00689410ac62a3c21c835312520c447748cbd03410d4e19481d7001a250457c82eb05fe0d1465e893886530ca42a889488653075c1948541001a250406a874d06a62f3400e435383ae1504194827506971d6c336866f0ce625548e289288653155449e427585d600344a080d503761d3413a818f0bba041431584650a7909d6006894101aa06ec00e8329190622c47b2827517c50ca665e80711272183419441d7924a075c124cde3125906ee0dd823f925a075e3aa894c837706ec4ae81d70cde25543d587ad1292023c49c41d783ae2b1c49c41d7837625743d689550f5e2fa44a441bb801a25040dd875b0eb20bac17c82fd05de150449c892512620d1469c823f151d06ee0dd88a118761e1400689410cda19bc338867306de25520ddc785001a250401888e1006606ec4aa8383118e20bc124866d0ce219cc49e8929129a1d444ac8005126a0d2c49c87bd06a20d4c70c865d128a1b5c2e881d6869725543c287b7069509260008383105e231c57481bb12aa2384870894d0e861d243a8895906aa0d4c49c87b7129215442cc88530eea146c1248dc286a700043a1835505f237bc54f83530b410e0e0dd8955001a25041c1875b0eb20be417e82ef05f615044a68939124a24c4494868b19c22f7c57b4383907206ec4aa8785001a250433686710ce60dbe49e8929129a1ad43a88de3124a158c1a587b7197e13f449c843916620be400e8bcd17710d2e6f1892512921ef46a38bdf049f0bbc49841bb806200cc337907680272abc11b824e801b06ec4a6866f12aa004c4a2834b12ba35ac4ac836f0d6a00321b7c76500661eac3d689491272152c2dd8c97038b1d54496400d9ad625640dd894d0ce624a4338893d0cde25541a5895d002625145d787650a46151c006859110fe2ba44638bc50822190c0e2892d174a349c0028939124a24d473282a1073e072c37985eb18c90d2e00989450a1a00bc01985c50a6221fc57488c7129a1d54496834b0ea225621a5c5470ed216443ae834f011b0aec3ba4013802625242a58759002625242a5807312ba00cc01785bf0a5e25344418791110223640468955004a2ebc3388673127a24a43aa892d0eba154c66f82eb05de249449c8931007a0a840e58cbd12be47140d7801d031a03444918c8b02963c8a0ddc52315d5004e0dd895519c624f42a38c430eba19cc494894d002637a4196c75512720ca617c892c8377148c3378aea811b00c401986d9011a19720d2c683085903362a389f0813339bc1df8285125d025e08c80a28107251c3b68a4c80cf151c7e940659a2a277a031c237045e0474089848b00c1012617482e306223852023c68f1cc901160c68eb523750006023804900c6019403380450fbe00043ae80831322026433a8979012e) (ReplayFast.packedGroup 6 0xc9c7f0826b02c2024c097810e82670d0415582f911b2235c46f8831108a1f645d982c10eb60c9c7f083d104860f3c0fd813304c205540498b18834b292c17c83d7011e29143d585db0bc228dc3ae875b0a9a19b451486f509fa0a5c0d289c5093719cc52443d794960f5c0bf82f90eba1d6c2a0808f148a1eac31584fd145219c433c8a49093627121ebc34105f21d6c336888b03a22934002885707ae0a2437a8a371bc6351c4d58a450f563d9a445c9f3122e215c002886b9a9e293237ac2f919be1d7452285410a9a153c3d58a29135613f45c4873f0dea178475e801c90d3378c4d5426d8ea627720e8c26d03a20ed215ec5610ede24143ae875b0aaa19b4514803d006629243378a4b148e13f465f8c57087221a4527886b003a47144f9886f14320af40e5486f800220c45f280570a2a1442435c5610bba034c0c7862501fe05342da486989fa1eac2ed8ac51706063c00e48639a6e28a242dc0731dca27cc3ac875b05d60be418089dd1356383c2a38a3690a3291c0398a60909f26dc2ab84c10eb9213618c80b101f9210633f86f7028a3dbc33083b303ba306a31dcd490c7520f60df86811d51128611a801c89371a143d5871886af1d544a741358ec6225446588d9026a180c3b88775093612841ab474993fa2c8c4da44478e92231c42e8e79088d20d639186b70dce1c843cc4833a04e2a62211c4f509f61edc88c81f7111e05b40cb8071084520a60d686e511a5209e0cc830b06b20e641fa87b71099208637f85ee903f0c64664481d860e13ec27a8cbd193d206e150910e8e5b0fc439683f49033222442e8879112622e240bc7b70d160a848af8e648fcb1f943534809846e31f466b8ec8845b459411648039dbe212a400c18f01a204123fcc01d09ea176483147f380320c7a09fc2a9071204fa3f6c545066e0cec1178d628e47313c54d85ef0e451c066d185ee81ef03dc3f687a281ef1c0438180f700391fb61da84450a873da429f44058a862e4c58584051d1d06063ce8eb119d902be28388cb118a233c43c8849112e14742bb8bd10302024c05744518b7a2b94424878d175a17042bb815f0a61043e087880508a1139e46c84e711b91fa608e83368fcb124c00e44c5898a108443747e389ba0b940bd80708fbf0ebc67d461b8c3629523eec14118d90ea61d485ea8fab34746838a128f9f1a3c27c847c827b03fc09e80a28f9710ec279847a8f930874129821e8f8f1d5452347c59a6a28da3e1c9c51a6a0bec3e0c75513b91e7e347893e8ef3050447a476d9f7a13d427d8ed10039139e43c888109cd1d9e7588eca8e331c6460e47218f362c443514719904a2f3a379c07f00f603920eac44b103a075236acaed1dd91ace0bd8e9e8c67036c730461d80fe1bcc76c461b913e28fa1dac3b516d1183e5b38d491d4a00722fed11f13d1173e4d8854f1479168672e91308b3f398c3ac45958242348c19b861506f9083608080ff041a0c6a2c9c121066e348c2468c0f0c2a01822bfd03b0eb915e605d858689cf225c273457389aa22322adc2ed026e2f94288400d9202290401d89da8003003400086d4855b003415640cf8002033a2a9c00d000223fa09cc00102711336000800d099914c60068001109d067e0068001033d14be006888a800f0034000800680770034000803a8a2f00042bf4009801a0022288c00d00021f020d8c00d0361143e000800d0b9d1426000800d115504de000800d026d0d5e00083568993003400084c88997003428844c7801a391a253c00d0fc5126e006895a88e7003400087f888b700343e24459801a1f22228c00d00022a5a225c00d00021fb2210c001001a1fa21eac0010f8d0ede0068450872f286c5a58a16870713842fc42158002003448089db1386285c520821513e10e0669d89c886df29ec3ad40e185ca038417043538dce37ca1a5d03714cd09d63478472828b1a1c0a240838106132a11fc2750ac608fc065875523922ffc1a341c996aa0722196c27319090b762a38a3e84eb09d411f8a8684eb08fc06582750f6e0d0a13ac23f01960d0c18a834b0ea60d4c27b82dd04ea3bcc25684bb0aca06647c7862b00be0cb41f584730dca33a400d8e94865b0c543a9835309ee3bcc0cc85650c5612b425d86a31d461c840bd83f885bb0c54196875306a613dc0cc85650c563bcc25684bb06b20fd41ce82dd00390d4e2b281f70696066411f80cb062a0d0c27e8e3304ea16d43aa80b706dd0d2e1a990dd06950dbe165810121be3e5c19d4353862a174c2eb801d065a0d2e11f80cb068734d44e1891b147d0cb62b2819909fa11a4719423f847e0bcc3bc42758aca06643db8e331db611a41fa82750bc23fdc0bd85f884eb13f476d8469049f17642ee801c847f032c3aa89c883fb0664673400d801a25320ebc30d18510036006823f124907162ee8d48801b075c494800d12a2093c4aa8c2f127a00cc4a08d35129a071449c864103f9093e0eb8929049e24f42aa875d129a09d419641c585f2071213ac00d12a207f434281e31c1609347538d48849f00344a881d712521a14019803d128234d413a893901960a844968ba1049d09d600689510d0a0be4178892d1262078c59991c51dde41920ebc1d7124a155c4a682750eb9075e0eb8679127a253433b895504ea00344a888bb1a6a250216dcc5505b3)))) (q (q (ReplayFast.packedGroup 6 0x126a118c2bd0cda176412781a5021e14d429983710cca08c45238a4901b619c43398a29138a13f420c827486e30cd43ee833c857b071413cc3eb149907160438a19049e0694087875313ba023c3a78a06834b021c50c817b034a01fc1408279057a17e426d81c4857b09e452581a5021e0af44e28a47010e28648c78a490cde216a15ec0871432399c5254279834a42a4523426d8f8e27720e2c1c51dca27ca0e2c08714320a041d58a07011e2774306913d1355069612781a3948e021c0d28a18821f13841c1810f0892293a087c10f138a021c50c82ff0eb619dc3398a4b148e29240e281a4821f021c08789f308ba21ac2dc86d7010e28643c788df0fb22364418826d1492291c32282f1120a1f040cfc351033e0aa40d1410f9a9e2934136810f149109b61bb808714322a345258a470dd6093c0d240b985f209b2043c7c713ba021c05c8a4b06e2091c13c87b5149a0ddc3ad8677138a378c69a89ab057a28da1c1c2851ce509e605c83e1010e0dc427087c713ba09e451b8eaf07061c1469a82ef05f60bf44f989c507c626aa13cc4ef01720dc4043824f050609e426d8c8f07f113be05c83e1010e0dc427087c713ba06640c889ab0706319417e875b09b7292c33b86750cde27145148ad714910f861b88449010d0dc61b88e1b149d0f5e1878efe86e30dc41f08a4c86e31f1c4ee8371033221a21b8c7b507ae02e404387c706e214041af878318b632b480c84db0fa50dc63e389dd09de0dc443444ef89de1ed460f862689df1ed41eb87850172021c3e389dd05de0bec17e89f3138a26ac7c683710daa18a4277801d197a1c141f1c1e31d4d0f5e05c8a4b0f8e27741f08a4d0f6a0f8c17d82fd138a26ac0cc83710c4e15941eb43e387c229343ae8a470a822e6436843e18172292c1bb83eb0cea19bc5148a491a6e1f12120d0010eb902e604380b907c2090452643e18e361c743db86cd0d9e2bb42d8819707ee18a4123c28502f6138400e424186ee021c05c871b0e3a1edc3ae8541048218b4252862b0a26357c56c83f68173021c05c8a291bd227143e687c713ba02e45148de91a66271205cc0b9148d09061238086818f0a8412040b9810e1d443728a4d14920ddc660408781720f8452580c7149a021c5238817138a1ad41f18a490ce60faa2a6c4fd0d121cda1f1c0b907c2292c0438a47102e27143db87c713ba19f439b84fd07c5121e03186a2810f031c526808707d70ddc3ad40878f8e27741f08a4b010e13f451480b90cf227145b58ca51355021e0638a4d06ee0f8452587b707d6144c52386c9032e021a1f5c3e11496031c52683770f6e2ffc39b40c781720f84525854d0f6e0fac06384870c261cbc1fb40c787d60f8452587b7018d0fae1f08a4b0f6e1f1c4ee8aed0b5e13ec36683eb0e7a19b415083e9138a18b417d80aa8a9b1edc2a68aed0b5e13ec366862907d21cf22a6c7b700ea121c367872f1929121e27d87b717521b5439990b680eb1edc7628783126e1b3a031c235045e018c00e8487092201d21f0cd4f149a0ddc3ea428d949207844e240558f6a2bb468183f3032e015205cc7c713ba0f8405c82ef05f60bf452689f3138a26ac3da8cbd03320a3452583710f86134c278854d0c4d0dc63da85b118b616bc1b885b28f870664779862d0a9b28a42a08bf0851b1ed415084f51f7a0a3440d43e186fe1f1c4ee85fb0f86293c6a78a4d1d420f843ea8a4b09ea13f465e87d3145227cc5038c49000a20e446b839504de1d742a685528fab1c1c3ea43e18fde0f843f347ef8f6e1f9e52587d5951a2924525875b0cea291c5148dab0f890f861f08bff0e7d1f4e1cd8ce48f871ebc3e943e187c21f0c5258a4704ee1f1c4ee8a8d1492250c80a89f30eb619d45148dab230628da3e1c7c713ba0a8427e89c507c7371451443e1948e352c1f0827707c61f0c2f0883e8f871f0c525876f07c209dc1f1837f0f8e27745278ea112862a34524901513e61f5446c8be522561d743e280bf0a82093c29c47d58f1a16e441f47c38faa09dc1278a3705421f0c52340c79d8a031a3eac2a1138a0f841f187c713ba376c31547d185420c4c1f947cd8ce61b9452446f587321bd23dfc3770eb91bd657d8b3718da2a8a2f8c87719690f5e6178a2886ef1f1c05c423b98ea429205cc9dd05fa26ac17789f305f6271417c8a19017203544bb823b04c3093c6de423b948a15445f6866d1aca2924541867114962f7c51440b985de27cc17d89c505f2286451b8547047629141308a491c62281c00288d70eb219b456a8b3d0172293a11dca370a8e0bf44d582ef13e60bec4e282f914320bac11d8a4b1506291c3208a4884771f3415087b7197a2ebc11d429785420cc2130c3770ede097c51b854705de0be43b782611d422a0c3e84261948a28dc2a382f91432098444081fb0eb22a0c5238649149614a435a8a9d1a0909862a382ef05f2232c46c877505760adc70088750fce1d6454186470fa22f2452741fb90f21fbc15c8e00834b1f1417c87c082c3293c3d5872282ab17843df412f9b4208fa087c4e103c61bec76182e8811f023c17c8ab30eba1d6c48d8a490cea271451485471bc628dc01989aa811f069452783230faa0f142f88133184e0d0417c880d162a024c1e7826707a201640478d350aa5024e1a082ab10b2215c41888450582) (ReplayFast.packedGroup 6 0x73405f81f902fe03ac2a089cf136a040407f82111df2028a05ec14b058e43cc19786a480d701cc0da806b091a124c350869b067a0cec3cb87d31bee091c72e801d02da0eb42c1814f19b20d9c237820d014602f411587631c260b9a115c07303cd083603981b517a608ac106876301be1d5a106ca7713ce378c4da8c1f041901ae2c48073036a01ac2708deb0af24024123833d066e08d46bb8a6f0382028c173876300423364512875d01660c044db406b845e0cec12e86a8802b01cc0da849515e2161c0358287002a4432143d0090aa2295a00ac4e1045e406412e83391bda0a1400a40fb80e606d407d8287017503ee2be8073036a08dc35480e3854e297a04bc06b00e606d404b80bb0afa2b3a04bc073036a01ac07d805d029e16a40a691311de2151452b809701c600745798a23116a2d0c4da40fb80e606d407d82371d9d03ee039806b0292288c07d8493161216242e98a57168626d417380a3116a302a07dc073036a007411a8aaf226101ae03981b5050e0dc452084950036162c03981b514da1d143a1814915e2288c2dc806b02f6175c0b7817914ae2d0c19b8595136a144c20586a3081e1b5c21485ab1a6a3aec05282eb05fe27f407e89cf01f61d5401e8c0280d72bc403981b500d6443480483b501c901ae7659009215a01ac117825d050a0ce21b8c495003601cc0da839702922bc42f38d77046a23d481f86ab0a260dc419c439780e606d4143ca5f04eb048408d84950eee454c81f8061133600720a4c073036a05240718b7f0b0e1f4c78140e380e606d414383970fa60e641ce8493161209d44fe80e30b12290453485d31a6a295c1778bf313ce08fc519439780e606d4551833d21de279c11a84ad1bc616244da8d77116a2c72143c073036a125457883b502f21f4c224801482930a1c1f18073036a0e5c3ae8b090fa62a8c0a4875887c70f8c0514449846a40fc25d90b287c701cc0da8287076a1f4c57883e3067a08d46bb43e3850e290403981b501460ed43e98aa31a6a052423543b595e201cc13a85d31f660a9c76e439780e606d40a682e715e2006455187d3048e174c85d42e78cb206d43ae846b029202cc4da87490602288c1cc8aa2829306d44f382f91a120bbc511806d13fa38c40a48a650cde29a2143c073036a161c246896b1dfa39745118b7713cd09d613a8ea082931d0c0da8ea101f63a8c0a4801d04eb009452f40fb9aba299403d83ad0242117c19b8c0f1a4616e42eb81791aee29bc2c986151482170c6578061096e12cc07d8d3517260bac44182e70f22073435186d70cb903ee78484292026241c13a8477014603ec2b44149846a0eac1434079807a1a3c03984fd0aca1784315862308fa052425b85b4804f19b433989bf238a00f41bf85650ac6150447383b514020ebc51284f3072e285c33680790852193423b878f0822236443c8751004d01e65128079004a021a1dac75513ae19b48e285651436150419183bf07c6351a16fc563142e14142b28a1b072e19b4188857b143e1d544eb807d05be0dfc1da83ad144a28043b584890c9a192469442df86220b8a0c3c03d238a1d5416f845d03b611246a681050206061c791444981a2112222ec03d043a0b9c75381bf0893239c63888b485bf471401e8d9311ce3534279892b05be11ec204821d037e22d21f1c2f914ea34341f5912d143a01cc50d8751144638241f143eb95a228721f1ca7500e6021c33682f9143634341758a830ce2288450e8a1514fe00f48e28a1707c60cfc82583af167639b4810817505c6039476384d301f222d21f1c50d0eca1dd446588811efa19240fd41258eba0f8c09289d687c70be459589a487c328045bb89d4849309240e24181874a06043ce83e105c20a0c2f743e18f321ca42f743d580e6021a07bc70101ed0f3625e88ec87073c6c46b4353846a243c0c591808283303c63e814106a50dde0068a1686e31bf47084367829e0df21a9d0f310110cae83d8a52857b2ac46e0801c847b0e1426383cd100a0f5411e832a851b320c1da80d50bda1c4a13cc439003909b63d2883484d30e7c64042499c9e17ba0e2c7a9183906960f18ccf197a39ea0d1c35f0f520e7c8a5879b1d9605d45664087810e291a0b3cda91b7e2cd2043c0871a95058e351859d0e7505860f8831e810f021c1bb8d47148902e63d68248811f2fec70e82350bdd021e0438a19011e02e456389dc81731d4c13c808f8346023c05c866f0cea218c524410f82c6059c274408f811e27cc05c810f0a8e155c51b8dbd1355043e3df886a811f09b40438a1905e2292c0878a4d011e20ec514408f810e28640478a0705e21d7427e87b1017215042a385571856188c51b89ab032a063c3c086b10a720d9c6369130821f021c50c808f140e0bc452580b9120a0a342a38555146e28a40b08389000221bc5f28a4904d22eda05cc10f146e06940438a19149a02e40e2428d810e2a1450c42318f560d4a0e2c10f0f8906961bb8d34821f093c0e28a4d021e292c1bb875b12362a3414684da821f071452683770bb6293c74e80871432043c2dc82bd0cda06944f9845d16be235c46f88c70fb208c41a8826c84631dcc1e786ad051207ae39c86110e7506960e28a4d06ee021c50c81a503d6281c04789dd19061d742ab89aa83d70af412781a504623d8c17489c503d6)) (q (ReplayFast.packedGroup 6 0x38c077cee5143903ae34791c281c713f44f6875b06de3c1406fc68f007a15946c7409785ee025c8d0875a812f366c4f789f123423282045c6e71769012602487ab0dce022c8548da4811701243d58ac28107029407f40498dce1ad4351808300e6022c537809704da30040318bab01be1d5407187a3066e13640e08cd71d0a0d340248bd481c729bc1d78bd481bf1b9c35a809704da022c351801314de11fc03980870f0a1d54236825f01be16e426c80e5196215d419f88890fe221e446787750da5037e70e9194812f025c045808304461b9c03987550ea2002c3d1879904be0dfc02887ad1a86290483e8a22812f022c37386b50d46020c03984d90de638fc4b386430cda1a2484f408b8dce1ad43518083005a037c04b859d011621cc493873a81171b9c35a80830d46022c04b80730bde259c3d180e31c7e007432181770cfa3a1a071c6e70f461ad404186a3011602e426b820b01aa14fa045cab1180208d400e85ef0115037e05c87550d8a049204bc68900e602e42b180970952133c7428e3f0806190c3aa88c8812f158c39d827304960a8c01e847b08fa10e471f408b8922135c18f853e81071ad460840158dda456439d40138026021c75080830eca005437e86ff0dee1b9c1d98a6518c2297c04b801b01be1d544f3808b05d20b8c0f7830d1566288a045c013010e1d947508083002a1bf437b83b314be056404b80df0eaa279c00d80e3136a0bf4532817101ba0cdc520808b11b6106451940e381a20122045c013010e1d947508083002a1bf437b83b314be056404b80df0eaa279c00d8a650dce022c32180eb1c2a1a5c17486df01c6034477e832081d7083c34680d1146615744da408b867e004c04387651d42020c00a86fd0dee0ecc52f8159012e037c3aa89e7003629943738c610cde1b5c3a3874304b2071c07580ef039a080432b82e3113a034406e8ae9105e26d40458a4081df004c04387651d42020c00a86fd01be1b7c48e82eb1a1d03ae10282130dbd037e00980870eca297c3aa80de81c7025c00980151d421bf404387650dee29943738c610cde1b5c3a287430916335c2078471085210d45208ff50bfe30d206fc013010e1d944f38ea1002a1bdc4fe8a650dce31843378c78812f004c04387651d42005437b80830dfa0ecc52f86ff01c6303c19b80eb01be27f404b88210f3a05f43aa80a307da0b1a06fcd23066e0ba417181ef06120c341be82c70221025e00980870eca020c75080150dfa0ecc07183370dee29943738c610cde037c04b40eb8026020c75080150dfa0ecc0718c0f010e1d9452f8eb5136a1d546f189e681c7004c0418ea1002a1bf408e80131d42020c00a86fd0766021c3b28a5f0dee29943738c610cde1d540a084711f95037e17882ef14460d644f340978cb21d7a010c4870d49005600980870eca297c00a8013010e1d940418ea10d4a1a8c11a80211446025c70e89fd05e2037c558801d09ae307c16440df8026021c3b28a410042288c7508083012e387455389fc817b02c4051409780263a8404180150d4a08d42f785e1010e1d94010871f010e1d94520808306ca337c51140218026020c00a86a5046a3a8404b85ef0041025e0098ea101060e7c3d140218026021c3b280831d42005435280210d46018c58089e7046a025c4fe82ef0bc22a1a04bc39f059a387460287ff07ce2e0425a40158026021c3b280831d4200546cc86b502b2318404b835d1b6e09a41b280bd202a1c0437a88111962273c4f38efb0cee0bec2f98a32817b004c75080870eca00540ac8083012e09a46db8d99004237044fe85ef1ef229bc26e80e502262c043ae82ef13cd025e0098ea1010e1d9400a81590d6a318404180970cda19d433b83531466273c420806a812f004c0438765054a0052035c79b02aa1e8a034cbcf02aa3202010c013010e1d940418ea10fbe27f467d839f14460bc4567801b046e39dc26b83b11802005435a815918c2188448d89ce802b004c043876514bd004e03981b50026048401080bb046e00543558c6b18022ae424987d31f6e0f0200ac073036a004c035856f004202ec3b180150242046c06f806880d7004c03981b5004202ec090811b01f6297c034c777220a22a4030801d10e233da010c073036a004c2b78275002b297c3b18850802701cc00980150ec612540f38586802701cc0da806b002644c419b833b0a8a08bc4b5900900d200745848a6f0042025a034c17b02ee162488180a2804301cc0da801312d61d8c0f3401380e606d403580bd0ec6004c0348c00802701cc0da80bd0026008455e876302461d72010c0bd0ec608aa009c073017a1d8c009802120a5004e039806b036a0d6472e8363091a004c34e8578817b01ac03981b501de288c05e830105f20bc44da89e713fa038c0758e8c817b01cc077806b036a02f41b08e5d06c612340098579050e1d72077c06b00e606d41ad8efd091a2b3c2bc8287029102f60358073036a02f447a80e301d6028c0a582c721e60cbc1d687e481d701cc0da806b01c623d445a803701b626d400e8a4116fe153c04b40e3959e303c2498fb6817b288c4f3833f00d601cc0da849f13fa02f407580e3180103ae07580a3017e2edc5f2885907a21d7407789b5063e1962075c073036a1d1c3ad82c1105a20bc41b885705a644ac1e783d10eba) (q (ReplayFast.packedGroup 6 0x41246868a77004a0be417e89a505d629fc5378759143a0b7c0c340f9804a0be417e89a505d629dc68682e502aa471401e821d01a23a042798a1d007a06fc45a843301f1055653f8a6f209100966868a7705d6275c4ef8301133e071c53789db036605540e089d9007a062c012912c83171a1c581818b228616120e0c1c70382276a0e3cd0d14ee275c180899f00a23ba20e0c9df13ae343453b81550336278c5f989e113ca352480a41b39a1a29dc0f1912d036a343453b81e3225a275c180899f0a4629bc012c025206905560aa912d05f206cc0dacce313b106ce89682f90602267c0128be913c9055653b82f90602267c0688d0d05d62c0a0a7c589010d04966ae8a1e80e71a3c0398187143901ce34791c5007a200427e8cbf0f62053c00e402594ee343434791c5007a0bac012812500e6200427e8cbf0f6236140a7c4df1c5901ce4eb8a771a1a009453f893300e505261d682e2824b275c2a080738ea2023a012c9d7024a005482980250aca158c0a489de804b053c00a905313ae29dc03989d5004a17f41c280870b72212c56e89db1b7a277a0a7c01520a6275c0928a771a1a1a3c8e2814f02a901ce00a905313ae04946868a7700e605564ef8a7f02930f1c4ed4073802a414c53b8d0d0d1e471401e82eb0246200427e8cbf0292276c6c2919f086613740aa837f10964274043402580e629dc686868f238a00f417581b30bfa16e469c8065100213f465f8d8508fa10cc3488025084906ce092801311ae053c463906713bd062e0f18e750f9223e4634416f9b9627620a7c14914ee34344eb8301133e048c4ed912d05d6236446b88df10f2231c3ec8ce313b200f42b288011b0a053c00a816d9502310a0a7c4f113ae0c044cf85651a1a00f453b812313b6049417590530d5e33fc556847b082210cc26b814f159e22d408180a50a0a151c28f415594ee0bac67d88b51c72040a0a7c9d713aa412c83683851226162c35686230c4a1eec0bf873b05120f4a0a4ca771a1a275c180899f0246276c89682eb19c6276401e85650d5e20042b98d84824736f412781df024505060cd89d880f31a3c8e287ab00f104964f382f91445048e06a831105c904763b5878c817b185c53440b995ee300a057c31f1575021600989fd21561dc2024c31f0179000e2fa800311ad00b64bb83a1118500560248085005a02e400a878508da01cc12f8013010e1c1c4868a5f14de29444338b77019e224c30286030eba0f2c3ba88cb118a02bc43c88490fee3e142ba886d09461004240411794de167a07dc9e70b1e277a047c75d05f2278200ac049010a02e400a808f01f6039686580e481f70f145288a5b17da46845a18a7f135d03163628a7f15ed023e04780490172005407d81171906031208bc3c50223398c71440fb878a038e84d91c8811f038c047879681c7005402486e70bde1e8c07180fb003a05dc08890cf0d29044637380e3011e02e41e2807302223a1402f84a91db10446373808f0d4503ee00a808f01720f1402486e70872135c26886950d4e1cec125861c81c717bc00a80490b3e150429b40c5a04e4722014cc370a6d005604786e700e600a4600890f002a2ac42f78f25018a3874665802a802b1b9c0478117002a0244336808518fd00560478029121e1b9c600811701720f14016808500e6334c459868319de22b421b8e431c7e3a143f487a30baa335c25480151d8e05bc10482070f9e15a40598c8a812308b43304029811e045c37386a5010a01cc048896f04f606cc02f8e8516fa33bc336868503da22dc2f780290f45024604288b3124e2b7a047c0b9078a021403986bb011e02441e6872703162b7c4b78abe812301cc0248085005a02e404780e314be28ec52d8a0b10ce024452840e3811e1aec35c802d010a02e402486e701c6432c072875701aa311c0398c830c1a1e544b786ab1d0a14fa071c049010a02e474b8a50811f1ae465780b9010a012437380e30e46023c393872b01ca03ec55885ed0a822bdc21c81f107b103ee37382bc81c7021453780b90092038c072ca8513ed038e0428a6f0d5a00b402486e700e6021c70e83af0b72039407188cb11021d7417582e3017e344451d40e5805a012452f40e38026097c3b840c586a62d9c00e408f9c3a023c3bc85ee817302e4016c6b70f4a021437380c5005a1c8205cc0e3175601240428a5101c6012450580b9009201cc04380e50a1a28ea072c085017201240398a5f10ce039404280b914de1b9c3d68049002601cc043858f01f61d64449866d1cc6180c1508f3081f721742bb88c7088e2b84192888481cb02e43d680850dce453466a83c901c9038e0248a1c8117355453740858dce1eac04580850f35022e40382c4810b021404588070f5608c4373820b012e287c04586e70f560bdc40382310416025c4fc80e30bc200740b68a850b9e2e0c84340e38dce1eac73f808b0dce1eac40382310416025c4fc82f104fa01cc043808b0dce1eac17b8a3d0a1a299400987970d561ab423f875d1b9e173c843858b01f5025e0398c1d02f61784038827d005646042068e7681171b9c02482310f56201c0458e430772025c27e80e30cda1cdc39f8a5f141627dc50e86ad05120bc445e40e38dce012411887ab100e022c04b82f701c503ee27e87ab0aca18b431181950bc232bc7a040e38c8a) (ReplayFast.packedGroup 6 0xa842fb860088171304685803d14ee0bac8c989f70cde100c41e89f8880b046c04340fda32603f46e590cc81fb464c5f4901b01fa46e44f140fd8bf6395c2728d0b098200f401282eb0a9620f4202840301f910162a585230bf602fc7cb840b05de197c202440b8a463e5c05f8d15080b358444088951d1e180c2c58086880700f420c83b501e903f601e883d0d1a314c2fd8e5709ca07b428291b7076a018425984ed003a100c0c68ae901fa224c6468e8f010d055e01e8c530a0a039c1e284110eaa113c1ff8d61172602fc214847709ca055c44a8879080601f426a88e4880717ec72b801d0a06063425980fd014a323428e858d010d055e25186030c1210542cd81570a590fbe15a82fb00d90b8e3ac8a8116560b8c4d842e985fa26a2171c2fd150626ca158c2c100dd0a8e83c913f05c502ee05d82ec82e305c4174425380fe01f4377867d1df60d3480a873b08820a8c1298b970c8506c615881b080b7017c02d832087d719f430743e7857a0b1403043e388f6137c6c743d983223522063c7b7018d0f5e09082d105d90f4e27a82c90c51092e12582931ca50f365e5801c879713f461243c98d161edc1508191168e36d21dcc5411c6e3d3a13fc1f709f6418a093c01d173a09fc093427584ea2e5416d860e876b064c42641619a7214e42d18160824f02ec19e4017824e005c05943b38a8234e453743b182420cda1d7c7b321b10a9616d82a500390dd63d089cd0cf228c21b7c36f0342051438389e106ea1a046ab805100d339540344375828a26e4686891a812f1bdc3d38f5d012e2f3a0e8c36f13c205142fd802503422fcc4ec867f1eee344a07cc7a501f207420d0c01506ea277c0a289e51502278c0b689db0bb6275c0d0875b133e36f453b43a194de1d821bac9e3028a17ec0128365951a27920a2ce1b13be154470d89df002a27945f989d906ca0f543ae8a830eb20bac2608d0b13c619b44f0803d107a00cc4ed80650b1a0e840a286f7031a3ad43308c8b08520dd21d0c4190252395c8db4397977600721b2ce1b06ca0dba1bec4c116d6342a1b8ceb500390dbe00a89e486cb0dbc1b289e086df29bc38387590eba19b433b8a8105d60d9e2bd89b886cb0d944ec83a50e0e06ec4f18a810eb22a3489d82eb06890d965f989de86c70ad417e9139000a26d21a9c5071baa3862148c0710c750a063418c5e830f07a462f412583660072039c60d0502320a007c9d7004a29dc68682fd134a0a440128a771a1a049450f89d705fa26940c3800f05d6148c1a98a150d1e00f43c9856509fa11f46c784df086633a4039919f082201e4512836506c6148c06c84311d310d8e2b2803d06c611f21b2c9a509fa159401e868f08fa17141b1c36100c2107450e4361832a0b143124353824a338c50f400f8852003c3c9842b142d061e4eb82fd134a343453b8025030e0a460918a16830f049450f8187142a400c510418793ae0bf44d28a77024a00940c3829104c2285a19cc2c906670a9c0374291943e148c510866f20d109ce2dd82728087010c148432f860e2d3212ec67d04b900866008020833b463c0ce432580b6454a190c56f0b69005e2b78016824f15bc09342f78ade125a043c587010d0bb62c18086823f047c04340bb8176021a08cc119010d0b9e247808685c316b404342df8afa021a08ac115010d046e08d80868243048404342db8bce021a168c5d7010d0b262e98086858f174404342c58b52021a160c5a7010d0af62d28086854f124c04342a58bc6021a145c485010d0a1e24a808684fb1234043427b8ede004c5d242758036110c6f042738b1a1012136c4b3051509a61c4855a80230c5c008425f91360b4212ec6b51051096e3b28dce80731a1c01c425994e23e8a12bc68305b503160628a6e849b1274275424785f21f82118c30b066508b63b4863c84570c2c3cf42238d1e2f7a09cc01f0271067680a862082d706740b541ff8f6a177a07ac68d01e903c634380f080471da40ff400980460022109c3a11d55084665e83d6841f1a0c3e5420d8d0e312a105c68718dd015e176805684130c1c86342078a26095a102c35510c1080633f8c3e83f31ed45f041f18dde334a0cec7ad033907b63468d5a83cf0c4c57141298cfe04a20efc56104b5071e340824c83831a3c8e241b38abe1ac2031c23700c5060e00a818283171064201418794ee34344eb82fd134a077c01e82eb05c209dc10f868d143904964eb82fd134a00946868a7705d6009c0928a14804f00f42b28801004d04961758a771a1a275c17e89a5024a0344581412594ee343409289d682ab3524705412585d60bf44d28cf3089e0fac0f18125140231a47138b031e6e3d4462e8dcd08822b3c45a412586460264634402783c600f40c540259a1a29dc175802505f20bf450d89a5004e287c0928a2102aa2fcc50a4155807a260a092ca771a1a009417c8027024903e61f785ee804f009417c8a1b004e066c50a406f8b02021a013c02505f20bf44d28d0d14ee29fc5378c191a1a29dc01282f905fa269453f80f903be076c01380d11d0222d42198a6f007a4124279847708322872013c02505f2343453b82fd134a29fc537904900de00946868a7705f20bf44d282eb00fa00f46a68a7f14de1d6450e802705c501be07c8d0d14ee077c037802505f20bf44d28a7f14de))))) (q (q (q (ReplayFast.packedGroup 6 0x151c0a5837f059e0e3401189d51dfa2c341d8801c8297276c01e836f13d2430c401858b0b32277c2b28d7318623e5c0bc82ec820f158c01e824706e6041c00e822102962c321b9c0d3048f158c8dd412b8e06463a022c019008a0bbc1b740458d6a091c8c980451b3204ac35a919300320bd417784c1048e3f6425f86ad14ee0f1468585510d7a004c4f3859910a623144678ae5112e1d641c98ca91502129c0198d150c09091e1758a771a16006417789df0982066435a91931b3203d40d7c03d0d1a13c42b28cb919fe32720cec681088a34fa07ec373103d006607e89fb035e091c2fd80190812342c80d80fd13f61a2c53b82a1033a1b5c0b1419d881200648668247072e27f4685901b01fa27ec3458a770542274c26082eb081610341bf8cdb11ae00140cd89eb13f21f4c1ce8d490e7613440ce440b898229dc0c6817f0032433412380fd13f6342c208840b083325fc00e44118812006486682470ab217ec1cb89fd1a16406c07e89fb0d1629dc150841113f21bbc5b3873b233a197c2728cba88230064866819b048d10362fd89fd0d160a841f884110cbe10345b3840a85170a2c0374411867e17ec8558bfc881b17ec2dc865f0b7a0454205c19b13f10456345897f003a034c0be853f024204542218f9500c2107c883440981fa27ec35a901a848f0e5c4fe8d0b203603f44fd8a770542274c26082eb13ea091c3db8331018e0dfc77e89eb000a235c66d86d70d6a2c921d4c6810ac22ce47b781dd22150e5e3a8901a86e30f9c19c42e1859201ba156c5611ba506be00a89fe829b09f403740fd803203d661790cc815b2fcc8c9408d985e464a022cbf3219900e60828d810c4d006680d84c10032342c02289f90066197c8ce8a6f00720cfc0d7919313ea02347ec844f13a60bf453b83c50ea2004c4fe84b10e122ff45fb82ad015a1b7436d8059094d01160d79193098200645f489f4807313046858039006627e400c89f5035e2fa48c9403994ee130401c8193031a342c01e82eb203607b434680f500c2053407e4039835e464c2608019007227e404280450982342c01e8a7705d6158c141ce6b237508865e987f281fb06bc8c989f909820064042ca6f150500e602281af011a130400c89f51a1600f453b82eb0d0e00cc8ce901b03da03d441e806117761d4407e87b900720fd2022d01b098200644fa8a771a1615440d79193007a0bac3468b0d010a011454189f8808b130453b8d0b035e00644fa803d05d600cc41e919d01fa04a405883b5008a3ad400e8f35043f0a9c3514085898200644fa8d0b0aa206bc8c9803d05d61ab454189f9107a130400c89f514ee342c2a881af007a00cc8ce865f22a203f409480b1076a011405f8f970a56054443f82e1118e02120d7c4c10032342c01e89d314ee0bac150868f039608840d7901b043e1b2431f819305061cb440f8e3d0e562de4078428389820064685901b13a60bac53b821f0d8e1ab404288cb11021b240c981f3029632e46458563017e3ec48ce865f0a55087e0f6821d0d1e072c01e82a1044206bc0f989f5164a1cec3d984e509e613e44fe84b101e2018471e819307e2052c1ae8cb913d6158c32f88a4843b072c34782a105060acc37780f083e715444fa41d98d1e0a8403f84f31a420aca046c4c11a1600f453b82eb011a0a8434781cb0f5a0ea45c4822118ca326403881af1cca051c3639156811b130400c89f50aa2130453b808d032606348c98d0b007a0bac80d81ed0d1a03d403087590cde27e40a6cc53072d0236046875113ed02361ea8019008a27d41ea89fd0b1e004c052919313a6342c64685070aa2147443c901b11962fa4604877513f227ac19f8841066d011600c89f513a6342c1758cb9191615042b180bf233a197c2c68d7d06e221fc00989fd15d2231c0468bc2803300642788d0b007a29dc2b28b8505d6053402280d3081a0072022c14d1a1629dc1758565007a06640838b85008a27dc346818b043a06fc04e40459a1600f42b282eb14ee0664618919d0816464c00c8463043a310c4fb866f037e27e421b8044829b342c53b82eb003213c401e8565170a06640a6801d01a60764204844d03e50766685803d14ee15945c2801909e20bac0cc814d003a076434381dd08f2011420c89f683b3342c01e8a770aca2e1400c84f105d60664205814d003a034c6119192829b00f40a640198982342c01e8a770aca2e140cc82eb043e00640a6c07b03b230c418f89f7086a062a00cc03d0aca2e140cc801902f2093c61840198aca00f40cc810700322ef40a6840917a607ca204c565033200f401981dd086e0114618421f8aca00f40cc8107043e0a6c4fb868d18ae11ec10e847d00c206fc20480b0881b0a5410fc21f0d1a27da00cc565007a2ef423d8475029a1a3400c8b90881713046858a7706fa43743c986b303950dc660c840b0982342c53b82eb06e2139407e8603054222544408b930eb2114c86681cb09e613e467880f115da06bc71e884686e3102c20884c11a1629dc175840d23262fcc866803d08ee10a45c985ab1102029444a8b7317d205fc4fb89f9191610ec629883d02520dc2206c7b30542180436686cf15da207a205c4c11a1629dc1758c43178a3a64336887515d210a45ad88931ac22dcc30180bf02fe139422b90cd007a322c23b840b0f66) (ReplayFast.packedGroup 6 0x1adc3d8811113c20be41f18123135d0b0e1be8751027e1ec46ae815b0d0628b2160c751011d0ac682a8a0d13c614243c582672241023e50e87510ea6023a12fc1c104c108b62a38a3a827f1d445308a1d06fa10c416082b10ea6006435b87b10e0e04fc2338e9104be08b44fb425f803221548e4875b1076278450591210512371c8d08a2e845b1da45728837045a0b0c69582d30ca61944327850704bd04fe4fb86b71be2093c15887690ea600641c4875b0eba20ec5eb850713c21504154813f0a72221405f82d517ca23643c586d70c8e3004517816113610b061be875308621d4400c8346845b2b9441b822d04de1422158c7b105820b1c15882ed21ae073c20e853f0ac2208a1a3c75d0eb61504336834716ce3d3c1c0897f01f910c63a8837d0ea6006435b87b108620f8e3ae91c90eb6150480080670cda13f401e83e30e6d10c61be875300321ec43ae875b00ce10c4336815a88631a0c27e87b10a824004218803d0f26352423e84370e6e1b3421244318d0613f42a09001007a1e4c0c7847d086e2e44316437d8ea20df21efc9e31bc626c21b5c36b13c90eae77483ab04c10e5e53c834286fb0df41ef83970ea6107a215c9bd0246268a20fc00f024634321cbc37d0ea60e5a20ec2c70a6d10461638b28881b0b1c29c437d86fa0f7c3ad840b8abe19b4539843d18f51026343857a87bf0df450e8a3b18862f5c69a8a7307be18d21f6c2f90eb90f7e17889af14f227da1eec2f118a10efe168801c86fb1d441be43b1803a0484176437d86fa30bc51643939382048c4f7438d8bd2428204ccf27166605dc04c437d8ea2319c51842b1858e0ac2015c02b0dee077434c866086e709f40108086801f003c180912885f30be400742178bb6085a1b8c0bf031e03fa1adc635041a29ca198ce410f1216f451c43278c060bbe2dd85bd14850b8617382e085bf2bfc4258a38842f32ac29c41bd837a085a13bca2505fe2742070c1db01c1085e0ed8bef05ca085c0bb8277077d02be21e855f0de21a0c27e8b390cd233d423d80af007d0b3e2c88b4108c10abe13e86a885370a1c351428396fa17546928c3284d7001475c4247831a0dca110c563007a0a0a10fc7b50442203c77984f715d9086611790190fa60b7c85941d989961fd422c41bf8cc60774056418b8ac203f20abc1bf03ba0862056c561049e0ab48854065833201443e9806506b63c4a032c19907ce019413e8efd008a0182032d03f003a0b440374051854e0c941b84023921e300435182a7050e09f43e9801d1dfa1fa200cc01905de008c866806513be014405641079a921982078c6f9043d02762dc806e804700641778d0b0316130453b82eb0046277c04689e08047006417784c11a16062c01989db0a96345453b802301e21a1c1b789e9072e279c00988f101ce0f1417585050b3214bc09a901b178a22040ab40659a16062c03290cd0d0e0144083408d8332159404e4065811a01460c58a77003213041778d0b00ca0cfc15080230d0a076420c8051124507663778cd10e7503c6078807d03b108863da910f0f060a6c62d418ba036342c00c82ef0316464c4f18be9185e277c866868d020d062e00c82ef13c6019419f80230982342c53b82eb0542062c3368671219a406c01e821d03da0acc586873b032613e4030418b9a1600641778065067e0bac2608a7705420cc468b41858d4645dc13e8060825b22fc35140fd849e0f7a010c1211d46008207ac21d008d019600c82ef01fa019400c82ef1a1603d48c98c2f0d5e4332032c01905de01944ef80f5020f130453b81991a160064177919305d630bc8668565020e276c6218a81013a2782083c1990aca32e46b98221020e06bc4f04115835e041a032cd0b00320bbc1b789e90ec603d48c984c114ee0bac2fd85510b321dd480d88cb10f222046178759219a19b4540803313b601940ab8bb081eb342c00c82ef06de27a401184c101ce29dc1e282eb054203d419889df0aa2045400989e70b321dd446288cf15ca225c3ac8d670cda04b44ea818507e2248c0bf860b09ca1cec10e8d49219a066c4f141859a160064177836f13d229dc150802309820dfc3e9839d10fa076436b90cd0e76066c2688e9a825b1dd44628ae51952233c44b8843071a0abc5d1897b064e1b5c135873b08421394405860b025a061208ac051108d03d600c82ef01ea03f61cb89e681eb006417780fd13be1544685836f13d229dc150802309820bac3b185990eea23144678ae5112e1d64336815100ca03d486688bb043a0acc023807f07da041a07acd0b00320bbc1b789e90eb219b43b78023098229dc227819b2036278c07a83ed07ba2d9c08a41518f122f1c30141158b7216f408a40f5854203d4732837f0bd6352207ec01905de29dc028837c81eb2314572875919b619b486840238046406a029c2a10d9e1ecc07e403983321ed45548053103e1dfc5cc8295049e00e2022c11b0a8a05440588287010d008e685801905de0dbc4f480230d6a360c8c98a770982366402282eb031603d4340803d0aca314c41e8ffd003a04a475a83b48317342c53b84c103260bac123809d807a32e48dd883d013a10dc0c5424781ea464a0a5c98f1a7d008e00c82ef1a160dbc4f484c1008a1ab453b82eb0d6a1afc6cc86bd2326064c4f38c2f219a00f4346810713b6)) (q (ReplayFast.packedGroup 6 0x2fda006c02b0019085601582148087004c021426f802609ba1cac0130729122e00985528913004c2e0448780261faa182c02b06090afe00982be890b004c589448180262eb223cc02b200d051e015814688eb00ac3bd4471802636c2237c013221111ae0098be688c700ac44c446180562c1a22fc02b1f5511760098f9c88b300ac5df445780261f6a229c0130c0d111e0098dfa80b3004c02c442f802610ba205c013162910260098d66876f004c1db4405802621ea1fbc02b12310fa6009878887c7004c2bb43d1802615d21d9c0130f190ebe01587b8874300ac3de438b805627f21bec02b14450dbe01589b486bf00ac5324347805629b21a0c02b14650cce0158a40861b00ac2db428f8056297a133c0130ee1090e0098772847b004c2c7845083ff16e40a7416580420cdc89887d3054a0a9c0a7414b8f6e3a8c39b873909ea07fa099c14b0819024e0488404809f2b94009838916be1e2c58a81650a4e11ca025c02b0026288c48c8a111ff60aac1a08133184e203458a8093224207e41e88267099a20ac147804b009e090c6ce823c833f0e240cf42b98bd21d6a15bc6350eb50a0e1c0875a84c31a146e986e516fa39545f58f25049e3b0429c42498d5a0a0a11dc6850d5a1b9460342178fd20072031c4f5032e018a105c6e509fa1a0c76a41ff853200720fcc013071507be175801908120fba0e2c23b1e8906fe4d68e2314110606362822314dd056e009859905720adc3eb86c282ab1ab4372802282631edc0cc8f1504c1044e06a897704c1008608d8caf004103e628a803a81eb1b943428e55037d02ae188820b004d023e015875681030b1c69b406386ba071202ac7b705420c341988154807304841eb8d2307cd004e009802b8ea21d4c02a808f00561ed401c80810d6e2784055880f18b62f7414f89af02620fdc3cb80630c7228ea055c08f00561ed401c80ab01e900e601c866d02b6398a07ac6b7011e1ed43c186d509f6205431181911d5a0fa484b801c810300e41f78d8a80eb1f4c00e819107e9018e04781990f6a15840c5824f09ea129403a402b8ea600aa029c6c5047e2bda015c751005629bc029402b8056018c1be805380a6044a031c053003200e48e440538ea603d402a8039011e1adc029835f0732020410b83af18fa018c11a81431bba219475181ef1e91014e02a80f501f200e402941718a821b141d98a8f01aa0c3c3f18d3081eb023c02a8039002a1adc07a835f0732020410b83af18fa018c0a18ddd10ca3a8c70a817081eb00e40ae89d5140a0fbc69a405382ba002a01cc7510071011e69a8a3c8073011c04780550ea600640c0805301ea07e401c81fe81eb0154023808f0ea6014c00c81810d6e1ecc12480f5129d092653781ffa3a61d7a023c055011e0c3415087b3008e3a8c1d1870f07f1011e19986b7011e0a843d9873d008e16746ee40538ea61d4402a824900a607fc192d1d3213d07fe04782a10d1e1ecc5a48aed0d6e011c3008ea31716357c5c6405380aa0c94047819900a60c642b081ff102a1b52192c055011e07e412483250667023c35b82a10f660c3410983311d46007427a8fce866306441d183f8864b474c7a783468493060402a41c58fa60fda0d1c30d1aca01045cf4181811e1ecc37286b70d95059e2af844680ab1d4c015c75100aa0dbc01583ef0c6a059a015c08f00aa00ac555808f0f520c340c0416780aa023c3d48167038a0e82015c02b0345071670d808e834729cc224402b80aa023c0e282491c9e36dc3d486f70e32068c25c8687003a1374015898a80ab1d4402a404d9ace180c30284c5009a129a151ccbd0545086610c82a7064909e63b4833080ab1d4c02a4217811e0e647024055811e085c199830f00aa294413c8a0b02ba15442298e9284f301541998217011e0f8c5398e310c69091e06a840b048e25dc13c4453881202e2205c563151d0f8e0478e2318fd0cce4d78de313c1085e10b80190665085e02a8217011e0ec611f80b8866701541f140a1854a028210fc5070b1a2bba10bc75300aa0446362811281430ccc1d840558ea2015410b808f0aae151c4db8a4316ae102a02ac75100a902562aa8a3080ab102c10b808f0ea601540508b571e9e06cc08880950015015604785410426114c0cc8b5700ce087c3bf805488a715048008f4f088f2f3409240958aae02544cf40a1842e023c3da9001061e1d4c0508446889b429c0364055811e0c343da86270c5a13dc2698cbd00a9102e20586350ea6112600c875a888f002c2a38fe28817085c3a980190072102c3ad4111811e1ed43e98cad1c0a316c0884039811e15040339001007a087c18c8038842f1d4410b443397e22a0c3ae8a2f04ca0b8a046c3190119044608884a08817102c2f44217842e3a4a1a3c0190ebd085e10b87530eba0bac4f083ef0812300a17bc50513b5085e3a9811380321d72088c08f06be0e743c1833702262aa204bc4ab05ed023e3a88753011e432c1a3408f82221e9c3a9836f012e023c2a08015042e03642a38a3d156628fa04bc097022110c6601835b86b61d621f1d0cb0eb90df66aa8af6868f00943ae42c18b2e2482088c11105821d4c16142d596ea2402161c0251a8d0b063a8811114a104fe50d8a5514a62b9c7728a830c6e27d406289c682230df409f82c10aaa0b0c2ab87510ea6) (q (ReplayFast.packedGroup 6 0x25c079812113c634d44ed8335024f06443db84fd024d048604b80f3011e04cc090835f025204841af81910f6e13f409383330d6a37a46a286730c7104863ae81791e9e048403341798a820d2415581910f6e13f481481270c56162c80085b902f211c400180a5019a0c3c080413383221edc05d84fd16ca049e2ee855f0c55025e04b8133012e0cf404b81e1012e0a24093809783660acc0d98d13036637f40d980f3011e1a2427e8093012d06ce07981b3011d026e00288d7119a112c3fe83490556089404d83530c6207620d9c68909fa1ad4751854d0e7606cc439801c840328345028ce3140507860788a6682670d7c094ccc10681049e07980bb0eba3d3c090d0af0eb619c433982cf072503c66608a34817728346608a02812f023c3ae834b16ca036442b83851c1a1ad4751890281271a2404b40919346155c1f0404b9522283447b8a010a0e1d6c134867313d6097c4de4039811e012c33e80f301e204cc04882d102420954047803909fa0f5c16283e70d92082c33e829d18650246100867d1a9202ec04882c507ce1b2412582530039024605d8d490122024a061c1e1226d0246099867d0592024205dcd49007219f427e80bb07ce030c149829d22b207c414840bb89fa02ec01f8129024d02ee20c8eef05920b840ee80ba840300e4099867d04020b44090822f04ab053c6e68b7c845f063c09082d10cfa13f42b283610c4a1b241f38d23075a08bc61942018cfa3524100824b003a024c16283e70d92094e14987390c321cea049cd490cfa00740998091012619f4364917903d5092e01c81330cfa13d41648091058a0f9c36480c304a608be12a824a81230244037420189fa1594100812783e2049a10dc7930876106201cc21b073a00e210dc7b70cfa352410d8197045d086e3db867d1a92086c117c6c90e6e1ce427d8b7a84371edc162835d07a60f32063c7b7018e3bf440d41338cfa2d9c0998275024e0f5c16286e50d6a0612093c67d0522049a099c67d16ce0b1c040897f003a04841eb814f058a0f9c7f486c9220d03c609980f30096059c0478241051219f427e85650d6a03c41058c3312fe0a7400e83e705a231da099c0f30096023c33e81330102070e7a7875c826715840994167811e01463db867d132e06b2025c0511a26012c07981c3011d01460b3804b01e6023c0e18051147a41f450f405181e6023c02581c3051201440f2c75b1a6a19cc4e1405180a2090406fc4fd01bd070e35a805100420b1c176814f058a0f9c1438185045e3a8c7cc81e482cf012c079808f0d6a01443e982171d460f5c15e821907cd012e079808f0096299c1a389e91426001441c8cc1146a13f434481671fbe289469a86370aca290c4e882c71b7600f41b089ff18ae018462881c3053a073410d41679982059c51a41f58f6e1a2c1508331012d012e02581f505110d2e0028b648513019c3ae41f5809603cc04784fd0d1207d414482b39a6a0cca144cd132096023c5b2800510ae235c3ae8541200203641c2880d184e0f3c2dc86d705120d8479541f5811e059e3db868909fa1ad404b83cb03220b4414f83e70c51012e38382b30096059c0fa81f9907627620fac70701e60acc025816720960b1c0fa81f90eb61144137c83b145d07e686283e083eb148c2fd800b000a235c3ad875d1e9e048c23383b903f20d2a025cd59009607d423141678566059c4f189d701e609bc31b89b884df023c35a855f0d1213f45988bd7133e1e4c21c80fc83f3001446b88390556119c1dc89f9081609bc1ca850e82cf0acc82580f3058e1c1c3ad81670836001442b88d708a2287c0fc82b088a30b3c33989bb1b7a379220dca01141a18dc4de416785661d6c047904b01e6148c2fd87070016001441c885711ae059c23383b913f2287c1ca82b08773001446b8857059e23344f681f90915059e27e86890d6a2cc40b3433d93c60cd666089d88567023c07986b505660b1c5ff809707721d72159c7b7058e435c1e5829f07cd089e33986711381087677e8061044e0cd20a5c7b707a632f41fc40978d6a052a026c04d1189008e33e86e5035a1ad401186a3119245943218a95012d03ce07981ff811e1d745378af71cb61b120dfc489078a0b3410e85070b7a11441d98481112214c402c860481e703cc6a38a5316a2271a07cc2cd06460f140ff8151047a2242079c0f3037e351c52989df0eba286c4848ac9018a27d407c8268837f06fc543421d8d6a07fe1cc8021042e0cf436b86a103fe0fa20dfc49b1a8e023c34586b5037e1d7210bc021181e1a943518185053608d4153835d042d06fe19182a10aae2bdc36281bf056608746fa42e782be07147178efd05ce10fc20d840e838b0e6471181c4893b00840a782a70fd9126e6a38a5313be2b24504875b0eba4754167818113e901fe03f86e90ed9018e37287b705421a14365873f00c632ba24bc1e10df60e6c11a8df8859f001441c826b0c9e30e20afce71042644fa026c8490992057c1f1401380260132158c013056106c600981b0805700ac00982ce83b3004c0ec41518026054202dc02b00b501e6015807880d300ac034435380260d4a190c02b06410d8e0158362817b00ac05e40fb805603ea24ac02b102501ae015806a86ef00ac1bb41fb802607ea249c02b0e9111460098450891f004c2e5448d8026) (ReplayFast.packedGroup 6 0x3ca40b1400b801a00640048025011e0fbc0e581db0d160a84678803d03da29bc38386b500160d1c5338a59060a290c236804d00f6025c177887f112635845c98327017e10a4272840308ed0136521834703b625bc509804d000a42143ac82ef10fe19245c9400b8d6a0fbc34582a119e200f40e581ed14de002c1fb845f06662b241af847901360c8c03d858d037e23641db874b03f5026e1fb81db054225bc548804d055616343ac83b71c8205443238d1f1125002e35a844f07de1a2c15082fb14de1c1c005891114a628f47d4815b0b322fb41db867b1792054424088a31122229c24286e280170f1453782cd0e0e002c191807b0b22025c43f88d7037e15c413c82df14721b840878530812f2ba416a80ce80f70e6435a8f29042d002e35a83ef0396076c34582a119e200f40f68a6f12de1d6400582ab000a224c46b804d04f201ec16f86470c9a28e43c3845680f70bbc2c78150809b0abc76b8061050e22d41da4039a3a61d62004c009001a0064175801302621134016c1f5011d004e20f80188013003400c82cd004a0f1401c802d002623c44f48d5913be278c4cf913b01f616f409a819b10f22064283834f07a2146c07680a7093210040048605082a18c4448885f036208f2009c02d001a009401c83c50e0e0bf44db89ad06de26c447485bd0b1e1b14067819b1126235c3028481002500b600682eb0032023c01c844d004a0a8404b868b005a01042b69143054a14dc29c80dd1fad00b60068019004a113403d82a10d160124026802c812f076c388404d81ba1ad4751804d05361a942798a0e805b00b4152853e80f70e64173404d8d6a3a8c39d4049886a10e465e8e2e8073003401280191c4600e44ef89e31d66088c0a04039801a00640128e2301aa00b4073808f05d60fbc1118af7007201248ea875880932bdc024835f18c60d02024caf7001a00941e287070b1e01245338a0d08ea101c2de8507009901262c78049000a235c0cd8a35119a36e4028c00511ae224c6cb801380b2004a024c19b140500e61aa82a10d160354152853f068a32f426f843f09a21cec3648119009100b6012801912ee00b41f789d4801b0054006401f93da07cc5bb400d80f6025c028800d144a290c55389fe801b014404b807b003e00e407982b3048216443ae854101b2019c0668547071200344ed8215080a029410d803d06e1014603d824100a2007c079808f018e008a028c09700f600e412080e700a2119c6fe82b31d22026c3ae85c50b92171c06c80cd120228144ed8377026e09ac0548be508e5026e3ae80cd0a8e281400189da812f01ec120807b0512025c079801f0156023c27e825c812f023c079801f00aa008c028c08f01e6014400f409396de39045508a0480f7023c079801f0126025c03d85dd1a6e070a03dc07b0cfa2d9c0c54097811e19f45b38d49003a0fac8b48b9d1b5625fc8bc89530636025c7128f4f0afd025e33e8b390ac2263c081853901621b240f5409381e6007c047809302ce0f2401140938f6e19f45b38d49003a0fac8b49171173a36ac59c8663085a0a644bf83a709f6254c36481471c6a0c742b0898f0279024675186a2808f3b7c1f4401f803e0a2400f8047007203cc0478d130122289483e8a4281230acc114809120fa28f2048c22903ca141c4438b77119640042a38be50106240428889f081071a2427e856501be1e4c01e831109be315c8cf8061032a06ba00fc03901e6023c049801f14ce03c427e86890eb62cb433989b70136274200fc08303f2020c023801f143e42bc5bb401f8106011c00f803901e6024441d83408123024404b40838126011c079808313c602ec025408381e6023c34484fd0126011c01c80831ab2118c04d8de306dd020e0798093008e020c05d8e2481af2f5c4cf408381e6023c04980470072035c07580bb0eb62cb4041412181ba052205dc5dd017503ae2af868909fa026c5e68507165a23a413489a08137157c2ee818f01a600f4312805b0135035e2ee8b2d134a02ee0698b288137315c88080fe8127024c53381b301e1024e0d9833d0366024c04d8a2f1b2a272a04dc0930366011c1138e28812f089c3ad4093836609bc0d98047003e00e407981290123070c1d585070eba155447e8a1504d227ba041c6731339012e50f89b10aae2dda023c0470512011c00f803901e6012c1ce81c30bba06443db856101a6418c313817d09f6050c190404b808e007c079808f03861edc0cc87f9053244945ff8b46808f03cc047801f0126049c02380f3024e023c1e481e4803f025c01c80f301d6007c533834713d2035c512904b0eb61d7431b86710a82274451a8fdf1bfa16440c780d3007a020c238401f803e0d7c094801f1ab203ac1af809701e6378c159836f0bba157c0c780d30eb619cc6a28dbd007a0eec07f8c8d02f9007e02580eb007203cc825801f13c6275c19a8385011e13f434485911c3241bc46886d70fb21ad448183ce803f012c075809702a600e400288d70eba412c38385570122007c29185c5101a0362048c00511ae215c1588a1e803f001446b82ab0ae2164470c84711196233c00f809a809703ac01c80f301762754048804b16c903ae04b803901e60484533834713d2284c06b834901e20d1c533807d09fa049c52185910a8e15243af89b70ce6159407589d08243)))) (q (q (ReplayFast.packedGroup 6 0x23c02a804d165a075c48d899c80b30dd43ad405583ae2c7a026c005011e075c0048e511c46011659689b280471254249400b8046002c08840438b22099a011c00b0032008c014caf70eb9002e002800b028a0e940148e7b07dd00a6002800b01ee2a1a011c005004600640478e5b150d008e00581450012001456a83ef1ae20d0a005c00900522794011801905d6002c53780050eb219b433b8366805b0bf400482e91366372c4d340298046006400283ef001629bc3ac866d18dd008e543800b80160574011801907de43c4226402380461b143ae4023800a023c00580090eb6396c1ba400b800a002c0d28018801707fc002c009000a35fc1af8d5900160dbc17e8a8c801700240028d7f1ab2002c1f78030801700240028d7f06be19bc224800500460ccc04780091afe002c1328dcb0681008e0058009000a35fc1af811300322a32002c005001600b400c89e307de0bf44d881130046002402a808e800b0014011802916b2276a014c0050046002c337802d00321d64014844d1a8203544a9874d197a34c2014c12307f900160168019000a0fbc011866f001600a4047804304ca4282021d001150500a601680190732002c0af8e2f0bb210fc0144005805a0bf41f780230cde006400580050086011455589b7148609946508a34808b002c0168019000a0fbc5558a6080870fbc08982fd121626da002c045005a0bf417d83ef004619bc00c82cd00160f1436c808f009a001444e88af11ae1d641f48e4d0ae217241748a0504ca233451384211056010c22a807a808709140218716800b0fbc002836304ca0802026c6d90cde0b342158005113a235c3ac83e9119a15c42a085b90b9214dc214807a808b00b400c804d05fa0fbc011800b00b2023c5ac804505d101661cc8e2300b226ba026c3d5005a0bf4011866f0032002c02689b719ba0b1c6de404d805a0bec0118019059a002c032804d16b20fbc00c82e904ca30bc513404d8db219bc5058a3b000a227446b875907d22334026848f0a4a01ee32d865503560752032c3ef0032002c00482c71b7a0b8c2a0841d00923d3a02cc05907ce0af4128821880ab01542194059858e0bb408d80a1029a0ce410e402d805a2a940114055a10e09942e7402d804600b4018c91b151a272a016c08f0046002c546875b233200b41ef40238012298c4f28031004501461eb8339003900c6018800913ca002c02a801905fa26cc02c826500a1016600480311d250156018875c808b0c640cc80650d8236641f3835d008900b618c8199005900c60048a6313ca00c4011404d8b9a0e4408e40318016002404782dd0012230418c8199012a00b634681150441002e0058009005a278c89d9034805b0024005802d05fa26cc4d886c5150500b6016800b151a08ca016c00b001244d2011c3ef0e15002e00580231a1600b4018891b139500c668580090e1500b668580090e16298a011c00b004605141f78031150d008e005800902ba008c1f789e313ca275471180848047008c0048b9b0016416c5468e688017002c00c8009005a00646a3402d94a62a3452a402580120d944f1400b8632002c3c283d5028a0e945f78025005a389c60a8c55116a1bf400e87a3092216e435186ad011e11b435f908d021205642c88267118a21241f1402d94de002405e8a6f00123c442c7800908da1d6453e80051812421443f8893119621e41398a3f0cde28f2012c3a506320d12005c0090016277c4f189e5010a00244f2824713b21564541400b805a00240128e2314de3c4401680251c46002c0048b9b059a0132028d1d10eb10136537832300120f142cc815b0eb201344888a63147a3ea41db870908ba111c2408e010a620aec02c848c809b166453780091506245430d8a3f076e2f24326864708ad00b6004802d0682091c53780bc805b00246bf8bf3159100960048b9b059a039c0128a6f1e2229bc53e8599000a364443f889311ae232c2048ca708ba21e41c7850b0a2e0cac2908e06804b091c00491d1213d008e7118a86801b00241af8a8d1afd002e004800b23a21d6a005c247150d0026006800b003200246ae8d0c8017002c004800d003201540368023214d002e006800b0049008e04780090cfa003400c8f430dca06b40118adf0d6a23244b7864311aa095c7f4400b8012003400c8f4307de277c0e8800d001200647a183ef089a0bac0ae89d504223bdc60a86ef03d222d4220834d13c1002600a800b001a00641758009089a003c0fa802d13c10026016800913b6278c005800d00320134686808f010606d2026c02d0012276c4f1800b001a01340368673188500b6005800d07de0be400c82eb005901363db82a1001a00645b5881b033232f409d868b011d002e00589df13c6050400680090016278c02689e913c2113434589db13be34546ac88f1004a0f1453782f70ad216643ac813509ce22045e4864d0a5101364ed81b513d2277c0068025078a29bc22789db1a2a3564478800d05d61c1c17b842f0b321d6409a867310f222044dc8bb11c0214ac29483ff049a029405f864d11d6114a005c00914de003401282fd011e002c4d489ad136e26c40268ce3134d013622785bf001a0bf4474836f07de1a2c15083c500321c1c35a850502b616641db848101f2014489c400b811e1ad4005800d003200941f7868b0542) (ReplayFast.packedGroup 6 0xbac34780090b22294404786ad0706012204ac001227e0822047c4f30dd21cea024c0010d5a32bc643836d119e225c5308aff0b7a0dfc302817f0e5900260248213054a14fc06e801d09e61ba4004408d82e2014c000408580020c240f18b331aca3d1c02081bd01b5002e012800a81070dfc1d98a4308da0302035c001060e0b9457d853f074635ba014cf390a85002e03582b900d60a240358283001600a460f8260805301ac01440818132000203dc001190618340f4807101663ffa036c6e5025901ae000875500460004005843d0eba1d6c2a0810d0cda34fa034c1b90001019616c8187031e034408080b300bb10dc5be40598002078c184828080af1edc0c882d11a790156000837907b230b2027cd37015e093a01bc0010d060c1c0c38b7d03e20b6421b8037041101363aa828e809700040cc83150f5e0e941978ba6808b0a34000403d8e9a01c2005c0010eaa002a01dc00103320c542b08104806300043db830700ba065c1628c9f07a632f2016c227145e19e44e540258eaa0002005c00b004734d451d400b8016008c52d8a1d151a1d6c52e866d1cc6474c0168a5100021d745eb8025135d00b62f28a1c804b00443c94023801600043ae875b0aae474c11f89ae80170004005875b1cc6081459689ae803f29cc73191d30426049c0924019800220743db83070662004e3568ea30e79003e000855f179a3f9420e400ba392002c062875c801b3e847fc400b8eb629cc8e981810eb9002615384e280070ad4000c00b0012000c00089e5001a0064686800f14f2359403d400d8002344c000800b0012000c4f2875b0cea276433b89b913ae00cc06b40018002000c17c82b3004a00240008d7f011e002c00686770cea35141a08033009a008a000c00305f2023c00580090002004c006866d1bfa1d741a18067108201a2009c0010062004c00182f9005a003400f885711ae1d74066838919b61c34706401f800200c400988c7105e09ec00f800307d9007e066851900ad0006009800305f2023c00580090076000400f800d0cea0dd451a812b165a269c5bb809b15ed007e0008031011e002c72d8f75109d000601d80310026000c17c800b0c8a007c006867513de23f415483890001007e00580310026000c17c808f0cfe36ac21e86d70cce073401e804d003d00f6154838908d500ee00182f9011e002c004836b0eba396c04a4031804a000c17c800b00121d74120839700cd009600182f9011e002c0048031007a1d6c33b802500760dd40dd89d0804b00c400182f90eb619dc00580f7004900f6018800305f2023c00580090f0a003433b802500760dd46b88064807740545458c5d077900c6009800305f2002c0048b2d16ee26cc6b88094805b000c17c8044804b000c17c802d004a2742016c00b1aca3d640e1402580120dea009c00305f2002c0048a21001a19dc33a89bf142a2cb44d280330451003600182f90eb5002e00681a10012004c01680130006002c53b800d03420f540048351004a298c4fc804b110e164415488cb0eb611bc5bb82bf17ca466405285410aa206dc0188aa5027e00f42ed8161009e283400681a10552002c0018a771df2073416982d706fe02fc01d8c0f01fe05a437e404f8006002c53b800d034200944fc82a900260d441ea8591057e0d4c0d3888711a21f644658be5106241d40d483dc804b00340d080131566004c0128523001a06841a8800b000629dc1ea8009122a27ec4438591165a0aa4465875b08de0d4c5f280a90c5e18c4325845b05a60b5c3fd8387019100ee00180090e9e01aa016c35f156635fa012c009001a068455982dd16ed004e001800d03420be40048a1f151a2882006c0090006104c0058013005a004c005800314ee00340128ab3122227e484482a90003000401d8de310622f94054819f176e1d740278854805b000c53b8a8d143d004e005800314ee0034012800914c6245451089fb04d200ec28a875c8017002c0048003005a004c17c816d13b500b60168aa5008b00243be402d805a00c4016800b00062a3450f812317ae26c2016c00b0012298c3ae88c102461c2a005c009000604fc00182c2800b081c1bf90c28007000c0058db70009000e0028009000635646bf802d003207bc1f780450682372c199402d80060acc0018005001600246bf808f009a2fe41a0400380b200640018009005a27944ed805500da19dc6214055800a1904047402d80b20064001800503de0fbc0168055011d016602c800300120d0a02cc0590006090203dc16f13b501660018005011e002c046828880ab078c80a81c71d4e35d2001c00b000a000c00c804507de113402a89e0808b00140eb808e8007000c02c804480cb2cb44ce4059800a023c005804d0eb619d459689a6809b34dc21e85dd0cd5000e0228005011e002c032800317f22762001c0050016023c0328081008a01340018bf91469000e00480050016023c03280590ac200cc340819d055a020c00180850fa6025c4628ae50136463c03d86d7063e2bf41f4409b8ac206740c540979c320cfc63e8497015902165fc8a02800709ac00186d70b720ea2041c033107627ba040c00b0ac200140478009010210742068443088a0c7c07e805900f70c64340829502ad0116004804500120014047800b0eba0254032cb8f1aea36aa026c0050016)) (q (ReplayFast.packedGroup 6 0x90c0168056806f00043db82a10d0a032c5b5829703ee13ec64c8ecd1a9205ec666402b804a002c0048fbb0012003c001802b00160bac2b3800105421a140368caf016e064c1f281011caa1a4a016cb61012500ae0008003001e002400582eb047e15a437286850056017400082a10d0a17540fb801f19de2b7c23282030e760b2c05a8cae8057000415086850baa07dc0128f890186468c107896f003a01840c4888f005610dc35284250e5611f2015c47b0e56346a009cacb0001003e000800900160bac0078cf91aa208fc4a9802b005a1edc0cc8561002500b60128001001600240078cf9047e0e04029875880573514179838a801f000400186850542003c01587b7009e01042118e7c8057002c004800f0052000c01282eb003e0a84342805b00820924061856d16ce00740158c451d8100ae2b689570e6a14ec15284431e4a00ac0ba836880530e2c17a836e801f000c004800b05d601bc0c18685001e034c4c78106801f002c175801f004a003c147401f8002077403b400f8002009415080cb0d0a0924007801f1caa007200fc01f08862ce429f86d70b72011c16d401f800202cc051810902e6047c4918043067e23144218a0b12f627da007c68516cd00260008755001600241758003001e3afc00f8833009a000417586830aca019200fc0010eaa003c005800905d6000c75f802d1dea09dc00f82ff1439003e00080090006002c175800f10660d140398e6f18b20354582807a801f000402c8f27166602147378df6801300043aa800100063d0c004810d006e003a004c00300160bac00480291e86095c026c381214100a600082a30dde11142ec8bc100d600a406d8483193d0026012800300123d0c0268037070213fa026c00300123d0c5378257001d0026001800b05d60a8c03e83eb0002000c004804d021a003c02dcd5500050136004825700932bdc007c3810eb100263428f590542068a001c0030012003a01fc00b1eda00e606682f101b100d6782909b0022445c1789094802300043c9868f0021003e0128f1d00150026001800b05d60024007883303be006c02480008037151c77a400f8002000c005800f0eaa0032007c001003600241158025001d006e00087550002002c0018009040a0032004c0030016002400d802d86fa0bfc6a2401b8016000c004827700363bd463f801f05fe19cc50f401f937e0f1c4e3401b8002002c419823100e6320c00d8e6f18b2379a004c001009a0004001801f14de1d643aa8008803f00040018755018a002c3ac91d314fe003650e8301135d002600688cb118a22045728a6108b200145298a3d078e287a002c64d04b1000e000804d0002002c00480050072001401a8005001200b400f8003000a009453081fd0b1600940cc87b7170616e400582eb0a0e00fc5a7825b118a11fc57283b306fe0fd4103805a807f162c3db82eb03321ab401f84ad00b60fd41d1809080b70cfc5ed8bfc807f00040fb8c9f064232f405b8e8b21be0b2a00fc001000a0024005801f007333e411f802d805a428200fc00b000a0bac001801f006b002401290010b3d00c64e48303135d007e000881d0f6e066478a801f0c520af41f381f7053e042a00fc2c9077d0016000800b0eaa001400f8fba803300040fb9119185a3fdc1428b70800b00043aa80090006001400f8a6100021d54150801920021d6433691d318e61b5c51d85c5008d007e00087550012032c007d1d321410016000875500060024530800100160bac00787550542006400291d309fd00163db83791bd21b5c00f858b0009007e00083790dae37a400787b7003e12bc01887d1197a0b2402f4031867e324c4628ae5013a0fa200fc0010062446400f82c91979003e00082a103320a5c0a582bd03ed002600080030f6e002c1758009001e33e46a8823f0ac206644a98013820a034c3fc829907f60fe419f81f706fe09b440a400f8012000c00582eb16ae003c012801300022d5c01f855f024e3f9401a803900b612dc0fb8321039243ea01cc0010abe049c7f28b57007e00d43db90d70e2a093c65e8dad193e105c319400f804a2d5c00780139e9e167a004c0010006002c1758755001202240378b5d00263d3c01c40138b220a843db84fd06f2049c6f480130dae011c86185b906fe081c86b406f800215840cc8b6b052e01bc0bd83c303ee13ec234881481130024001800b05d60b1c037808900023d3c3aa803881130004163806f0f6e104409390d71bd23b4c77183e680df000413f829680bf00c4145801f8002079c04f82ec801300040018b5700160bac15087b70662084c0928f4f0eaa007c3ac40038002000c0048a6f0eaa023c04c40038012000c0128116800700043aa8a610002000c004805f0eaa026c53783c500162944177858f121a04d451d89af10f2220447780e9069d017e012805f0012045a02fc00100121d5404d800b05d601bc13e805f0d72038474a406f800200243aa809b00160bac0378287054e000410980e10e4a0822037c00101c20284043806f0112262c10440a18426118418681430472053c3b386aa8137000453780cb007102364e382f313e90026004808d01330d5c000409793ea0bd44d6408d80021d54004808d011f08fc01c40098002023400480498eaa167a004c001011a002c3aa80390002084c04a87550542) (q (ReplayFast.packedGroup 6 0xc419d8caf084e1a7c67586b3081e004a005c003000238c400e8005005a015400585910a0e000400280030646060c3ae8097043e16f443a88c511221814160834f1c3204e45a7400b80060074000805502aa002c13388cb118a2204572800f0005002e0028001000638c40168599012e1d72000c02500220004005875c8003001c7318a73000a000c000800d002e0262006c0050006001c7318a73000200740e28098801700140064007804a001a000c7b70002007400d800a802f000c00e800500462cfa007c009001d0046002894a801f000c0029001003a008424e8f45006216e4041400b80520a8403a8197195e01fa000c39b046a0002003cf7b000b0014003800b004a18d2005c025005d001e008800b004a00fc015800f004a001c008800b004e005c850402b804a00ac017c0111f9100ae002802514e500460128011006e00ac008800b000a00cc2f4875b005e1d62015c005002227dc539800b01dd00460038003002200ac1a28121065201c2003c025006a001a01bc00b000a426c15b4035804a00d401b8039000a29bc31a8758807300146b88375213d00de01a800b000a009453c80b8806b00948748005802a0012000ce03000100c65518000805b0434000402b8c1a0002014c88f0001008e1838000803b0d64000401b86260002008c30b0001003e18b8000800b0094002800b001e0e04008909b0eb500460078011000a0e044a9801b0eb20004185854100ce200430680d500e6007200dc0010616000c00d856104620d1406a80730242093c29e81cf15122b3a00ec1e91ade34ba007c005001e002c84d801d1176008a007c011000a000c00780290037398c005801b0eb100a6000830b0c1a0d1406a81210079006e00d91c8801f003c0004011800a012400580050022426c00e808b0eb9007600580e2802300040018011001f1a0c00740119cc61d64000830b0006258c537400f85b20eb46b64005851e0014007800b0022474c00b8f1d0eba03d403340118eb20044005802d0eb5004600082052141003e00280010456002c0088f6c800b001c002801d0649001600280078016039450e4005801e002c227870701ce0b340628a7f121a1d640678a3b10fe235c530850705be09e42e284871b1a09c40028006801f0a3c001800f00022ad401083e7010e014413e85a080230044116401d80020c5c5ec400f8016003c00e8af71ed900760078af70eb2005e00083170cda15ec8e9400f94c2005c347800b074200040018021003a000c010800f067644c419b8b170782053c0bb86a1050e1a7c0098184803b08dc2a28e5d0d720aba00bc00b0d1e070453083a100060084007833706fe0eb400e8ea309e60a9c39b814f010e1ab42dc8b62801f0004001833f1cba13e400180210d7209f41b98737029e162c36b85b917f9002e00087550006002c007802900020c541ac83d516020e7c70190df065a0b2c1f880b7031a005a014c0010016003c001802b104e08fc014402b8002002c0078003075e0ec4000831506b20e641f9832d21a9003e000802b0017003c01889530702002c3ac40318002000c007823f1c46095c4138116801f0a3c000800306b20c5414b80cb213e3e8452891d3001e0066000850700060d640c1806d15de1ab446284c2801f0004001835901960c5414b909f23a619b40008359004212744128aa280170004001835915ee019c0cc87b700762f2c06987f8801300041ac8164800700043aa800b00120034000875500020024001800b0032426c00784311c8a006c022911705fe2702017d11705e239144f7402d806a00e200cc00b00123c740008019040a00b4033800f180500b60008003003201e41068a730eb2000400c82050459006600c800f017100660008003008a29bc007835a801300043aa800b001200c400087550012000c0058019005e464200cc0010012002c00c823f011a0e045f640198002000c5a280d514de003c218400980021d5400580091f7600043aa80010196003c0018e1b0171003e00a8002801300043aa80010012003c800800315aa05ac749400f80060e941ed85ef1e3e0252004c00100062d1456a80cb01aa098c02591d118fd000e012800b0012000c50e82ff1391000e00087550016002400680010eaa002c0048f1d0012000c0078d6514f20024040400f80021d540008003001e0814549400f800643a2004c0010eaa002400580310002003c0048003003228ec0978028803318d4621400f8006002431a87310006002431a8c7f000602e400085f1047d002600080190012003c08680250c3d003e00087550002000c0154009800200640018755001204340348c02801300043aa80090006003a00cc02500020064001800b1f7600ae06580299c8a28b200cc0010eaa00240018a731ef60004007c0cb16ae0e32004c0010eaa000c05c8001001208fc029861e8013000400480030eaa01a42f4800f12ae1d62007c001000600243aa80690bd2359463f400980021d54004800314e6294464889ae801300043aa80010006032c0e940038002002c00480030eaa3c72001c0010eaa000400780090016000c67c823f0099000e000800f0012000c00582eb0d0a0a8401587b7006e2d74014802d0082108c39f87411a92006425d81910ad62052016c001047601546f48379067e07dc25d86d71a92) (ReplayFast.packedGroup 2 0x94147802500060004002802d000e20cc3ae40078006001c0028001005a18d41c08d55002e33e43ae4003804a000c00385e900020014034802d0c3d000e012801500060014000802d1aba4652001c00b00121644000800300c600645284009800a006c001800100823e2400f8e31003a0024010806d093a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2437602 : (runProg 6 (evenMask 217) (s2437602,get4 s2437602 0) p2437602).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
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
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h42 h50 h58 h59 h60 h64 h117 h122 h188
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u106 := (R u42 Z2117 42)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2437602 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3428,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z979,Z4077,Z979,Z979⟩,(R u1 Z1647 1),Z2442⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3719,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u71 Z1153 71),(R (R Z1875 u5 5) u53 53),Z2677⟩,⟨⟨Z576,Z3919,Z576,Z576⟩,(R u60 Z1394 60),Z2060,Z2849⟩,⟨⟨Z755,Z3997,Z755,Z755⟩,Z1535,(R (R Z2323 u105 105) u125 125),(R u122 Z3203 122)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3517,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1003,Z4098,Z1003,Z1003⟩,Z1742,Z2481⟩,⟨⟨(R u65 Z405 65),Z3792,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1207,(R u6 Z1921 6),(R u117 Z2742 117)⟩,⟨⟨Z622,Z3940,Z622,Z622⟩,(R Z1427 u124 124),(R (R u42 Z2142 42) u58 58),Z2892⟩,⟨⟨Z790,Z4017,Z790,Z790⟩,Z1565,(R u42 Z2346 42),(R Z3262 u123 123)⟩⟩,⟨⟨⟨Z189,Z3581,Z189,Z189⟩,⟨(R u6 Z1067 6),Z4130,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1784,(R u122 Z2587 122)⟩,⟨⟨Z484,Z3866,Z484,Z484⟩,(R Z1292 u58 58),(R u7 Z1962 7),(R u117 Z2786 117)⟩,⟨⟨(R u70 Z667 70),Z3959,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1482,Z2223,Z2911⟩,⟨⟨Z882,Z4036,Z882,Z882⟩,Z1585,Z2390,Z3317⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3633,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u7 Z1113 7),(R Z4152 u50 50),(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1830,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z522,Z3895,Z522,Z522⟩,(R (R Z1370 u89 89) u123 123),(R u71 Z2004 71),Z2824⟩,⟨⟨(R u7 Z701 7),Z3979,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1512,Z2256,(R (R (R u60 (R Z3078 u58 58) 60) u64 64) u188 188)⟩,⟨⟨Z931,(R Z4056 u50 50),Z931,Z931⟩,Z1621,Z2418,Z3375⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3446,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z983,Z4082,Z983,Z983⟩,(R u65 Z1670 65),(R Z2460 u64 64)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3737,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1163,Z1883,Z2685⟩,⟨⟨Z580,Z3923,Z580,Z580⟩,Z1403,(R u57 (R u42 Z2072 42) 57),Z2860⟩,⟨⟨Z768,(R Z4001 u50 50),Z768,Z768⟩,Z1541,(R (R Z2328 u105 105) u125 125),(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3524,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u117 Z1034 117),Z4104,(R u117 Z1034 117),(R u117 Z1034 117)⟩,Z1746,Z2485⟩,⟨⟨(R u42 Z431 42),Z3823,(R u42 Z431 42),(R u42 Z431 42)⟩,(R u57 Z1220 57),(R u70 Z1935 70),(R (R u117 (R Z2751 u113 113) 117) u125 125)⟩,⟨⟨(R Z630 u69 69),Z3945,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1451,(R Z2191 u59 59),Z2897⟩,⟨⟨(R u1 Z806 1),Z4022,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1570,Z2359,Z3294⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3596,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u6 Z1077 6),Z4134,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1795,Z2597⟩,⟨⟨Z496,Z3875,Z496,Z496⟩,(R u122 Z1315 122),(R u7 Z1974 7),Z2791⟩,⟨⟨(R u70 Z674 70),Z3963,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1488,(R u42 Z2227 42),(R u57 Z2926 57)⟩,⟨⟨Z894,(R Z4041 u50 50),Z894,Z894⟩,Z1593,Z2398,Z3321⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3651,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R u7 Z1124 7),Z4163,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1835,(R Z2645 u123 123)⟩,⟨⟨Z530,Z3903,Z530,Z530⟩,(R (R Z1374 u89 89) u123 123),Z2033,(R u117 Z2835 117)⟩,⟨⟨(R u71 Z714 71),Z3983,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1517,(R (R Z2272 u106 106) u124 124),(R u57 Z3117 57)⟩,⟨⟨Z939,Z4062,Z939,Z939⟩,Z1627,Z2422,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3475,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z991,Z4088,Z991,Z991⟩,Z1693,Z2469⟩,⟨⟨(R u1 Z370 1),Z3758,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1189,(R u117 Z1890 117),(R Z2694 u124 124)⟩,⟨⟨Z607,Z3927,Z607,Z607⟩,Z1409,(R u57 Z2081 57),(R Z2880 u64 64)⟩,⟨⟨Z775,Z4007,Z775,Z775⟩,Z1550,(R u42 Z2335 42),Z3245⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3566,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1041,Z4109,Z1041,Z1041⟩,Z1769,(R u57 Z2503 57)⟩,⟨⟨Z448,Z3829,Z448,Z448⟩,(R u57 Z1234 57),(R u70 Z1944 70),Z2768⟩,⟨⟨(R u6 Z642 6),Z3949,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1462,(R Z2196 u59 59),Z2902⟩,⟨⟨(R u65 Z824 65),Z4026,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1575,Z2371,Z3304⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3611,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u70 Z1093 70),(R Z4140 u50 50),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1800,Z2607⟩,⟨⟨Z506,Z3879,Z506,Z506⟩,Z1336,(R u71 Z1991 71),Z2796⟩,⟨⟨Z682,Z3967,Z682,Z682⟩,Z1494,(R u60 (R u42 Z2235 42) 60),(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨Z913,Z4047,Z913,Z913⟩,(R Z1610 u64 64),Z2409,Z3328⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3690,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u7 Z1130 7),Z1842,(R u60 Z2655 60)⟩,⟨⟨Z554,Z3907,Z554,Z554⟩,(R u60 Z1382 60),Z2042,Z2839⟩,⟨⟨(R u71 Z723 71),Z3987,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1522,Z2280,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z949,Z4067,Z949,Z949⟩,Z1634,Z2429,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3495,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z999,Z4093,Z999,Z999⟩,Z1722,Z2475⟩,⟨⟨(R u1 Z386 1),Z3763,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1198,(R u6 Z1912 6),(R Z2699 u124 124)⟩,⟨⟨Z613,Z3935,Z613,Z613⟩,Z1418,(R u42 Z2130 42),Z2887⟩,⟨⟨Z784,Z4013,Z784,Z784⟩,Z1561,(R u42 Z2341 42),(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3574,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1051 u69 69),Z4124,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1777,(R u122 Z2582 122)⟩,⟨⟨(R Z469 u106 106),Z3837,(R Z469 u106 106),(R Z469 u106 106)⟩,Z1272,(R u70 Z1950 70),(R u117 Z2782 117)⟩,⟨⟨(R u6 Z650 6),Z3953,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1478 u125 125),(R (R Z2219 u105 105) u123 123),Z2907⟩,⟨⟨Z856,Z4032,Z856,Z856⟩,Z1581,Z2382,(R Z3311 u124 124)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3616,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u70 Z1100 70),Z4146,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1824,(R Z2618 u59 59)⟩,⟨⟨Z513,Z3883,Z513,Z513⟩,(R Z1347 u59 59),(R u71 Z1999 71),Z2811⟩,⟨⟨(R u7 Z694 7),Z3975,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1508,(R u60 Z2240 60),(R (R (R u60 (R (R Z3073 u58 58) u59 59) 60) u64 64) u188 188)⟩,⟨⟨Z925,Z4051,Z925,Z925⟩,Z1615,Z2413,Z3339⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3710,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1146 71),Z1849,(R u60 Z2667 60)⟩,⟨⟨Z566,Z3912,Z566,Z566⟩,(R u60 Z1388 60),Z2049,(R u117 Z2844 117)⟩,⟨⟨(R u71 Z730 71),Z3991,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1531,Z2304,(R u122 Z3195 122)⟩,⟨⟨Z958,Z4071,Z958,Z958⟩,Z1638,Z2434,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3441,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z980,Z4078,Z980,Z980⟩,(R u1 Z1650 1),(R Z2456 u64 64)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3721,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1155 71),Z1879,Z2679⟩,⟨⟨Z577,Z3920,Z577,Z577⟩,(R u60 Z1395 60),Z2061,Z2850⟩,⟨⟨Z758,Z3998,Z758,Z758⟩,Z1537,(R (R Z2325 u105 105) u125 125),(R Z3208 u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3519,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1004,Z4100,Z1004,Z1004⟩,(R Z1743 u106 106),Z2482⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3793,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1210,(R u6 Z1923 6),(R (R u117 (R Z2747 u113 113) 117) u125 125)⟩,⟨⟨Z625,Z3942,Z625,Z625⟩,Z1428,Z2170,Z2893⟩,⟨⟨(R u1 Z795 1),Z4018,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1566,(R u42 Z2348 42),(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨Z190,Z3589,Z190,Z190⟩,⟨(R u6 Z1069 6),Z4131,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1786,(R Z2590 u113 113)⟩,⟨⟨Z490,Z3868,Z490,Z490⟩,(R Z1293 u58 58),(R u7 Z1965 7),(R u117 Z2787 117)⟩,⟨⟨(R u70 Z668 70),Z3960,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1485,(R u42 Z2224 42),(R u57 Z2923 57)⟩,⟨⟨Z884,Z4038,Z884,Z884⟩,Z1586,Z2392,Z3318⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3635,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u7 Z1116 7),Z4154,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1831,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z525,Z3899,Z525,Z525⟩,(R (R Z1371 u89 89) u123 123),Z2005,(R Z2829 u53 53)⟩,⟨⟨(R u7 Z703 7),Z3980,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1513,Z2258,(R u57 Z3106 57)⟩,⟨⟨Z933,Z4057,Z933,Z933⟩,Z1622,Z2419,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3469,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z984,(R Z4083 u50 50),Z984,Z984⟩,(R u65 Z1673 65),(R Z2461 u64 64)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3739,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1181,(R u117 Z1884 117),Z2686⟩,⟨⟨Z590,Z3924,Z590,Z590⟩,Z1404,(R u57 (R u42 Z2074 42) 57),Z2865⟩,⟨⟨Z769,(R Z4002 u50 50),Z769,Z769⟩,Z1544,Z2329,(R (R Z3233 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3545,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1035,Z4105,Z1035,Z1035⟩,Z1754,Z2486⟩,⟨⟨(R u42 Z437 42),Z3824,(R u42 Z437 42),(R u42 Z437 42)⟩,(R u57 Z1223 57),(R u70 Z1938 70),(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩,⟨⟨Z633,Z3946,Z633,Z633⟩,Z1452,(R Z2193 u59 59),Z2899⟩,⟨⟨(R u1 Z808 1),Z4023,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1571,Z2363,Z3298⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3602,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u70 Z1086 70),Z4136,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1797,Z2598⟩,⟨⟨Z501,Z3876,Z501,Z501⟩,(R Z1316 u89 89),(R u7 Z1977 7),Z2792⟩,⟨⟨(R u70 Z676 70),Z3964,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1490,(R u60 Z2229 60),(R u57 Z2927 57)⟩,⟨⟨Z896,Z4042,Z896,Z896⟩,Z1599,Z2399,Z3323⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3656,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u7 Z1126 7),Z4164,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1837,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z534,Z3904,Z534,Z534⟩,Z1375,Z2034,(R u117 Z2836 117)⟩,⟨⟨(R u71 Z717 71),Z3984,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1518,(R (R Z2273 u106 106) u124 124),(R u57 Z3118 57)⟩,⟨⟨Z942,Z4063,Z942,Z942⟩,Z1628,Z2424,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3488,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z992,Z4089,Z992,Z992⟩,(R u42 Z1704 42),Z2470⟩,⟨⟨(R u1 Z373 1),Z3759,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1193,(R u117 Z1892 117),(R Z2695 u124 124)⟩,⟨⟨Z609,Z3928,Z609,Z609⟩,Z1412,(R u57 Z2083 57),(R Z2881 u64 64)⟩,⟨⟨Z777,Z4008,Z777,Z777⟩,Z1552,Z2337,Z3246⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3569,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u117 Z1043 117),Z4111,(R u117 Z1043 117),(R u117 Z1043 117)⟩,Z1773,(R u122 Z2578 122)⟩,⟨⟨Z450,Z3830,Z450,Z450⟩,(R u57 Z1235 57),(R u70 Z1946 70),(R (R Z2776 u50 50) u53 53)⟩,⟨⟨(R u6 Z644 6),Z3950,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1468,Z2203,Z2904⟩,⟨⟨(R u65 Z830 65),Z4028,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1576,(R Z2377 u106 106),Z3305⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3613,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u70 Z1095 70),Z4141,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1802,Z2613⟩,⟨⟨Z507,Z3880,Z507,Z507⟩,(R Z1344 u59 59),(R u71 Z1993 71),Z2797⟩,⟨⟨Z686,Z3968,Z686,Z686⟩,Z1499,(R u42 Z2236 42),(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z916,Z4048,Z916,Z916⟩,(R Z1611 u64 64),Z2410,Z3333⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3696,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u71 Z1139 71),Z1846,(R u60 Z2656 60)⟩,⟨⟨Z557,Z3908,Z557,Z557⟩,(R u60 Z1384 60),Z2043,Z2840⟩,⟨⟨(R u71 Z726 71),Z3988,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1523,Z2283,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z950,Z4068,Z950,Z950⟩,Z1635,Z2430,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3498,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1000,Z4094,Z1000,Z1000⟩,Z1725,Z2476⟩,⟨⟨Z391,Z3784,Z391,Z391⟩,Z1200,(R u6 Z1915 6),(R u117 Z2729 117)⟩,⟨⟨Z616,Z3936,Z616,Z616⟩,(R Z1423 u124 124),(R (R u42 Z2138 42) u58 58),Z2888⟩,⟨⟨Z786,Z4014,Z786,Z786⟩,Z1562,(R u42 Z2342 42),(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3575,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1057,(R Z4125 u50 50),Z1057,Z1057⟩,Z1778,(R u122 Z2584 122)⟩,⟨⟨(R Z472 u106 106),Z3841,(R Z472 u106 106),(R Z472 u106 106)⟩,Z1281,(R u70 Z1951 70),(R u117 Z2783 117)⟩,⟨⟨(R u6 Z651 6),Z3954,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R Z1479 u89 89) u125 125),(R (R Z2220 u105 105) u123 123),Z2908⟩,⟨⟨(R Z868 u50 50),Z4033,(R Z868 u50 50),(R Z868 u50 50)⟩,Z1582,Z2383,(R Z3312 u124 124)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3619,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u70 Z1102 70),(R Z4147 u50 50),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1826,(R Z2619 u59 59)⟩,⟨⟨Z516,Z3884,Z516,Z516⟩,(R Z1348 u59 59),(R u71 Z2000 71),Z2814⟩,⟨⟨(R u7 Z695 7),Z3976,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1509,(R u60 Z2242 60),(R (R (R u60 (R (R Z3074 u58 58) u59 59) 60) u64 64) u188 188)⟩,⟨⟨Z926,Z4053,Z926,Z926⟩,Z1616,Z2414,Z3341⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3713,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1148 71),Z1850,(R Z2670 u50 50)⟩,⟨⟨Z568,Z3914,Z568,Z568⟩,(R u60 Z1390 60),Z2051,(R u117 Z2845 117)⟩,⟨⟨(R u71 Z732 71),Z3992,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1532,Z2306,(R u122 Z3196 122)⟩,⟨⟨Z964,Z4073,Z964,Z964⟩,Z1639,Z2435,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3443,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z981,Z4080,Z981,Z981⟩,(R u1 Z1656 1),(R Z2458 u64 64)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3733,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1156 71),Z1880,Z2680⟩,⟨⟨Z578,Z3921,Z578,Z578⟩,Z1396,(R u57 (R u42 Z2067 42) 57),Z2857⟩,⟨⟨Z760,Z3999,Z760,Z760⟩,Z1538,(R Z2326 u125 125),Z3211⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3521,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R (R Z1027 u5 5) u53 53),Z4101,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,(R Z1744 u106 106),Z2483⟩,⟨⟨Z421,Z3816,Z421,Z421⟩,Z1212,(R u6 Z1924 6),(R (R u117 (R Z2748 u113 113) 117) u125 125)⟩,⟨⟨(R Z627 u69 69),Z3943,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1434,Z2175,Z2894⟩,⟨⟨(R u1 Z798 1),Z4019,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1567,Z2357,Z3292⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3591,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u6 Z1073 6),Z4132,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1789,Z2594⟩,⟨⟨Z493,Z3873,Z493,Z493⟩,(R Z1294 u58 58),(R u7 Z1967 7),(R u117 Z2788 117)⟩,⟨⟨(R u70 Z670 70),Z3961,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1486,(R u42 Z2225 42),(R u57 Z2924 57)⟩,⟨⟨Z886,Z4039,Z886,Z886⟩,Z1587,Z2394,Z3319⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3641,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u7 Z1118 7),Z4156,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1832,(R Z2643 u113 113)⟩,⟨⟨Z526,Z3900,Z526,Z526⟩,(R (R Z1372 u89 89) u123 123),Z2011,(R u117 Z2833 117)⟩,⟨⟨(R u7 Z704 7),Z3981,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1514,Z2267,(R u57 Z3111 57)⟩,⟨⟨Z935,Z4059,Z935,Z935⟩,Z1623,Z2420,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3472,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z985,Z4084,Z985,Z985⟩,(R u65 Z1679 65),Z2462⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3756,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1184,(R u117 Z1886 117),Z2689⟩,⟨⟨Z599,(R Z3925 u50 50),Z599,Z599⟩,Z1406,(R u57 Z2076 57),Z2866⟩,⟨⟨Z771,Z4003,Z771,Z771⟩,Z1547,(R u42 Z2330 42),(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3563,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u117 Z1037 117),(R Z4106 u50 50),(R u117 Z1037 117),(R u117 Z1037 117)⟩,Z1760,Z2487⟩,⟨⟨(R u42 Z440 42),Z3826,(R u42 Z440 42),(R u42 Z440 42)⟩,(R u57 Z1225 57),(R u70 Z1940 70),Z2753⟩,⟨⟨(R u6 Z635 6),Z3947,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1453,(R Z2194 u59 59),Z2900⟩,⟨⟨(R u1 Z811 1),Z4024,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1572,Z2365,Z3299⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3606,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u70 Z1089 70),Z4138,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1798,Z2600⟩,⟨⟨Z503,Z3877,Z503,Z503⟩,Z1322,(R u7 Z1978 7),Z2793⟩,⟨⟨(R u70 Z677 70),(R Z3965 u50 50),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1491,(R u60 Z2231 60),(R u57 Z2928 57)⟩,⟨⟨Z898,Z4044,Z898,Z898⟩,Z1601,Z2401,Z3325⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3661,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u7 Z1127 7),Z4167,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1839,Z2647⟩,⟨⟨Z539,Z3905,Z539,Z539⟩,Z1376,Z2038,Z2837⟩,⟨⟨(R u71 Z720 71),Z3985,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1519,(R (R Z2275 u106 106) u124 124),(R u57 Z3124 57)⟩,⟨⟨Z945,Z4064,Z945,Z945⟩,Z1629,Z2425,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3489,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z995,Z4090,Z995,Z995⟩,(R Z1716 u50 50),Z2471⟩,⟨⟨(R u1 Z379 1),Z3760,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1194,(R u117 Z1895 117),(R Z2697 u124 124)⟩,⟨⟨Z610,Z3931,Z610,Z610⟩,Z1413,(R u42 Z2121 42),(R Z2883 u64 64)⟩,⟨⟨Z778,Z4011,Z778,Z778⟩,Z1553,Z2339,Z3247⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3570,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u117 Z1045 117),Z4112,(R u117 Z1045 117),(R u117 Z1045 117)⟩,Z1774,Z2579⟩,⟨⟨Z453,Z3833,Z453,Z453⟩,Z1269,(R u70 Z1947 70),(R u117 Z2780 117)⟩,⟨⟨(R u6 Z647 6),Z3951,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1476 u89 89) u125 125),Z2214,Z2905⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4030,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1578,(R Z2380 u106 106),Z3306⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3614,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u70 Z1097 70),Z4143,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1804,(R Z2615 u59 59)⟩,⟨⟨Z510,Z3881,Z510,Z510⟩,(R Z1345 u59 59),(R u71 Z1994 71),Z2805⟩,⟨⟨(R u7 Z688 7),Z3971,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1500,(R u60 (R u42 Z2237 42) 60),(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨Z919,Z4049,Z919,Z919⟩,(R Z1612 u64 64),Z2411,Z3335⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3707,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1142 71),Z1847,(R u60 Z2664 60)⟩,⟨⟨Z560,Z3910,Z560,Z560⟩,(R u60 Z1385 60),Z2045,Z2841⟩,⟨⟨(R u71 Z727 71),Z3989,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1529,Z2297,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z951,Z4069,Z951,Z951⟩,Z1636,Z2431,Z3408⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3501,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1001,(R Z4095 u50 50),Z1001,Z1001⟩,Z1731,Z2477⟩,⟨⟨(R u65 Z396 65),Z3786,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1202,(R u6 Z1918 6),(R u117 Z2730 117)⟩,⟨⟨Z618,Z3938,Z618,Z618⟩,(R Z1425 u124 124),(R (R u42 Z2140 42) u58 58),Z2889⟩,⟨⟨Z787,Z4015,Z787,Z787⟩,Z1563,Z2343,(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨Z187,Z3577,Z187,Z187⟩,⟨(R u6 Z1060 6),Z4126,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1780,(R u122 Z2585 122)⟩,⟨⟨(R Z473 u106 106),Z3854,(R Z473 u106 106),(R Z473 u106 106)⟩,Z1283,Z1952,(R u117 Z2784 117)⟩,⟨⟨(R u70 Z661 70),Z3955,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1480 u89 89) u125 125),(R Z2221 u123 123),Z2909⟩,⟨⟨Z873,Z4034,Z873,Z873⟩,Z1583,Z2385,(R Z3313 u124 124)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3620,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u70 Z1103 70),(R Z4149 u50 50),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1827,(R Z2620 u59 59)⟩,⟨⟨Z519,Z3885,Z519,Z519⟩,Z1353,(R u71 Z2002 71),Z2815⟩,⟨⟨(R u7 Z697 7),Z3977,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1510,(R u60 Z2243 60),(R (R (R u60 (R (R Z3075 u58 58) u59 59) 60) u64 64) u188 188)⟩,⟨⟨Z928,Z4054,Z928,Z928⟩,Z1617,Z2415,Z3372⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3716,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1150 71),Z1851,Z2674⟩,⟨⟨Z574,Z3915,Z574,Z574⟩,(R u60 Z1391 60),Z2054,(R u117 Z2846 117)⟩,⟨⟨Z735,Z3995,Z735,Z735⟩,Z1533,Z2311,Z3198⟩,⟨⟨Z976,Z4075,Z976,Z976⟩,Z1640,Z2436,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3445,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z982,Z4081,Z982,Z982⟩,(R u1 Z1659 1),(R Z2459 u64 64)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3735,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1158,(R u117 Z1881 117),Z2683⟩,⟨⟨Z579,Z3922,Z579,Z579⟩,Z1402,(R u57 (R u42 Z2070 42) 57),Z2859⟩,⟨⟨Z766,Z4000,Z766,Z766⟩,Z1540,(R (R Z2327 u105 105) u125 125),Z3231⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3522,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1032,Z4103,Z1032,Z1032⟩,(R Z1745 u106 106),Z2484⟩,⟨⟨(R u42 Z425 42),Z3818,(R u42 Z425 42),(R u42 Z425 42)⟩,Z1213,(R u6 Z1925 6),(R (R u117 Z2750 117) u125 125)⟩,⟨⟨(R Z628 u69 69),Z3944,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1450,Z2177,Z2896⟩,⟨⟨(R u1 Z802 1),Z4020,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1569,Z2358,Z3293⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3593,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u6 Z1076 6),(R Z4133 u50 50),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1794,Z2595⟩,⟨⟨Z495,Z3874,Z495,Z495⟩,Z1312,(R u7 Z1968 7),Z2790⟩,⟨⟨(R u70 Z673 70),Z3962,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1487,(R u60 (R u42 Z2226 42) 60),(R u57 Z2925 57)⟩,⟨⟨Z892,Z4040,Z892,Z892⟩,Z1588,Z2396,Z3320⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3642,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u7 Z1120 7),Z4157,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1833,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z527,Z3902,Z527,Z527⟩,(R Z1373 u123 123),Z2025,(R u117 Z2834 117)⟩,⟨⟨(R u7 Z706 7),Z3982,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1516,(R (R Z2270 u106 106) u124 124),(R u57 Z3112 57)⟩,⟨⟨Z937,Z4061,Z937,Z937⟩,Z1626,Z2421,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3473,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z986,Z4086,Z986,Z986⟩,(R (R Z1687 u105 105) u113 113),Z2467⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3757,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1186,Z1889,Z2692⟩,⟨⟨(R Z602 u5 5),(R Z3926 u50 50),(R Z602 u5 5),(R Z602 u5 5)⟩,Z1407,(R u57 Z2078 57),Z2871⟩,⟨⟨Z772,Z4004,Z772,Z772⟩,Z1549,Z2332,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3564,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u117 Z1039 117),Z4107,(R u117 Z1039 117),(R u117 Z1039 117)⟩,Z1763,(R u57 Z2502 57)⟩,⟨⟨Z442,Z3827,Z442,Z442⟩,(R u57 Z1229 57),(R u70 Z1941 70),Z2767⟩,⟨⟨(R u6 Z638 6),Z3948,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1456,(R Z2195 u59 59),Z2901⟩,⟨⟨(R u65 Z821 65),(R Z4025 u50 50),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1573,Z2369,Z3300⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3610,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u70 Z1091 70),Z4139,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1799,Z2601⟩,⟨⟨Z504,Z3878,Z504,Z504⟩,Z1328,(R u71 Z1988 71),Z2794⟩,⟨⟨(R u70 Z679 70),(R Z3966 u50 50),(R u70 Z679 70),(R u70 Z679 70)⟩,Z1492,(R u60 Z2233 60),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z907,Z4046,Z907,Z907⟩,(R Z1609 u64 64),Z2404,Z3327⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3689,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u7 Z1129 7),Z1841,(R u60 Z2652 60)⟩,⟨⟨Z540,Z3906,Z540,Z540⟩,(R u60 Z1379 60),Z2039,Z2838⟩,⟨⟨(R u71 Z721 71),Z3986,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1520,Z2276,Z3158⟩,⟨⟨Z947,Z4065,Z947,Z947⟩,Z1632,Z2427,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3491,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z998,Z4092,Z998,Z998⟩,Z1720,Z2473⟩,⟨⟨(R u1 Z383 1),Z3762,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1196,(R Z1900 u69 69),(R Z2698 u124 124)⟩,⟨⟨Z612,Z3932,Z612,Z612⟩,Z1415,(R u42 Z2124 42),(R Z2884 u64 64)⟩,⟨⟨Z781,Z4012,Z781,Z781⟩,Z1555,(R u42 Z2340 42),Z3257⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3572,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u117 Z1048 117),Z4123,(R u117 Z1048 117),(R u117 Z1048 117)⟩,Z1775,(R u122 Z2581 122)⟩,⟨⟨Z459,Z3835,Z459,Z459⟩,Z1270,(R u70 Z1949 70),(R u117 Z2781 117)⟩,⟨⟨(R u6 Z648 6),Z3952,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R Z1477 u89 89) u125 125),(R (R Z2217 u105 105) u123 123),Z2906⟩,⟨⟨Z845,Z4031,Z845,Z845⟩,Z1579,(R Z2381 u106 106),Z3310⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3615,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u70 Z1099 70),Z4145,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1805,(R Z2616 u59 59)⟩,⟨⟨Z512,Z3882,Z512,Z512⟩,(R Z1346 u59 59),(R u71 Z1997 71),Z2806⟩,⟨⟨(R u7 Z691 7),Z3972,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1502,(R u60 (R u42 Z2239 42) 60),(R (R u122 (R Z2998 u106 106) 122) u124 124)⟩,⟨⟨Z921,Z4050,Z921,Z921⟩,(R Z1613 u64 64),Z2412,Z3337⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3708,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1144 71),Z1848,(R u60 Z2665 60)⟩,⟨⟨Z561,Z3911,Z561,Z561⟩,Z1386,Z2048,(R u117 Z2843 117)⟩,⟨⟨(R u71 Z729 71),Z3990,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1530,Z2299,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z952,(R Z4070 u50 50),Z952,Z952⟩,Z1637,Z2433,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3512,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1002,Z4096,Z1002,Z1002⟩,(R Z1741 u106 106),Z2480⟩,⟨⟨(R u65 Z399 65),Z3789,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1204,(R u6 Z1920 6),(R u117 Z2736 117)⟩,⟨⟨Z619,Z3939,Z619,Z619⟩,(R Z1426 u124 124),(R (R u42 Z2141 42) u58 58),Z2890⟩,⟨⟨Z789,Z4016,Z789,Z789⟩,Z1564,Z2345,(R Z3261 u125 125)⟩⟩,⟨⟨⟨Z188,Z3579,Z188,Z188⟩,⟨(R u6 Z1063 6),Z4128,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1783,Z2586⟩,⟨⟨Z474,Z3861,Z474,Z474⟩,(R Z1291 u58 58),Z1958,(R u117 Z2785 117)⟩,⟨⟨(R u70 Z664 70),Z3956,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1481,(R (R Z2222 u105 105) u123 123),Z2910⟩,⟨⟨Z875,Z4035,Z875,Z875⟩,Z1584,Z2388,(R Z3316 u124 124)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3632,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1105,(R Z4151 u50 50),Z1105,Z1105⟩,Z1828,Z2639⟩,⟨⟨Z521,Z3886,Z521,Z521⟩,Z1365,(R u71 Z2003 71),Z2823⟩,⟨⟨(R u7 Z700 7),Z3978,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1511,Z2254,(R (R u60 (R (R Z3076 u58 58) u59 59) 60) u188 188)⟩,⟨⟨Z929,Z4055,Z929,Z929⟩,Z1620,Z2416,Z3373⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3718,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1152 71),Z1852,Z2676⟩,⟨⟨Z575,Z3916,Z575,Z575⟩,(R u60 Z1393 60),Z2059,(R u117 Z2847 117)⟩,⟨⟨Z739,Z3996,Z739,Z739⟩,Z1534,Z2317,(R u122 Z3201 122)⟩,⟨⟨Z978,Z4076,Z978,Z978⟩,(R u1 Z1644 1),Z2440,Z3427⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2437602 ok2437602)
