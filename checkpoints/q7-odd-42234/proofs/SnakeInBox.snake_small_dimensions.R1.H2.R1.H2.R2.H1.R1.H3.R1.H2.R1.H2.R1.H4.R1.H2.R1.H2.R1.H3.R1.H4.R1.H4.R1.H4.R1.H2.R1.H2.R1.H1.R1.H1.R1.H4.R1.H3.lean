import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s2438093 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 131407411994831) (lf 155653) (lf 155653)) (node (lf 88255274378863047984037892) (lf 12215001142) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 35738356244535) (lf 5973401673)) (node (node (lf 647185) (lf 16980484317) (lf 647185) (lf 647185)) (node (lf 129204361732267) (lf 131953475846196) (lf 129204361732267) (lf 129204361732267)) (lf 46734143692867) (lf 69825364451415)) (node (node (lf 30238650327059) (lf 3227943) (lf 30238650327059) (lf 30238650327059)) (node (lf 132504104607917) (lf 138553095848026) (lf 132504104607917) (lf 132504104607917)) (lf 128107132035269) (lf 1062977070777794724)) (node (node (lf 14832345243) (lf 12885991488) (lf 14832345243) (lf 14832345243)) (lf 101717107974297) (lf 14966972619) (lf 130857723322570))) (node (node (node (lf 73733) (lf 132507192107217) (lf 73733) (lf 73733)) (node (lf 56628003282983) (lf 15436226662) (lf 56628003282983) (lf 56628003282983)) (lf 106115691405471) (lf 14564270233)) (node (node (lf 270353) (lf 140203706269886) (lf 270353) (lf 270353)) (node (lf 7315234853) (lf 109963645616186) (lf 7315234853) (lf 7315234853)) (lf 117111747322053) (lf 17114587295)) (node (node (lf 7896026205551422750854) (lf 3277117) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 31339638579237) (lf 139654889193596) (lf 31339638579237) (lf 31339638579237)) (lf 12175328519692063703115) (lf 1071984270166769830)) (node (node (lf 6375858207) (lf 16107217008) (lf 6375858207) (lf 6375858207)) (lf 4501284810151336230954) (lf 16174948557) (lf 68726792429645))) (node (node (node (lf 1630343) (lf 1007699) (lf 1630343) (lf 1630343)) (node (lf 6715398561535624495238) (lf 117657945423896) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 9371806279240076607646) (lf 122060556427418)) (node (node (lf 10403094675) (lf 3260675) (lf 10403094675) (lf 10403094675)) (node (lf 4228259887) (lf 128655746220096) (lf 4228259887) (lf 4228259887)) (lf 98531217785703672605851654) (lf 14832836769)) (node (node (lf 7969822190145161576584) (lf 3342673) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 279253966913945622) (lf 7315497035) (lf 57731139051561)) (node (node (lf 10625473221738958618640) (lf 12214919222) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 68723839311931) (lf 46734814781461) (lf 139104396091597))) (node (node (node (lf 368669) (lf 8523849851) (lf 368669) (lf 368669)) (node (lf 128105521160357) (lf 125355600674856) (lf 128105521160357) (lf 128105521160357)) (lf 869299194305052832) (lf 14832853197)) (node (node (lf 99516339626131) (lf 3244303) (lf 99516339626131) (lf 99516339626131)) (node (lf 16040452263) (lf 126458065109076) (lf 16040452263) (lf 16040452263)) (lf 1646665) (lf 7181459491)) (node (node (lf 120409073901723) (lf 1089543) (lf 120409073901723) (lf 120409073901723)) (lf 35737953558569) (lf 15906611405) (lf 1049465172316979368)) (node (node (lf 3422871587) (lf 15436144742) (lf 3422871587) (lf 3422871587)) (lf 139101174472891) (lf 423386749323591702) (lf 69826438324303)))) (node (node (node (node (lf 9518817198302440767492) (lf 140203773452495) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 99517413531813) (lf 12886089792) (lf 99517413531813) (lf 99517413531813)) (lf 35738356211743) (lf 48933972287513)) (node (node (lf 1302673) (lf 2089087) (lf 1302673) (lf 1302673)) (node (lf 102816082649251) (lf 105565330604086) (lf 102816082649251) (lf 102816082649251)) (lf 55531042021443) (lf 69825364418639)) (node (node (lf 100615582834835) (lf 3244331) (lf 100615582834835) (lf 100615582834835)) (node (lf 8855301943827497320592) (lf 131956697071716) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 7969930299079227113608) (lf 495453140528414790)) (node (node (lf 12684861589) (lf 14228168788) (lf 12684861589) (lf 12684861589)) (lf 106115288703145) (lf 16040845519) (lf 130857655943338))) (node (node (node (lf 1122437) (lf 132507191877809) (lf 1122437) (lf 1122437)) (node (lf 88858040197222780681601030) (lf 16107315312) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 140200686117047) (lf 51133398212635)) (node (node (lf 1319057) (lf 8523849841) (lf 1319057) (lf 1319057)) (node (lf 11611234469) (lf 125356808634426) (lf 11611234469) (lf 11611234469)) (lf 8412670170696942895236) (lf 140202699612367)) (node (node (lf 3246879172297385738248) (lf 3178821) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 270246767524986916) (lf 129206375243971) (lf 7047274597)) (node (node (lf 12819112095) (lf 17046741118) (lf 12819112095) (lf 12819112095)) (lf 105016045559979) (lf 6107603027) (lf 132507057873125))) (node (node (node (lf 79791760533807327459983364) (lf 679987) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 31338833174565) (lf 128653061865496) (lf 31338833174565) (lf 31338833174565)) (lf 106115691421873) (lf 1810525)) (node (node (lf 29138736029715) (lf 3350935) (lf 29138736029715) (lf 29138736029715)) (node (lf 4228243495) (lf 116561655005256) (lf 4228243495) (lf 4228243495)) (lf 127007083520195) (lf 122060556402848)) (node (node (lf 50031738740763) (lf 3342687) (lf 50031738740763) (lf 50031738740763)) (lf 105015777091751) (lf 6241755205) (lf 132506789404901)) (node (node (lf 10805829785) (lf 12886007872) (lf 10805829785) (lf 10805829785)) (lf 68723570860077) (lf 396363501956268052) (lf 8855504637150434525356))) (node (node (node (lf 1286289) (lf 8523833451) (lf 1286289) (lf 1286289)) (node (lf 8560081976655523119240) (lf 138549740404776) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 4765294659) (lf 139103053766869)) (node (node (lf 117110136316053) (lf 3178773) (lf 117110136316053) (lf 117110136316053)) (node (lf 26941189365801) (lf 139652204838996) (lf 26941189365801) (lf 26941189365801)) (lf 44535120453641) (lf 55531981545509)) (node (node (lf 981886983952621714) (lf 1089553) (lf 981886983952621714) (lf 981886983952621714)) (lf 3825655833) (lf 6376005711) (lf 59930564976683)) (node (node (lf 11476983971) (lf 16107233392) (lf 11476983971) (lf 11476983971)) (lf 139100906021037) (lf 122610110881991) (lf 110620845065368920025317422)))) (node (node (node (node (lf 1204359) (lf 8855513644349823500462) (lf 1204359) (lf 1204359)) (node (lf 8412490009117514285188) (lf 14228267092) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 69823216705591) (lf 119311441764553)) (node (node (lf 1433735) (lf 8523604031) (lf 1433735) (lf 1433735)) (node (lf 837765199746654370) (lf 119858981978166) (lf 837765199746654370) (lf 837765199746654370)) (lf 55531042086981) (lf 14967070935)) (node (node (lf 118209782161559) (lf 3244337) (lf 118209782161559) (lf 118209782161559)) (node (lf 3557187603) (lf 131956831289446) (lf 3557187603) (lf 3557187603)) (lf 8560262142083443753096) (lf 495452590436827174)) (node (node (lf 1302559) (lf 14630821978) (lf 1302559) (lf 1302559)) (lf 864792845495992488) (lf 12396576851988690042896) (lf 68726792478821))) (node (node (node (lf 1105927) (lf 132506789224625) (lf 1105927) (lf 1105927)) (node (lf 127004935774371) (lf 17046839422) (lf 127004935774371) (lf 127004935774371)) (lf 105015911309471) (lf 4501428942933745811482)) (node (node (lf 1543675923) (lf 1024065) (lf 1543675923) (lf 1543675923)) (node (lf 12685025453) (lf 138550948364346) (lf 12685025453) (lf 12685025453)) (lf 47833655337027) (lf 9371950412022486253726)) (node (node (lf 101715094462613) (lf 3227975) (lf 101715094462613) (lf 101715094462613)) (lf 270246767524872212) (lf 129207314768067) (lf 7047274569)) (node (node (lf 14966579355) (lf 1187975) (lf 14966579355) (lf 14966579355)) (lf 104466222637226) (lf 5839151171) (lf 139104127639781))) (node (node (node (lf 7379382255801213173892) (lf 2072757) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3837174991453258285064) (lf 98967321215016) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 106115691323553) (lf 68725718605901)) (node (node (lf 46731190542357) (lf 3178765) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879702699) (lf 126457259802696) (lf 11879702699) (lf 11879702699)) (lf 118211393151171) (lf 6913040483)) (node (node (lf 87421711769747) (lf 3211631) (lf 87421711769747) (lf 87421711769747)) (lf 101167352037526) (lf 13758980293) (lf 132506789404841)) (node (node (lf 12953329821) (lf 14228185172) (lf 12953329821) (lf 12953329821)) (lf 68723839311925) (lf 14832804037) (lf 62129856929895))) (node (node (node (lf 1417349) (lf 8255266875) (lf 1417349) (lf 1417349)) (node (lf 1400875) (lf 105565196386356) (lf 1400875) (lf 1400875)) (lf 6644359235) (lf 14832804045)) (node (node (lf 7822230220957885309060) (lf 3277083) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 91882494649641645491191824) (lf 128657222615126) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 3837319128084159971336) (lf 468429893160960036)) (node (node (lf 4093911069) (lf 11275378728) (lf 4093911069) (lf 4093911069)) (lf 31339638497305) (lf 6375989319) (lf 4058770143806306730026)) (node (node (lf 55528088969251) (lf 17046757502) (lf 55528088969251) (lf 55528088969251)) (lf 139101174472885) (lf 122060287959190) (lf 132507192090831)))) (node (node (node (node (lf 1597587) (lf 1974385) (lf 1597587) (lf 1597587)) (node (lf 1368103) (lf 14630920282) (lf 1368103) (lf 1368103)) (lf 69823216672799) (lf 119311441666201)) (node (node (lf 1695919) (lf 140203773386943) (lf 1695919) (lf 1695919)) (node (lf 3020251173) (lf 131953610063926) (lf 3020251173) (lf 3020251173)) (lf 117111478853827) (lf 14967038159)) (node (node (lf 118209782210711) (lf 3162419) (lf 118209782210711) (lf 118209782210711)) (node (lf 3959840803) (lf 138554169589866) (lf 3959840803) (lf 3959840803)) (lf 58829979639883) (lf 130857454854342)) (node (node (lf 2080595991) (lf 15436128358) (lf 2080595991) (lf 2080595991)) (lf 1531963) (lf 132505178595529) (lf 68726792478765))) (node (node (node (lf 581639) (lf 1085498367919390896) (lf 581639) (lf 581639)) (node (lf 100617059360931) (lf 102264782405656) (lf 100617059360931) (lf 100617059360931)) (lf 140200551833775) (lf 122610379350171)) (node (node (lf 1812127763) (lf 3187075) (lf 1812127763) (lf 1812127763)) (node (lf 15906349229) (lf 117660629778496) (lf 15906349229) (lf 15906349229)) (lf 56630687899719) (lf 14967054545)) (node (node (lf 6789122479188201341064) (lf 3244363) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1499191) (lf 1053962173263995074) (lf 62129454227529)) (node (node (lf 8191210140627843104918) (lf 11275395112) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 104466155389082) (lf 1744981) (lf 139104127639725))) (node (node (node (lf 630801) (lf 138553767657652) (lf 630801) (lf 630801)) (node (lf 128104447402149) (lf 109962437656616) (lf 128104447402149) (lf 128104447402149)) (lf 106115288670369) (lf 12839352759550854397980)) (node (node (lf 83418980732527781374738436) (lf 3293453) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11745452199) (lf 139651399532616) (lf 11745452199) (lf 11745452199)) (lf 7896134315035445444742) (lf 7181492323)) (node (node (lf 120407060603027) (lf 3252619) (lf 120407060603027) (lf 120407060603027)) (lf 35737953558581) (lf 14832771277) (lf 128108474212521)) (node (node (lf 2885984291) (lf 14630838362) (lf 2885984291) (lf 2885984291)) (lf 95509714830349899919622172) (lf 1761367) (lf 62129856897071))) (node (node (node (lf 1679533) (lf 8389501021) (lf 1679533) (lf 1679533)) (node (lf 58827831861283) (lf 119858847760436) (lf 58827831861283) (lf 58827831861283)) (lf 13624713411) (lf 16980353181)) (node (node (lf 47830433718291) (lf 3277089) (lf 47830433718291) (lf 47830433718291)) (node (lf 132503030849705) (lf 125358956118106) (lf 132503030849705) (lf 132503030849705)) (lf 128107132035271) (lf 15638241445)) (node (node (lf 6241624093) (lf 12214902838) (lf 6241624093) (lf 6241624093)) (lf 4362543129) (lf 14027448519) (lf 131407546245323)) (node (node (lf 55528357437477) (lf 11275477032) (lf 55528357437477) (lf 55528357437477)) (lf 9298023808194401632412) (lf 1777753) (lf 132507192058031))))) (node (node (node (node (node (lf 548869) (lf 131407411994799) (lf 548869) (lf 548869)) (node (lf 95119098552483) (lf 12482723857) (lf 95119098552483) (lf 95119098552483)) (lf 35738356244511) (lf 48934106505241)) (node (node (lf 385055) (lf 16980484285) (lf 385055) (lf 385055)) (node (lf 102815948431523) (lf 138550545711156) (lf 102815948431523) (lf 102815948431523)) (lf 55530236715075) (lf 52232909938719)) (node (node (lf 47832446984211) (lf 3309863) (lf 47832446984211) (lf 47832446984211)) (node (lf 132504104607913) (lf 139652607492186) (lf 132504104607913) (lf 132504104607913)) (lf 128107668906181) (lf 1892455)) (node (node (lf 10805813397) (lf 13422362629) (lf 10805813397) (lf 10805813397)) (lf 106115288719529) (lf 16040714443) (lf 130857723322538))) (node (node (node (lf 172037) (lf 132507192107185) (lf 172037) (lf 172037)) (node (lf 56628540153895) (lf 15704342545) (lf 56628540153895) (lf 56628540153895)) (lf 140200686117051) (lf 977398781112287384)) (node (node (lf 401425) (lf 140203706269886) (lf 401425) (lf 401425)) (node (lf 7315365933) (lf 116560715481146) (lf 7315365933) (lf 7315365933)) (lf 125907840344261) (lf 122610245099727)) (node (node (lf 1253401) (lf 3309885) (lf 1253401) (lf 1253401)) (lf 33538661834789) (lf 113813212455107) (lf 130857387475110)) (node (node (lf 3468267126628559306774) (lf 16912449541) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 4501284810151336230938) (lf 16174948553) (lf 68726792429613))) (node (node (node (lf 1122313) (lf 1007667) (lf 1122313) (lf 1122313)) (node (lf 8486285992611741450374) (lf 119856968712216) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1581121) (lf 999920078253801626)) (node (node (lf 10403111059) (lf 3285391) (lf 10403111059) (lf 10403111059)) (node (lf 7449485359) (lf 131954281152576) (lf 7449485359) (lf 7449485359)) (lf 98531217821735768159698950) (lf 14832771233)) (node (node (lf 7969822190145161560200) (lf 3277149) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 252231819058266134) (lf 5436448837) (lf 7584161865)) (node (node (lf 10625612834976808796176) (lf 12482723847) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 33539064504365) (lf 51132995510293) (lf 139104396091565))) (node (node (node (lf 630813) (lf 8389615723) (lf 630813) (lf 630813)) (node (lf 128104984289417) (lf 126455112319016) (lf 128104984289417) (lf 128104984289417)) (lf 869299194036617376) (lf 16980353243)) (node (node (lf 117108525670547) (lf 3260687) (lf 117108525670547) (lf 117108525670547)) (node (lf 16040583343) (lf 128657088397396) (lf 16040583343) (lf 16040583343)) (lf 44535120453701) (lf 1876069)) (node (node (lf 120409073868947) (lf 1106053) (lf 120409073868947) (lf 120409073868947)) (lf 35737953558553) (lf 8707854109071898132676) (lf 1080992018976014504)) (node (node (lf 3615787041520735256611) (lf 15704342535) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 103916399665325) (lf 396364601467912214) (lf 69826438324271)))) (node (node (node (node (lf 1204357) (lf 140203773452463) (lf 1204357) (lf 1204357)) (node (lf 125905692598437) (lf 13422362641) (lf 125905692598437) (lf 125905692598437)) (lf 69823350956087) (lf 5973385241)) (node (node (lf 1433745) (lf 8523833455) (lf 1433745) (lf 1433745)) (node (lf 129204361715875) (lf 109963377180726) (lf 129204361715875) (lf 129204361715875)) (lf 46734412161093) (lf 69825364418591)) (node (node (lf 118207768879251) (lf 3309867) (lf 118207768879251) (lf 118207768879251)) (node (lf 3691421747) (lf 138553766936676) (lf 3691421747) (lf 3691421747)) (lf 8560226109437932765320) (lf 495453140528414758)) (node (node (lf 14832345237) (lf 14362001413) (lf 14832345237) (lf 14832345237)) (lf 106115288703129) (lf 8781650092566125297862) (lf 1941613))) (node (node (node (lf 1220741) (lf 132507057856721) (lf 1220741) (lf 1220741)) (node (lf 88859811084653856798556166) (lf 16912449553) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 140200686117039) (lf 52232909905995)) (node (node (lf 1450129) (lf 1040497) (lf 1450129) (lf 1450129)) (node (lf 12684992683) (lf 126456320278586) (lf 12684992683) (lf 12684992683)) (lf 8412670172895966150788) (lf 140202699612319)) (node (node (lf 3246879176145877778440) (lf 3227973) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 270246767524986900) (lf 129207314784459) (lf 57731273498697)) (node (node (lf 14966595743) (lf 139271) (lf 14966595743) (lf 14966595743)) (lf 105016045559963) (lf 5704933443) (lf 139104396091627))) (node (node (node (lf 79791760605864921497911300) (lf 67076786634802) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 22542605918217) (lf 131951596797976) (lf 22542605918217) (lf 22542605918217)) (lf 106115691421857) (lf 51133398294605)) (node (node (lf 46730922074131) (lf 3178761) (lf 46730922074131) (lf 46730922074131)) (node (lf 7449468967) (lf 117661166649416) (lf 7449468967) (lf 7449468967)) (lf 118211393167559) (lf 122060556337312)) (node (node (lf 50031738707987) (lf 3244397) (lf 50031738707987) (lf 50031738707987)) (lf 105015642742935) (lf 7315497029) (lf 128108608659657)) (node (node (lf 12953329823) (lf 13422362631) (lf 12953329823) (lf 12953329823)) (lf 68723570860061) (lf 414379549934518292) (lf 9298226494919463764140))) (node (node (node (lf 1417361) (lf 8523833435) (lf 1417361) (lf 1417361)) (node (lf 8560118005452542083208) (lf 139649252048936) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 5033730115) (lf 121510733455517)) (node (node (lf 6641530511650192507012) (lf 3227925) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 35737416605737) (lf 119861129461846) (lf 35737416605737) (lf 35737416605737)) (lf 3837319128084159971396) (lf 59930162274341)) (node (node (lf 1286173) (lf 1187973) (lf 1286173) (lf 1286173)) (lf 35737953542185) (lf 7449747535) (lf 58830516477995)) (node (node (lf 93469629776035) (lf 16912449543) (lf 93469629776035) (lf 93469629776035)) (lf 139100906021021) (lf 122610110881943) (lf 110621361578709332567638062)))) (node (node (node (node (lf 1335431) (lf 9372026984762365821102) (lf 1335431) (lf 1335431)) (node (lf 8412526037914533249156) (lf 14362001425) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 69823216705583) (lf 119311441764505)) (node (node (lf 1695879) (lf 69827243663423) (lf 1695879) (lf 1695879)) (node (lf 1053937981860438178) (lf 125356540198966) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 97926090784102505085681668) (lf 14967070927)) (node (node (lf 100615985488019) (lf 3260721) (lf 100615985488019) (lf 100615985488019)) (node (lf 3959873587) (lf 138553901154406) (lf 3959873587) (lf 3959873587)) (lf 1663051) (lf 131407277777063)) (node (node (lf 2214846487) (lf 15301640197) (lf 2214846487) (lf 2214846487)) (lf 864792845495992472) (lf 12396716465226540220432) (lf 59930565189709))) (node (node (node (lf 73735) (lf 1085498367919587536) (lf 73735) (lf 73735)) (node (lf 100617059377319) (lf 92369177608216) (lf 100617059377319) (lf 100617059377319)) (lf 140200551866551) (lf 4501419935184131276826)) (node (node (lf 1812111379) (lf 8389533761) (lf 1812111379) (lf 1812111379)) (node (lf 15906250925) (lf 139650460008506) (lf 15906250925) (lf 15906250925)) (lf 56629748359235) (lf 14967087321)) (node (node (lf 101715631349911) (lf 3342663) (lf 101715631349911) (lf 101715631349911)) (lf 103915996881045) (lf 981897982156300482) (lf 7047274537)) (node (node (lf 12819095703) (lf 10200743943) (lf 12819095703) (lf 12819095703)) (lf 104466222637210) (lf 5839151123) (lf 130307900350669))) (node (node (node (lf 7379454313395251101828) (lf 1876181) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 3837174995301750325256) (lf 100066832859176) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 106115557171377) (lf 68725718605853)) (node (node (lf 46732801155093) (lf 3195149) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879702695) (lf 128656283091016) (lf 11879702695) (lf 11879702695)) (lf 127007486173379) (lf 7181475939)) (node (node (lf 102815008792731) (lf 3285391) (lf 102815008792731) (lf 102815008792731)) (lf 855785096552431766) (lf 14832738507) (lf 128108608430249)) (node (node (lf 12953329817) (lf 14362001415) (lf 12953329817) (lf 12953329817)) (lf 68723570810925) (lf 121510330671253) (lf 69826572574827))) (node (node (node (lf 1679493) (lf 8255135803) (lf 1679493) (lf 1679493)) (node (lf 58827026571307) (lf 109963242962996) (lf 58827026571307) (lf 58827026571307)) (lf 5570650179) (lf 16980353237)) (node (node (lf 1237015) (lf 3178785) (lf 1237015) (lf 1237015)) (node (lf 106114751783085) (lf 131955757547606) (lf 106114751783085) (lf 106114751783085)) (lf 3837319128084159954952) (lf 486445941139210276)) (node (node (lf 6241394717) (lf 12080021509) (lf 6241394717) (lf 6241394717)) (lf 3825639465) (lf 7449731143) (lf 4501501009324950503466)) (node (node (lf 29140078338083) (lf 10200743953) (lf 29140078338083) (lf 29140078338083)) (lf 139101174472877) (lf 118761685827734) (lf 132507192090799)))) (node (node (node (node (lf 1597603) (lf 7584194641) (lf 1597603) (lf 1597603)) (node (lf 30239321546787) (lf 15301640209) (lf 30239321546787) (lf 30239321546787)) (lf 96114251527134608856825886) (lf 14564368585)) (node (node (lf 927837191354318982) (lf 17114710238) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 4094042157) (lf 138550679928886) (lf 4094042157) (lf 4094042157)) (lf 125907571876035) (lf 17114587351)) (node (node (lf 6715326495144419672198) (lf 3195187) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3959840787) (lf 139653681234026) (lf 3959840787) (lf 3959840787)) (lf 58829979607107) (lf 130857454854310)) (node (node (lf 6375596059) (lf 15704342533) (lf 6375596059) (lf 6375596059)) (lf 33539064487963) (lf 16174948559) (lf 68727060930661))) (node (node (node (lf 1122439) (lf 1085498367650955440) (lf 1122439) (lf 1122439)) (node (lf 127005338427555) (lf 105563317338136) (lf 127005338427555) (lf 127005338427555)) (lf 140200551833759) (lf 121510733373595)) (node (node (lf 5570224147) (lf 3195139) (lf 5570224147) (lf 5570224147)) (node (lf 8707709976289488486564) (lf 119859653066816) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 56630687883331) (lf 14967054497)) (node (node (lf 7969714099905612644488) (lf 3342667) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 30239992635415) (lf 1053962173398212802) (lf 62129454227497)) (node (node (lf 1318945) (lf 12080021511) (lf 1318945) (lf 1318945)) (lf 1548349) (lf 48933972369429) (lf 139104396091621))) (node (node (node (lf 237573) (lf 860249) (lf 237573) (lf 237573)) (node (lf 97318121824393) (lf 116559507521576) (lf 97318121824393) (lf 97318121824393)) (lf 7121298999747529801888) (lf 12839492372788972978204)) (node (node (lf 86321931657363) (lf 3326221) (lf 86321931657363) (lf 86321931657363)) (node (lf 12819226795) (lf 117661971955796) (lf 12819226795) (lf 12819226795)) (lf 8486430125394151096454) (lf 6913024067)) (node (node (lf 120409073885339) (lf 3187075) (lf 120409073885339) (lf 120409073885339)) (lf 31339772813353) (lf 15906513101) (lf 132506789159081)) (node (node (lf 3422855203) (lf 15301640199) (lf 3422855203) (lf 3422855203)) (lf 106115557187765) (lf 52232641470487) (lf 69826438324327))) (node (node (node (lf 918828892453732484) (lf 8389500989) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 10994520702001000833058) (lf 125356405981236) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 13624729795) (lf 9298154428528259072156)) (node (node (lf 30238650343447) (lf 3178789) (lf 30238650343447) (lf 30238650343447)) (node (lf 132504104607919) (lf 126458467762266) (lf 132504104607919) (lf 132504104607919)) (lf 114912455614601) (lf 128108474179749)) (node (node (lf 10805813403) (lf 12482723845) (lf 10805813403) (lf 10805813403)) (lf 3825541145) (lf 14966989007) (lf 131407546245291)) (node (node (lf 55528894308389) (lf 12080021521) (lf 55528894308389) (lf 55528894308389)) (lf 9298010295745849426076) (lf 48934106603593) (lf 140203907735759))))) (node (node (node (node (node (lf 548883) (lf 140203773485263) (lf 548883) (lf 548883)) (node (lf 99517145063587) (lf 12483436602) (lf 99517145063587) (lf 99517145063587)) (lf 69823350956091) (lf 5973401625)) (node (node (lf 647199) (lf 16980353213) (lf 647199) (lf 647199)) (node (lf 129204227498147) (lf 139650057355316) (lf 129204227498147) (lf 129204227498147)) (lf 46734412128323) (lf 69825364451407)) (node (node (lf 47832447049751) (lf 3162411) (lf 47832447049751) (lf 47832447049751)) (node (lf 7084346957107568115856) (lf 126459138850916) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 128107668971721) (lf 56631493189671)) (node (node (lf 12684894365) (lf 13422862408) (lf 12684894365) (lf 12684894365)) (lf 106115288719513) (lf 14966972615) (lf 1071986469458493610))) (node (node (node (lf 303109) (lf 132507192074449) (lf 303109) (lf 303109)) (node (lf 56628540137507) (lf 15704662122) (lf 56628540137507) (lf 56628540137507)) (lf 106115691372719) (lf 1794139)) (node (node (lf 663569) (lf 140203706269886) (lf 663569) (lf 663569)) (node (lf 3984766962290204688420) (lf 117660227125306) (lf 3984766962290204688420) (lf 3984766962290204688420)) (lf 7822338331541218279556) (lf 140202699612375)) (node (node (lf 31338296188951) (lf 3277119) (lf 31338296188951) (lf 31338296188951)) (lf 29140480991253) (lf 120410416455883) (lf 1908841)) (node (node (lf 10805829787) (lf 16912523388) (lf 10805829787) (lf 10805829787)) (lf 4501275802401721630746) (lf 8855378520966094717072) (lf 110016382146554406048989228))) (node (node (node (lf 40134926082057) (lf 811091) (lf 40134926082057) (lf 40134926082057)) (node (lf 8486322024707295297670) (lf 125354526933016) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 2398355985748246003744) (lf 120960977551514)) (node (node (lf 84672462880915) (lf 3293443) (lf 84672462880915) (lf 84672462880915)) (node (lf 3154468903) (lf 138551351017536) (lf 3154468903) (lf 3154468903)) (lf 113812943986883) (lf 122060556402896)) (node (node (lf 1269787) (lf 3342685) (lf 1269787) (lf 1269787)) (lf 279253966913847318) (lf 6241787981) (lf 7584161833)) (node (node (lf 10805829789) (lf 12483354682) (lf 10805829789) (lf 10805829789)) (lf 33539064504349) (lf 414379549934633028) (lf 9298240007368016167116))) (node (node (node (lf 630829) (lf 8389615707) (lf 630829) (lf 630829)) (node (lf 6789194545579406164104) (lf 128654135607336) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 869298094524989600) (lf 14832853149)) (node (node (lf 99516339658901) (lf 3293455) (lf 99516339658901) (lf 99516339658901)) (node (lf 8781505959783715651750) (lf 131955623329876) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 40136939708425) (lf 59930162520133)) (node (node (lf 837756402579759250) (lf 139269) (lf 837756402579759250) (lf 837756402579759250)) (lf 4362543159) (lf 1695823) (lf 1925227)) (node (node (lf 11208532131) (lf 15704580202) (lf 11208532131) (lf 11208532131)) (lf 103916399665309) (lf 423386749323493398) (lf 69826438291535)))) (node (node (node (node (lf 1335429) (lf 9372026984762366017742) (lf 1335429) (lf 1335429)) (node (lf 125906229469349) (lf 13422960712) (lf 125906229469349) (lf 125906229469349)) (lf 34638576148527) (lf 5973286937)) (node (node (lf 1695889) (lf 8523735135) (lf 1695889) (lf 1695889)) (node (lf 129205167055019) (lf 116560447045686) (lf 129205167055019) (lf 129205167055019)) (lf 55530505183301) (lf 12913148743045081579550)) (node (node (lf 100615985504407) (lf 3178801) (lf 100615985504407) (lf 100615985504407)) (node (lf 3959857203) (lf 139653278580836) (lf 3959857203) (lf 3959857203)) (lf 8560262138234951729288) (lf 468430992672604198)) (node (node (lf 14832607389) (lf 14362386518) (lf 14832607389) (lf 14832607389)) (lf 101716973658265) (lf 1712209) (lf 62129722712165))) (node (node (node (lf 1351813) (lf 132507057856689) (lf 1351813) (lf 1351813)) (node (lf 96218610196643) (lf 16912621692) (lf 96218610196643) (lf 96218610196643)) (lf 140200686117023) (lf 4501428942933745877066)) (node (node (lf 1712273) (lf 1040449) (lf 1712273) (lf 1712273)) (node (lf 15906218155) (lf 128655343566906) (lf 15906218155) (lf 15906218155)) (lf 8412670172896167501956) (lf 140202699579599)) (node (node (lf 3246879176145877762056) (lf 3342661) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 252230719546621972) (lf 120410416439491) (lf 57731273498665)) (node (node (lf 10671579287) (lf 1187847) (lf 10671579287) (lf 10671579287)) (lf 103916399583387) (lf 5704933395) (lf 132507057873101))) (node (node (node (lf 110512261243017) (lf 2072805) (lf 110512261243017) (lf 110512261243017)) (node (lf 2066251531580122365960) (lf 138548666662936) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 106115691389105) (lf 68725718605909)) (node (node (lf 46732801122323) (lf 3211529) (lf 46732801122323) (lf 46732801122323)) (node (lf 7449600047) (lf 119860189937736) (lf 7449600047) (lf 7449600047)) (lf 127007486189767) (lf 122060287901856)) (node (node (lf 10404224882845128286226) (lf 3309933) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 104465954168998) (lf 7315628109) (lf 128108608659625)) (node (node (lf 106113677893785) (lf 13422878792) (lf 106113677893785) (lf 106113677893785)) (lf 35738221977645) (lf 14832836821) (lf 9298240007367613317292))) (node (node (node (lf 1679505) (lf 8523833403) (lf 1679505) (lf 1679505)) (node (lf 8560118009301034123400) (lf 100067638165556) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 5570601027) (lf 139103053766861)) (node (node (lf 7822122132367603810436) (lf 3277077) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 62126769446953) (lf 125358687682646) (lf 62126769446953) (lf 62126769446953)) (lf 3246987285079943315464) (lf 486445941139456068)) (node (node (lf 1946378261) (lf 10201636888) (lf 1946378261) (lf 1946378261)) (lf 35737953542169) (lf 5302214727) (lf 4501501009324950700106)) (node (node (lf 1351717) (lf 16912539772) (lf 1351717) (lf 1351717)) (lf 106115557138605) (lf 122609976533143) (lf 132507192090855)))) (node (node (node (node (lf 1597575) (lf 9372026984762097385646) (lf 1597575) (lf 1597575)) (node (lf 8412526040113556504708) (lf 14362484822) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 69823216705567) (lf 14564384969)) (node (node (lf 1433759) (lf 69826438225983) (lf 1433759) (lf 1433759)) (node (lf 1053944579064430763) (lf 126456051843126) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 97926681079912863791333380) (lf 17114587355)) (node (node (lf 118208171532435) (lf 3309873) (lf 118208171532435) (lf 118208171532435)) (node (lf 3691405347) (lf 139653412798566) (lf 3691405347) (lf 3691405347)) (lf 58829979623499) (lf 128108608413863)) (node (node (lf 4228128799) (lf 15301910628) (lf 4228128799) (lf 4228128799)) (lf 833265998702641304) (lf 114912858317001) (lf 59930565189677))) (node (node (node (lf 188423) (lf 1085498367919587504) (lf 188423) (lf 188423)) (node (lf 127005338443943) (lf 98966247473176) (lf 127005338443943) (lf 127005338443943)) (lf 140200551866543) (lf 4501428942383386017818)) (node (node (lf 3422724115) (lf 925761) (lf 3422724115) (lf 3422724115)) (node (lf 12684992677) (lf 109964048269376) (lf 12684992677) (lf 12684992677)) (lf 47834058006599) (lf 14967087313)) (node (node (lf 119309428007063) (lf 3162443) (lf 119309428007063) (lf 119309428007063)) (lf 12685058213) (lf 1053955576194228418) (lf 57731273269289)) (node (node (lf 14966579351) (lf 10201653272) (lf 14966579351) (lf 14966579351)) (lf 855787295844155546) (lf 6107586627) (lf 130307900350637))) (node (node (node (lf 237585) (lf 1876149) (lf 237585) (lf 237585)) (node (lf 3837174995301750308872) (lf 102265856147496) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 106115557171361) (lf 68725718556749)) (node (node (lf 46732801187861) (lf 3244301) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819243183) (lf 131954818023496) (lf 12819243183) (lf 12819243183)) (lf 127008023044291) (lf 6778806339)) (node (node (lf 120407194837147) (lf 3309935) (lf 120407194837147) (lf 120407194837147)) (lf 104465886920854) (lf 15906480331) (lf 132506789388489)) (node (node (lf 7084274890716363292816) (lf 14362402902) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 68723570810909) (lf 14832803989) (lf 69826572574823))) (node (node (node (lf 1417373) (lf 2072701) (lf 1417373) (lf 1417373)) (node (lf 58827831877675) (lf 116560312827956) (lf 58827831877675) (lf 58827831877675)) (lf 3615931174303144902723) (lf 14832803997)) (node (node (lf 17044108140563) (lf 3211553) (lf 17044108140563) (lf 17044108140563)) (node (lf 132503030849709) (lf 138552827412566) (lf 132503030849709) (lf 132503030849709)) (lf 114912455614661) (lf 15906709733)) (node (node (lf 4093878293) (lf 12080685108) (lf 4093878293) (lf 4093878293)) (lf 3825639449) (lf 7449862223) (lf 4501492001575335968810)) (node (node (lf 55528894275619) (lf 10201735192) (lf 55528894275619) (lf 55528894275619)) (lf 139101174472861) (lf 999917878962077846) (lf 140203907735783)))) (node (node (node (node (lf 873787397950718084) (lf 4169459615997977296944) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 56627600613411) (lf 15302008932) (lf 56627600613411) (lf 56627600613411)) (lf 106115691405495) (lf 14564368537)) (node (node (lf 1187857) (lf 17114710206) (lf 1187857) (lf 1187857)) (node (lf 7315267629) (lf 139650191573046) (lf 7315267629) (lf 7315267629)) (lf 117111747289283) (lf 14967038111)) (node (node (lf 7895918115861830975622) (lf 3178813) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 92484965266054652776169490) (lf 138554572243056) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 12175256455500821782594) (lf 1071984270166769830)) (node (node (lf 4228112407) (lf 15704563818) (lf 4228112407) (lf 4228112407)) (lf 34638576115755) (lf 14027432137) (lf 62129722662989))) (node (node (node (lf 1237127) (lf 1085497268139327664) (lf 1237127) (lf 1237127)) (node (lf 127005875298467) (lf 109961363914776) (lf 127005875298467) (lf 127005875298467)) (lf 7084410014100092207262) (lf 122610245001371)) (node (node (lf 3025491222364862709779) (lf 3219847) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 1433647) (lf 125357211287616) (lf 1433647) (lf 1433647)) (lf 56630687948871) (lf 14966988961)) (node (node (lf 7969822190145161576596) (lf 3178833) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 34638307581975) (lf 1679437) (lf 7047258185)) (node (node (lf 35736342749209) (lf 12080701492) (lf 35736342749209) (lf 35736342749209)) (lf 35738222026805) (lf 51132995625029) (lf 132507057823949))) (node (node (node (lf 368645) (lf 860217) (lf 368645) (lf 368645)) (node (lf 128105521160359) (lf 117659019165736) (lf 128105521160359) (lf 128105521160359)) (lf 869299194305118384) (lf 12839492372788570325020)) (node (node (lf 99516071190675) (lf 3162383) (lf 99516071190675) (lf 99516071190675)) (node (lf 16040452267) (lf 119860995244116) (lf 16040452267) (lf 16040452267)) (lf 8486466154191170060422) (lf 6913024035)) (node (node (lf 102815008776339) (lf 3219847) (lf 102815008776339) (lf 102815008776339)) (lf 31339772813337) (lf 14832738501) (lf 1080992019110461640)) (node (node (lf 6644080675) (lf 15301927012) (lf 6644080675) (lf 6644080675)) (lf 106115557187757) (lf 47834326425623) (lf 61030076833871))) (node (node (node (lf 253969) (lf 68726792364093) (lf 253969) (lf 253969)) (node (lf 10994736874783114616866) (lf 126455917625396) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 111063963566275) (lf 1826911)) (node (node (lf 47830836387863) (lf 3227941) (lf 47830836387863) (lf 47830836387863)) (node (lf 106114751766697) (lf 128657491050586) (lf 106114751766697) (lf 106114751766697)) (lf 128107668906183) (lf 130307497435301)) (node (node (lf 10537361557) (lf 12483338298) (lf 10537361557) (lf 10537361557)) (lf 106115288719541) (lf 16040730831) (lf 130307900137643)) (node (node (lf 55528894341157) (lf 12080783412) (lf 55528894341157) (lf 55528894341157)) (lf 9298023808193998979228) (lf 5973401685) (lf 140203907735727))))) (node (node (node (node (node (lf 548899) (lf 140203773485231) (lf 548899) (lf 548899)) (node (lf 125905424130211) (lf 12885426193) (lf 125905424130211) (lf 125905424130211)) (lf 35738356211759) (lf 5973385289)) (node (node (lf 9961593105864873607174) (lf 139104060407996) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129205167038635) (lf 102266795671606) (lf 129205167038635) (lf 129205167038635)) (lf 55530505150531) (lf 69825364451359)) (node (node (lf 87421443301523) (lf 3195179) (lf 87421443301523) (lf 87421443301523)) (node (lf 8855234388183685070992) (lf 128658162139236) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 8560262142083443769540) (lf 61029808136231)) (node (node (lf 14832378013) (lf 14227767301) (lf 14832378013) (lf 14832378013)) (lf 101717107875993) (lf 16040714439) (lf 129758144315562))) (node (node (node (lf 565253) (lf 132507192074417) (lf 565253) (lf 565253)) (node (lf 56628540203047) (lf 16107044881) (lf 56628540203047) (lf 56628540203047)) (lf 106115691372703) (lf 51133398278171)) (node (node (lf 1187977) (lf 1040509) (lf 1187977) (lf 1187977)) (node (lf 11879686315) (lf 119859250413626) (lf 11879686315) (lf 11879686315)) (lf 8412634141899923931268) (lf 122610245099679)) (node (node (lf 3246879176145877778452) (lf 3350935) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 33538661720085) (lf 120410282221763) (lf 62129454243941)) (node (node (lf 10805829783) (lf 17046683653) (lf 10805829783) (lf 10805829783)) (lf 4501284809600976371738) (lf 5839167571) (lf 110016824881924623630434348))) (node (node (node (lf 79790579942186610048679940) (lf 811059) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1384489) (lf 126454038577176) (lf 1384489) (lf 1384489)) (lf 106115691421881) (lf 122060489179290)) (node (node (lf 1220629) (lf 3326211) (lf 1220629) (lf 1220629)) (node (lf 4228243499) (lf 139650862661696) (lf 4228243499) (lf 4228243499)) (lf 118210990497987) (lf 999920078052524192)) (node (node (lf 50031738724379) (lf 3318163) (lf 50031738724379) (lf 50031738724379)) (lf 279253416822489110) (lf 7315529805) (lf 7047028777)) (node (node (lf 106113677910169) (lf 12885426183) (lf 106113677910169) (lf 106113677910169)) (lf 68723570860085) (lf 414379549934632980) (lf 9298240007368016167084))) (node (node (node (lf 9887797121271134814212) (lf 8389615675) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8560118009301034123428) (lf 131952670539816) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1597507) (lf 121510733455565)) (node (node (lf 117108525703317) (lf 3326223) (lf 117108525703317) (lf 117108525703317)) (node (lf 1450033) (lf 138552693194836) (lf 1450033) (lf 1450033)) (lf 48933703852103) (lf 59930162520101)) (node (node (lf 981871590655615122) (lf 1187845) (lf 981871590655615122) (lf 981871590655615122)) (lf 3825655849) (lf 5436465223) (lf 59930565173291)) (node (node (lf 11476967587) (lf 16107044871) (lf 11476967587) (lf 11476967587)) (lf 139100906021045) (lf 423386199232135190) (lf 69826438291503)))) (node (node (node (node (lf 1597573) (lf 9372026984762366017710) (lf 1597573) (lf 1597573)) (node (lf 6641602578041397330052) (lf 14227767313) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 34638576148511) (lf 14564384981)) (node (node (lf 1302663) (lf 8523735103) (lf 1302663) (lf 1302663)) (node (lf 129205167022243) (lf 117659958689846) (lf 129205167022243) (lf 129205167022243)) (lf 55531042054213) (lf 12913288357382577569822)) (node (node (lf 118208171548823) (lf 3211569) (lf 118208171548823) (lf 118208171548823)) (node (lf 3557187619) (lf 128658296356966) (lf 3557187619) (lf 3557187619)) (lf 8560262142083443769480) (lf 495453140528185382)) (node (node (lf 8117414157133615939732) (lf 14630469637) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115288604825) (lf 62127843418185) (lf 68727060930667))) (node (node (node (lf 1613957) (lf 132507057660081) (lf 1613957) (lf 1613957)) (node (lf 100616656707747) (lf 17046683665) (lf 100616656707747) (lf 100616656707747)) (lf 105015911309487) (lf 4501428942933745877018)) (node (node (lf 1204243) (lf 1024113) (lf 1204243) (lf 1204243)) (node (lf 11879686309) (lf 131953878499386) (lf 11879686309) (lf 11879686309)) (lf 1630279) (lf 140202699579551)) (node (node (lf 88520954929301) (lf 3162439) (lf 88520954929301) (lf 88520954929301)) (lf 270245118056103956) (lf 129207314800843) (lf 7584161895)) (node (node (lf 12819095707) (lf 1105937) (lf 12819095707) (lf 12819095707)) (lf 105015911211163) (lf 6107619411) (lf 132507057873069))) (node (node (node (lf 6198790635083801870468) (lf 2072789) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3837174995301750325284) (lf 139648178307096) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 106115691389089) (lf 51133398294557)) (node (node (lf 29139004497941) (lf 3227913) (lf 29139004497941) (lf 29139004497941)) (node (lf 4058562945784431853606) (lf 125357748158536) (lf 4058562945784431853606) (lf 4058562945784431853606)) (lf 127008023060679) (lf 120960776274080)) (node (node (lf 10404368998033204142098) (lf 3342701) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 104465954168982) (lf 14027432139) (lf 132506789404873)) (node (node (lf 10805813401) (lf 14227767303) (lf 10805813401) (lf 10805813401)) (lf 35738221977629) (lf 14564368581) (lf 1957999))) (node (node (node (lf 1286277) (lf 8255266907) (lf 1286277) (lf 1286277)) (node (lf 8560118009301034107016) (lf 102266661453876) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 6644342851) (lf 139103053766813)) (node (node (lf 7822230220957683957892) (lf 3244315) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 91880723694654925561987088) (lf 126458199326806) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 3837319124235667931144) (lf 486445941139456036)) (node (node (lf 4093878299) (lf 11274616837) (lf 4093878299) (lf 4093878299)) (lf 4362543157) (lf 6375989323) (lf 4501501009324950700074)) (node (node (lf 29139809902627) (lf 17046683655) (lf 29139809902627) (lf 29139809902627)) (lf 106115557138589) (lf 122060287959238) (lf 140203907735787)))) (node (node (node (node (lf 1335443) (lf 9372022478413690945710) (lf 1335443) (lf 1335443)) (node (lf 8412526040113757855876) (lf 14630469649) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 69823216672815) (lf 14564384921)) (node (node (lf 1695903) (lf 572024230268092478) (lf 1695903) (lf 1695903)) (node (lf 1417261) (lf 128655075131446) (lf 1417261) (lf 1417261)) (lf 112713432342723) (lf 14967070879)) (node (node (lf 118209782145171) (lf 3326257) (lf 118209782145171) (lf 118209782145171)) (node (lf 3691405331) (lf 131957099724906) (lf 3691405331) (lf 3691405331)) (lf 50033081278531) (lf 131407143297191)) (node (node (lf 6375612447) (lf 15435874309) (lf 6375612447) (lf 6375612447)) (lf 864792845361676440) (lf 14027448521) (lf 68726792478797))) (node (node (node (lf 319495) (lf 8892402629997261095088) (lf 319495) (lf 319495)) (node (lf 127005875314855) (lf 100065759117336) (lf 127005875314855) (lf 127005875314855)) (lf 140200551866527) (lf 122610379350219)) (node (node (lf 5570207763) (lf 3162371) (lf 5570207763) (lf 5570207763)) (node (lf 15906218149) (lf 116561118134336) (lf 15906218149) (lf 15906218149)) (lf 56630151028807) (lf 14967087265)) (node (node (lf 119309428007061) (lf 3195211) (lf 119309428007061) (lf 119309428007061)) (lf 846777897163456660) (lf 1053962173398221003) (lf 7584161893)) (node (node (lf 14966841503) (lf 11274616839) (lf 14966841503) (lf 14966841503)) (lf 103366643761306) (lf 6107586579) (lf 139104127639757))) (node (node (node (lf 368657) (lf 1745077) (lf 368657) (lf 368657)) (node (lf 97318121824421) (lf 105564391079976) (lf 97318121824421) (lf 97318121824421)) (lf 106115557105825) (lf 68725718556701)) (node (node (lf 83417800140907063963435012) (lf 3260685) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16040468655) (lf 138551887888456) (lf 16040468655) (lf 16040468655)) (lf 127008023109831) (lf 6778806307)) (node (node (lf 102814874558611) (lf 3342703) (lf 102814874558611) (lf 102814874558611)) (lf 1515577) (lf 14027432133) (lf 132506789388457)) (node (node (lf 2617548835) (lf 14630469639) (lf 2617548835) (lf 2617548835)) (lf 95507501207548606221221916) (lf 990910679573102740) (lf 62129856897103))) (node (node (node (lf 1679517) (lf 8389615725) (lf 1679517) (lf 1679517)) (node (lf 58827831894059) (lf 117659824472116) (lf 58827831894059) (lf 58827831894059)) (lf 13356277955) (lf 16980353229)) (node (node (lf 30238247673875) (lf 3244321) (lf 30238247673875) (lf 30238247673875)) (node (lf 106114751783081) (lf 139652339056726) (lf 106114751783081) (lf 106114751783081)) (lf 128106595147973) (lf 15638241477)) (node (node (lf 6241361941) (lf 12214255621) (lf 6241361941) (lf 6241361941)) (lf 4362543145) (lf 14027448523) (lf 4501501008774590709802)) (node (node (lf 29140078370853) (lf 11274616849) (lf 29140078370853) (lf 29140078370853)) (lf 7084401006900703232156) (lf 122060220711062) (lf 132507192058063)))) (node (node (node (node (lf 1089541) (lf 132507192107241) (lf 1089541) (lf 1089541)) (node (lf 30239724216359) (lf 15435874321) (lf 30239724216359) (lf 30239724216359)) (lf 106115691405487) (lf 119311307448473)) (node (node (lf 139273) (lf 17114579134) (lf 139273) (lf 139273)) (node (lf 4094009381) (lf 105565599039546) (lf 4094009381) (lf 4094009381)) (lf 125907840311491) (lf 17114587343)) (node (node (lf 7896026205551489900678) (lf 3244349) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1482805) (lf 139654083887216) (lf 1482805) (lf 1482805)) (lf 12175328513094859710530) (lf 127558852591782)) (node (node (lf 6375596055) (lf 16107044869) (lf 6375596055) (lf 6375596055)) (lf 34638576115739) (lf 132505178579145) (lf 62129722662957))) (node (node (node (lf 1368199) (lf 1007715) (lf 1368199) (lf 1368199)) (node (lf 127005875364007) (lf 116558433779736) (lf 127005875364007) (lf 127005875364007)) (lf 9371810785588483047582) (lf 122060556427466)) (node (node (lf 10134659219) (lf 3227907) (lf 10134659219) (lf 10134659219)) (node (lf 3288719399) (lf 126456722931776) (lf 3288719399) (lf 3288719399)) (lf 98530627489893313900199942) (lf 14832836817)) (node (node (lf 7969822186296669536392) (lf 3211601) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 279253966913945638) (lf 5167996997) (lf 7047258153)) (node (node (lf 35736342732825) (lf 12214255623) (lf 35736342732825) (lf 35736342732825)) (lf 35738222026797) (lf 51132995624981) (lf 132507057823917))) (node (node (node (lf 630789) (lf 729145) (lf 630789) (lf 630789)) (node (lf 128104984289445) (lf 119858042454056) (lf 128104984289445) (lf 128104984289445)) (lf 869299194305118368) (lf 14832853205)) (node (node (lf 117108257235091) (lf 3211535) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819226791) (lf 125358553464916) (lf 12819226791) (lf 12819226791)) (lf 8486466157489704943750) (lf 7181459523)) (node (node (lf 120407194820755) (lf 1105925) (lf 120407194820755) (lf 120407194820755)) (lf 3825655861) (lf 15906480325) (lf 1080992019110461608)) (node (node (lf 2886000675) (lf 15435874311) (lf 2886000675) (lf 2886000675)) (lf 106115557187741) (lf 423386749323591750) (lf 61030076833839))) (node (node (node (lf 385041) (lf 563017030879117372) (lf 385041) (lf 385041)) (node (lf 102816082665643) (lf 128654940913716) (lf 102816082665643) (lf 102816082665643)) (lf 1613893) (lf 52232909938767)) (node (node (lf 47832447000599) (lf 3309861) (lf 47832447000599) (lf 47832447000599)) (node (lf 132503030833321) (lf 131956025983066) (lf 132503030833321) (lf 132503030833321)) (lf 119310502125705) (lf 15369543845)) (node (node (lf 12684861595) (lf 12885426181) (lf 12684861595) (lf 12684861595)) (lf 101717107974313) (lf 13893198023) (lf 131407411765419)) (node (node (lf 88253503491431971867082756) (lf 12214255633) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1564735) (lf 48934106603545) (lf 140203773485287))))))
set_option maxRecDepth 524288 in
private def p2438093 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2b4055808d0116316c50e874910aa1bd43ab8a2113fa20e44fc86d90f9e205c1b9889f0e161c2411184b91402285421484330c2e282450289f50782317e1868c5d81a60caa62dc6d318b31e4462bc48f0dd93156328865300cd314e13a82790c5e18b40a3814b0a3614545ab493592b624d2628c4790aa212aa613c5a1184d313e1c18c4d846e09b25e9c3f517a5312e3fc823b0e3531261c1834c988f074433c86c8988b226c44f842d1711244e26b89129887158403d86790f9531062ae84a4987f135461f87190bee1fe43fb8119013530fe00d84d50e321c7c3fc8240987b15742554c3b8ff220ea61cc7f5144130de035806d015a1f2c41e4c3586e230ce022812c981b191c31f85f7018619bc0b24b698cde2da2601c5830aee20ea5f6c429113d2fae1c781d302812f8631086cc97bb133438c4bd18c2617ca5e5c7f9171d2f0e181845c978308b41354bbb845e0d42492c699099617d2489c7f70e31230e4cd8791132509365e1899680b703cc02d80ff12ee09341ba837912e6230c4bf48e391c6254c492424d80b603fc4bb8c0301e62eec4bf8913134e10a45f28973004a008c0108331025a0eec0dd834f06aa0e0c10c896f049a0b9c2304913914e244a5ddc05b180622c4489c9a3109e2fec4c344ed8db21cbc5a7405d8cc6221a02dc0f31806262c02d805d12ee244c4bf8375004e00940118bd1065a25ec4248c1b083a17241c18355130e25bc10c84ed17c1244e1ba802500460cb44248bca80bb0dd45f5405b80b625dc02e897f01e625cc461cbe50852269c4538851134513b63998747177501761bc898b180603cc0118021115a01744d3405b81e6300c02d89a706d2262c011802100bb04b40dd805c824b0e245fe405d97c6261c34d8027004600842768c0c80b703cc601897301f62f044bf83691316048c4b3895f00ba016c4b280230042007c09681bb1156229c4cf89a303860fc447c88c312262f1c4b7804f17da265c5ee8be1043e0bc40924bdd8e4a1d1c4c186150b46133c2874bc787122f725e0c3691316008c01088ad134e04b434d889b113e1f3c1ff8bc1132e1fd44cf8c330bed2f065e0836917da25bc5e588450bee0cfc2578bc70e1113b630a85cb130619242fb86cb095e16342764bbb9776265a619c027004212bc2678c3313052f064238bc097db088c5f64bc39786264a619c74309dd239e4a488c9810e23244734c0d97c630344c34c31878e0e8a617c8490b9130b623b84da98071814601898a98571ef403d4c0381e6300c4d3860b130e229c42789a298531f0441e4c278f7a20f2603c7c1180d30962148be498471f54610c6d10e11307e25c8c1d8da21c3260dc41d069d306611b871a982f1ab45c24c15899e1c62609c2df0135304634287e1112d303e30a85f0981b2ea44c78c0b8d2217c2604c5a30eb60c0c41d4c078f8601ea388c7db0e213016189833e9807182c5f18986980306dc21f4bff87c20eca5fec30308c52fee013802317e12fe63fd8bf78b3620e25fac72f17e71b643854bf18b4e17225f7c7f511392fb63998be09753009c0118ba897d700940118be986160cb25f3c423168d2f961be834e97c7183c34d85f0979f2f3c4b94be1804a00841284bdf8d4e17da5e0cbc110aa264a5e0c72917812f2e01380230b92261c3078bcb0be12f76181846497b714c43234bd98cbe19025ebc7f511352f5633e889697931eec41e4bc78e4a086401280230e5e1ca4398899f1326260c5e4897f06062f1a5e9c3f300f52f260dd861517912f2e34d8bca97a30c345e7c02500460cb25e6c37f06a12f2e45689a69793168c45686cd0d36269a5e3c32d12e62f161c4820d04cd2f0e3688bc1804e00943784bbf8d4a17da5dec4b70e1124064ac89009777260c5d3c4cf174d2ee625e85df0aea1c225dbc4af0bbd04964cb8219024a03fc4c58bb30e4a1d1c4c18bb5899e1c7a5d9c025004209525d8c8e1126325644984baf8db2212a5d6c5af0cfe12f42ef4bab86fa2e825d4c5a90b912e9e30885f2974b1fd441d4ba38c2a1a6c3664ba187e211925cfc30d078e0ca25cec48f0de12e6e36886ee973321bc5cbc5a9109524a6235853f0a3a125449a895b12512e262c38b88972b202c2c3809a97270a3c3c44b918da61e343b74b8f8fee026a5c6c7ed0f112e2e36987910ed92e26171809a970f1b4c3bb4b859012226a5c1c7fb11352e06082810316812dfe0a983b296fb07b41944b7b876606dc3204b7982c619025bbc42107652dd624486ec96e703fc1a04b7184460cfa5b7c5610f012db635586a901352dae06685c696ab00240fe8b5496d319b403d4b6787d62d325b2c7830f120ae42aa807a96c718642f94b6185be07aa46fc21903da07aa469c8df117b019c45e88d296bf1f443854b5d917203345adc8b700112d6606a8b5780122d5603388b712b623425a9c7370ddd2d4625785f90bbd2d3e25c8708969b1ee43db807a969714bc5a4c6a90c7d2d1e1ed83b2968b133c2f74b438a5a11f25a0c225044e2cfe0048b3d810e22ec4ae88de9677237c0434b398626212a59bc313166b21cc4254b3388f21e02598c38702812cbe08885f2965b08dc38f4b2b95c21cbc5724b29951618045474b27964e2a241b78a6c964f0d7c1b28a70964b2c94582872f16112c96394873716212c8e0b2800b00f5) (q (ReplayFast.packedGroup 6 0x7ec1984cd1895e1422664c0f3142228542d3867d1991333e2fe8ccd8b4e178263ac6d318e9332e2ff8c62999317f42f04cc781e61782662c0ff0bc1330e05680ab0fde1eac41c4cc1891e171265fc6950d9532f62d385c499771f3c3844cb9895e142a65bc6d30f1a1bba65ac73d173932ce285847f0b9132c62d385c6995f2d3c5104cad862632ae2d3884a995308f43914ca7847a1c7a652c5a90b8d328e29a863e994314d43234c9f8fb61c2264ec0ff19370c4c1a04c9989721c3264bc7db0e1532561be8464992712343764c918b622d6a647c0ff190d323618d884a9907321464185c7091231f2645c2230e1932262d585ad16ad321e2008340990b1b4c3c984910dd9320e36986ed0b9617143c985ab18fb26b44b3809d019603445ab4c7b90e22ce2636c6d30f1a1cdc37648bb92ba22ea469c8d3010d31ae1858340981b1ddc3b785410a392fc605580a906de0d7c6398a089173033c19545cd81a62fc209ac5f9144a02b405580a70b9a2144426884f13fa287450886d3181a282409a88b914421ca46358a3118f627e445a8a2918da07b463e8c55141a1d6c41d82690f9e320610c870a98fb1e2c37588870c92198c2e285a9143131b636980ad01562e6c5ce8c6d0f16283427e883c98f71ca436980ad0156022403481fb17361e2c3c68a291072221c3e7870b0432088c5008c6f140a10cc1d9889f06aa030c31c816698df0dbc18683bd065131b636980ad014e2e6c3788b9d0f1a11fc5068a290eb6142a635cc0d115a282245cc84d143a31ac3928737145222e45d2c0ad01562e92635c84d143a213c508885113fa0dbc51286d30156029c63681ed03f631ac4fc8c6f04d21d443a98a29141a31d63c68c5498df022c0358219046208dc1498a01067e0ffc20083b1140931b636980ad01561bbc3c5878d145231f441e4c6b8616280442480ab014e07b40fd832513f2172411b8269091e1d4c5064135981a282409a88b9915a28c209ac5cd10a227f44268a1d109e28446068a0906de0eec035806907ee17e44418c6d110a289436989ad12ce02744d8896b18d6288409a83ff07520eac2198a0106160d0419f88b906560ca45cc80f30432210406381ed143203140f58641003a1a942338a1517722e0209acc6b1442173442889fd109a28744278a11181a28241b783bb110631b451286d3015a02ac046808b113e22743e788110e161c2441e821918de28343ad89f903f6088c1988a0101a60d341aa813513e931be25c869b142931ae2e6885113fa3034504806b00d20fdc635830b140210cc44e87f5116a28a2635c5cd10a2213450e884f14223034035806907ee221451286d31732286463083ab0d2a1902630c695113d30362e6884f1422213450e885113fa28944d68967015602a404e8c0d0776221444183e1140a21c41868c6d18c222e41ab846307fe28944388c7a91731b4c425832b065216b42d585c101aa07d40fe80090dda22dc3c988b911a323440334c6190e21b4c6308c751139318618680ab015231841ff8c6a98db02b405587250e6e31b2630c30d10e21b4c05580a9074605146308c6b88c60d5c195832901a607ec4fa838f13f1318644c864117322862606ca250b9a213450e86d3109e284442889fd015602a463583ff18c211941ab8c7b084610a463a8a0514021f3c44c830d0682303442580f318de169c25785f7142931ee512884d143a1b4c4278a1110a227f405680ab015202340458a31115628a463d8c7d1442205c3ed8839112e220463fc67d0d9531f6392874f0ea228344fc81fb173931ee05680ab015220f441d88810f9e2f543654c6190d221c46308a3098eb108c44d8a05061a2e644258a190b4e1a9450a4c6f8da602b4055878b0f1a28a441e87f50e4a1c245104c0d94021b4c4fe8a05061a2e6450c884b0b4e285405580a701121db462a8513141a18644fa80d306ba0cfc196821903da0e5413484fd181931ae05580a908c1318e2d38c7098b71e4462ac73d18ad17365168c6918aa31ac4298a110b9a02b405486cb145a1a5450c864d18dd31562e680ad01521b2c33e8a25145a218c2fc89ad12ce027462d8a1110a6183c42b861d0c36287450a89fd13ea283436987910dda1bbc631848303ea07f44538a310d2a28642d78c550bc2234407c8b5b91722d6a62dc5cd015a02a43658a25145a316c3268a190d2a31a64538a3098b719f42fc8c69142a1a4430a8617143228344fa85a918b631c450e885513f931a643185f9015a02ac2d38c7513ea18845068c5b143a31a43c5878f145220f43a48c79944231de25c85de98eb169c4318c7113fa215450e86d30f2217842e386ef10fe03fc06381ed11620eec5008a0906fa0cda2e6ca25145a218c2fc89ad12ce027432485cd14221acc1e08a0d0c2a188450a89f50b4e31bc63889fd10aa287436987910b8a171c248848901a2032c42586ef10fe076c14f8b5698e731945004c7181a6171a637ca25145a218c05680ab0e4a31ac42a89fd18c61e2c3c78c6d907a28a2635c7250156287461b873714510f065128863015a02ac1e087250e861cf45148a1d107a21543c58c668783289443183c118b62874634c85518cf318c4fe4c658852118a631c0ab015222c4504887f114e0eec1e38a3108c231862118a048783289405680ab0f161e3c514883d144a) (ReplayFast.packedGroup 6 0x18840a04d5d82f60eca6aacd550e11356e1ed83df01dd354e1c1834d0466306c4e88a111aa62ba46acc89d113e16240da809a9aaf16bc56e4d55908a178a6a9c3831a9d35462d1883a9a9f22ac4538ae515ce0c0c1f0845c9a9b1f1c41e4c2b87720ec40bf8b648f8f1efc61547c58f8a01e43e34d4b9422262469b8886925f256c4974d498da21f543854d47846e0d326a2c31308220e8a6a1c23d06a9350625c85e49a7f03fc2f2460381fe180c2f14d3d88622e2269dc2dd052534e642183289a6f19dc33c807a9a6b01dc03c83f69a671ca43864d31884e04341a74d2f8da2315a696c3131a57100419f4c13807e304a694c7fd086a2272693c2f90ffa20ea692c43b113d348e186830b150d348621d86af113d347e0d985f69a3b1b443698b0e91bb256c46e4d1b88f214d268cc30d0651345e21983549a2b0c2c5b94d138e4e1bb2688c3bb10fd33b6368872d19d90f0650a8caf0781335e3088b4487830f0466b8a3099f31b643ed8ce099b70c2c1af8340878333e4514806b0782330c66d8bd7113628843e78d070e1212bc09a85ee9a1f12bc686c0f30bed0f06516806919f228a403580ad0152192432f8a110d9a226c30a87ef07822832685c01901863282684c0d30b95340e24784ea9a03006426a811b0bed33e665788af1459337e24785ca99b30e3c22d4caf8cc601a264ec8470e1131e60fd832c80d301ac056806901521b3261cc2310e352e960228250823f0114277406d8c0e1712034ca1900d201b4324811f142a183c30a8a110cf628342d48ceb0bf2330208fca1900d601a40368649023e1a0433f8683146230e45d2867a98e71d5441e4c538da61bba19ec33d0e1d2e965d2889a97570d045c0833e974b28442d785f9174a188463948e191c2021a5d2c7cf142216bc2ec85f9135a02b4053809d12ce27d43118ba5141222d45148cc319b61fd46838a25144232c42e28b990e121c2c065847f08d212bc0f080090a1622fc3ad895913f223841108086974b2e9405580a918e227f41f88bab08c130e650c811f0d0228c403580ad0156186c30e8673141a27d45168c53115e22c45148a0918f21c9461c4c79975622843e787f51a0e32ba5d5c3ff0852108c5008c9d14092cf625c85e293631f3c3fa8d0714421cc45a7411f943216bc59e8a310bb202244d88649115a229c5048a2d0ce6284463c862113ea31c466c89fd1756047a641c3ff112d31e650885f90c9231ce50685c5091e33aa5d2c37906d20dd45048a01175627f25d0c6e110952cf605680ab00d201b45d08b3d0e4a2e94516867b115e186c5148a0d187320ec3988c38974b1c942fc80ab014e19cc5d28cdb142228345148621116a1cbc3a289f5141228844fc8c4f140203fc6664ba1943216bc2fc806b06ae2fc44fe8c531742280467c889b14120de445a89f51452188463c8a0c98a701a40368a2d0cf622c430e8a0918e627d259eca190b5e17e4035806900da177c59e8a2d0cf622bc458861b0c3a28a45048a0d13ea12e46628a211402228e3fa842911452cf62d785f90bc203cc2ef84af00d626b405680a7013a259c3248673142232c42e280c7016211fc2348b3d141a142c31089f5198a33645008a09116a226c44f8a290f9e1fbc68384330eaa28945cc8a05143a21bc629831919061e543b74b3d81e616bc2ec85f9135a02a4053809d12ce138425c84b50c46288409c889b113e31e43ff83ff1452289445a886f141218bc1c5838f17da108c0cc89fd13f22804502830b19be0cfc004821f167931e63fa8c7899b702b4055872519b533fe2d785e0974b1c94398874314422e945144cfb81e60d02633c79b0dd91ace51287ef107101ae67d8a2d19fe340450a86b30cfa192405580a900d601a445888af141228a432f8a190b5e2194681862f028a319c5008385085227d423086050bc203cc684837d07f53426045806b113a0ee43f7835503d20a4a633c8650b5e319c317884b028a0c2c18989fd17ce2812633cc671a0f1fd43f78a210db22892633c0ad015620ec41c878b1a0a28343008cc513ea0e2c6334d058e9e1d5451086d11439340e43280ad015602a4231846511320eec41c878b10fd340634d8cff946233ec66b4cfd902a1e0267dc6730d6533e605580a918c933de3e88cf58db21c22679c3ff067d33c61858328997712bc65d4cc983f62e6a359ccc90d361aca676c1fb0de1339e3c586ec97632ec40434ce381a60cb2670c2230e152f260fd83288d6728c46648691143221ac50885a90d66338433e8649015a02ac67189fd115a28246738a01061618b4425851319da28846798a250da628744558cf1179228a2679cce119e633be3d58cee99e71e0445587ed145133c63a48cef915628a2676c6d119d7213450e4ce98822225a673c64919ce31c44fa4ce78152029c672c111070a0502638c60b18e1338e4288ce0974302ac054835706ca2e845044bab815602a45d54ce1999201b403486910cf533260468089199228c4358866319ad3326036806919921a5433d4cdf8dc231ea66ec5a718ed33265088a150c9202a405386b3199217f465880c7027627d4069885113f9336e41d883d0fea1eec5108729143933662fe85a7015602a46628cb11402034c4fe837d184a119451883f119af229c5164c73815602a41ab836918e533561ed844099a7))) (q (ReplayFast.packedGroup 6 0x235403348c791ae019a004c8c70011231646280089183230400448bf917e00225ccc6d3173135063008d409a5f1cac6974c3f802a30fa5c0c03517012d0601b8b409a0300546804c458082311245bc025116d34ce3688d32986f02ac61b44ed8fa213b2388c6d90e2134f63938d489a63010469e4cc9870a34c25f8c72d19912e561ab8bf0925301045ca42f181460bc20e1c0a10385070605081c081b3008c06c42ef81460bba0ffc02503fd08060128200845700dc1154229806e08a225fc039097d130e01c84c2898300e42604495804e12522c8c0271251124e0138492809302942c8402180420122023c021008d164e05285928097008402540d78046035a5c5c863171536061548d80985b01046164c41805e310261ec02f1879137e02084de89b3010426c44dd8082137226dc04109b512a601784a880a700ec02945a5815a1692075c02b01d503b601580ec81df00ac077430781560c1a182c0ab0609075605481d4809f00ec0274051807601425c4c0411711046e01e811a823b00f408e4241807e0902090c03d0241129601784a481e300ac078430981560c2210bc02d042d091601f8244848700fc12144ab805e12aa253c02f094d12b601784ac842b00b410a4211805a0842109c02d0425083e016820e9b0700ac6c14d1b8aa2346a628c02f18a122de36886db0dba002410088b712b623ea6d7c6051989367603c83fc9ac301340a04bcb8a5e18fa315c5950a1106560ca89d11422107c210809b0c5635841818bcb0ea2166c41d4d4b89ae1c8a5eac6cb0d8a074c311462b832a1074546842315d22744508841f0842026c1ff8ae11ac20c0c6d7844f0712111c53a859b114e2b9c6d98a11131218ac60387ab0cf22b8c365886917a918ae4538ae71b660c2c4e88a111a9620f441c88870eae09846ce866315be0aec5718add04e221a45c3862b112d36ce3e787db10721eac5714daf9ac20c0c570819508462ba44e88a11083e108404d89890b3636bc4538ae707c2301c232883d1072221c0e9875b1712162433186c1147e2b2456e85ef0c1a2b6c6d8c4b91b1136be1ef8dad83a211926d5c1cd08c936a62c4857b1075368e41a857d107935860ca842315d235364558ae496db14bc400878096570134287441b808609b20cac19508360c0c5728737115e358456f441b965606545b68adf08362b243a18ae517de2ba44538d60883706543928b2b13a228446a68ae91156229c20d8ae49a9b2cac4e88a11113a20244058daa96db2cac0ca872513a2284439e873715922b945f78b6d15d12cae0ca8725142226245708da3159236a459585a31a9a20f423083df0f8d36a66d48ae09b57227c350809a9b5306543948ade9b4f133c30a85069b4b01340a14da38e6206526cac77d0c8935e60bd845e9aa706941d94d4f83620eca0cacd53151a28444c481951a9e22ac453838915ca2b9c53a830307c235e41858461110e07440e5884d0cc61adc3608d9507662b7c56e816715c621ac06186d30be2212c6d0c5af15b5367e2d086ca8c5718ac5d74d9d8fe61fc404d4d978f5a1ebc03d4d95969a221c69b8d7d850e0ec246ec8dd010d06566a98a8d032a2b245748d6715b618046be838f1b2e28fa6bec19515922ba46b38adb0c02354c54689d1142226246ce8ae7115e2b94181845d08c60eec1ed81d314ea28fc028835f01fe35f46b68d949b3b0f8422e845f05ee072c04d8d9b8d3e227a6ccc2ad0525365e6cb85af18c22b726cbccc50cfa227a6cac75115c2364e25c8d549b231a7c4504cf5897233d2166c2cd05960cfa6c7c0cf07aa0caa6c6c1770655362e424834291b3019c4a388d89b131a046c3c5af0bbd361642286ec9ad720d42ad883a971f0c2c07f835d06852db6453841b95ce0f8423085a31aa2072c61d8b8e832b091c6a98a8d09c2106c1ab838f147e0e2453a819515d228444c48b6d15ca0c0c3ad88a715ce35ac6bcc3e1180e35c60e884609ad31b4456f4b6d848e354c54684e108360d5c1c78a3f071229d40ca88ab15d106561858d6d1ad2181407f8343032a0d0245dc8bb0011065607f89d1141e261c4e78a11113a227c33e8cc50bca16c42d985af15ba2db44058ae111c612f40048b41116e06544ad812b1196012a6b6c7cf113924ae4ac892a9ac70b0415f833e9ab30a341d8441b883635641818ae5115e35864268ae69ab3354c546841b10aa29d46ac8a3f06ba35b43ac845d08c60eec0dd8d7d0c0a35e26afc3bb1ab7031c1954d59931201346ad8d5e8837106c17b89d11422353c574889d113e1a846b8441b9aa62a346b6841b147e03fc22e846307760f6c0dd8a7506160d743028329068635e40f68d628837106c17b8d5f13a228446ac8d609ab718840e981431ab6117a20dc04d15be354c5468d6d08860e6450789cf08ba0eec1ed8a7506160d7c19481ed04de09943a9875b04322b8457283431a920cfc368810508361c2a6c1c0c102fa03ba6c0c1e7042935fe0f483b09afb0c2c5be826e9af703fc51f4d798086013451f80ff06d204aa6adc0bf1ab535de3e788a49aeb08641a148e3844a1b74385441b8fae1f6404388e3083535ce14783b09ae3162404d4d6f8ab614226b6cd691ac135ae2d1883c9ad32b6c6b3c69b113d359635288a49ac708641324d619a9e2ba26a6c5a303a235326afc04d03a6) (q (ReplayFast.packedGroup 6 0x39540fd8a1a9dbb19243c588869db7122c2754ed39da602a4056806b0d9d3b660e9861719c93b5662386631d963b543204c9f8db2327a76bc53313b13b560e581650186302a05ec5a9061a03340a580bc9da702a405686cc9da300e401a85e29d9f232c0104ecd84aa094415f82f09d97198c34886c89d9318d4316814b028e192c5ab4b5d861a380c71f832d16ba2342763c4910f3a38c2746c64b0b8902e648580b91d193b160698c789d87034c2e44ec18c2a2d1275fc709108a177a161c2c30596094a75ec6dd043a1c2a75dc4790aa2129a75cc4b909d53ade2d485c49d6b1b7c4254eb38b7e235442586df117d3ac62588eaa85830b04129492b9256124a757c5a7176d3ab61b88c5c9d5716c42ef4ea98b4e177a738c371117239c2753c4af08f93a961dd832a9d4715fc29a4e9d9d3a18fa750c4b108e93a7e13883a09d3b06c43224e9b847e1c8a74cc17d018203aa74bc85316153a561118c049b1b0c346c64e938e963052748c6d70daa15345ab4e8f878a0caa6c6c3c51b193a3613e83a69d1707bc19648b9861a0f1445c4e899196011c2784e87882a104c59d4e858f4627126ffc3131bfd3a0e24584f293fb27f400880150026256a740c51f1276019c4d580089cff1b4439686f08cb3196446389429cfb004c49b4e7b816216cc2f04e79860220f273bc111027d39d668c8e031ce707bc5ab4e719c0622f2737c5730bbd39b6068812c9cd7123c2774e698e9e3052733c6d70daa22ea732c5ab0b5a22ea731c1e90521398601082509cbf169c57b4e5d958e100454e4e5b8c32133c2f94e59847a135c71c4e57891e172272ac09f01460952729c48f0e8217144228b9c9ca30b0c165824e9c9f1714726c46f109539264438641077639225b5c5ad16d512162d584850b89392e3208e49828a0e8a723c48f0de539163698af09c87086464b4e41850a1e0a71fc30d078a38f606a832a9c7706ac2304e39802a004401f4e37808a094a71ac04509e537f636987e31bf938ce0fd8d189c6307ec3794e2f8b02346a716c48f14e538ae36e8b3e9c531fb438c4e2786e6380e1868e029c4b0cb42e0c8450b821bc2711c1ef03ee3222710c5ab0b5a2d6a70fc74117393876088813c9c3716dc45f4e198f4e019c4a74e1784f2078a70aca1f13be234a709c747159d38463098e0f822217c2706c6df1c1716d44254e098442087459f4e078f7620ca702c111069d380e1e181f7065138062088b709bff10441a04dfd8dde2cec3c988bc9bf716bc4254df987760ca21dfc6d310950a960fc83bf05d609d41524df782962d5a6fac54d11a1130631784c10c5937ce50c80150022004c48d4df1892a00244964def8da21b4c57d87ff15f937b6186884a8983177c2f084c10332212c0a6830f117e23ba152c7950549130636886d7007215b42608009126537ae24885c49bd31b444254de79bce0ddc1b78a509bcf295c1b98a709bcb37941b3837314d93796528835f14a50dae1de836a9bc721b44358aa69bc30a043c24ddf8af616142874ddd8bc2292407f8a969bb7376c529837b146d376e1b483671465376654b87911525375e0d881669bab0dec02282549ba72c3439f8a6a9ba30b7417081ea9b9f08ec3914dcd851e365c3c14dcb9b2e1e026e4c0990b021e244e882909b8f1d3c38c4dc590ce218c5564dc38b0a160423e4dc1808200f42f94dbf8b0a137a6dec86510c62bf264bc6d9192d10162028411151136d66da8dbb96361e445864db98fa21db26dbc1b102c936d658d8d49161936ce68e87910dd936064af89471a931b4c376478f8f1e2c5c3c88b0898472c345358b15153a1b446454bff90ce21845594bc9836a0482029c0a700a51e3e3c7879b160d27c652180ff152127b608b834e93d321944338aa693cb0a9c3c149e180ee05924eec041007e1c8a2eec84b0e1a17741a149d98f0227443e649cd83ce27321b5c30d06d62f224eac53108f927463c082ad0f112736154820e86c30c4c200836116e127160fc8b9a938317ec66e49bd8e4e308a00ec9a1003926364c689c4937326244e049b5930226f24d7c979137126964d289b4932326a44d7495f933a257a4aec98512b9256e4ba895a92b325b44ac49539332254a4a3c995128d24de4b88936924f25f4493491b9322246a4e4c41d17fd026e4b5809a923325a448c403b805200ea018c9610061245e00f891692c700b46c040538052014a027c029009d014601480508043027c0104047813e011a025c09f009500860198020808f00cc023404b8066012a04dc9630135005600a809a8027004c04d40118022026a00ec9e9003927164ea801c9383274400e49bd939200724dcc9c1003926d64f6801c935f27c400e495f93ca00724aec9cd0039256e4de801c92b326d400e495393c200724a3c9dd003924de4dc801c924f271400e491b93b2007248cc9af00390246048801c811f023c00e40418082007201fc03f003900ee01d801c806300c400e491792be0072049c093003900f601e801c80cf249c0334009924e0022483c927122d021e4a38086918b251c46248c792a6231a460c953118122fe4ac88be91fb256447e48eb92b223aa467c959119d0c764ae831c920b257449b48e592ba241a46bc95b11ad236e4ad8904863b246c18e48d792320c72043c8e5010d019e46d806691ab) (ReplayFast.packedGroup 6 0x11bc7b84fd783ee22f27e7c7e111b911be007800d001624dc6fa835f06160e64221800f001a002c39f81fb114e26941f0846f123a22ac4d0832d065205d41ec829b0546093c5f88f55043226644af800f00e61eac3f688870f02198c2998fad8afe1c8a237c35f0616002c006800f134a07ec39f846f065a3f3c194446f83f6258400f8e310dde0cb423786d71f593f3e0ba800b001a003c4d2844312d2258400f82a307b2248c46c854b0de21b5c36a8fad96b6213c06689889f2f02cc0a64b5d8c2626a44538b5c9f1b106407d834096bb091c4bc835f0616170430989a9001e003400589a507c22d744ac88ab1342213c4c48f970cc6034c305896912c2003c006801f0016221c426878b0f5626544ce88690da6212c2d3898d1f1a31547aa86ef190a0cac0fa8e651c4223347d688d09f1b00bc014800f001a002c392873d0e523e344ae4f979312003c006800b123621ac2d4884d132a3f3c44387ab1f2d3f3e4c480d30c163eba7d6c04b02e204b27c8c0d30c1625a400f8c710b9205e42a4892187b2231c4904df5909a26525aec38f0b820f8401580290016074c792845f0272185c21081208b8325e430989a9005600a4007800d001625f418984111f9e2694428895b1bea0d7c4b681d30b8225c41c78cfb02711706005800d001e269442689951bea25b44d4885112b60d7c7ed81d310da1044189896912c2007c39f81fb1fae3e441968341067e1704079821b10963eb436a898516ba123c729854d0de53e46017802b0052003c006800b0bf217f4303813b131a25742d18f910a113f6e005800f001a3f6642789b89beb003c006800b134a37d44d44fd7801e003400589a91fab22ac00e4df586d20034005800f10a2256c2088313109a213c4ca89890c16034c45589a1067e0cb410c896912c200a4007800d003e002c01681d703fa07ec4b8830304d21c943ad8751130a254c24786d10b92172c3768e3f1c4237d27e7c6131f9b229c4d44f25805600a479246139f9a3f3c309889c9fa711ac28e4fd18b5e36ba7e7c42b085a1a7c04d4fcd8c26226a7e5c31306850f5e463892107ad3f1e0b08fc70c8d3f26355863e9f8f1dfc1dc46138c263f162168fc38d42227a7e0c6ef06521e2c7dac3bb110d3bae39d8eea9f43034c7974f33885a227a309c9790c261ff416e842b1016201c4ce8fa11f823ccc7da4fc1801e0034005886310e226947df89269f43003c005800d113e3e844dc884f1f813e86007800d001616a42d38fa09f83003c006800b1f393ed6007800b001a3ed27dfc4231f7b0f841d84fbb909a2692799c00f001a002c1898f330846249a7dcc863175d3ede211889e8c27026c2c48613113d3cce007800d00160c4c185892712ea2c8e1ed83b08c27026c402807300e22024007800d133a002c4a985830b0e16244bc896b00de108c4be8b23062621c45d7896b001e00340058647123616bc2d4898d13723ccc2fb861302353ed65d789529f670b5c1834fb186ea31727d7c00f001a002c3248663194a246a7d6c02b0052074c310813a9f5717f46584fa98a86151465e4fa782f205d46584fa581aa171a7d1c5a918e13e864c686a512353e767ce801c9deb074c36486cb0c423bd27cfc233084a0d4a7cec8af13493e6e0fe83cd06513e6614687829f2f0efc4ce4f9588160cfa7c9c5c306593e462f686cc9f1f1fb473446e590961b942e24f8d933239a426788210a153e2e437884a9f1310a45f74f8783a6118a7b9c029005a3dca7c2c5a30a213e0e45689a89f031cfc7bfc1fb0ddd3df60db81b107693dee34f8b829ef3227444f87fd0ff63dde350809a9eeb3dac44d4f73860609ba7b8c8a713493dbe45689809edb1aec09c4f6b8ffa1fec04d4f698daa1b5c5ad4f6785da093a73bc02b005239da7b2c6d50dae2d5a7b1c5a70bfe33127b0c5830c8d3d7e38680fd1c113d765b581fd03ea3d6e06a8f59892212245ab4f578b0219127aac1fd18a53d4e3da87b300f53d4611186db0686040c45f4f4f80ee01d43e54f4d89723d2e39a870c9e9312ec25e8b3e9e8f19f42ef4f458b4e17fc7614f4388ee137a7a0c181076d3cfe1d982ab077109ee16281df04f536661d983b705b6366279ec73b1a913cee4238328835706ac0ea4f3988660ec279bc6410c8e06342a9807a96ab07d45aa4f358dae0c3c4254f33988a17ba798c84b06820cfc36d80f701f62d02797c3c706553cb60d6811a85930d0416483429e570324188832a9e531d64026850c96bf1b645af4f278026005401e4f2583a6050a791c30d1d593c863f6871a9e3f0dcc7194f1d88a6309a78dc0a5013e13cc5054f1983f61cfc6294f178b421b3a78ac1d3070a050a789c4610d8620f2788c30108c13c3e2d4862e9e1b183471a4f0b860220e2784c1d308bd3c1e57a8ed914993b563488ed49d2f213c74b4f058cc61eac4434f038e6e2982780c0d3024d3bfe0ee82009dfb034c0944e1d83a638722f3c039006a179a70ec3851c393bee0e986c89df30db462e4ef78b4e296a77ac5770b49239e27b8477094d1a36473868c9de70eec68c4ef188f615fc26c4eef8d921b3c2bd85a49ddb1b8445f4eeb83f632da774c8f503853a7e74f87829dcf0f0c1954ee58d3a1a6471c4ee3818e1722770c78b1c610946019803713b607ec12843c1815202b41e086ca9dbf)))) (q (q (ReplayFast.packedGroup 6 0x2564451897107060c0c7b98ff704ca1d444c2823312a61b44651809b0d3231fc1ff841d085225f44d4886d114e2694428884f12b6262418680d3109616a462a8faf12361e2c7244c7f801a003c005896d136a01bc45189710706328c014802d060609941198dd7134a229c4d48f6b18fd375e006800f001625b44da806f114625c41c1830308c606ec1a780f300523b644ac832710a2213c4ad898906ea3c02651c06f084e04641a748a392da091c4518ca31351228e006800f001625b44da806f0d3610a44518dd71ed62282651c00f00160034014806f136a3b644ac837b1fae265439f88a7134a2144427895b131207ec069832d0662211c424830d0dde0a8c7c848a3801a003c005896d136a01bc34d88a292db3e0c6b38f7b1d210c9e037800f001a002c2fc8ca312da3c944c68e77070a260445888b5115a26944d089a9064e3f6a792c00f001a002c2fe89b91fb626944588f251369328e651860b1311328e005800d001e328c4d2806f0c0a22c4453898d1eee26d2792c06f0c0a25b41c28f24994717e43398ca2a01f200c7cc500d8ffe2272805c93f1c6b011471a8cdf09dd40260d6811ca00f208436550058ea2306263cc74118f1400e1e681fd0661400626d85f6880703f480041a38292100c0d150018d0633327fecfd7005e00a47fe4fff9aee1c227fec5090a1a168c3af4feb808a3faa6ebc06f001a025408c8dd69ff704641aa4ff987aa033c1984ff78eb63dca7f2c06f08522fb47f281b5069d3f96037842917da0d3444e82e11fc93fd60b286409fe719342e24f258c3a3c927f6c5af1fd931e60fd8c79108e2e727f8c4830daa1bc27f7c961003e0c441878b5a9d233a440374fed8d02178246bc59b106516fe2df884b016a076c46b4feb896613ba7f4c0f307fe0d3a7f3c43311393f962c4809a9fc71fc43c04fe18b4e178a7efc63f0b121e027ebc00f001a002c42689a51fae3f76457801c9faf003c006800b109a269403788b1114e26d44d48fc388523de27bbc9a91eeb10a46b34f71870a044460d4f6f8222185c6054e91887210ec04d446f80de003c006800b116a22ac4da89a917da10a423786a10d362274170834d06aa0e1408e4e7383aa1b326fac38503a6116a6ebc24306a93606069895883c307840eb832899f70c5c2d6884a99bf159c2c94c87891e315442285c898ff11bc4504975837631fa237c69f1eed0c9e007800d0016182c2fe896d131a0c9c34d8f7480df01bc4ba846f1302003c006800b18bb21446eb4b5d8b5219342e349998ea21c6a4bcc30b06b2321a4b5c28d0771102647e8200864f185c01580290392043c09d406f80de3dbc4d441f386160d6467d407185c610fa037cc5d12da002c007800d00e2263430b869b1136227c03782e303e60c9c099810f1b021b32193c61712d600ac014813b0bea07245c441f392f231744b6800b001e0034038898d0c2e0c2c237898106b200ac0148cfb027d01be237898112f201bc007800d00160ffc200889f113a249c34f86a10d2a2d720e0c6490d9101c67b8898912f2176462e896d061611bc4c0835900e218844c28f6f135226641c883d103e6101c6b18409038223d447b88cf064d1026007800d0016111445a83bd1342337c49343d186160d642048105068107ce237898112f20d641858f711312003c006800b0bfa176462e896d00e218847b789a913320e444c285a712d225840f988cd167612d42ef85e30ad2040c27584f1091e122c2408047132a37d419483d11f7537d64b48961003e0f3e0fb8e7283e711bc4c0897906b20c2c7b889890bfa176462e896d00e218847b789a913320e444c285a712d2258400f83271196233c46e84b50bbe178c2b4810309d6122c24088d511760f340f9832887230f3c71e43278bfa169c4b4800f001a007c005839107a20f344d288bd0916172406683271d2237d24ccc985001e1c943988743133226843fa871909b23e1634f889a872317f41958329019a25a44b0801f1f0a22ec0f781f3008e0e427c2c969003e12042588cbd09d613bc2a28fd7008d3a0e34484b50bbd0e4645e8fa91d0501c6007800d001611bc4c08071132a01ce4268dd680e30c7c2378c5d12da17647e183911ee22624007800d001617f42d38979061626041ac896912c201c4037801f0dc6216445a88ad134226a47c28cdf130a25f41fb848f077a38fc68c8073197a17240fe81f512360334325887311aa212c36a88be9d2325a44b0801f197a1bcc74886f09f0b00bc014875b1f093f0e0158029001604fc0a181a70241328e017802b0bad3176237897918ba1924185831f130201c4037800f001a002c45a88ad116226844d489a519460fdc66fcf7b1a52026c21b8fc29947003c006800b00e6221c48d884f109a1eac4c489951732267262ec00f001a002c7b8898918ba3e8c48d40738d2a198c0078073110e226c3d587fb19453176005800d001e11bc4c0897906b20c2c7b8898919be2694331860b01a6048c0378c5d0b8e0ef42d38927131a1a44320816103aa3f744ae86151d953f763098df49edf11bc7b74f71801e0034005846f1302213c6ebc8b1134936062be809a99bf0f4462e4b5d9bae026c16e83b88c27182466f446f8c2626a4007800d001611bc4ba88511ee117063c88d8088df17044bc86131352003c006800b16ba) (q (ReplayFast.packedGroup 6 0x31a204ec5310c7d01ae0358a31013a3b4c6778134814f1d34596409d99d602340458089195e221c0358a31115a28241f889fd07c22814186886d015602b44558a29107202b40548caf0d963b4c427813514221fb451086d1013a1a446558a14813b022c044808d172e37ca035c0ad015232bc365867d1da617e4053808b011202344d083c1109e213442881351be616bc50889fd19860274035899d141a178463b896701e6288406387ff02721c8c38c825d0ec540760bc832aa0370d5412e834ea033058c1db5017818e2d72797c30d1e5d04de09b80f0a02b1e44377501381160224046864d0d2a37ca808c60118ed3ff60b186448d6702b4055878b0f221aca7fbc8af14510f0650a869b07813fbe3268c709fcb17f47f04e8b861e3a2a7edc143028202fc0904fd78f1620da7e6c37b008a04a27e1c6f1108e0cb27a1c50f1e8614427d7c7b3093e1e042c3847c9f230c0c41a4f8387ea26b27bcc78d0ed93dce4218343020603fc19f819d107e1c2c25c82cd1e9223740f888cb1cc1322e41f8c8a9ebf0a3c3c34f5d87c60f9403d4b618ef20adc5b08b689eaf3afc2ef85e50fca21142d885b31ebd3d4e2b0818d00f5386e2da8e1a9b4f05ec0b347218b461d3c50084cf0c2a369c7ab8f5d1ea63dcc2558c510abe1c847bb8e910d3a1b1c0d385f49eef1fdc34c858a8e431fe439082d3106d3dce5d38cd7036a1a647488f6b8ff239a27aecf5714021d3c26786150b46369c7a9855d187a19d45d38cd700f606d434c8e9105ea30ea7abca010e9e133c30a85a31ea6143c74989130e3e1fe4748869d0bea043c08a804f046200ea7a9c01b0e3217bc38f87f919653cde18c884a9e4f168c30d86c49e4b183c2f74f018ea23b9611a871a9d571e846494e95901610ac44e4e919402004c0088015135d39de181883c9cb338e456288ad164138e64538dd791622b1a695cac5156234ac54d4c878c0e321a6e6c5a30d9d372e67d8315117d3706033894f0f49365e3738f3a9b033d5c320495993ea004c00a801112b134de5778e95154932fe2818c40997311a4755400b80163cda659c00b1dc9328e0058f2698ff002c7a94c6380163962621c00b1c7130ae0058dcc8123002c0484c078016372a047c00b011d00f6005803c8127002c049403f801600fa5e9c00b1b810106005804093bb002c4ee47c780161f1a5cac00b1a6d2da60058c2a96cf002c6cb4b658016310a5aac00b180d2d460058bd2969b002c5b4407b801601ea50cc00b16c926b60058b4c9353002c5b3409d9da6169c2fe8b95015a02a4053808b0112023431089f501a6318c2e4864908fe268436583271be619f407c85df013a32e24b3ccb10b4e1724324848f143a259c50c89a1815a02a465f496796ba2134516406b8b7226740468089011637cc2d7806b0cfa17e42ec80ad014e188c4fa80d30bbe178407c8cb3013b034c27085af172a26b404e89670e4a31c4325864f0b9211a44d083bb110e21343c58a1d005e25a44fc8b9b0ea628824d0c9ad013a259c1958331061e25a46f8499d811a02240458df30b5e19f45a849959eba32c24c4c17f02c926163cd8b9a93030aa4148497d830611824bac35f19e125b6455899092d312442448b548a432ee425d852108e9228e2d1874f0a1515c62f185710bc101be5cd89c500dd11be1108e510e15049e07e85e1032e049a193c5e112ea049a04dc1f900df07c45ab402f8b4e17240fd802909120cb4198884706223e9c37788bf05462352016c383083a351a015c00b007e00f4185830d135e345c493402983ea0c3c196401f8852003e1c18352801b03fc093400b80160034007806f005600b44d4846f115a26844da801f07063fda00fc00d0016003c4b6802d135200ac23789a10b463f5c4ca802912a61ca436888a30bb20c9c49b801f1ffa12bc6df87090d8a223433986630bbe26242d4891a803f0034005800f12da21444ad8fd7132a00a44a9832706e62fc40fd8e7f0a9600ac4518969003e186c310898912b2034c244832d06623fbc7d382a311a100a603788a3005a26a4015896d1fae26540178029001e0034005846f115a26844da85a30e9e2144285851112b6133430d89890b4e25f43fc87ed0e2e026c4ce84270da621a41aa884b035a0c344e4892692fb0034005800f12da00b44d488ad136a21444ad802b08de26842d18fd7132a354441983030f161eac49b8f19133900b6037800f001a002c237802d13423f0c4da402b8016003c006896d00563f624b0c30d077d00ae4c28fd7132a003c006800b1146123c2d3896d064e01bc01585c9005a26d442883851b02256a016c46f005a2682015c46f134200ac4c0802d915a26a47bd8e911ef100ae007800d00163f5c4ca88a3091e169c4b6832710a23f944ad89a900563b0c4ac402b801a002c007896d10a2256c23789a1005600a40e9813901e600b44b08936805b01bc014802d060609941a5846292c33f5c4ca873d1146123c2d3896d10ea0c9c4b0801f03f60dcc7188ff1173a31e441f88470dae033406a88c10dca250c2a68fed0cb525b6007800d001626944b688b1130125c60698c7892db002c006800f134a3f34007800d001625b47e1806e9147002c007800d131a003c006800b114625b6237801c91470c9c7eb899500de00a4007800d001600b44b689b51db2) (ReplayFast.packedGroup 6 0x33a453645eb80d20f84537886d16a216844418885109a29ec02e8a7d0e52213c53a86cb0d9e19f42fc907710721f3c2c49079088e02ac44b85eb0432419a83cc46320d60b8c4fe507780d22d442d088850d9e1b2c1f08a6f1106213453d8a7d0da2213c53a82fb0606114c8398a770b4e1c4c83189fd0b12160483685630a061d82389cb3914d90176034884d14f6213c53a805d0ff21fb43fb8a7f13fa1b4c43481cb0e260c044118829172a221c36583e108a641cc8318a6f14ee32b4536471380ba1fe43fb89fd039641ac3898a730e9e168c41e8883110211840db86caa0d701a40e5846508c622145a881b71b3d1c4e034884d14f61cf44278a75091e181c02e87f90fee27f40e587ed14fe21a436987cf0dda1e2c7a3888707c22d442238a6f0b421b2c41e867d036a1c4c44b906786aa419a02ec84d14f6213c53a805d0e9e29cc835878b0f5629fc83ac6d318a941ae4278a7500ba1d3c5398607109a29ec247906b20e21d440298839110e0bec22b84530d961b3c2f5907314ee188c2d38ee3027141ce34c869d13f917ae33e80f30bd6333453b507180d222047858b94a0d701a441585a116a2221c7a3c6490cc641aa02ec069109a29ec4278a7520da1e2c5aa888103a201743d58a7714fe169c2fe86d31e8e168c62a8a729e8f1c642578f470d950176836878b0e32213453d884f14ea244c73484d514e6123c39e805d20df352453f506d80d220d441983010b422e545a8888680bb01a43d587811066153c2998b5100b9045608a808ea0d71714834c5a914f1419e2088a6ca0cb10441898346a0c706d40db834ea0c30a9c182505f80d21af40e88b67107141761198c48a0b7169c2d48a770d4a29e282cc23104d5415e11f871aa0ab10ac829c69f13f941460db871b0e32413e2c28c12a09b0ad41d84b6180d214c4295815b02c601ec5b08090873f0e7c1d98a6ea0971f6c04650498b121a8440589fca08f162435087fd13f9411637688790b89410e25c872b18414106537831314d940fe2a98534a07b2aa40fd8a54a077191c31f818102c940e60618164a06f01a444f8f9f113540d603480111945344e3688d12a067042c0778142a06312a42b1502f8b5607d45ac502d821e17c2815c233069940a6034828d16d1409e0c483fca04b10e480f50238d5a4086402889aa03f201c44e501385c62042804c4cb0bdd3fde0348013002a00444d24faf89be3e86286850f0aae12aa7cfc1b317113de6026826e9eab01341364f4985c2310a79ec1190be1310e0348c429d9321cc7644ec586e23b12796c78d1e7936ce3b28db29a2b0d7468a49858e4e2612780c7951ea9203e034817d00f520364068099101d13062d784c09d9316a47644dcb908e372a04dc025013525a601289689da71ccc6704ec780723d22711c0251c45382601b8e089d0b148c7d74e6f861a3e8270ac9971c2917fe3698f78880717fc201473b8e763b1a4e2c72d138938364378e0c9b9316246e44dd58e8e3752731c72d1d0936163fc8f009a8b21b46a24d118ffe1c8a683c3831f3d341616c8e62811315fc044498183ce2602678c0c31e5933be28685790a2133ae0348013002200544a94cc380d2004c008801513692f765ee8c9a996f01a4404892918261c7a657c0c32011326e0348011002a004c4ee4c1380d2304a621c013188531f6010825498d328fc4278a4c986f07b423f8700984b0df4214834c965b10446024a3184323012516c35919e128a6064832c944b346c31f4a2182220e041a84a1d8032059250ac30d175d093e14f829b049d28460f38210941b04446124a09851e1e0a502c22f0699280600b80ee93f3100464d49f5871a187c0748da4936336142e249a186160d0a035c6d700d525262148c488deb1cdc65b46b388fe1bb2075c6d10dd902b600c80ea81571b4438540a98f3e2342046c6d10e5a3382045c26f04da079410a408988f6136a035c1d70ddd01a603480ab142201ac51680ad0152022c044808d1da617e430e860f0c3627d450a8a0d114e22c44578a31141228a44d086cb1be619f42d786b280d302ac508865f00d11ace6628c7714023e2451040ab80d628b40558c688adf195424585c487830d941a24135818e03cc09d40ab80d628b47fb86f5078204d47698621141a17e42b780ab14421d2450e848f197902ae2b781351da6188450686b301551bd60358a2d015a02a432490130d9502ae05580ad10721e2c69786f514391ace09a8ed30c4228341e084b90ade1c943e78d070e11164606381388adf0f0409a8ed30c42283405680ab136220ea09ac5b900d628b405581350bb23b4c31188af114e28a4518856f14421d3c3fa8d508adf27d40358a2d114e28c44578a29026a16e476985d90c4617fc0458089011a15bc39287551a0a1d6c50e89f90d662e6c37689c503e212242488c7d16ba32c46f98649134115be4fa806b145a229c51888b1141222bc51485b91da604d42ec862309c2169c2ff80ad015602a46a8883d0f9e1fbc683878b144a30dc43186e312921b2c32480690c4a2fb45008cc50b8a1db42b78590929301ac51688af1452229c51880ab0b723b4c09a85d90c4622c45048d510fde289443180ad107a1e2c054901311323444230468f91922524347499d81fa1a2c2f049678706351a12ec5751cdd04d60358a2d0782))) (q (ReplayFast.packedGroup 6 0xdfc6a350df89aa135c0088040a1bb08f400988091a95436e0c281d4a1b3005400880131319435e1bf90c2a1ab22c45894d91847e310c4048d90a1a7148c2c5855708f94346465804a99bf13bc66f84f2861309b413582af061140ae1bf902a974b0dec5d250cf8e3608fc5ee50cd855e0c1a865c7530e3943262bc84d8a18f08fc21c834ca0ab202440590349f9f1a5c82a4fa9871e074c09e47e38fc63f3a76dcfa91db543163a88e76a18708dc1a849258c4228840888e051992249460950c18c9a18ca85fc3ef07da01ea85ec6410c7e056c295807a9afb0fa46be41ab8d9e06ac36250bb90e221bc553429585560a5285cc1c9087604340dc50b78cea2d9a85acaf5216722c455c50b1809e1422145c28b002542be22588990d9542b61ef83dd00f542ae1f583e900f5237e46f833ea15310741a650a78d024042852c89d113e0b742c48010a1471fc43f98010a1431e043c382dd0fe239f284fd09f14c21ccc582509f8e521cfc5314f8396161cfc534406980d23e0a7a9c0691ea5002e034800a996701a46594ca380d2328a63fc06918fd318e0348c62985701a46154c0780d2301a009c069002500460348010802b01a400a47c780d21f1a698c0691a612e560348b9496d301a45b44b6780d22d9a61fc069187d2d960348b6496ab01a45aa4c4580d231125a8c06916a12d360348b4c925301a4494404f80d2013a028c06900a12e260348b8880f701a403d4a1980d228624d6c069135926a603489a8a13b1ca40fe8b9b05460ca284dc4cd0e3919ae36887290dd9199e034866b0cce01ea59ec601167940563699014a1330ad410a5097870e381284ac89d1e920d52849cf4b108e0d0a848c6c90d9a15642d24f5d80d23d72847c2b9056e0cda846c069135a1e0a845c06900f62d34293863ea11301a41f583e9075601ec5a6852b0c8539f603480151cf93e7e03483510e3e3e7c38d50878b06191c5df863f210b06047cb5083915e22c45614d4f836e353a840c2e1048141fe03486710cea01ea83ec8431b9541ee3338644a0f341e45908865160541e6430886b160141de58e8861163d41ce3c3878105ba0a42835c0690026004400a8926a0d322b45605067915a2a7a7a5c2231e95416e2bf847b0a654156034852b00f619940aa8640976b1d4c5da5053822e0d52824c2071ba1411e40588a4a0731b2436586150b493e5e0d690389eef135c2cd8f76998f06dc6634f558e921c6a681c6070e7a340a7a3c15b076d3cc63ad8f549c930da45364cc7835e190263dc31310e62e5a342c223044a07fa2c7c58f091a13aa2f5c1d30d99066e319862d03363e5a17ac05d150a0bd454188b1115e29c454085eb085a10ac7bd89fc85eb0174542884f109a29d453d82f50d0a31ec44d82e3198e2a043f787f5170629fc68e89fd035e10dc21d864114de29b453c831310e22e5a663c68500ba2a1463d889b05c60ffc17a884f14ea27ec4b988b514e210a4216842314da27f453785650afa2014404858306261b2c53f8a7d0c7e074c4388a79146a16a41b48f3098f71a1402e8a85036e31ec54088b520aa29c263dc05d150a1a1463d8a6d109e29d482d81b70cfa213453d8f7b0d2a1a6c4fe8c1314f229dc69485fd14de0c4c439884b0da21b4c2ef8a7d14fe12bc6884c7b836e10e482947138eb620f2342c05d150a22744278a75113e416c2c4867d109a29ec2f58d670d4241245408a771e9227f453e88b50bfa201c16e86d114e229fc7df8a6f18f629b41cfccc706a90bd602e8a85110a0bd454088b514e21a1444f889d073e1a842c482d713f91a164278a7505ea2a043318a790b5222d4538884d14f601745428429085a108c2158a6d14de27f418988730d3e226c40288091a3a212a17ac0691102213453d884f14ea01745428f7b0cc62e5453c85a90bd60bd444d8bd70ffa1fbc68e89fd14fe10dc21d886f0e2629ba17ac6a10d6a22644fe82f5107117ae02e8a85113e411c44e439f913e1adc230405d914e22ac4568a83150229c4427884d14ea29ec02e8a7d0da217ac7248ce920ce221c324866314f216a47a381d3089e28d430586851122212c7878145073d3d1e03485eb00ba29f47249067110e2e54180884f14ea11841ff86850bf2181c2fe8a7314ee168c83886cd05c641ca342c069109e29d42f5805d14fa392483388870cc629e42d48b95060219244268a7b0e521b444fd897310963d1c2e3848f091202d453985a320e220f43e7875b0156225c52886870d0a3822833c069109a29ec39486d1109e29d44fd897313761e2c3d58b55110229fc0b581d10fb61db43b79067190a31545cd80ab0e1229cc0eb8299058a15b46e686210c2a22f44688a3514ee2cec710899ca0cf17e43038dcd14e533a603485eb1c92017453e8ce90cfa419c44387ab16aa29fc0e887db1906117a833c069172a1adc782c30108c93926434886b14fe3c1453c4ce98bd639244438ce90cc621ac53c4e4980d22d5444081d10d9620bc2324ce980d217ac4438663172a29e4180846520d6117436086c307fe41c43e78b890bde29dc34088968bd701a44268a7b00ba29f439483e1110a220c5a88a6f0b4217ac0e5844b08ae115441c87cf19d23924536834d043202aa724c84f14ea21b44268a7b0da20c4c208884b1c9241a2674c7cf10da19f42c48f49069a) (q (ReplayFast.packedGroup 6 0x46a4663918d23aa110404c82e305be289416a86b90d22473c41c85010aae477c253801917921af41ff847f0e4a1d8463480c723ca11941dd919922ee229c5588a9b15060c4c8f3c35f065547961c4838f22ee229c8f1ca9b15062bd468a8a4ca3c32a741af8a8498d3331c22082d50b720ffc23f8fa910ae0bd48978d2302ca05fc232835722ee229c54d8c6916e62bd28efd1cd0e4547568e7918d198e10948e591a91e4e47528eecb0d15ee2b6458a91db897230828ecc6a3002a475e0088bd2a3ab3aec31f51d394de40f48b351d18be217bc81a811709a201028e6c4f72399473e8c68e588d731ae441c4a25813228928e6c47709b1470e061811ca36f1e4478c51ab96321f6c589518d8d2a18fc8c68d1aa35346dc62891a9235620548e151c5802200728e1d1c318a2465c8e291cb8d26472687b88a71fed471e4af894718da00728e2cc510c7d470e628919708fe1c945a48015002217067fb895f0b82251a8d5d1b718a246aa8dbd1b718a2465c8e1916913c1470e6288644a37719144f0c0150022278425551b7a35e314404a8645236e140c8dd91c3110e112c36751c3812a31443228a1d237547068e0886d10d22ab28e0cab310e22c6a50ec88710a234d40bf8a1d095546ee628863f23761a548a9c47f2326454a8c8c0c1232137166e28ab110e22c628dfc313237b169c5d751bb85aa0b8c8d78838a3732b4c3038ae2a36f12a4256801913c146be28085570959466616a82e3217e45562ab8838986313dc23b84a8902b30c440a884f22aa331c8cc4c31a2aa331c00982db182630c437d81eaa35b20e48c0d1812327229c87e5181a3022c82618d1a3102a025416f82db03d6005c61882d5225e05940bf817b00ea213c42b821704c2119472c514f83a201ea74bc78f235e2c2a618d1a322aa464c16a82db05be0b8c04a88150036005c1ff847f0e4a44bc0a2816500ee129c27b85011b9e20e442b82f51a3a07ac69181ed0de230c474b4815a2aa006c8a791ad0df646c48da801302c206dc3218d1b0a560a3c25287830e961d5440a51b585be46ce14481eaa36310d421b8012a35b453c8aa8c51235a18fa8d7cb190f1a2c728d6c1b7002646ae21a841f1cb246a632291a18756221a8cfcb0d163631b458f51998026107c21a8e58a32b45ac8cf514fa2aa4664280850323421bec8ca8d1b2346453c00951a597fe21b455851a385c60b6c3c15195a32a46940db91a2a34f29ac542837314d62c545b88a9ca34b190c0aa91a38026304c16d81eaa343006c2558c5100ee46528cfd17916414676585919b914e2c328a0d14115d1466600d84a500ee15448cad195232f06dc0d78642a32b005c0b28644a32710ec21c8012a32305f40b24c9995ee2c5464c8ad8a31f18fc8c6c583113530c63c78dc518621bb4554518b861a30c250ac863142946264388a14830704fc0a0818301dd461e57285a715e5461657186d915c1460e55285a7154546064558b1ca2ff2c8458c917d992e2c4a8bdcd1d0de236cc53f81fb14c945e64308869163145de6da8b20a2eb0c1441c517396162c4c5348ced150545c658f916f9622325c58b516d962212e456a4d1d9a3a2c1c36c8b04a2d721844318b1aa2ab1bdc00d8d8122d2149431e857722aa129a8b4c6930c7d459e36986f0a2cb2b7c5718c6d15c9458e7758a5aa2c32bb45798c6d15e1457e58e8af515ae2c4c2768b18a2bb0c2c19f515b950622bc540515986162dc28abc50122ab140c3625153963a2c646368b0aa2a3213c37b84aaa29f1a5c0d486c6a29b155c252514b96820cfa8a4c07b0a56301a8a3c1b3035a0ee28a2c1ad018604828a1c07700f20fea8a0c5fd0d222bda89fc40d081e2cea106c20d07120cda89ec2210fbe1c2a89cc1d30c2e0e2c89c8465178e0bec180913b0d921b345f085a100a601ec0c58142a2771a7434c90f6a2730e2c30b81d3217e0fb42d08f170d9a3d4c34e869921ee0bec23190f9107143de00990f6a26f155c2ae86cea26b1e6c377513385ee44c62128462a05f0c0c3a8826c9ee7123c6428b9d16d6172c81785c49763088c055857310863dcc1a1833f059a12fc0ce8bb0a25f360468d8644a25b081482c4be18b462f82895c209066d44a62f785f109ae043c81a51278e9a1c6a6fbc1471bed432e26790caa23b0b7c12051158d362f5a86ec109072d3fee11f83551ff617b46e74c178d36305c5f6889f1136447421c843b0fea43740089114a24b044430b85f51ace226c21d8b88a2470e141a951218ffa2272308c6112011447e0288264a23b10e421d8014a2371d4c84d511985ee099288bce6f148d426e404909aa22b330c889c8b500394446086835293331fd44cc510b89aa010282ac11920a93fee7fd835520a64154885803ca21f182c3038a3c9ff710ec7fd50f99cda43e2886cf490e3d43c626b8427084a43c2885c4d50e4544261c190c2a20f10741d94ea59d4a221a882c23707061d44880510396a2221a880cf9f12cd43fe7618a4ea1fb22bc58f50fb85aa20e287cc1b70b120b8c87bc011002a2642736c589036e0b8c00941bf837e39b287ac1170bed43ce2138c1306fa109481a8350a1e3004c86f50ef891e4112876c803100240d2875c7f70ff240d2874cac7116a2c7a873c83b10660acc18250e58c1e2ba247ec8fd11a9438e3fa88a0a1c3) (ReplayFast.packedGroup 6 0x8cc1a68355070e470a923c0af075e4604922c6950b9f22942e7863ea4871a442f7523991522a628e4c80b1139173e2c18d1a815f173c33480af109e12ac62880770c7e191474e8781214636da8a7ca9f08162a1a2e7d07b2472173c74e8ebb0a063f260e58dcc8b9f3f2405791c9247202bc3c0852b18a23aec2e78501229d49061e383a4a3931fcc3f891c8a29f3734785914ea47f0a2c3c1523d850a1e1a720c15502be390403d523b85a220e286ec355069a437401e52399f92396291acebb0ec21fb43c045d18ba230f2919c7ef11413906720808ea44f1fbc44e504195ea2c4c63b8ad69a47348c8204a1d869e0d3401e8239206902be7e491c1075e11fc39292270cd248bc91985030a021d3c3ad8d1d109e12ac62880770c8a36dc7cb8145036202bc3678887143a21441dd8455069e48d46748de523a548de2088a8ca3a7474c68c8d45152607ec5295235945e269c4f78b0d15662c545358a9d15d20c4c111836710961bc42d58c2301560cfc0f888bb0ae644fa919d227109e12a2917c63f2453213c62852279f921c9491492270a0614043a7875b0d2241ec33e91c108fe45dc72c86cf0376074c68e88a715622c2c4d189eb14562c4c58c8a6915ea29343ed837b0c0a3d5c37880ab112e12ec25e824b082a382473d812ca44f3f24914869108fe1c942538557245e1d4468e91771cb20c0c9138838a46329043008a3ca45f1a5c3b08e59239647fe3fc91fea45b08fc1aa4ca38022328c6218354a4572ac42088a9aa453484c83d9156a44f1f3c453922595ae2c4c5a78af4a4472ac454d8af5149a0c4c2088ddb16e548865498a971bb235228e9caa923a62ab290fc60f1815484e75d84a70aba18fa8ecc1fb150519a63348c3c9f933f24281850123b1481e3fe91ff85f620e28fcc01102c9476634a86c520f7197c61e4fc9875e2fbc75d84a709521d8403b85570aba41ec5a48fc902ca00443fe82f9107146b60fd916698cf100455e47d398ce1f543e98b0e98cf2c443ed8b168b831a4c2c543af8dee0eba27bc2db05aa0aea1d7cc6709ee0ebc2e0865f23590ebe23c878723462ccc1d78647036e47e28d6c5c10aba12b428191af242613dc23b847918ce192423f91cf235a481c8ff880d23b2487490f841f002a1a8c2c5521f969a0fa421f82db0bde18e41db51d9885e476490e51ffa3fe4872903d207243b45946e49160a40f481c2f751ad98ce13dc8e785c10aba12b428191af242611dc23c864908fe46b48c08725086a47fc00a858b1012347474b86ed15be372457651ada35a10d43548014a4372a4c1af8a7aa427170432f9212a42f22c455e5215850e1e1a909d2130cc61702909c5c10aba12b463384f708f211dc8d792130a06192423f92150bde39642f59219114e2b9c90b8af4a4332ba457b9217a3fa32f290acc6709ee11e423b91af235a484e21a8437002a1aa43fd858a89ef170432f84f6a39f06dc8e74e459c8a2bb28d3ca9d150a0c2c8d351d9886217bc351801323b1484635291ff1712226a8ffc6a50bdd13de2e08c3d18821d5427b91fea41f06cc81a520d872a119227bc5c1187a31043aa8c6709ee192423f86630846420c72544f78d4a13da65fc36716e1205600c8531102913de6208cbf09ee17ba905ca6b150a3ab452752098cca01ea903c1b70d46304c00a82e30e45481657385a715e9480e4538ab3149e2a14574830d1f6147d604b91f4a4032a9407f8a38841b42fc1064c678dee319a8ffc6632301113e22786cca3fb182c2fe8a40a3f7420c56288b5163947e62c48014a3ef06cc0d780c5011d43ee17190fa98cf170432f8c66a3eb026422051f38e4634728e7c097035e346c3234c678b82198c63351bb915622b45614e9f997a2b7a633c5c1187a46bc6288c671d3e46b60db91ad239d3a7e2e08c3d18a2006440ac8150c8d392e5738af51b93169c2fe85c498cf006440a86950c8d20560c081af02c9170637b8e4b109e20542e091bb198e472a40ac6950b83392c6638dc90b82205404e8b790c7e02444a380931d76213c7fb8c67132222a4793801c98cf20542e08dc916f202740488093198e213c7fb90bd050e1c9404e8091198e024c01f80411a2233ac368847f0f061fbc633801c9c9737242e08c510f0e0ebc3224dc98dee37225e5cbcb002137262e088151b92213c8dd85c1198e392c74f863f0a5e47228f8c8a721ed3a7e8dd8cc72396392e8dd88150b82372466383ff169641ac00a80111fee219c42b82f500560f1c72588991d3d46ee8d185c0a35b0b5417191aca32f2a4c1b48a449b9331448cb91f12376372431f51bb98a246ea8f8c2e30f0131a65bc8c690c7d47be4dc898d12ba27044a951ed91623fda276cb1b15b22c7c58a84ed15ed47ae785807aa3d32c6454d8b1319f229a28f2c8a715ce2bd458989c115ad477e36c8f4ca3ab1d248c051d19026326a8e7c693002946a630085fd159146668cc8ae89a6f2a3c69b8a5ca3332b642fd8af6a31b2b6457b8cdd1629170637b85c0a2a70ef47d846b9813210f22e0c8152352331c35c912f02c6213c634863f0b82107c21191ca8b8346a435c8815225e058c634884f198e11fc2e08e589e9b088c7a6503d8fb6225a2e0c725086a2d2400a85c098d3346c23c80928d7346a4427918d0d72454a5e4d03d14dd289630791d08d73))))) (q (q (q (ReplayFast.packedGroup 6 0x35247188a6488f30ec4168845c83cf0bec23040af815e11e40f3863e9313229c5588a8316163cb468c41e7815e11e400c81e716da191474e8989110d2db692381e7015e11e400c83af0c8a3a746db89890d2a05ec1308e588df70d9c54645cf98ce2aa2130c69308c20bec00a41e7815e11dc23c83af0c8a3a740ad82610dee213c8d7888707d20f8403d849703ce1aa444e80151016173a0f3c1e7093f46ec87441e783ce1d4424f41e78cfa1a440f38643915a2ad455b8ab913822afa2e7d1210eba125c03d83e9110d140653a81fb14b5127e2e787f910720b4c3914261815e11e4322815b1d3a0ebc92386951cb2472c17d826123fe155c35e90ad08c1098624f86950d22472c9238e5905f619f43928261235e20e43e78501092e47948ee4501a48e472c72c82fb0a020ebc24ed0ad0761098624f86952396491c72c82fb075e126424e876100f642b4321826108b9127e34a86fb093e01ec321ce59239642b4321480d85a60aea321c27f24bd173e00a830512d9140613f82dd22aa01ea254ce9d1fbe494c00a41e7a3324632057c0af075e079c25485010b9e42f489783dd23f5173e923884d0b9d14064438c61230112a60f380af075e12a428090bd225e0f749198e588a030ebc05781e7095214042e7c23b0aa2314442790ad0d2a3962280c3af015e079c254884d0d2a08ec72c8551215912a66b9888709522de44d288a724662642254cd7309523ff474e8091066912a631e83b2847719141d6878683cf02bc0f386f70b9e14043218e2f1d3a08ec44383e907c2213c25491af0eb6085c4a980990b1245d211dc0af0c8638bc322815b1d3a140411d8b6d0b9e1bdc0f383af0e4a3964349869100260a2417d83b107ba01ec2ab88390f9e20343ad91dd22a3229c93a480d88fe1c948b988a722ed190e37b9157242514065b680af0b9e1bdc11d83af0ebe1d7440685012302221c1f4884f0c86314493086930c8a004c1d6822d05ca097c0f54c69845e0d3413081ea96db0ebc92245cf815e31a47178ffd1d3a02442e78991239622b444383e1136925b62bd8589107124de1858fb08c8718fc320855102b601ea2e7c643015d08ee05783af04762db480786f7126e173c147801302c20ee249bc74f0ea248d22e7c23b0b9e1bdc057893712da48a47fe512f8c7e15448a84937847646042e7c3af201908ee37b80af0b9e1d3c9098ebb1d3a1c940f387511ffa24dc2538079042e08ea49bc47f126d173e37b80af075e46b4897816102c6173c8d951c78b0a162439151b3909e46022e7c47f0b9e1a9435491cd238e004c40585d0a35b1bdc05781e708fe12ac2548c5100f21d4c7fe8e9d0c7e085c8e3823b8d2646cc11d8012a1430a0c0f5495b9ec626ba49bc95b128e24dc8d6895e9e5b47645344dcb851e0ee20f3c85703cd350655e87911581263607f8d4092db25b400e46438d2a31a219ac6952395079e0f386f71879079e0f385030dee12a20f3c6f70952079c05783af24fa3ff4321898d0ea61d3c23f91570d260cd449b895f128e3cb400e4335802608ec14491b3066a0ec24c6c3af09521d3c428900d2301254e00991b31ba20b4c41c45bf802608e48d941e78dee12ac03c80af10a246bc25483af25021d6c93f85bf0422079c1d883db1cb116fe392847f015e0c7c1d7927d10a23ff437b84ab0a7a499c321928109521d6c8d7927f0b7e01dc4a98dcd07b6074c8ab83b101da1a4c19b845910720b7440b4953a4fe39622dfc3990c4a1d947af90a11372254c4a38031122e24644d28991131a1b444308dc90bfa169c37886570b9207e446a806711a2212c49d85bf0a42372a940c6f710a246bc93f91808c87058434b8642a36746cc009527f8d2a1b1293ec6f718a149ee11f834ca31b463457447d58faa1c3a67ed2531fbe33f293ccb0514c62afc1b58a7ca4ef12bc64f527596262bd456b8cf5163149ce0869034815f1bdc057527181fe37fa8efcb1b162a29ac56c8a9d23be2bda937c67d17a949b6562837714d148c6918860d0c0a2b2a8f7c013002247ba50acab316362c8458a8e5f142a2a12935cc43206a0d4a934ce5f0b91499e348863ea4cb030c01e4e5d9cba2aca72fce5f15d1498e35e84609c831a5c3208e41034a209436552618d2e190c0d286ca9fbf14bc7ef42818502497e17982ba9c030c4c1b38e00a4bb0a2c0f5525b950a0dbc563525985620fea92bc32b150945a62979168a4ab2bbc6628a46a4831b6c73a51fda3fa2b6c3028a3e84fb0e941d182c704f948be43392409af305fc6bc51d3951631dc54a497d831225f28b2c8fd03fd2b0e56184011531458668e8ca39a46212a2e8cc9b1b9e2772057c5d10cd202bc9148e9c93c3040c76340af815e174442789e0817f02fc01e49e18cd212ac628807700f219140b2801720e502be2e88669015e0ebc23f922f0d2a1a4c34891c11a361914427916513c21d7c68e88511946348c42585a722c127860a2847f0e4a12ac25489e100ee1d4c7cb8851245a0bd444383bb1bca474c8cf507b81a600ba2e8c0af0ba241ec8c052538f020b743c3524d86be0dd451b507ba0f61a545a592130c7e190428185010a561b1c0d2817b23f2493403d52519532479c540524f95ea2b9c54185cd14994936403924b85021e0a924c15f011d491e34a91808ba317449234ca39946) (q (ReplayFast.packedGroup 6 0x3347b78e5f109615bc92046678bd6293a277ca6b150a0dcc55983c7061a2b6458a89ef134e28bc0298a9d0446214c57486071c4e2e7c1958e3f2416268460281ef018e03cc72e81d30276185c57b8e5f19323d442b788d48173215405c4159914e455434889a502b21902064c8c912822d2205cc261234a199c3d48e4b0eca1d543ab88190e4a396417a88ad114e268c4f58a2b16262ac45348ad7061a0dcc8ef8e0323fe032457a84b901721f3c447888d0fca1e0c82085e51d6209c442285b3074e1c340cc8e08817312e475f8ebd169e364c38788910d161a2436d8221010e02e470440c986e6380c56b8b13145627ac4d186911ede293445c80c90f9e1f943f387811a9e14c404481910bee43d487240c9808a17641b98a2b13d6268c31280c9112e13bc2a1868d096e15a62b484f08a87067c6c044ef857a08847fb870f023212bc5ef40c986e63af445c80451c06104c20a8d4f096e13bc27887090a861b6c73888d5117e23d406481c30259353e02283731192021c46e8941122a23cc6a782f1038612cc1298c35019238228ffca9b24562dc28efc60d0c02181c5268af515ce1a4432f88e6a3bb0f1c18683a0a3b31b747a850e5a47e00f273ac37306f628d2160c2210581199e42a86669b03065c0954d4f808a2d2627784f10a86164a50ac68b112d1bde52a8367150d199e39282610eae1d5433386f716922a145908ab3078e0c346a788531429353e34892671ede022490590e50bdd2d265908a8515660f1c3928e590cce477c348926711ce19040448cf10bea183c90146f79bea229c58c8a8316261f6c56b8c9f19ea12bc57a86911ede17dc2f780f30bf2183c37b46678c92199c32f8b4915662c845428a15078e3dbc9014b499b8a229c4d189eb14562c4c5588b1914d22b5c5418ae7061a1f6c36c860710962dac2d585a7193e44f475e88bb15ea12dc7438b3b1ede225c0cf86f68ccf19246e28d230cbe37d451789a713de2c545598b21163629ac5428a9d23c22ba436c83c71f7233ec43f8e3f0b561e5c73a426184c246021d7d0ad220d0ab61ee82ad0761098613087a90eae1d543df87bd0f8e20b40ad8e59215a47648838667168e0ebc6a7841f0d26004a333d0ad02b62d240db841f23ba199c3228d81002a14d28eec67d0d2247948ef51d982b645543204b4988ba11840e6839490c7218c8de452d8a5a2d228e6c6a91705472e56b84b915e946ee3fd883884c3213413051ad886210bc009426184c246028d3c6410c7e056c293807aa2932c6467b8b1c9f8f4554282c6cb0a0a1b22130c75704c2392c80091ad21ee1a5c42a8e4b200243dc0b091a71f8e19041d98f3f031a45228d3c3ff0862469a8d6d1ad04c2400434b91caa35b21548d651b3813a26928d6c2612002392c3aa87571cb2229c17a8b1315ae3fdc0b0842103962f640dc8ae701e6181c37b810f15ea169c59e517b8026005400890d90c0225728b9c355135d35668d18d58a2ab1984904504d8c2e17aa800d1a32001083e826820ea2a302242fb50018fe640a27f1c015206a4002725c52f1fc509863aa82610cfa392c348915110a6397a8a8cb1515b2404457b5123883a448a7e6c41f03cd392e72582610cfa1d5442991e49d3f17ec63b4e4b8d220982717ca6906f62932486c8dd121a0bc2130c85304c1078e0f7830f043a078a296c52d01251be62968014875f0ecc1db82db052509863aa87570e4a098472c86f917aa1684320815b075e01ea37cce5904c21d543ab926711ce02242fb85ef01e617e442a82f50dee2ba453586f915b11bde4538ae714d22b5c37b8a4c9beb229c8f44c518616338a473c6171df51be652786f781a63f32334c2b507f909863aa87570e4a1984332807b1cb209841d7c8551cb20ebc20e91df23ca22348a844d199ea2bd21d7c301215a45cc2308df503963cfc1d891c305060aa4334835484c32154330866500f61d543ab83af0bde022413086f91ff90ebe330866500f60c0485691990d82185c20e920c84c3191c0b1828304fe010426884ac815f0ebc130889f015d12b600a81610c8d02be05786631c5e1bdc057855d011a12b43a791808def475404645038bde185c680408d815e198c71786f7015e15742558019095a140c8d78c5104c2191c33288e7075e02bc2ae8e2f0dee12ac130808d1ace199403d8c510c8e192423f8161242a487487480150ffa2282046c0af0aba38bc37b84ab04c219946288647003212b428191af011a239e0b281a50d9902368c088e7015e157471786f718a20984332807b242a12b428191af0c920ebc23f87250eb6396485685eb060247f441c845d0f9e45ec1be8e4b24423a7c52e8aef011a2bb274fce9f1b6645528bdce4b22f63a7c57648e7815e157471786f704c212b428188e70bdd19a63348242880b101472e51998cca1b04788807aa31b29745778af1151e088c5f951758d8611828b9c301215a118422e81d3072945566e48ae2a25f2fcc38784b915a517062cd85c0a1d31fec450506f8db21c32109c2131ffb0c0485682ba9fbf42b41da4261815e198c130480d85ba0b64391466985b22032130d2470d2a02bc2ae86b70cd21a5c71783af0dee396413090bf10b138be32f80ae8cd302bc71786f70cd138be2ae865f095612943aa92469b6f1a4c34b801498cf074c5274b6da0de) (ReplayFast.packedGroup 6 0x348c5e580d31dcd05660af88a70172396431b8a1d013a0aec03d876103a24a64364882b104a0564644c17f0c81056672c83032526188c3c081591f9e39020afc8a704262ac48d280b916162c4c5738a2b13d6268c72c86370e4a0a5c03c815f16320a043ad8ad723be123c64490bf15062f2c52688e715ea33465ea858d1d71322658c8301052e2ac48d28ae7162628ac4f589a3252601445268e4317971b4418680d306ea212c6428e3f00523222140c8a704262ac48d280b916162c4c3688ae71456268c72c86370e4a1d84534850519a2074c2fc8615149a2bd42d3884b06320c6c93a8c9f133a3b1a0afc079156202e45858b1315ce1c943d782bb0ec24a34541830d02be0aac14081cb257e1b2a140c09d0f5e39044d290a30f05057e3d783010da24a4c18e8a4d06ea19040af8e25179607b414042bb8a0a497c0e587f10fe63fda109c8a715ce396431b8b7904261d6c18182bb1bc216845ea86cb24ce072c8d385550a4a269441c8ff705120b8c7a483b111ce0eec1ed845500a22934541826501a60dd40f683309bc34a2403d42bb9cb2229c109875b15ae477c181863716f202e45858b130e4a0f74949831d232a46ac15d878b25150aee5bc830307ba0c7458c807915ce123c36882bb173a493c0f692671ffa144c1388776863b01d45b382032365084e1cc88a701722c2c58986d115ce28ac4f58e590c6e1c94312876114d2168c28286c503a607440e585f90c2a293457a837b0b4e49d4942899d16760c7450e82131f8d0c7658986d1250a169c51589eb1346465458c91ab1096325c67c8c851d7a41ec18e421380f229a458586d116ce0a1c720927d042518de3318f730c6e19f405c88a70e4a39645898ae70d22199434986970cc2455435b830115ea3fdc4e08ad70eb640646f08df5084a118423183bb217e0d5c4c44de196ce1fcc6f05019a15a107c2304f738cc602e48cc87612032192445387251cb2268c4f58a2b16262c2c56b8ae70cc2455418191df0da2123c14b92bd16324b0c85f8f7315054b0e9498051149a3424721ca831c8647aa95ecad723be0c0c8aa86650c922d9c95e8a831a12293494982ab258232f457a52c18c2e17ac95fc8250f054af63328b670606455433092a1217e2f1c40a8203252a26928ccc66323313896712884aa3331d6c80c86490172229c3928e5916262c2c573866122aa0c043689199163237d466886150c421b0457a8a4d0b4e31c454190bf1929466633085a30eb61924453925f0fe21fcc7fb81cb17c21b34526861524462bd421385a7233231c485f82f4a033229c80c866301721d843248e5916162b5c57386650cc2455418191df215a123c9498051149a342454192a1071208248f5841d083e0cdc12292bb802e03b28f5c3890412099280cc6630eb602e445390191a3a1c9472c8b0b163219848568cd1233210746fa4cd18b462c4c3ad87250bd6013c0468cd1193d406605c91eb0ec2198c72c8a1d0cca455418190ad16ce0a1c10184ad203226928f5c6631cb2168c50e866522aa47ac14387f10fe63fdc0b084210396451c0dc4f1b8c0e123c78d5297919a4a5a95cc7ab143a4ade8558886a56b2a941868a768f4f1bc42a587a6a567197c34892b18c1e499c04485eea55f029404f8a13097213c2956c41d255742b491a52a98ae615ac68152a79d5621142b752a5864a1722951ca1d25414a7e17f929ea5430c0c1c490bf08b928762d08a1ca53f0e241f6845ca53b172c2e280d519114a6e85f929285772de403c83e304120aec141827f0c8218fc0b086f9012614d294cd15524971b2c0bd86409c83392c142c0130fe648fa0b2c07500f2197c5ec809d1c820594851924b1795080e101828505754a3610482ff00ea01e41c490bf251a4a4c1408337179603b294bc04709e54a560e586c3214620e2949c38f2523074c232528f8a622742946c1cb178d4a2e5898ad71a5e2b9a7afc52b1ebd12b62988e4b200212b2944c15b0c814a1e33185a30d96221c36281850c4219040b081d496b30c445ac52858fca12f438452839f02295273ec0111cf9322e5d88c8aa3d72d9c8f55281a34a21845628ff7215a49163f982fb083e417c230523587660ec40ad9244943b1eb4057923493db0df426584c721e627b450e527d8e4a42fc92f87cf104e1fc43f98ce11fee2a6c0e58c94a4eb08843f380aaa4c31534376525f8b463f1c3d78f0a9f8f01ec0e88fc6a48b0a1c03d52418f161bba91ac7ad0a5619842b15229807200dc386522193f648761b98ede94231eac33185a3110e141436281850c42190431f81a50a562d440ea49058a56158a046c72508fe339c04642a985522842472c4910f421bb218ec90511ca0c72909c55f011948360e98be0a4130f8444352038c4247fe0d2817b03a943d62d186150d894396185884a863b0c74002851d0eda1ddc3ca827a892724b42494f518cbe3c9a701c0f30255364e8878a3f0c1a2b226c0d0f3069d353e2fc91550d921b140e88bdf8b4201ea5a4c37706f228ca05cc84d01711a361bb8ac0817302e48c04109821200f2345c6db0e1113f62fb84fd0be10cf630084b9067a364a277ca7306be2a2a130ca7506be2a3205cc261017221545908ab310ce1d5456c875714d62c544f789a7145e1c94542830d078e0dcc277885315d2181c1958e3f2416))) (q (ReplayFast.packedGroup 6 0x12bc60e43e796f2134404e90ad13221eb47af43ad87ba1ebc14384ad102a0eda109c5f90c16199a005c0b9026e2c3458a86d11cb2256c0058ab30cc62144542830d109e190431f815f02fe3e5c1098089238217dc72f884a875712242de884b06360c645ad400b92b60eec72c8137158e02e41f490ab07d60f9c5a6908b0f822a145bc80af13221684943800b0ac61d841d683ab02c214946348953153a26260f68a2c92b70a0472c48158c76058c91e89908c8712ec23a463d8eb6315456c44d196f202744c8828f1ae60edc0d7815b16ce390215dc6632156220c2d080af21f6158c31e83b905ba48ea0afc15f057511560db8e3a8503198c443882b05022d5218ec2db07650a06331924a84ff0bec3f9905e840709fc1d84165a2aa0c0c3328b6704064a8c5e391eb102a4a5401f4137826e213c09b88a701721c9472c8b1316160a043b08ad7063a05943488af508aa2c648d58cf488ab1a5c3498ff70d222bd433e8ad723be0c0c32f8a1d0fe642fc82f8a8308aa293430e838f0d9e118c41591a288ab12e4268846322660ffc68a8a9a82cb0c7472c88a7026e02e4585828115ae2c4c3928165163246ac22a46378c3a3bea0b2ca1d17b242b485f817f07f62d9c0b2431d9cb2229c09b80b916160a0456b91df0ec20c0c58986d10e4a4a4c526831d0cfa1a44349869715ea3fdc25c84d108ca1174171922520be46aa268c3831a7e2a6a18ec8a71cb202e409b8b0b05021d8456b8b130da21c9418e91ab169e4acc57a4455a566134218ec8a706064a4c5268b0b05022b5c8ef8b130da2197c51589eb13461c949598af509720c748d28ab110ae2a0c1ba830d109616c43849285183a223c44682191756179454d80f307060d4218ec30316f20c7485e428196261b4432f8a2b13d6268c392875b1ea2168c30d8a690cfa1a443678af503a629343028f57011a12bc666423b83f60dcc19441598f56392c14088870c8a3a7411d925307ea47e209bc98902b219f431b80b910a21a4434986970c860fdc17a8b591a8a0eec1f08b5107ea220c2d080af0ac6149c09b876123de0c0c87d88391e923124691895b03a61154028924d16fa09924adc3031e2e118c1c78622826f1a442d080af0ac6149c6df863d07761a5c349867d01721d6c10b8ccd026e2b7c52d8aa30a020dcc68c41379e2e18843ad8de10b4202bc2b18527077602e44ad88391c86118c09b8f491a9e2bb42d3839e92b70bec22484530022004c4ac90d924d6256a09bc5a1015e158c29388391c86205c6e881370121333635d81d3216104de78b846306ae04dc06280f3199a29747198aa49bc317e48fe81d31e2d351631b89890c862d640ac869110a202e4443882d10562d540e886cf08ca11846a28d4f0ec24a4c3114d4f8eb618841ca4d4587fe1a5c349867d083a10948e08db719d6004400988970fb6257a5acca1d0f56440a321c1590d222624428867d0c6e02e44568725157a2adc55f89c7140e25fc5388ab90da217f42d38d4520d2190c434875b0bbe379c52b84bb10963cd46428b589a8b1b4442888ad14e24ae48338a1190da37b24c4c1590cfa02e445387251cb22c4c5858ae70d221a4c34b86d115ea3fdc2fe85a705f628448ca8b1923ca177c3ad85a3095e12ec5348d4519120eec6a78df51bc22a0c1b989889bc30df485f84630d76074c02792130a11353e2d385fd145627ac4d190ad07b614f4541837310963cd45accf0116b200ba6a2c4251be9322623086bb03a6013c0468508942339640ac8693114e1a5c7fb82fb15ce1a4457a85a701722c2c58986d10c6e22b450e92810fe6417c80c8ab114221d84425830d05ea42fc5e34a1185f64064453875b1b9a29a43108a4d24460dec2128461077642fc4c442818f5614ac881415982b218dc05c82810c8218fc1fb82bb1a3a28446448089110e0f845a883f51f2e16842fb8bd494230fdc15d8641028a2144392875b0b4614147e386c503a6072c3e08615110e470c1dd83e108ae115422591c110720d3c3e78d231096460c8c68d45136b169c54643f78f860fcc443428182b2214431b80b9115a2af455b8abf05020aec834886914221d844da8c89110e0fdc0bf800a991320ac94c8b54936b2adc368885114e21c945bc92891bc22d5484585a10c8218fc44389b502c20eb41d5852518d2254c5448b2703da0c2c7124a1194e225fc50389c70e4a1d6c2d18de714ae1b142fc86150c422ae451d80d3190a00ba15dca1d0f5601ec644888685032afc39280750f86221c1f486410c7e3e5c0af90690fb6084c55a80890bee33d455c42138b46141436281a50c4207520afc7c3110e0fa403a86411f2e0aac04e8a111c961e0c26d88250fe617dc36586c523f2072431141598c6e02e44538e5916262c2c57386d104264694558815f02b22c64140875b15ae353c15d8eb9228616845ea86cb11ce072c0288ee7071216843ad8ad706061c940578563107214947a4826503da2e7275cc48f145627ac4d1872500f642fc0e88a830d962f2c2c68eb9149a239c57a42bb8eb60c0c58c8ab115ce02e45858b13145627ac4d187252526293415d81d100f616845ea8f7315062f2e7808bca9ee70c0c1c4845d1c863b9e2aa92669c8716840578563107243ec292881685770c0c9498a4d156228ac4f589a308ca2f1c1ab83831506) (q (ReplayFast.packedGroup 6 0x227240ad0370be11d7e44d889f0ffa10ec7fb45cd8d4a06cc0d7864709fa4542256c1d10d9512a61c78462873f0f1c78f42c58a6212a2109c6a5113502e621686ab114102be085803c80171c9431280b900161d7c3ae824709c20e7c43a82c5145e269c4f78b15161a1b4424f84ad10a2293c1098a8506ea2bdc302884f15d2034c2e68ccb0052124424480af16363c0411d817902e63cac0968b5b21a1199e1dd83e106560c3455940af90ea1c9431280af0f1626b4377816b03fa08ea32dc79d11a200a41968e210dd6172228ec0cd12d10b1600580b9058a0eae4558b08858b0e7c05c800b0eba1d7c39288ab093e2c4425686630da2292c1d5865b0f16213c58b88690fa62c4436889e7144e1894572860b0cd632143b7876d22de327c24482c50a2615b428e926712762bcc8c3899d1191196e331885115020dd4443884f07760f845728c5f155d0eae4288a81015e213c3db87b907ce3f1c557869110da0c348c3884a815f198c05783ab2205084e3318615042518f6368863c87cf26b433789a907cd18f65cd89690dd9084e34882128b7b1a440af452194de0dd451c44d185b207a412244ad871e013433181d30c422fac2828ecb0d261a5c7ed913320690f9e0ad8d951e8d0eb655f836f14f90eae2ce8904873f002c8c042bb864a1bc2116c22d223108ee03389450cb5084e36284f90bdd057e30a85ee826f2b944548ae6811b2bcc4548af480170234427813702be1d6c56c800b162a4504574867d0d22337457b415f826e02e4005808d0ec21384535867d161a2c5439288510d221a4c34b85a3150a2bdc87b83730476084c5f88ac70f160bec427883921f62ba472f8f49073e057a11dc84f2281084e349869721ee2144542866317e20dac3c58ab30576221a0b2c0b701b1023609b81650eb62b64590800b0cfa02e45868b150d222bdc4e08ae904262ffc5598e590d261a5c87b875b15b22c543488af70972180433e8c770bca212407988571a0e2a148f083c7011a0cac52780c70c3a3ea2109c165026e002c349869721ee0be43ad8ad90d222bdc300867d01722c3458a86d10e4a396420f8ad9162a2bdc25c89a7145e3afc64c8eb10bca1f3c10c80f305ca003c1468a9d16361f745c04165826e2c8400580b90ec229ac0b28bff156639645868b150e4a1a4434986970b4643dc109823b17e2215c542423b95ee2c544f789a7145e189457491411cbe01be368884b1cc62394335831b0476122443f83cb00dd059672c813701721d84590800b0d261a5c2d190f705f6084c5358b0d162a05945f88a8484270bec3c58dbb0fe620e20b2c6930d2e43dc20f8b0d162a1b4439283db08f232241be84af1845057e5868a6b03f62c5436886f1091227bc4d38a2f153a308c1858bb11c49002e09b816500162144542884f15d202e45868b1513de269c51787250cc60a040af83e116a2470458d8ab30b421b2c0e98bcb149d05960b28137075a2acc5908bff001602e4586865f1ea22b6442b8a85011a18dc527408d861a0f1c32f8b150da227bc4d38a2f0e4a0dd4425808d1d56427479588b9173e0cac46881f5018e2d6c2eb85b10c1e2bda0b2c165026e2ba41d68ab316422ffc00580b9161a2c54392862504261d6c56c8607091e0eac1f388e719a22bda1f3cab3150a0c341e38ae91f62293a1d5c13701722c34312800b16420eb45ff8ab302ca084c58a86d115d22c343ad8ad9091e1c9462a91770f16287494690bf00f607445e3421395d22c3458a86d113de269c51787250ec229ac28285a303a61b141098a4f0c2a2bdc72f884b11ca398c18c823b24323eac24480d107ae234211dc6d110960c6418d88e50cae234449a83ab16b636cc2904165826e2ba41d68ab31642002c05c8b0d0c92059454283c7061a08ec535875b15b2181c2478d09149e0f9c181872522aa4a4c15582b9258245da1f3cae9197a2bda1ebce21191a2d6a0b2c13715d20eb400580b9161a1c943309155217e0c041eb875b25262b64028848f02ca45da1ebc00b22aa0c0433090bf0c9204dc57483ad15662c845ff80b9161a2c5436887250ec2168c1eb81d303961b04027808d0a1212bc611870906fa27b43e78af710723eac063908e87af1b3464a8615153a397c59c43ad826e2c8400580b9161a2c5439283ad16f20f9c8b58dbb16360f5c3208f510c7e1d8456c92b306062bdc25690ad0b42155441c87cf19e912b62898161162a1b443778775193207b41388219076207ac20f86f913210f5e09b8b210172002c1d683e71b762c3458a86d115d20f5c542863d0b790f5e09b8ae9164202e400583ad07ce36ec8b58b7907322c3439283db09a204dc574800b01722c3458a86d10e4a1d8453585050b4606ec0e981d10d8a084c52780ed0c2a0dec57b8e5f208a1bbc73181ed07ae0cdc2e1837d001a2a721d6c1371642002c05c8b0d0c9219848aa865f215a0c041d68ae91b7612b454285bd0eb64a4c56c8a4f1b26123c68445bd961a2c545f88a6a895b04dc59080b9001619848aa83ad1b7645ac32f8ae906020a5c856864907322c3439284ad09a31d6c56c848f22ed12b600580b9026e2c343b08a6b0b46084c1eb835706f6319c23243d78b4629ac18f8443162a1b444d38a2f0e4a023447286ef10fe0f5c0b881751f4e2bdc89c8615149e013c09685090496) (ReplayFast.packedGroup 6 0xe36815838c96c310e45b04ba58e8e2e9239cc5a90e71318640c8c6097f70d0408281032295196e3cf865a805f2fec01747e18fc237f24cac02713290e361c68d369db717ec76d4ce990a233a2486c0a31219140e26a850288f3107c23c4b6190163fea3bec77d16c1424e11190929fd71cd47f544fd89fa47ea892c72d24e944663379288a1f31b6489e492587022492860c73722691ce643290c08b1f1ce42c750ef85fa47aa630c70318c1078e36e81e2a1a31f0c78550bd861a48ba85cc60f248542be433918aa1471a8485c508f870644ca70ec6171c393a2e34d912498c70dcc745423f847e318a202c39908090d8e2218362a1171a5444d50878d3644ea7e9c53f1fa5369e44c90f8834b06946d34f5385723d4a7bcc38f1ef142163ef822717e541ee21d906a9c971ea47254ff59c3218f27f1cd1d10953d9692a8a949df732345424d7b9af62b6a648c5b319210d8e0be83631469260692989810f0d323e1898363191d25c63fe906a86e30dc44b8417d86b20d7451d40ed8022005481d8efb00ee154c7fa40c1818205f40764ef78e5a40526facab51476353e06986128ab315842ac883c9a8b03347b24c8d95d22bdc6658a4e98cf0b8c2204c618fa61f4458d4c5b8026471262cc48f15b12f2e29586610c7d173600885cc92b73bdc52e4945927a164a482c0190235239e91b8aa28a0b2b8c3ed8ae884272ac45348ac506c22a6a037c00b00de084c5be8505109a1d72109c00b00de084c6a7875fa3f613f463046f78bfa2b922eec3131bd113f6215842d199a0a060098011002a3f72109c06f16fa002a037c06f00163b2c005806f050213f2037c06f191a01bc0058df50ebe239c429876080df002c6fa875f11ce084c6e287250c4a24143aa8d1d00de2aac5708aef195a2a52037c9451162371468e806f155a2bc42ee8a9680df34740378aa514ba262c50989d315b62a3c5768313109633ec6d9901508da46345e581f111761f7489f406f9a3a01bc4bd8a0314aa2a8c8c186f7150e2a7c11185fd241a28e407f884b19f6333c2f18315227a0d140d08ec680df34742ee8dd9151a2a4c4bb89ff137e294c2d385fd00dd2416392800b1bea084c3af88e7120a25166e28944920b002c6fa875f11ce1d8410988b112b62afc64489050ff63ccc675495b9162002c6fa875f11ce1d84109872512b62bc454b8a651582088c48287cf225d256e0058df50ebe239c10986d912b62a9452a8aa11e9a2a1a4adc8b1001637d43af88e7042637143928c591572256c5444c59801637d43af88e70ec2084c6e28725120a1f3c42a8d23231a256c8de8a8c920b322405c890492b71b642eec3131956177452d475f8ebe22c462d48e791ce37d4005865f12b6254c44d87fd104a319a4adc65f1912226c41287fb18cd239e6fa87571a3a1d6c0058c5912b6239c5584c598eae34743ad82130e4a2b8c58c8af123722b4c58385a721dd256e6fa87571a3a002c1098dc512b61d7c64c495b9bea1d5c68e875b00161c944588c5b12b62c145708c5915a1316e5f68c69113e473421d8cc292b722c46fa87571a3a1d6c392895b157a2ad462c8ab692b737d43ab8d1d0eb6256c6ec8a8d15262eae62a8a8a92b7002c109875b0eae0c4c4ad8acb15b6316c576495b8016084c3ad8fe3060632243ab872510c62b7c7dc85b120f6256c3e78987114202e41ff8d450aca2eaa83dc36904c24a6c51f4fe38b4219845ea4f7397aa168485f4df59b8a002c8fd8f731bea2fb47fe8fe320372abc4578ab09ffb2c5c4578b189fc73ec436c8cd1115e32627e3cde101713ec658888af162537d66fa889a9ee73234429875c9ebf18fc84286468a3b035428e4f5782060d024eccb6f13b13d1e5889187162e46245404efb8b0614d2773caaf116a2a7a765c89b0cc618fc2c19013113d1bd637a8aae9d732b041b28a9697572b844e78a0f15b62eac54646b9812e1ae2452c439114914163318505113620144038c5f0c81390e3688abe9c8315249304e3b94f61b4453e411d870204726facdb92026359a6f0c097012a20426a7c8050a5e353c8aa863e9ba3073c3634db98b0e421a685c0c31a16191c2a986409b2b1b646dc4d4f8a5e27426a2d06b19d6005400990d900223a4443389b9128e0c4c2d38de8991b197c5ec91570a0a06946464d37a4d6043480d43f994320aac1fc4d099a463ee266ec389040a0cda668d18716722a625b7c52b16dd3336215842d1fed328617e845a99332ac45738af5195a2a6a646c65f17b2186c8c885d699131ff421588a098d310e444f4c678c821b2c62fc1a502f647e24a2cb1315622c645348af50db2177454d4905928a2f5431f85a10b3624124a2d1550cca19843df830117f225125e5cd3714ba0d9c5474bb190ce47725bec7ef11352d664388dec85031a54140866316a2226c44f85a1215d28b621591208bbb0d9c11183130bb9287657385fd15e9271650f92af141517360098015128d084e35282130b9926a63ca89c4903f1c3419d884a89fb198c40f4213842613f48e6889f0ffa483a4c8c5a71bd9256e5708adb23b62b224a9c09701321fec21e88a0928b47e400a8ca0903f473444d889f103e1ff444388511a6a18fc66389058df214d22e6c6a50426473444f87fd0b9a3f8a3afd1cd0ebd239e5548aad1542316c55148a98872)))) (q (q (ReplayFast.packedGroup 6 0x3b2c58e52f78ffa422a63ed2f50d2a31a47d692f30a5a20647658ffd1f62371463e52f58d2a10d444f52f39ace0b8c44d4d25838e12a2355c6ab1a494bc63fe88a89e8f3d1c89c52ef8f7e20da976c7490e314bae0d981af1a362efa943c011250d462e8c585c4a5b71f6496d41e983d20902974c22304a52fd658c8bf5163907967bc81e504894b9e547835f14ed4b9654c835f15013bb646a86df1dd94b8e36992dc8ae3235446888bf0ae2040c16452e196b622fc46888ef04ea0f0c0a783a4a5bf1b6490f52dd861632aa96dc2270155449e11b91269fc300e401a8fe113a515c646e8b5b020615c284dc31321354b6601c803522db3f944e94f47a1b2004400a801320d617344fe85a71ea2257a781cd0b22da2c22685c7451e051d0e3a18b090e7a2b523a1c7370e8531f636c8c9892ab25543f5433b8bc60cec386411d955e2c5c4388b110db2025404c852d19a23d1c45284391e9204746858354823b0d3408e835489b3136439142ed85da31f2969c9fd179a39f2958c30d213527862d3884b0dba3aa44f08cce9ecf29545e48f66a4ff117423190ad217e0ae40c283faa43f2a7c5ac8a70a3f31dc456891db8e7a2c1284dc6d319553d463698b589dbf3aa45764b4b8ea64b4a296c52d16961a547a84c818e5232041344d61846e426a68dcd610c8d317e1c3804d23f12f664fd8edf13ed2d2e2968d1b0cbe1a5430d8bd9109e2d2c31f852b23f61b248ed901f18bd476e21192aaa36301347a1516d8e7e299a74ccb0b18422c4a5c7caf5149a2a0c5c78a9a9c9349347248a349a3714b4427924723f6197c30d8bd90c6e18fc36285971a36175c42b8e98a2bf082c1334d618afe11ec81f4773871e3582354c6a90ee5435623d8dbe9acb2c643698b0a983f132423e4b43809e142a3afc42b100e2282296c6950a5a2df4427852d0cbe2d2c3af492995ae2bd460f8b0a8df31e2c3c2452d8a5a1a5437c865f25611be634a86f9125232247db8d6492531a5432f86f90c6e2fb45ec8145109e14b47db88571f623ff436c901b1a46457c4578af3144e267c56a8a4b15322a048b6873106d20f1c7dc8f2b215e16c4384870d081e24a237cc6950cbe18fc5ec884f23f62d0c2d0859b0a6a226c3fe86f9035e227a85cd0d5157d359644d87fb1e6603b25a1cbd90cbe49fc365861d23fd24a63ee8b4089d312bc27491da8ee31ca43988ace8d4b0bfc13782b7106d14b63b8852d0d4a1d8a3b8c52d0d4a487c5ec90b9018606b426b84d5125201047af91b11ac91aa641f87708a5b14b43ff86a911351d8e3ff889a8d5314b43ff86a90d562d0c3b1853109b23444609900c8ec74b1c16d900c8a5b14b434a865f0ec6227a3a1c743159d1d8e31f926b0ec54b1658e873716151d8e32081af251114b6429869517ae197c34a863f0c823eb44278763259a227c0d780110a593eb6405889a96871aa43558c9a93bb2d0c00a452d8df2144c29692c5046220247d6452d8a5a257c4ee87cf0b9a2e2c7fb4cd9838e336296bc73d0e7e296296ac235224d3d7e7af8535207e01dc7cb52d3846a1c72968c43923914b3e65783549d773aec3c45279a4f22aaa966c6a917094b2e4018ee4a593123c6a452c790061e22962c01b002613644058dcea58702548d24c4b9896004a960c2a705254afe562840b15354af62c285890e3146968d283b8a5730b5c169871aa5672ba458f8b1b161a31d456c52a395ee2a1454e8d15149d4a6e5848a4b14ce0dc456a5299850e1ebc3c152958e2e20da6cec0771b394a36297880117254a2e14183b6a51349d46098b890e35204e1718812807f00fc020871e9687134c5a15287802a4a060099212a4fb026404b86f90c7d469e53d830b152544365748ad9150a29ac527837116192d3688685d08cdf19b48558b4d0cde26b414391a6a4eb1c7c7a48718a4d7160c2bf8718a4c31c6c2c3871ea4bf15e43665255a15a117a91dc071247610fa925c6d90edd490e2cd869310760c0422891550d953d365768acf160a2a4c7a68a60a47b0adc10a523b85aa20ea91cc2f3203148de0e8818ea45f0a1c63f8786936b26d454752259ef2293a911c1fb1c4914162828ae091a7266c4f18a2311a548664c989db1436234a909c041007a17da1aec35d19c547e617c91ef846609b2395cb1316161b44395431d863a0eda8f5c83d10660b5c1824ec586163b128f2c79114fd477e08c90348e571cac5ce51dd85f209b26facdf5157916ee2dd832aa07f191c81f8640a3b7380c2fb4c6b87fe0d661ac8c6aa38b2a4c54b878d1531470e1058700842f0ad410b51bd85720ff25ddc1111775469e8d39214a36714bc3224b6f96de01ea8d3c63b0769345e62190351a2e3a428d2cf3f05251a2e25d868a83ef232c468802103ee09528ccc6ab231b10dc44f5029886a201c814518b8a3a0ca28bbc46505aa117a8b7d2391535278608289e0826f04dc574516b90ce21b4590515784de09ac1698244a2a329146628a92a29723a406b514385f61ea43f98834a2832b1c77c8a4ea27b2af477c8a44a2772ab4835901f8856407a89cc011002a44e24aec011002a004c4ae5139802626e289ac7a9234544ce5b5863ca25f268438285e29ff70bf41058f789bfb18840e486c8965718842d18b2a9853167c6144d378f3e07f45cd49958bfa265219ec7310679) (q (ReplayFast.packedGroup 6 0x463e56b848f1615455e2d091ea9aaf3e846ab512d958a193455b50efa57230ea845c69b0d8925261198948a04f3cfc81383b2a07721a44358afc9faf275465d928e81531e740544faf81a618242e44fad953a2c5411189a0978308dc5da44b7896612dc59f462b88d212fa2cfce0f06a20d3c34e8699182514de1858b968a533da436f87a48a1b49a4574421584da09ac17e8214892f30640538427171108b6264849b0a150816026838f22720c0c8178f791886071c10282b508c90816026808d06060e3c8178f79046208140e3807b1a4a11940d981890271081603b80790b3e085425187c7252a142a0f2c25f08c904de216845e811b1884046412f81562e6c3e78fd6820f0e3c02681e504d90236046804d17d50236428808d021e042c42b850d0eb61d64310838f009a04bc08387c5026e4604116869b235e17aa083c08d021e042c083850d0016188429b816702220e3c0268bc10c560bdc16f826521de081403d803d092e14a4650c4c708f918ae81a844109960f6c1db8287051e01ec01e84970c552f062159023206927d635685ee826f188429b808d0222215c083850d00161d64026801b098e04dc2848497217e01ec10490ef09ee091229bc38f01ca07346d24137a35e11f42a785770a6d04be046810f021618841c7804d026e08b426385090b3a18841c7812f1b4a07347e3412f871e03940978ca0845b00f4102822d206a132c284857b201104de0e98136871b43bc03d4137811a215c28687591862043c310838f009a36940728ca1092e02fc102822d206a1a644fa408d820e1434005875b0c420e3c7d7810d10ae2f0406380e5025e2144845903b08fe0e3409b808d0bfa3eb2845c5970b3a40d42128ca0a0770134310850d1f5e215c428875b01e61424257903b071b17ac214869f07192f06310838f17813ebe42b8621071e01347d781d31fb5002e05c800a9f5f1434310838f009a071c0da8da501ca3ebc27c85eaa07704dc7f2808c9f5f06cc6508faf017e125c2ce85089f5f06cc65081b50eb2006c4fa4fad8b923e862d485a715d527d62ce8509187a1b1a286c1070c4201342868097021e071c42a89f51f42006c7d74fa18c420e3c28681c71b4a041c086804d0366455c199845e8a1b18841c7850d1783074c6d2450d820e18841c7804d01d20374072812f178202fc81d850d098a131c81a812105ee47ba5e0c01b040a21545e080131f5a132c7d0503b817e125c85f807b05fa422a083c621071e01343a99139020e40d4266903b0a1e03742be8c19182a0482083c753071e01348968621020e06cc0e3808f1b4a1324072850f0a1a155c650d0bf194201ea89cc23505ee09b2895c2570e3d446626685950a15422e844826d08b60d2c12250898132025417b826d1826116a81dc38f009a3694287850d039a155c7e3d0bf225601ea046c08d15ed3eb601e8121040a08bc1354fa780320482765c42b08c528a61ba8311145137162be85890d9936e64288e5899a302d40ba8b5698fb16a45814c698be2043c9434c5b92d21722254c3ff03a612a262cc6d321c92f2e58f8b1715322c245728af3150221a49714b7d9f4e0caa4f2cab30d2b0c4c1df452d957217f455b43e795d2316458640b981721a548108695017214b41f38b7d0d2a1d7c7e2811c87cf02e434a83e716fa47ea431c7af13ca20d2296c69501720f9c40c84fd113d0f9e34a908b0cc62df4431889f07ce31a4008811d116a330c81d8bcb0ef2440a1f3c3e72112221a08ec01518b503b681a8c4325a502e634a8ecb017203b46dc889a81db3b2c34a80b9259a01bc076852d023a31f4663c8751ff914b6765869501724b34037811d0a5a31f63fd9243114114b634a811d17da3b2c05c92cd01da21d46e2852d115e3ec480d86d919a1047605c80ed239a420a05cc11d0d2a02e46b392eb250d02e6076811d0172257c7e286ab91622b0205cc11d198e1aac63e8fad21b22bbc5478ab90db23f1c05c87cf22323b4c52e5119a1b2072c216852d15b60c0c0928d2508c229dc52083bb126d3eb67658c7d023a331c35580ed0a5a3eb281fca39126e29ba7d6c8751b8a3eb481f8fc520d633ac8df8e90a07f2a7c55f91bf15111aae34a8bed0d56330a63ec695113e03b443a8c7d11353eb689c8fc5156d3d1e23f8dc89d9704746638ecb239a03b434a8fb721053b2e8cc86951f6e330a663c8b101d93266219889e92bf0054008801312bd2efe57185fd15e103b608e869501da359c44d92eb250e2e242c192111b722efc3238617086633c2076c0ed1632331c5898ecb1b8a3d1c8e686950db214b48fd8bed19313d1e0768ecb1b8a04742968cc716322c4c36c8ff70d563262765c0ed023a46647fb91cd0d2a3edc8fd4cc78d2a4b3444d889f18fb1fd427e40ed823a1a548458663113e31f45c480ed177e499c2c1903481db31f408e86950a5a03b47658c7d0d2a227c331908b198e204400a911916aa468481f40ed98fa422c34a92cd17ae004400a8013003a22d46618fb701d93b2e7658f7b109a21447a34cc78d2a198c8c74c7d8d2a227c634c663198d218e34a908b05c6227a08ec69518d23eb4979852d25ea31f443a88af11624bdc08e8c8915822a7c5448ab715720c4c431411d8d2a3eb463e88af25ea4bcc08e52f79622322485c4c7d8d2a3eb463e92f70d2a) (ReplayFast.packedGroup 6 0x3fdc457811d00e6330c35d885513f91aee0098015002226e405c8df317a22d74063864d10ca16a401d9035005631c47dc895912be074c3d487ef02761e0431086170a2614cc2a7855324de18b2039c0150026004403946038e9a1c7a076c0ed0d763fda076c015002600447ec860321ee02e46f9801f198600540098c43002216a4076864d134a22d43bd811d13fa00ac42689470dfe345c4938873133237a467546ff8c0643dc00a80130022007c05c8df301da19344d2877b13fa00ac661836f116a0474327864b0c9216a448c89170062310c37f88870776266467586d10e52212c195909d10de03347fa46ff803e180c87b8013002a004405c8df301da19344d2877b13fa330c45a811d0f56257c43781838da614da076c01f1986005400880130c061bfc4d7824701da40d46218bcd0b722f4401d88b5023a1c7484390d91962332c0638959070e3db40c146ff8c0643dc05c8df30b52007c6618bd100260054008891900620ce41b286ff124e10f418988b1134a359c86c885113fa0ef465880732316251a37fc01f0c0643dc00a801300221bfc01589fd0ef7330c00a80130022317237fc01f1986180c87b80b91be6004c00a80110dfe219443787d913491bfe00f8cc323da180c87b80b91be616a437f860321ee007c66180b91be6005400980110ef61f664af911301721eac3f7889d0f061e041d485330aa6221a3bdc5a9175d1c7630190f7002a004c008802b003e330c1b7803b188626bc68b892711360ef477c832912b207b41c3826b104e099237fcceb0fb2212a35dc01f19d9180e00f88ad1985056629587b70cda056467e401f802a004c008801f21b21bfc00a8603003e436400892808c07007c86c871d023a0c0c00a80130022180c2e6875718a226e43078bd28c07007c86c86911be6222438e811d0c0625741238bd1002a004c008877b0c2e183c35d89591372123c2d48ec313fa03b45e38cd502491dee00f90d9002a004c8eb471d803e436400a8013002222ac37fd0872425180e00980150022010401d90350c2a17d48438fd50503168c3ad850e803f2f4400a80130022246401d8917006240d462186ff21ee02e400f8df31d2216bc301801d050227f4015835f0ef6212c3ec8ceb0db61b7438e86fd03da257444a895901fe36bc51485e305921a0c76348958c422faa38ec6ff21ee1dec00a80130022180c14089fd005602e46f985af10961c7436889468fb3004c00a80110082310c688871f12be1d3436989468ef702e46f9801500260044439886510de249c4d2895f08460f8444e8fbf1afa1dec5ca88868e3b1bfc87b8603050227f481a8c43003e3a440098011002a007401580b91be616bc38e884b10ca3eea38ec35f17a216bc00a80130022246401d89170062310c36d86fd12ba1d64135838f12b203fc89746fd975a1cbc2d78c7709722cf434187d8850321441408ff68c071bfc87b80b91be616bc81a8c43003e3a4400a8013002200ec18186fd0eb61d444ae8ceb09721c744fe838904ca22543018958912b0e240e99293066604e238ec6fd0ea233ac00a801300221d5c4a386d10eb6257425c83030dfe43dc05c8df30b5e40d4621801f1d2200ac425887310ca180c49389a512b20f8494946fd86061bfc87b80b91be616bc81a8c43003e3a4400980150022010401d826d04d20e241c7895901fe1bf44ae8b3d19d61fd438e46fd8b46142c41e86fd24791bfe5e880150026004401d8c430dfe25749338ceb24d21cc425c8303248609b41c48383071e27f4748895901fe336c6aa88950bc9490e37f895d24ce33ac5e8800b2485499e009801500220104621871f0ea23f5237fc013002a0044020803b188649a418185a30eb609a4287850b107a186c37f9266a4d3005400980111fa9499e2af84aaa48736c46f94c51802a004c008803b188609b4134835707120e0c1c781ed13fa3a446288958a2f710a41a94bd18026004400a8bd1003a17e445789a517a643642fe8fd897a317e4009801500222f444dc85fd24d12f462fc8013002a0044020903517a217cc9214bd1a4ce17e400980150022010401d8bd1250e2f4c8bd52878b4614225e8c5f9002600540088bd112b21814934cbd321b12f465e88cea99db22c46614bd188fe0054009801110ae27f45e8917b0eaa1d6c4a38ced1cf92f460098015002201045e85267a4ce0054009801112ba45ec30389b9008218344ac8bd1a06a2f42933c5f90026005400880410076168c2875243802600540088041007645ec2d1874f0a1d423603a8287211947de2d48960a1d7176c44b4eb58b623ad2715c0f30be12e0630a84cf0be91f660818b810e1e1c343ec8e2a8aaf155c2ae86ca9a5734ac55883131535042e087810b189600f2840c5ed036a49d2829d0810e3d39a672d8e69021e43aa824c84906ea0caa1a4c34907fe31bc1de830d03da0e841958271018e07ac8fb403f814e135411b874d24c2449c829803f1a8641248ef5211953e22c44288ab0a4031b14366818703a903a606380e90b8e2ba28f7c5190fba1db28f5c73f2029473650b80b9145d46fe432914f953a02e45484fa184ee0e8272fc6d31581397672f80b91aaf355c7d08ada880b3974202914e9bb3376454d51af980a48041a24dbb9b762c828d0caf916021e4457e49f193e22baa8cccb5d0b92))) (q (q (ReplayFast.packedGroup 6 0x15542994d55836e00424b5c42f12d506be1db83b1035e10fa5bcc437086a0042357c6af00210ab61d982ad030201ea071c0e3011d0d76185835c813b02745bc808e9a8b0a3c1db4d1f8db6382a0acc42d0856056268bc44b21b533f62648cc38932141a64dc4d519d915ee2f990810bdd12ae525860b15c9046e6c991fd193617e42f985ef036a1a4434c869b0956004408d8cd51d361d3c401881324f60df424f44ab9b2633f43a9804f0bf2326c8fe85ef0be606d400c8cc3095615ec8c0849f07e2221c61e86b50a1133f62fc8c9b23fa33b62f785f3036a3352675cb950d9d330e3a78cd48af71d2c66a44aba3fa17e464d85f30bde06d46c98cc3009e33543a584ab0abe35ba255c019036a12ac42885090f8a15ec8768ed699ab4af493a4cc3802e214466188550f89330e8fe85f9193617cc2f781b521da1c8c11a8cb2993747f42678d929917442c26b801107b610840ae83b298bb06d47ed425f84be44aa621c42107612ff6400880300212e36210801096ff01ec17e92929363293c1b48a9c90372a641b48a4a8cb706dc68f40938b5e1a52048c7510606099a047c08f01260244008459182aa1912286c7ad0b4220ca12dc25b23021fb43a8871b04b6460472c87ed0ea23e445b387af060635ac41d859b046a004428687188b1f42b421084608a1b14345c68d05215a10845bf450d9f9e416a12dc25b04c71fb43a887ab0f061e0441988630a9e2e5444390ab1a0a3c8212dcb1f093e2f44427884d17fa2a1454e91e104c6086411a823104b62684118823501e612c452780ff15ee32cc5c044b183a626c212dc21906162c345748a2f13de269c56c83e70b1e181c257865b067e0d0c52783ff01e60e3c0e98a1508c6143412d859084c7127c5e88a8517fa2a741858b1f109a2c3439b91e1109e2ba451789ef134e206c4008803002206440e58c43095e1c7c3a98ad907ce181c13180f3036606d44d090910cb6293c1c7861708be26e457b8e5d0a1a0eec29e84b101aa0ca40f081fd0ae1196e303830b01a624dc643861302f2196a131c263210e17da131cae915b2181c0e58af70a1a37247a280c70c92293c1c781390086098c27984630b1a31460db8bd498872ba42c78bb515ee39742fe85e301e603fc52789b18c421dca2c7cb0d0e6e2ba451789ef134e163a40dcb0d0e6e2ba451789ef134e1c8c38d84af0ea6163e56c83e70c0e163c275881b1c8e26c43768c8703fa05dc6a24bfd909e08dc1c191091a8e10942138f9f002243b43a991c70e46135c2bf85790f0222045ea4bd3846e1d447904bd190a246025d7c7f90fee00425a6c6cb0d92168c3114a15996617da4fece87142a2cea4dccb5108bd26be2668dc6934b117c2318d7924b1257e153830692bb006c03c855f20e5179e42285e692b32a941898a8e928f0e047024927a1162f8c34d8675023239ca490cde91579246e18586fe92331a6c45049179cbe2af2140c621009a0a02451c34301e62f8a44ac86d10e62b1c05c8aba912710e421d8d61002100fe893803f046e029c5c481b306a1209e01a8037134226fa3ecc38f17f91dee00885d18d3e40822e6c5a90d023a7a076cef9126e2a22020c43b002100ee35c8d9a803b026421f40138d364bca008c01d0b9a004c00a80111f7600ae00a8011002604747ee401d8026004400a811d1f3a03b473e8013002a0044020802b19d6310c01d90f71a22257c08e801d1dd621444fe411d807643dc0158ceb0fea326a01dc02b19d603b473e8013002a0044020803b111222ac453811d134a21444fe85d112be1dec4a3873f03f61b4c378847f114625745ce8fd88ba322ac08e802b19d6004c00a801100821fb42e8477b805633ac0098015002201045a6874923a11c76196832902ea0a8c49046bb808a0322015c159198600ac45690f682b300ac87b80ed1cfa1ccc00a801300221aec4d2885113fa0dcc38e883f108605647488ce111262dc20acc0110026005401590f70e3a21ac48d88270d7626943bd89270e060564956471d8026005400886bb134a1dec49380ed1cfa21444fe8373206a310c38e91590fb11c760768e7d0e66004400a80130d76269442889fd06e640d462183ff0e3a0c2c8b94827802a0044009877b124e03b473e8733005643dc81a8c4312be33e43ecc073135d1dee0768e7d0e66004400a80130d76269442889fd06e600ac87b886d061a1c76427884d1372251c36892228d7700ac8f84291908e0c3c18888bf1c1223843f3870a80e710741aa402ba06a00540098011017237cc01585af0b5243645f189b8806303b473e9035002a004c621801106ee1aec661402b802a004c0088073128e1b4405c8df30e3a3fdc432884b005627f40768e7d1cc61ccc5e88919122e00c442b89b90c9a2d7447285c509120a440f886eb19a221fa148c0b91be62f4400a8013002201cc4a388af023a03b473e87330da223945ae8e631232245c0188ef70dde257c3c587ef0f021e0c28985330e7201e40b6829111aa41f468b471d802a004c0088073128e1b4405c8df301da39f43998919122e00c44278851137227f41b9802b03f6389473f8b9d10e612244938c8b1a2d1bfe4378bae8583088c1b387330e16211c1a1833f033a1b6c3878ebd067a03fc0818ec716b63b3c160407390a601ca35dc35706ce45ec4d74073909a) (ReplayFast.packedGroup 6 0xcb2919c841108a212471250258ef640948104f67916a22ac54f8ab31a8e40947758aac8ba3174489d4d0b95622144537830b06e6091c4268d0b17922aa44278aa312f6280c4e192330e760cb41ae8175019a3d9c5a98e311c8e1b5c7b48f59053607da7b3cab110a229bc4278aa3048e21345e4837306160cb40668d0b246605d4554873b12f6280c4e1871d0f3e02a47b38f6904363d643785233909a21445e4897514dd240e22190668457240c11544879cce1bbc37681f5090d44fe0e586ca9f430c4c45f88bb11c244fc7d052138c2a33b28f8ca05022d383e30b8e0e90e321c4970512f804644ba6f0c5fd13c11bf630086fc99031b44640452981723782001c0030a51476642391d89cdb17647364cd1804633427abc30b1ead33e63998cf8a3df1b648f74def82ba4b0a69bc7271a6d058e39392da82af02e46f7408f82ae023a0a8c151011d05760ae808e822f045c04740db81b6023a06fc0df011d037606e808e81df058c0474019803203ba0b3c01902cd05a600c8168802f005c0b34121802e04828f6d12d1575475e26586190be9474e45a8abea3a31bfc58b517b95ca22d455b4ec38c163b0a8b9d14d230145ae7d48052a29b40946a34b31809a2cc2852c683020a333a0c2c18502f63512777c1d11ddd40e695f8b209ecb2aec7a5c5a9156d0b9614682e49cdb3d948e985e118ee03fc51e477ba04a10ec3bd4df388ca3d2c22f4c7fa5960a4a5ffd1551be51ed68b58bff15611ece3da915518fe1ecc3d4869122d219040bd9038983717c42fb861509b52d1e0f689748f6f372c7368b928f6302e48c0466f81721ec43d49180854f074c31086c6852700444008bdc834b06945a38a80834b0c341858aaf1532030e20e8fbd13920f8423c845d08be35e44af82a700f6306c50280c3011e0a4c0d287b70cde0b125a3c851230202e48a6917315320c4c185901b15022d1c1ed845f0762072c85281a4a2e746048a6834d113a0b846a35159869a0b4c6a3514d8852108c54c8313155d43362b0845f08ba061c159807aa1270cb42e48cb9079d3d2e16a90cc84bb0d9c16090931e960414422884723b2097416688e08b3f04442cf5077963a219483b80b915fd44c6350869f1e9144be317862d02da11ac5ab512b81e63fb2890c42308bd0db60db928882fb05f451b8a6d06da2a2238cc4d50e3143de5608869158d3ce66de90f7163137862198c99113a16246f08811212a0b7479c83b907d6030c0b3503ba0762c6c4378b02a2271a6c44d511183524242885c6ad170543de4378b009f3b2014403801086c72a047ce8a7a82fb0d8c0be8a70976b08c45da4faf9466123c7d750d98d823a7a868c67716a1385e10e8e16a1032be42d48adea0fb2bdc2d78b0291cf239c57450639a3a3f3c425505b88222dca81fc097012a205a7bdcf7b207e4bc4020505394aa0c3452840c5818a023a81fd1212043346c44f5011950e40fc5514ff5913a06dc44d4fdd885a11827ecc18107653f565558aa11a5e2a8a089cab3061a2a1201ec11300793f3e85d8aad10e62bf263ecc7d15d13efe3408cc49f770b8416988348af716242bd4f9d94e631d453a4e91913e2d26216801094c7158415b8b670f8e1f2a42ec95b14c621745a48a571bb6256c1ab84291eda299c4578a6907e23a4422e4f6da5e2351a42ec95b10ba295c4588f6c90bb256c42e8a6394d6229c7b6485d92b621741ab8a6314ce22bc7b6c85114d1298e0e98ecb1a36298c21680110b361fec3658f6d10723d4c2324f6d88923db2531c1d31d96346c5f08a5908c648cc45090e314ca1f3c4148a630db217ac5a7861714b93b2e17d8eca9edb074c22f8f0588563be62168f7b00213b5e532879114c10ab62b08f5305593a7e7828b9492b729441ba8a331bce074c6f283571d3e29ac45388ab14d2299c7678ed70022166c4ad841d14aa0c347828b951df21b2a782c3f31e093be64278a5b109a29842cd86930b12297c8688b951dee1eac5cc8a649def221c224896c92b70d5c6f28de714a20dd45198e9f14d622ac53381d31d9e229c5348ed70022166c22f89b907c219dc3e08f1714aa39f436586170c3a296433e85810b1229744ad878120da29948088a630e9229843698a109daf074c21389b90cee168483186ca9d9f0bec8984e9f83a63a762148e9108c5351e5f68fc51a8d3a462148bed1f8a227434f82d7002139f60e98e738c421b3a72fd0530e31382e0a383a29a8f1a7c0084d21a0464094690801081c3038404744f589ea453268dc69f1a3534c622f846505aa0c1a68dc6a100210d262c281b5002108563a88bd3046e351c1c38a4f042a0d54079871f0e3612bc5d78119035a06d457b86050bc616bc68d8b02842b08547058d4707062b1c5428bd3046e1d4438f871b24c24a246988ab323820d5c1a44d47846e1d447cf8d469c1708dc3a88e0a842b08dc3a882151c170dfc7cf90e0842b1d4411b871f09aa132438d8baf1b0a006c5e98b0d150a08547058ac699b30e1c8884215846e1d441818383042a109c048805121323362705cb1b0da6110c6eb8b211c162acc5ac884f1cb9382e6988355035a4692702c7f10fe600426f9cfcf1d39371e30d86151cb9069e0d481a706a9007604b801c890f22ec24388bc9b3739bc5744d6f8f06160c3c34d4b9002352a6b0c7830f12)) (q (ReplayFast.packedGroup 6 0x34c02349039562406c45888a7120625c22cfc6170b3d26163a6800a852726145378851156222bc55788a72422240c14949858b7a035418f89851552213455883d50dea2cbc5438d2323cd2cbe558901b114e3db45594985805e2a842de8607091e261406a835f061640742e549858b7a16e40178aa1091e03543038a870b92172c2d4918302f22a9c82492da9167185c59745bd9546213c55885bd1fa91f963f28bbc8b7b16f45558aa310a62aa442b884f15622ffc5439261155e22cc4c28a9f0f662f225ffc0b9154e2a8c4298aa90b7a2aac368802f15421cf442b8a6f109e2ffc185884b0b5e2a945f1860f0d3603cc2f78cdb095e0ffc7ff4c9d8fde227444d87810b0205622decaa3109e2ac42de8ab31f9e1bd22decaa3109e16f263ac3852521302e3f68f2110c6341248fc7511f21240e45888a7153e3f3c55942398c3a175a017c239005e2aaa11ccc0b109a2aa44288a6f10ea08e43a9874f14aa2abc7b38d0b150d00be2e88c0b10a2213411c87250e06002c5538c751566419c48188ab155e1d6c52a8bc9005e2a9430a885114de0dcc4278aa30b52213455486d10ba221d44bd89c3109627845f886f12486348c244859f117e28e448f80d318e20cc432782a307b100be605885114de08e42e88c75156622ac557875b14aa168c833884f15461c0c0058aa70b522134554897b1406270c2fe802e98eb213c55182390e06002c55385a9109a2aa4368885114de43949334c0b84722ac480d88b1114e1d3c4b8ca9f05272acc4b88aaa84730a4c5558c0b156608e4558901b11622a7c4b8cfc512e2227444d869f02b125c63fd8970847308e45528c0b156602e455385af05262aac428884d24ce29bc554830b0da2316e2e8884a981708e4552897b1406270c83388a711562ac45578851109a213c2d185d114de2aa455191830bfa302c52a802f805e39f43248b951e6a0a5c7ad4c0b8b4639dc00fc883003d1ece4a48d4684733e2455990671f122acc11c884d0b790a2e0e987d8847308e419c86150ba20a4c5558f8915521b443d98d2305162ac44278ed525862a8a3d9c7b3156508e630a8f89156608e41ab8c750a421ece42885bd914e2ac211cca870c2a17441498aab1406270c7c9859f147208e455486d10e520a2c5588851109e3b545378aa3154e034c30585a918e2212c324864f062218f462d878b1f6a0cc2145cf891fa908e630a8f930b3e28e41498aab10a621544268aa314de2ac430580d316ba2a9c2de8691181612bc26584c70232045c7af906b04720a2c3d9925d22861e0c0f68aaf0f9e338c3978c9c8b3f0e142cf4f93a5023e2630a8c158d36205640a85ee85271f0c149457b982a133c2bd8b448f87133c9094293954a0a4c19c8f8922d22acc2e888a711562ac45578851109a213c2d18d2315522a8c8c185fd0f86295401783bf1cfa2ab43f690708f871f0c44190c48dd31ba47c94f5b9f5617145b58f5aa2d33e247e7ce9522d13e2654f86f5156222d48338aaf15664b4c39346f591622a7a149ca8705262a8c4278fcf15610a4e5438aa50b7217f48e08ab110a22134554929519463e241498bc919922ab489d86f485272a942fe85b9150e3e2466483850526109493d5267950e409439351c19f9e2a1a89dc5a321de2ebc5ee4fcf914e3f3c5594f89954a2a8c8c18a87194629540178ab1115e2abc7c48fd5914e2aca017ca391406270c428884d14de1484554873f01a6171c7a28549005d328e11b896707063e7a63ac59f150d1c164238705068527860fa92331e691c9e3938aad109a2aa4369884f154621444f0833924d1278605c8aa70b5217446514727955a213455486d3109e214489d8aaf0f1a27846a38d1b22d2470444f8727113527865518a6f0ba20af474a801308562aac552889f0cfa27844a4928293c317f44bd8a03150e348c4f04b5f83a60e1423147279552159404b8a8701722ab45c4857d18ea2a945af85eb0e4e28e25afcaa9155a1e343938a390c4218747ea4727954e16bc5548aab0e4e2ab43e8897b1406418c18b8b5f0d163f443418b4098eb17bc30a860f154231d455151c1a2d22aac68d8159114244ec40851699a362e147e2906aa0f71d6c6934fcfa5a2346c5c2907b113d17465ff85d11dcf47047e74bff95621ed405c89e88ba32ffc55985d11dcd2ffe83385d1a4ce17445598de30cc645a44438b5107e614ac5ff925320d517463b285d0a4cf1d943d59267259a2acc2e8cfc50ba14b6e7b78a38a4cf2a7c3d592669dcf3b9c969cf7b0fde1eac91391a31fea10f26f5ce411bd52df642180d516f94b364558aae80db16a403652c3972e2a9a95fca211c1e08cc659501188520e0c22e47c3803e213c808401f8606168c3ad8c09107a1eac3dd87c316aa2d9425681d10b12115423082e3003d40461819293202221345545011954228e4551860b10ea2a1c4bd8a03091e1cf44288a6f2022034c1ae85c90b9607f442285a91c8205e411d52b98da62d4a89dc8511ef6348c05c8aa7109e21345518aa9227642ec956513b955a1fbc7c28ff522754ab62d483bea52b49a4940d06715650f363cf83cd03fa3cec5a95269953e4984933c8b5155d498654392f11a36227c44d843b0ff641aa92cc74d092e259a8e0c0b92381459e1b9873f1c621bc48b38e190546365a921c311019a) (ReplayFast.packedGroup 6 0x2146a042cb8e1a0b2c384413fa06e17ba06fc0df027d1abe35686ae8ff30c0c3894791a0fe3c9a389c5a30e251e3e785907e810b021468e878f10ea21dc4538dbb017246843c88f5f0ff20c0417d8d1b10523b5443e8947172e0c2c7c4487da0fe18da414c87d125221d44538dbb0f1e1fe417380851052427c0188ed70f223d7c0228dd504a607ec58282231f1121f643a88a71b761e3c3fc82fb1a360c043c88f5f0172468443c85a3241a3b5443e86c520fe3e8c4a3487d9b8e186c45147f990ea021441487911ebe229c6dd88790f1e1e2c5fc887d1a3600ac0e587f90d9a20f43b08dc717c2186c76a88a398e2251a3fcc8750f161e3c04288a71b7620a443e8bf9005610b462d87911ebe02e48d088771a3a11cc7ee830d0ff121f690387fd0b461d8441a482990ea229c6dd80b923421e3c3c588290856481c64485a30cfa1a6c35e89291792423c3ec86010b5e37646628ed490531e2c3c78875114e36ec1818bf90f223d7c05c91a110ee021468e802b039610b423183831bb20c2c3fcc84b0b5e359c5e4479190ea229c6dd878f0f161e4476b83030ff210ac2168bf900551fe618181252542072c2d09207237600aa3c8c875114e36ec3c78f8910ea0214123909f114e36ec43b8d1d0f1e1e2c3c887f906263f742118d67160a0ce41238f4d19c2168c3e7920718b51fe60428b05048e21d401880b9234234743fc8dfb17911fe6111884b0172228c840479190ea02141238031114e36ec05c91a110ee34743c88b0f04461fe442585a90b5e251c4518bc88ff302143c88b0f1446278c43a88a71b76230c1898fdd0846359c5e48d6d05811da669486319a36226a2f3c73d09e502160428d4088e7072c41485a10b1d021604288750f1e320c0eec6a11dc502163c5878f11ae02143c7887503ba229c6dd87f518b509262d4848f1fe502163c788751ece0ffc3c787511dae21d401881dd1f9e37647738fdd062609240428c05043e320c58387a307fe3f5443a80b9085a4684015856511a60f2c7054085960e1e8c4cd8fdd1dce0ffc43a8dd91faa064422080b923420524042831307460e9c602834110fa0f2c0ef8101033e18c431784731d01092643a8dd91fba0c4c77383ff1faa229c6dd80b9085a46840158565049205241a083a3074e067c43e87690c6109263c88a1b1326276c3cc83131c1a301410f821b049237dc1e583a283bb21d40ee842b1905077643a8c830f1e0bec3fc874f125221d43a880310e4a3f3c6ec878b0172438c59792071e72468433e89190d7a16845e484610c0216bc1dd90bf1ebe348c42585e71b2e3cec0ee8bcf06562f6475885df0bc22c1c55480b1096a04147d04fdd955a1e445544fcf90ea3f3c6414fd58f421e5c5834fcf9f9e10a46a04fcf97de1e3a7cfc34b0e4535064588d409f271dc48ed4817906a368c40b4f899eda3762717c30120fd235e5d788d71c5d3d9e5978c829dc710b48714e2f975e00ac66ac2fb10692e8618a8ba08b830e1c2e048378be617bc0878cd48217135426b810a8d1b2ebc41b45c18222430a124c7990f224862018ce2f04923b5c1b38dd90d1a0d5c6648e971dc610a40e98ecf0b8200c2771c2491907229c6dd4bff8c4237325e4caf10f222bb24a3cae30f222b7a494cad30f222b3a124ca6904920dcc541424994d209241b38dd884933a5c1ab8e2f0d1a09246c0810d1fee074c7674523884a109c0084353a1e6251a124c52304923a5c717868d1f061e2c49483531442475c10c8589179245fa1a9ce9717fe0d4a494c2490a4638bc3468f83022224a21a9caf51d2e16646dd919506ae2c643c58bc910662c4c8d5800b23421a0464b821919060d4a494caf51d2e16646dd919506ae1e2c5ff8bc9106624a48d5800b043246841a6868119052ffe2c4920c92533a5c58c878b179245f2291ce9706ae38bc346878b085233241a68523013217063fd8c5a8a473d247fb88a11d961af490342498d1a38bc1ab82491992148c59090c717fe0042291ce2f0d1a3a5c1ab805304923b6457a8cc9175e35943c5892924f62f941a6801101e608f408484d315ae180434683571d2e342c29185c11fda4682494cad715ea18046648baf1f062c2c879859b1072112442b8ae7240a463c5ce835703da3b8c19b424980a638bc3468ed91f0629a4124885715cd09265898ad712520924395468da4da3b5c346837715791a3676b87910d193d7e8f28a7a9c5f38bc76b837b1dab29243c88a449a1742fc22f845d03a232d6180807a98b7346c4504bff9d2e2ffc34f90e297ff3a5c5978ab116162c643fa80b923423ce42148ccd1bb20c4c1df85af15ea1ab444d4bc98e9e16644194b2f8fea108c44e41ad965e06b400b4b2fa4ca06b40b3497b8c1e25c626b85ee9207072c7ee477b8bd6481c68d45bd91a202a40fe86f285471dec44e42939f3e0d32017c97b1406270c0178aa10b7a181c149890310a221345378aa90e7a123c4b885c51d8617240668487054623447b486f1064a316a151c9c3140625ec0178aa10b7a181c149890310a229bc4268aa90e7a123c4b885c51d861724066848710ea07f47808cb50de62ab4368879f05462aac557916712ea1fb452a9005150d121e032854d0a8a121c718929692e3123c39e8607108a1bc462a81fb03fa07d471088cb11a215342a385cb09e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f661cc830d00760f1c433878b10fe226c0e2c64901721fbc3fa87fb0ffa208468d80110d9607143e39062807700ec3fd87fd00221fd43ec80b9061a22c477d8d41085a2afc6eb8fb917c6393277dc03b0ffa4082776c73119e939366d385af1571375e55f8f651f71369e4588aba80771f64433830d0732444c5e78ca10075365e450815917f2166c180845120fe1b2a650c89d113610ac68d403b817222c455d8ab90b5e3ee44258abf0da62fbc55e889b007606dc6098f548fb30f1c18687d90d561fbc433878304e20e841ff889c8fb302e43728867078e0c341cc8ca1185a021457e89e313362c1c3ec839f10fe2e7c53286510ca607f446a8c4120c61d440ee88d68fb31f641ba81d314911f6618f837306be0dd44ad8a97149210a43ec4ca18dc6206405c86e510ce0f1c4298c2d1eda3fdc57e899b152e2b8c43f835f0b5238fc49b8b9f14920a840e98dc104f215042e2862d237219f45f04c9d9cba212a47ec7571f211d9e706876711f931063138e1b03b242f247ecdf707491b9e15088fd0dcd252e95e836c8dcb016402a807f0102015c03e894b24321b945078867061a020403f807d00b2015402b88a7116222bc51791cd140e289c7e28c2d11a61b4c42585af1426004c885903517c530b67e28e05203e18c24d5c8af144d25964588a0692971b9442fc853141d1e961b9835f06ea27dc4ff89f3060610a45af46e590ce0f1c1868c2d10fe1e2c45388b1115e28bc8e68a07144e16a442586e51882286c2d4884b144e26ac040807f00fa01644b2805500ae1d543a48a0b1c2a181c68f86ff0dba2dac3d288bf12951b96372885f1b2d3106040807f00fa016402a80571f8a235c70a8c9d0dfe234a373c6e71dfd30b632688a7239926162368e4c84f3152c2a4887e83c709e40f147bf85f6074c94884631ea643ea17fc07900ea19ea074d07916422c5483f8c7d01d238e41ed8ab30626212c3688855161903a683f8c7d15d2192417f8af7042219240c580dd00f615742a980e919422b62074c60701d10bfe7d580c704230cdc42a821081e30e1c657406f8172198c8c09155130a02e40788663164201bc3df82ff1c72368c41e83830a461b0c23149858172198c33289850172197c574915501e2198c590806f185a2acc42a8a8502260f1c6d391810602368c2918c409b4f02e46eb4c419642375c8c0830116be482a616c0b922aa03c4331806f164243f46eb8301083a0f7478940f18172198c8ea800a80df02e4078800b00de198c590420b8c16293a037c06f0172464a037c0b900de2154542406f817203c403786490c4a473462091550cbe0c043df8ae91b4620f441a85a30d6a1afc3e78ad90c0e369c535820b0e0211fc6168cbd0bde2bda6d3cb15153a269c4f782c11f5a38ac57b4d83a0320042620c0b91c7103c605c80f10cc63962078c85501e126163e3918081e302e40788a9d109a460405c885315d22134542830b0c9241ac8aa8d8306021efc41e8a6b0e261afc10587011882326c77d40f181722a74542830b01e229ac426885315d226148358d8381722c840378649134e27bc31291cd22aa0a5c18087bf106a20f446b87ed08e6168c58d919515662b641e3860716d621fc5cf8e3f1dda1e5c7114985817213b6426918081e302e44268b2123261d341c780b904b60c0c8aa81d304161efc2318701239e3dba037c0b910aa47840378855130a062c1ab80b90cbe28046c180f11b4e496c7b0852280df26140c580b910aa0d5c32f8a0101e2496c29188550172197c92d8357130a062c50080f10d2601ba078c0f1003204241a7406f930a025c20e9191017221545429091224e062c1ab864700de154c29785770afe01ec17e820b22be0d2c2fb92ef06ea48942764f6f860645548af8f911b463d224c2d0c7017221545428375149e4784848898510a62ba48aa8f6f2385431e05c8855150a0dd4527925b212247844c28ca30cde455470e87bf1ff613b2848c37314d5420654e836714d53dbe23f864901723dbc6e48af6a0d71d240054eed8b8a212c2a58eeca0a31d4400550378dae3cda5a9c8ff040111ae46388d511e222fc235819a85db07ec3a2837305da2d4c14d8f6903ed0bb646c88d51246233c17683d88b2306340c485910a62031280ed27b24e60d3a7ffc17102ea04b215ac2b5031201ea7fbcafd0c9a2b8a7f9c59d094614427eec1cb0b1d35d61d88431085e004259fc30b1ae903f607e80f9167d3f5644990e09f9f03740624fa1913a3e26828889a9ecf32bc88341a381fa068a630cc6116293d7e5898b1d0fa22c627a6c52324f6004279ec7ed0f053c2e3718dd30e523b8e12d8b1496f72dec18e86410c8a16040084b7b82c22dea708c11110523844683869900213b5e214838503a62d7c22f82b1060e3ecc4544ed599ea2bca740c67f0d062382705c4b915692d4e3cf8b529bb3320c404880b1b8f346c8c6801097772eec95f4dbb8d3617bc92f90909adb025c8884d4185c6483a412c69b0ffa1fec41280110d9a330e0d48d669907227444d84351a352f3e7c28ff5115200425e4c1cb00212cde2478a5894472b3459b8a8a928f445c570492986262e62461c1cb08be118c1f683069147290c0698adc90ef088c696413f827e2f8a2f0c5af0d0603f42f044c7898e330a308c6990c2120a634e8f3c810b) (q (ReplayFast.packedGroup 6 0x1e5e31486e7914e28ba222c0a30142100422246e5823243b232cca2f0ca3229c51545738c5228ba276c8b5140e12fe1f884a8894b22ac51343a5874a1d24392885513f60dcc25244a9915e28aa252c0a3013e094c10c8d1109d90f1e39190ed06a10e963a58a0b0e4a12bc1cf88530c0e283a1cfc09f014a13c2197cb2123563a62163cebd043a30742b984be84fb072c36181d99c0a20e20e2c38b2521070655980031509052e14383b680df14c4162921522a900ee17e807a800700ec453814b14d642441cf8b0d000638fc373400383820f1c186803b114e052c535839f161a0cbc0f78e27074a2c7c4f780250dca219c001806f11aa386c42581c510fe193437341c5838a3702037c625063e09e4328887f0a82214c5748c7d241618b42e2867d0c0e483456c400383820f1c186803b114e052c535839f161a0c7c1d28b1f065e07b44338b0320d6000c037887f0caa1b9a037c53d00de1e2c3cb87011636450c7258853058a004457484a50d2e483490540038076229c0a58a6b073e2c341d283c7061a4244195832f1c4e27bc372886703b221fc373802511b2253446881ef1c4203344258003079d076619780250076229c0a58a6b1c4e1b9446388f111b2242c468839f161a0e9458f8b0320d607041e3830d21220cac0f789ef10ce196471080cd10960f3c75986db163609f458a866f029e064446b41c1807638e20a5c03b1c7200ec1d288a7163e0c0c254832f0dca219c186831f03820d5c1ba91e1149e2e7c29183ff1c3a2ec4857905103b20a64581814b116d070601d88a7078e0c3419581c1161a0b1c52780d30dcf214c57442c780760e944538b1f03822c343ab83c710ce0cbc0f6830d06562d5c56c80c7060612a412380250dca074c1c7828b1c3a099c1ff8c13176206cc0ec8299027a08042fc861d0c2e23fc5748e5d0ade23620e0c03b114e0f1c433832f03da0e9458f830d06560b1c059830309521b940fe81f5116e0704527838f0516387413383ff0a46086419f8a9c83830c3443386e500760cbc45383a5163e12a40fa83c706560b1c05981fd116e07b45ab8ad90606091c4f780250246034c0288ae904de09a41c18219153a268419f8b3f01f6103457b86e70c1e320443f81cb0d3a07025abc0c706061fe43ad8c090f163de443f8a4f0c92034c57488530c362c342eb8fc908fe2ebc3358b14858f0f1c186832b018e12a401d83a5114e2c7c19786e510ce0e8c85e83ff04e2076416382990516293c79580d315d22d5c0e588b71dc61fe460488530c361e2c5d78b0d10fe2c54324866b1dff11fc2eb4ee383960ffc1458303004a07b456c805104de09a41c18a9d081e2cfc57b860f1dc6320610c89ef0e7a26840798c81162a08c411a90df0be5320625b8c1c916f091c4f780250e4a41443ab875b0ea22c0c58688b715b12d5e195828b149e034c5748f2b018e0c0c12389ef004a118c2308383153a3bfc5818f1315b2320439287570ea22c3445bcb15116e347c7558b5699033c4c18181ed19022cfc57b4f138ff23d4c6eb4c818c1e32043fc8f531b993206181805104d23c4c3248f5310fe3e443e78c811dc7214c5864c818dc6320477180849e272b6430786c90bae214c843847f161a0b8439e8ebb1b693bfe18190510cbe375c59f8af70d22183c3644dd78c36373259fca4f01fe07b40288b3f04d112a601d83a5114e2c7c43383c7061a38e41818dd7065622e40b68a4f09520e8a6ebc03b074a229c58f8e3906060c7c1ab837523c2293c5cf83ff0a4642bc70e814720a22c0a373c7a10dcd26963ed876c8dcf009446388d50dce23c445f884b0b6a053a197c03b10ce0f1c1868d19065e031c6eb89a49d67008c32a8eb29c9b04e409e862100a538760e98cc72521375e71c8357063e0dcc1ba88a712b6478452783031c3a2e7c0e992910a46331c82887570ea241f45868de91629331e2cd8da3107636a47a9900698830c7c1b9895b06be2a24145924c973f0c0c5af49a58076464a1d2c03b10ea20648c0403b90ea00ec1d291fa8057407c015475f8d361d7c4d246298ffe32821d2c629074a00ae6508fc5100a00aa4d2d0230d533f1400843a580760e94663462980760e9443a901f1ff90e9601d8875063e0e6445783a506ae0dcc1af837514ce2a64525842903a62d7c4d2845f211e0bf485183fb1a3600ac62d8627831a15f436543a5817200ec1e388af15fe267c372886710ea0c345cf8dd710fe19443298c4111aa389c0fe829914ce2c241d083a507fe189c3148fb90d523ec43e792d518b5310601d80b915fe1934572899f13ce0c344338c4110961b4c4298b089baf00ec1e388af133e279c05c8aff061a1b944338797038a212c2d785a915e62b9434d860f0ecf31142f7436d9d96346a0e2c8670dc21e643b3413f8d36183c09f403b8172219c1e3803b0f1621fc32481c506da375c77d88b11c993bee889860f1042422a6ebcdd7145a346a6ebc3c710ce00ec3c5887f0c9232843eccc890fb10db60e283c710ce00ec3c5887f0c9202e444488751cba1a6c45891ed19120db43ecc7fb200e072c015436d911207148898e5c838b219c186803b109622c41cc83c70f1621fc0e2836d19421f6244dc6d115d91f6655f86d90da21aac3d48abc86db22c43ec869f1a362fbc6c2836d08561d2452b839f1579) (ReplayFast.packedGroup 6 0x15f44328a0306261aa46fd8a130c1e113a354c35b13ee1b444cc8a1e889f229c51788b1140e1a6c3b340a58b3636a4362400b8146282c02b805900fa01fc040805506b627dc35487572432096450780a51c2a1b440058a17014e27fc3d28a2b1162229c4328a07145e0c0c2be8a03062637ec509869b0ebe183c4128d9712323d3c77d882b14c6113c2f5911e8f4b028c505805700b201f403f808100aa0d6c4fb86a90eae1b9e90c84a98952096630382588d5302940518a27167e1d72052c35b13ee1d4451388ab145e02944048f848cb3166c00846518ce23c5a051c35b13ee028c50f8753098e28bc88d80a5144e168c3fa8d270c61029645a8a071d2a1aa2051c0a3010201fc03e805900aa029402b84c7145e184451388b5167e1cbc503921919421f3c32c901f0ca119665178ca10f9e3f14051808100fe01f402c8055014a015c00888050ca3234c3c6881c8c23131c51780a713fe12fc1ad89f70afa280c22285e78eb6168c6938d1b18121fe418187fb0022072c4818f530d9515f63b48d290ff6371a1cfc303073d131e1ad89f7115a229c4558a071456289c00fc01f0ff112963e08b50888b281c4a689fb077a111224bc3bf11a50e7e1c78f3084af193465e412f871e3c22078c34d01e20d52053c0a7140e22b445a8a2f1ef6289a053c4c704ae04bc4fd84bf013e028405389f3025a034c42f40a7898e1294509825706b627dc2be8a0b0bce287c053874d095e125c1cf8b9f1762289a2f3c73109720e7a2bec1d3070618843ac84b1009a36947fd810d1fe601ec0c4818b211200442cb8ddf054d131e2528a1304ae17f442f44a5894a28ac7ba86e6894b213412bc35b13ee0e0c12b84a5098e289c2be8a130c0a27cc0e989aa8afb0d6c4fb9097069e0d3450289f3023208cc659860b144a283a263c5f906b627dc1c18b9f13e6182c3068605141e282c509875b0b46131c8f8834e894b095c02b805900fa01fc0408055243204bc4fd841d0852148c5018a2f094a385436888ab144e166c0018a11145615f434c8693142616bc50b457d8bf217ac3628b7713e512962148a2f06b627dc88284a484af015c02c807d00fe020402a921904ae28bc09789fb097e0d6c4fb809f0142179c20e85231406000c5158611143e4424079812b13e604440e98a131fda285c331869324fa1b2c084857d0af232a2308c12f13f61074501800314560d6c4fb83830e061ca44558a27060618443e08b5516a236b2308c5230b360d6c4fb8303084e1fe441c896d141627145c482590bde183c50745e78ca204bc4fd84bf094a0d6c4fb809f01422e7c4f9812d01a612a64278a0e84af0d6c3d989f6825f0d6c4fb837f09521844040807f00fa016402a805710ae283c12b8855243209645058615025e04643d284ed8d32402212cc09f014a123c2f3425784ae215450d4257977627cc30884bf013e0284701812f93e618441ad89f706fe12fc04f808100fe01f402c80a100aa015c86b8e150e521b4409680c709da0cdc42881ed179a28ac860821904ae096451385a3025d13b62768a270cb225925ddc9f30c2212fc1ad89f7013e02845dd8e0321ad2eee5058611010201fc03e805900aa015c70a873113891e961ad8bbb13ed18461ad89f70bf21e944f9860b0c1a18145078a0b142620a43088bbb802240ac21c8523145e22b450347a58f4a284c2fe8857141d1e961ad89f706fe2eea25fc35706b627dc25f89ff06be0da41b289fb13e6281c0e987a506060a2c0e290bf07e228ac373890b8b423b2c2168d1b00221b2c2b091ba8f4b289c457890a897f0d5c3d289f306ea0de44fd8a070cb2289c1ad89f7094a28bc21484bf22b2404232ccf6d10a219625ecc757184d2ec61ad89f70e6e1cbc50d9259143d1e961ab84a913f60dbc50381d306b627dc4d58a2706060a2c94887a50a4628bc2cd88a714562d443e08e9f1dee1b2a254c94d140e074c2548a27135722ac74e8a2e89532534503835b13ee2f1c7b683f10cb10e9633e920c86b70e941b989fb06b6214432843a586b619444d588b686b72ec44fd8a2f0952289c03e807f00ae020402a8059074a3854399835b1ef627fa5d8c9650952289c517807d00fe015c040805500b20e9470a87330146027c7b689ff06ce4ba2254c4a910a201f403f80570102015402c83a51c2a1ccc12389fb06e62cfc5ec460981a6182461a435b80fa01fc02b808100aa01641d28e150146027c1ad92e88bf7284c2fd92ae96ef182c3398a0e96af289c59fc8af0f2f213451543a580ae020402c807f00aa01f41d288d30f2e27ec1b98b3f145622bc51391b714361d245ab88af144e028c04f825304323d543fa86e696af1d1c50585a3114e22c45178a070fea07748778bdc967f1e5c4fd83731357015c040805900fe015403e884d243207ec39f8e5492cb281c4a6c8b112151e5e3cb890b90a228aa3cbc8a7115e22c45178a27140e1fd465043a5874a28ac3cb89648ae71ea479e43a5874a289c2b988b5140d15ce1d28a27115615ca45bc85113f50e961d2824710cf1fb43d587830f0220d4419886305a215dc2a7830500222d4403d888703022ddc60543a58e4a0e9443388512441219e51588670e9e26aa433c86713f6215c507805700b201f403f808100aa0e9490c87251e36282a433c3a50e4a4872279c48f09e5))) (q (ReplayFast.packedGroup 6 0x16bc12c4059915a27bc05389df00661a6c5f1897b20aa04644528010807f00cc4ed873f04a200de42b89ba8067029c4ef89cf00b208c44db840b136600cc4e3837925b20d1c4dd8037137e08dc42a837f21ae43844ed8119041a272c2678ec121960f1c34c8baf102500de02c89ef0066271c01b8035089d00ce019803f13b500ce4e7840b1366182c11889b700b227bc05389df006e00cc01a92d9041a272c2678bc1137e0da48328827068a04a409589c313760ffc06381bb07b60e2419b825f08b500fe11889b7139e029c4ef83f125b20e0c01f440b846226dc02c89ef139e029c4ef8037006a4b6420585c1138e113c4df440b939e029c4ef8231136e4b641e089cb041a276c1c7803f07e108363038033007208321f8c9bf0d5221541f84253899e18542874231881626cc4e782310e7e276c1298855068e26ea205c2310e8e272c3a289e7014e277c4e78035007239a48b6435b99920d4e5d790ce84a70dcc32c4231939e4b6405389df04620d9c1bd837306ee26fc4d989bb138e04441a98a210132135c11e8a14846301644f789cf04a626fc11889bb04a20d1c4d986111ee2270c001884d13d50d1e01980350c163bf2129c037006a26844dd823180b227bc42884be80b3094c4e980a713be016420589ca80b301644dd89cf068e02e44eb85a90461016602c89b704a6274c05389df06e6305c413405984a6274c4e780a713be00cc01c869b1d82272c30380590e4a1d3473589da80b3273c12989d306b626ec05389df0d363b044e5805913660dd42fd40598c2e01644058ee48bf7181c01980351df9125e1ba8efc86b7094c4e980a713be0d6c205c69b1d810f063a984cf0c3220da1adc9cf068e02e44eb85a9139608c630382310b890d1e05c89d70c9a21444f5425386b6273a118c48f092d083639e8e6a826f3db476b40a78462274c05389ef068e08344d983c104a6278c36c840b0bf61ab44db838f137e08c44e98037006a209c1a189bb062604dc4e146ad8e6648a22fdcbed25e21aba205c23113a6102c4db836706e626fc50689ba881708c44e9825313c61b6420589bf06be26ec04688550ee248a2205c11108162fb21e0c9c7041a26cc1a3823113a6029c4f78037006a3a2c2be89bf138610041e044a98d5a43a2129c7ef04a50d1e05389ef13ce1cbc11889d3006e00d401c8cf70e1a1c3c4f188470f9e348444e89bf07fe0d1a205cd070d5d094e8118159113904de1ed8fb708f21aba053c137095217ec4df8037006a029c12987330e5226dc4ed86e7068a0ffc205828b138d1b9e4df86a986be196642a89ba84a700dc01980390e22307438789e313b61f3c3d4883910660b9c3ab89b706ce094a053c58d0b46272c3988037006600e42788c1d0c0e029c4ed45fb8bf608c44e984a90d32383a2fdc23113a612a430b88290bf60042308c8ad138d17ee45588ad13ce271c29182fb16bd131e34e8dfc897f229c4f544a99366083601b8039041a26ec69984a913b6182c05344a986ea00dc0198035007234cc4ed812901a6029a24bc85513b5083601b803910aa083209bc13713cd113e20583c0888b0dbc41343f994320a3c1fc43f1904e26ea1adc5d90bfa3f8212cc6051da108c601a803904623f944e74231806e00e4429820d9a66276a09bc03700721cbc3ea40a790a6273a051c74f18760b545f740a1951a17f4547409f8ba227a44398b00810346a4565860715b501fe04a80971aea06ba03ec26d04de08c484c40598d5e44a202bc0ff06860d1442481a1198901563fa8fa08017015c02c807d00fe020402a820d2432002c39b8a270e7a1844505400b8016096451388ab116a28bc503809f0846227c898889c813f0fc42228a0b04b2289c45a8a07115e28ac4558a2f00160d6c4fb8a03014e027c4f9838f03a6028422f81370b2e304a04fc259144e22bc515809f116d028673e867916fd027e2278a0f097e027c05080a2814f096451388ab239a21cc05389ff06260fc42278a0f0b5222bc515805700b201f403f808100aa083490c80770cee221c4d6849687e3113c50784451416096451388b5140e22bc51580a713fe0eec5a883f10b3a19dc4fd8e7d126e27ca227c2590d51111612c8a27115e28ac02b805900fa01fc0408055041a1b9a12cc05700b201f403f808100aa083490c8259140e22c451586110889096612c8a2f0016113c16f8ef8889f0d6c4fb8259145e179c505805700b201f403f808100aa2fbc1458d671c2a48c4957425984b2280c0058219014e27fc25f8b2c84b3015c02c807d00fe020402a820d2432096451788a7098e28ac222c4a91415096600580a7165e108c268889f113a0ee42c481b11e9108365ab885f0ece0d6c4fb825906061d5c0058a2f041a287c11a87f503ba196441d420d86b627dc12c8a2f0bce282c303884d145647342d487570606309c053808100fe01f402c805500ae1cc45ae85fb018e1d7c106857d1a12234a12cca0711621e5a051c0d30c1604b2005c44f141e1e9451780a31416096450d8b3f144e002c05389ff097e15f4501844506b627dc181884d178a28ac4fd8e6f13e6074c1c7828b25263b2c6638b488f4b028c505844f141e096450d8767914e1e5a227c853089e1aa651388af109e28aa227c05700b201f403f808100aa486405389ff109e28ac4538a2f239a) (q (ReplayFast.packedGroup 6 0x455a506c78320c220e2505c1c9021a0502476c0110b361a648264363891e1d046a4414786c629fa06bc14701ae1ec4476492d8a3e066a24ac92d0929281e5b086ae940b29cc0698a3c829b02cc0b6814c94073ebc52c49098f2e24224ffc15d076527f6248864b197927ee297801085b3019c4a041e985b207a24fbc4af184106b60bf81ac8b2b033406a890c84571f5411544d1a10a2192266c42d1a49128668f88dc89332ad44568ad88927031c77f42af908e0c3c18886f10012124a0bdc13b02f60312122c24509a21fcc3c1426b8da24392117c4cd0b32143a06fc04d070e128403d8cef093209ac117810901bd09ae13582af04d9128625085950a2127ce55d88ad1ef62c0a4f7c74f0fea028c87349eb915e2c024f3cc8320f1278e41c859b0b423f74008420f939a083a2bbc7a90eae1e042bb883293bf1cd448082288677212419d49db8f82221a496c0671259275e0db904e91d723ac356404188720102493c60f124d274e10c8c24939f244c5d790570021272e3078af48adb15b46ca49c79eba0c722c8c161012a3cfc1d991a50b220ff24e2c0ef0c8922de4238367058222dc1668734903f207c2f149c38f2e1cd24dfcafb18ee2b32478c7b111e126ee6b48ae09137226c577490d8ece1962235c48f173a1bb4150890c80671c5c32c400b8066002c23542ed801600cc17649b78066002c74044878066002c24340fd8066002c07e45bd801616f24d9c00b00663d6a4d5c033001644ba4ccc0330016424a054c00b01512656019800b226525a6005803313f90f3e0058033079d12de019800b096d0b06019800b05811bf600580330df92596019800b19a10a4600580330521257e019800b1eb11c76005871c8d7700cc00586ba90e3002c0198870929b002c6f0490d801645922b8c033001615c2347c03300161a3a470c00b0066462a46ec00b17f523660198c9091ab00cc6f848d1801638620fbc00b03ed0f5e01983d68a3b002c019851c8477002c11d463d801600cc31e48c980662432064c00b00660322463c00b00664a72462c033001637da460c0331ed11f8e019800b0fc522fe0198e1a813700cc005809a917b00cc00589689177002c0198994916f00cc8ec48a58066002c764486580163b1a42fc0331cc920de0198e20904f002c73847e1801600cc3f048258066399a409c03300163a1a402c0330016388a3eac0331189002601980088f6300cc46047a5806622ea3cbc033117d1d9e0198b5a8e8b00cc0058b3a8e6b00cc00588e08e2f002c01988dc8e2300cc00588c8810f00cc00580868def002c46346e780162362033c00b00cd1ab600588d48d53002c45e465980162342260c033098118460058e088bf7002c5a044fd9c0a301a27bc735169d131e2c486b0889f4b5c7098a60888b40545858ae71aca463c378440b907243ec18243ed8c422d0a151c7ef0545097600580330c0212e412e436d8b5e3efa1a3c75b0a0d0bfe74a86ae81d31d4c63f40a7871603a401f88510f62029c074403f83a6186401f8dcc814f21440e9861910ae02341c580a705fe00fc8c08d311746167485f4333862616a44398de885a3071c087813c8463442c11840e990a203a2106c0b907160f6c5f38423041a35e422e81c70602059c00b80dd04210a56168895e81d303a405c836d10ae355c046838b03a618841a3820d013e406c189884b052a42fc1f6859d0bd639f434f8d1b1ea6154c27e84631f661e047fe86d91d2a3ec214ac0b91a6237cc12c845f05fe13dc68d86c8841b0f6c89041eb8dee2bca074c85123020e2c2228851098e1674227820d081639f42a985610c42074c89b86cd00f203a441985071b8a0d24358813d03d61fb46df825f803641ca0f5c333052a40fc264871703d60372074c44f0716111442884c70b3a39f433881d30c421b34324807906da097c046874f0bf6031c09e80f3036a04840748dff005d113e1c5840b10a2131c2ce81d30c421b3473e85610ce2192404683db08be1084008858910661d5422780c70bf717ec7d58ae7114e2ba22fdcaf7114e2bd2263c621217e215c22281d3011a0e2c8c085a31b9a083433d885501ca113a222c445241a2f4225fcaf51f562b9a227c337027a0aa48a283b6888b0e2c34986970022102c4289246881718840e985a30f7e37321f8c861237d0dfe4578a9a84bf097c1b3836d90a22a6c1c5836c868f074c1a3436d83a6229c4578a9d15320d1e1b6920c84bf023442e425988ca0acc698420d8c42074c6e685eb0f7e117c01f8d1b23ea06dc35840a783a60e2c36484c71cfa1a642ce8011217e45da02cc69b0d9100fe2d185eb0f7e00de34c869d002100d60e98bfe806701640198357006a00dc4e380a713be26ec1b9835f136e26fc3a98237220100ce0198853041a00fc4db420d841a27ac12c88af13cd096601a80330c3600dc4e380a713be0c0c128c5a318122ebc0e58f13007311543664035841a27ac45789e7139608344f580350072229c4f780b904a2275c4e985af0c02178a128c033006e271c05389df03ba1a6c4bd823199120042106c84f0065016642b8032806f00cc01b8445006601641b7803680b308344d9805913a622b44f780b913ae16bc05389df006600d401c85e30c02272c429803f136e08dc1c3875311260d32106c8ad13de02e44eb805913a6) (ReplayFast.packedGroup 6 0x112e22482e308a2180c5808b9f15f2049453c81cb08963814008888715fa1fec81d8b8c97b311443018b01173e2be4224812514f23dec291841d16061fc42c48de315fa2e34443844b11412e7e0928a7906be0dcc1ba8a9114be290c5cf81d3131a148c77b88a097a311240928a79175e2f441af837306ea2a4452f8a43084e2e7a5e8c4490fda2bf43fa903b08a2180c5808af9024a29e45c6888722060eec1f085a1154e43147198a5e971b1cf44c786490ce62e5456e82970c0e123c4f08c85118d22866cf91028c072be439e8c3508921fd43f78afb11422bf2228c449024a29e422887250e8e1cc452f8afb060621345d7883d160211cc5ee445188a2180a5c1c30317b12dfe6ff8f8d01ee17ea228c45115fa11244508b4f95f626e63fa8c34914311243e7812514f2000c5538cf515d620c64538b8288a3112442687ef08a11af62d18755106511262248b01114e2282224cb4f08922e3457f867713722dfc41886bd105e11825bfc9b9171a2bfc224812514f241c4443878b0f562d5457e81d10da611841818f8114bd26e65c68aff024a29e41dd83e116a22a9c2d087c110720c0c78f8a5e8cef26e45a886770b421f043658457107126e647c883116aa20bc6b848318b4241b4881883122e923e68388887095a2d5201dcb51137211740e8803a8893049453c844917a20d7c1b9837516022a4452f8a430852148c58188f90899263633c8b950cee0fcc5bf48f98606166c41c84a5894a285a228c451160511266508b0308a23284581844907fe23e45c68aff107220ec83887ab0f761f045aa8afd20762be45a884ad0cfa263452f8751207a2bea5c6cca116af22ac5814b49910e1b2c0e889ac91f3328458183ff11f2148c5488b4916a216842264b4991562bfc4278add024a29e418585a3159a2d2483688870c922e3457d8b7114be285c5ab4b8d8c0e1d243a88af914be07ec72949f1883e2e3247cc59b089911266508b0308920b540928a79089a166c418882f002241b42108bdd16011126224844d11433284581444d91562bfa224c44905aa049453c830314be113468d8b0311421074553898d15f223e483887bb110d26360928a7903f61cfc4538b0120e2221c3c587ab18a62bf2450c44d05aa346c01b8b030892049453c8a910616228457c88a7160241c442788871aae1eac57e903b077d2286581884d08a3229c580444d88a211340928a790d9a1b2c86c8b01186a108c5ee442d98fe2c0a092cc3b114e2c0c6408c9115fe30ec4538b031eda2a4421687cf0ffa1fbc3fd8afd02b2004436c81cb024a1d367698a5e885b324457f8c3b114e2c0c7b68a9117fe22846688c9115fe30ec4538b03114210b46628f6d1522088c52f8303194e20e43c58c9115fe30ec4538b031eda2a441118a5f10aa2be436885e7159a108c553831302b215941ff874d17fe263c1a080f3131a2bac5f18c5715b9263646e8601097216c440f48a199222bfc61d88a716063db45488bff1142316c48c867d15d633bc52189f1131a088c56685e714bd33be1c581d31d9527c65758a91148627c46c58dae99a30ffc2118c05154d33162cd85a1002242fc644842b05f6498a65bc30307121172659c7a10d51329e3928c9115fe20ec6b58d51217e2b340e2874700a20e3452f4c91915e30ea640cafb18ff3a547e28ca118fb20240084c3b90a22c0261ac8a71605305e2ce8e7c97ff2f441ab88af114e369c57f8b031eda2a441b483671486297c0e9828b06062f1c48590be97f719242b14bd197a229e2513c61f0eb6289a5fcc61d1c212f461b78abb06e6297c1af8a9106ea2f445214bdd80062a9a5e8c1d3114e423c6a38b02979b0c0c9484b8396c22c0a4f4c06b062a0cfa492c925014d279e8128c830a52227c4058d1a91f3000c58047b18f6223e24a5c89f170601023a6c9e713d113fe27f80b90c07213458044ff909a2c8227dcb1501722bea1c9caf901722c32184c1a1199d05f642a88530e96252c3a68cb703662e0421b842d03520b8c3fa83ff179a0e4c0be82190c060c2427f84fb0d9905f60be91af1a462a345368a371512454c5434bcd8e961d3465b81a90366252c05c804d10a61d2c6fe86211fe604ec0c5884d0cf51d363a58f88840f081c3a69058978b0a340084bc1860611745e38f9103522eba5ddd1c91a352ec63688dfa974722c454449df8da2307416589de9713120c376449389260cc25bbc0c70bad2d868858d2900221abc8c644958b521bfa002ca5f017229aa000c00500021252203c227080e0cfa4f3c87520f236f43f789e6881310243564b5b86ea034c6718a2906620c3c3b383d30cb10e362cd85a1254242fc5e381a903a2304c1c64b579486228c56e85a3159a16845a491030c922b3456e8613169f213457c4b498f161eac3dd8afd20ea2be25a0c6151681016630b81d300b12d0e1bd8e368703074c1c083db083a117a5a0c4cf0e9e329c64d81170be52cfe17d882318b52cee215842d002211247a991ba945f1fe414586229457168c30d92071a361e44366830103962fe40084a2781be317c008462d8a2a192c3164a21871e36aa50fc37d0b42166c2918d0a9437168c8388dcc943321148c285c50b8e261424585950dc21b745874a1786064a4a4fdc9fb0f09285653f80d31491284e3cb8938816302c41a04a0f80f2)))) (q (q (ReplayFast.packedGroup 6 0x210c2b0852b0a5e1dfc3bc83b9076e468c1ff89f11a82112c1dd8f5d002210c45938641031a0fcc3348635018a031c337886106562a0a337c0b924ad18d605c87b5214218d410c8b2710862c845628f95153518d6593884310c20fc454288df1a71158632380b90f6a15843db8583a2aa27122b0c287076e0ae43c343b5a51e1624143921505720ed47be82e3002913f605c87b502b618ec27e80ef0b96158460389d88ac302e43da84fd01de172c585863b02c238149628583002a200c9298b130f1615843e68603907e1bb423f8fd68b0702e43da84fd01de172c0b08e05258a2c2c31d815b107e161c2c144fd8c7602e43da816102b62c841478b930f0e38142b08f530cde2c7403d923516160adc850821918264a3469e8b12866b02e48c080b90f6a13f43018c2b16ce03bc19a8f990021180e3da818d03020c7419a801089fb02e43da85310c06056c0b084fd01721ed430185cb0a621924420883f258a455432f8ae70b8a11fc8c78fd7183e2c4a301cbdb01721ed4301928f22a9180e8aa8db700de0a1c15c82e30769172e0b0815b0a6219bc917925300f63a14008458393aa11fc2ae86ed00f61e2c90a456da36619144f8852b25550cd683c8b2122f2025c04c852f066a191a29fc86b0c6912a648c84a909ff1ff400844e38d360e0c181842918ca32242548bc8898f01343ad83870172168c3108d1b14161b343628511030e1574513867a889b1fd45e744498c1617142e380d112bd0bfe17f82d6886b103c2fd442d8172011a0f2c1e51be50ff65408b1715e62c242d78c5880e33e7403843f3831a0ff21b0c51b0a2a24320d7cd590f0e1e0c0d785831ae90c261b78f9a816302d405842ef86221e5a16fcd0d19b50b5e74a8b851d210aee11b8d4b0a46259a118c231145a1aba118cf33046101261be834c808f012455d88b5008d092e8468b94833b0674184404780922bfc02389f31521066615d85c8829f168c30a9200808f011c1258a78808f012455d836515fe0b5c023898f116222b45808b0317ae2bec2be8aa725a62bf477386d908020ef4185839112f234b419581e1074603340cc814f109623bc2d5879685af0124216884f15b9055e3068c32824b168c4f7404780922aec16b8049085a0b7c5758125159a18040ab80470cfa2fbc16a89be824b0494548804915760d940ab8d1b0b4641ec0518a5f15f6088c696857d154d092e024824a824b346c09288a882af01240ab8aba85bf012455d869b05ad06b66ba81ad0771011e0248abb008e055a16ac84f1aad011e17783ff07e610e421a8a91154e0c4c0238acd0b4641ec0518a5f197e2bea023c12505de0fcc34d8aeb05be2be421a8aa708722a44189804915760d9416a82bd07fe19f44c784e10e7a18046968c8f13f23ac40828103008e0d8452f875115f626fc82184b911ba089446c856b1d110d860248abb154e0dac53c824b90a210b2023ceb1106a20ec3c5858d13d21d9c3cb88cb0e6a12d42ef84f1108a011c12586ee85bf012455d8439152210d455382df05aa3d5457d836114be1d5c41a87bb085b369c58043f380920b5c55d42ef80922aec68d82d7915a2c0a092c049157604945818d1b0ffa055e45a8afe824b01244568aba80930fcc57f8b5702ae19f41f98aff08921f3c0928a791112226434d8d1b15d60af440582dd100e2bec57e872f0db20b5c52186051d7e12f402489eb109e0ec46ab8b59154d012622188af160213fc1f08af921763bac02442d78892055c68d880b15f6201c57e86d905ae22643e781d316be118c548838f0e99055e2268b0308923ccc7ce84c70892113458183f3085a2bfc4578b011e663e7457e884d15f2055c0928a7917da2a4457d87cf08861e343978163184233842b680498f1a1cbc69b8c6d1b2a3f4c29f893b126a241c49e82ef103a138c02444c79f6e3b9a216c42d089b0fcc2264447870a40721f9c44907e611442238b0088a3208441187c116aa2d4433c81d108c21b2c225c2e3036e1624008444788920fcc41188a716061ff43fd8d1b00221f647a9890287e7112c32483f31602111c56687f9024a29e42638451145630d2263c3f31602111c56685a30c421dec61a445195ba297c1b985a31486013c4518c710c16172c4248d5708fe338c30a851103f61d5457c444b88a22bec2258447159a168c73e83f316021fe452f8449024a29e40018aa70ce6180c5158dd71e4e072c26346039486049453c88a30c0519ce1f988311601180e56e860b024a29e41b984490f9e263c5758d570d163eac19386550cae03e41e78b5a88a30fcc58089b90891112e2238acd07e62c043fc8a5f08921ccc5a743f3824a29e42238acd0ff2297c2d183f3110e39f41dd83e11486213c5538f2315b90fce2238acd0ff2297c2d186490ce62e5456e83f3060220f439287550e9e2be457d86d1024a29e40fd837308921f3c9198c7119c2290c63a8a90888f049453c845115f21cf43018b0117a22bec368844714be07ec2258673173a2b72225c12514f2114457c844714be07ec3018b01173e221c1dd83e11a322a9a223c4510c062c045cf8af9024a29e44c6888707760f845538447061a0a2c195884f1145111e228860316022be44c6888707c2440c181844905c62f6422588a1088e242c0db8440931b049453c86490ce6263456e8d4f1485) (q (ReplayFast.packedGroup 6 0x10b44278e588e5b12bc45982811c162ae2390c0371c1d1ba644a8dec890f169c4cc43b9908a0ee202fc05f090d0b1e39682c6888b1d9422246b386fa4562334c7510cd10cee423833a8d63211c374462d9d16249a2bbc5a9233106f63f88576834706f40d145cb90de18b2219c4330b951abe34c897a8cf701d491746258c4a1ac2322c6250cf5005e312801682cf18940b341698c4a05a229cc6250a7114ce31285328a77189429d40478c8a011a320c641008d1a9e924804681df03bc023463b8c76011a0aac155008d056e0ad804682c3058402345278a4e011a336c66d008d1a8e35380468d2f1a5c02346938d26011a348c691008d199633280468cc7198c02346618cc2011a32fc65f008d14be29780468ce71a8c02345258a4a011a298c531008d14ae295804689ab006c26a8e5e8773211c1dc400b8046002a243c549090d13a6186887089cf139c27441f7976607da163c007058d111637184448cdf2384195466987122f0230fc0951185037e30f80de83471a0c0d1435b8e9e0d6a323c0771ddd0f361b783cc831b06347ec463f90da25a231ccdd3184518b62d4862c8c6b1d1c5a1415786f6055a2cac0230b29141e3a38f0c87db0dbc620407f988601fa07ec3ed0a0d016e02d80fc8c6306dc6b643cf804a0f3a102c7530409180e013895e8bbb009c46a44fb806e2892212c42520b905f627d817c888f148c22345cb8afa279a117c74f045d16463a98fd48b071d4c651456d86fa36022b0cf53219913f63fb89ae89f71d4c44944f58aa22572276c86f23dd131e1c48fc6845b1d2c116449b80f248e223ecb410e4111de30a84ec88971fd47aa443f89c23e4a21bd17323f510065aa8a6284b7083c12d43f988ee13d21d6c1a91a2d0b5624d8f28817304341d68a7106ea28ec59391fb093e409405c8e8b158214a416a92de87e703cc67f410d9bce2c9c08683f1093e2f3c9688c7c821b0d5c5938de714e20dd451d810d21850fc65d7900487cb18fc02343e38f161aca1dac647008d04763ad8c5f009a282c2d18b2b023a161c2c288331c0e1a9436287ab16c904467078037046604421c3c75b18be131a088c111070e0d42057c0af16c50de623f866a81c709a41c7805081c3038c0708858858b00545898a9b0bba2c2a151c48907922592107c20f0fde02e402382a3222630b41f18015058a15f45f790b9076a2a7c55e837915110ed63f7820f054630b41f182c50afa2fbc85c8c5b11622ac454d840106ca0ed443b85a320f629a21f1cc2d0afa4b4a162c57d058a1fbc61682a30d720cd485c43b98daa1b5c2b8433581721d8c0db8d1b18260b6c68892c708f63582162cc2d066a2de496982c50dea2ac2162c7ef185a0cd45bc92d3222642d410782a3185a0cd45bc92d30172011c2d78015058a0c4c1dc892087bb1d6c8d843b9862600544588de916150ed688980b9008e0b143b883b9154a2a7c2d783b487731dc485a85af07ba2af41dac36507720ed21eec5af062600546f443b9802a1c0c423889b0da2264c5678601076f2eb425043b5802a0ed41d48a2315410ed600a895910950ea630084b9103d0de655c831317610cd63f78f84858b2e8c54d420f8fde489c89a863083e71e5c48841ad9932346c04a8099086602e47f3909505ba06b204fc70110aa083a00ac0151e7202e48ca409da31a3e7200ac01520f2027404f8f9d086e227c00a9079013a1a847ce409d802a02740f9889d20f107ce00a809f20f2108c8fd409d802a027c3b4907880df1fac3888956802b02e43da81f302c20054077828f00de1e245b48a090efa14bc4f891ad087d01be05c87b503e605847029180802b02e43da81f302c2056c312883f0a62172c19a801516423c2c162863f06f21f3c702907700de1e6c04e86ed09f611fc40189dc86f34a3c5b742c58172005431287b503e6172c19a8f0b0a62056c31c82c51b6e0a349638789162a1f3c04ec78b0a6220fc301807b0e12157c75340158c4a02e43da81f30b960cd4298801b02c2056c41f886109fa0274162878b16ce41dc96286ed08fe11f46e184af002a26f414692c716250cd65858861072507ce05c87b503e60cd45ed853107690cd60f9853122aa19120f9c0b90f6a07cc1db828722aa2dea0f9c44b01721ed41d483e301721ed422581f310c20ea41dd8a85066a0fe42b0818d07e22d1c31a433581721ed422581f30752367419a809d23660de44b58011036e06d42c84379a366027405c8861150a2b1c1f8837900f6062406280f3036a00441468c6b07710de614382b90f050cd605c81f310c22a143da844b07520cd41dd884307e63d4c33782871e7e031c3c283ff018a14bc0799147002225ac66d83f0866b02e40f988610f6a0cd492d83dd22aa15b219ac0b908961ed41ed83e283e7112c05c87b50cd22b140f9837906de0d945268a831536158419a8fce83e702e4334844b0f6a07cc1f1c3e31eba0f9429583f90b0519a622580b90f6a0ea61ee90ad0a562e4c2c141f3889602e43da81f312d6158419a80c50312409c8de83a9086227ea19ac0b90f6a112c2b0896b021200f408b8a4d00222bd48d98605066915865c98dcb0a5e46b20f9cac515060eec22580b920722a6c2b081f307f206344c4863581721ed46e591b5180219020f9c1f30189158654183bb1086356a225c0b90f6a) (ReplayFast.packedGroup 6 0x1914350859d0bd5016631081d31b4a01640c5826089df0a1c6b789f084c31864026903304c113361bf90d11cfa16745a844a3850e48544f8863b1fbd10ae47183ed0db61e5a1f6c8e30e161c2411384b6873f185c16d41cf8a5e19ec0e742f7a01e28243c0852f0a6214ac4f88011215a27fa0a1c8010285081617b8780817f074c31080be8077081404b803a86ff4a4c44382fd17290d7e3c0929905ef14ac03d42db806e31a215bc663110d006600c835f05e9039e7a981d30c3a194443e86cf00f61f2c85681b71042039c61684410bae0b6c75d408b809a1d6c04582b704dd0b5e34c8970840f074c30b81e50f72081a16ac1d3135a01a45108881188e0bdc01b828083cb074c0f287c4854f284c7e941e583ca1f242ad8cea840f2e5467586470ab601ea05fc04d1b4a1dcc10380bf09920b52130c6190ee5079617e82b9252500665938de506ae392400c81e515320c0c3ab8261153a133415387bb0f7a49fc2158e1d00210a9e1818f911b4613fa130c39f111237940f28a99164e0c0c5368e4906ae0fb40e981dd2521079600c884d06fd073e40581078a5e1a4c1f24019820e4b941538b2703ca2a6c08392e50032486c7248de506ae074c63f929308be0bf42118b951a46073c54341e5820e4b9443a837e820f00647248de5164e0d5c5e6407d8a560f9200cca6d1c923794593807d00322a643a88a9507da074c08391e1073e07765a883f507c22d5486885a123ea43ec6aa88a0820f392459381d30946346c0ac859b16761b2a00cc07d003220643ae82b5164d01f690d807d020e4b941bf8b2707c2348c54390d1039f077454a86d103ca073c97341e59096176442789b483bb21cc436914e839f39245938059054d041e7248b271bca041c3e085a116a1041e6f28b27060629b47248a9b07da074c66389f1020d01f67248b2703a63794593807d05ee073c04a8099251101f603e8043003213bc90d873d1c923794593835705ae15fc1818cc7002207740db91e103ca13e436586370b1a13cc13044f99d3e0e7e4538a9a85a3185c2f841e586ae17e43038b2903ca0b442ea8a8c85af2c9c97282b5915631fc54e407d9bca2c9c1ab913900fa0c0c59392e5056a0b5c15342b59a360a9e45591e08503050462e86c883cb17e459480370d91050e297878080330064724410780062a1a01dc75b060602642cc868d020d00666f2804d164e0d5c0e98621050207940a180190b3a00ec0e7845f05fa062485683fa83cb392414080191bca2c9c3108357054e07948f042a79c922c9c2518d1b0bd5079631081d308c60bf4675916e803318841ab8de5009a2c9c0e9814317d606cc7ed839f054e142400c8699006e304c17b913703c90a9e6f28b2706ae16742cb801105ee304c0f2c26d04ca0ad40f240198c420134153850f0a12062c2e98759003230f21cfcde5009a18841ab8b2703a62fac0d98fdb099617b40088c1305ee09b427c86cc850339246f28b270afe483414089d7073d1f061818e770f822d545a88a2086e70c7c1b9895a90ef2a6c0d68ab090e337ec57a486198c22c7a418c9f107651fee32785c48e27198c1f2434f8c9232943314305a4f6477c1a74075812e02642cd87fb0d9620e441981d50eae01d418243978db213da1a6c0ef0c810b86707882921b61b22158c5a3107220cc158875b060904ce2d190fb069a1c4c41c82e102650d362d190fb05f20b4c099c5a310a20d541a68397026639ca411c011175e3a6a40fc0990b361fdc41c883305621d44182481d9e6e0f5a03cc07900ea19123a0c741023d205e3a489ce90171984332807a900f072c5d746b5910e2e5435b86b520e20c042c4852308c11ffe2cd84ac8ffb0bec16e88388fdf19843328cb51b4620f44f891748fd7058434b86408eef166c34986ca8d471b7c35141df908a16b42d583e50a261ddc13d81df12111b0e1f08887172a0c04836883d1b4611cc36187d99f9a00420aec15d03711f362d18c728f6f1d5c18181cb184e163a3dac3ff05151e6e2fc902d1b251e2685f85a1209911ee23d8ea282ff1a441f2864102fe3e5c60785f708f6022426b85348d471b842ca44d589aa30fc35189ce81c70c0c07180908f0f1d5c40b883505c61e1616e83b082cf10741d890a908f211746bf92c081bb059c00b80dc8eff1a8c33980108efb22fc356477989763aa23b8c84b1e1e0c6446247698196180a3b1c0411012281c26b874d9f3e17da3a5c64f0c051cb65dd889e866b1ffc7c2833520191b1e36c87dd17791a9637086df196232f42e58f0f016617722bfce4905163792262c6171b75128e6f2842b05ee073a1c3c7cf19410c8608288b6839f0d5c7c38e48823b08f4149410d885a36e206fc615006e402400840b994e22c9c6f38375147602e40888ab881732c9c6f3810d157e29c41ba8a3b01721cb41ab85d906422ad43ad804d050218842d18f430b0e13146df811d0d4a0e1c56381cf0946037c83f8dd0894717642968ea9156d073e51d82810afe161c2d18621009a1d6c28885d90d021d342968ab7039e169c03d874b09461ca455e41cf839e1994363474d8c42037c32f8dd08e9728ec310872d193e178c56080f31662073c6034321964e02e47bd8a71021a2afc72c874b0e62213c55b8e59158e213455e86d120862e74445832110951d2e2d385af156e))) (q (q (ReplayFast.packedGroup 6 0xc2c57489a70f561d9440c8875200200dc20380f3213a0e441ac83ff1afa2e5487a888715b242ac62a853d11a1101e5748c0f0be20f9c30b8ec3149d101624f803303aa0c944358851109e22b455b8abd15122afc2038a7085f318543d5900108ee0b6a0eac49f002e21443d58033109e1fb446f8f8f0f0621340178c0b0e4a1d440f48723095e07545868a6b158e0dac54241d5805e00642e888ad156e2af45388ab514ae123c0fd92331e6a31e47f88e311c4e340c2a38594802f005c7738033093e213c17c81d515d22a7458d8ab30b521a544268b0c83ab213417c8ee7109e214469181d515262a349568a9683ab3b9c83488ad03aa2ada1e8cabd153e29c42d48f5085f3214433186910f7a1904155847b05f217ba155cd3513b5005e019849f109e21441558ae9153a2c6c542830b002e0c9424a8b14802f0aac58d884d161a1b4c4288a85153a213c5748033002e21bc29b42ab893e21444268033109e0aac68e832510d60bd44568ab70a6e2a22192c6630d221ef432090f50112203c17cc5f70c2e33c2155c851109a00cc427801710d641a417a88ad11b1075655e818314e103be23e8a8b15262a3454b8a6d091e1b4c39e85a90c0e17243788325172d005e24f86630d2222ec320850302b603bc00b85a10d8a1b2c30b81d48067213424f82f910a200643b28819109e21d401984051a460aac4d38ac715d22c3472e8af7153a2acc54283bd1e1617f47ab866f07220c241b58a6b04b62c54368863d1c822342155c2f910a200cc69184050032213c45690670ba225fc55b8abd157214b45448a710556390c1e842ab893e1eac3f6878304e20aac2d3884b13fa38fc1d090a507860ee2155c7ab0fda1e0c33181430502221c60582ab0e9e341426c4033893e0be44288019109e237c37b82f51206269c5638ae9161a397457b8a9d00662c52481c8ad10d62adc55e8a89157e101e2d4826a80673c2c36885fd214a0c2c20392dd1bd62ee45be909d00651bde3d586630dee4ada471ca8b151e173454648e186d629aa46fc7ed0f56403c94c8b95110e42ac2d0850d0ea228323c2cae915ee2a7458d8b150db21e1217cc84d05f11266325859485f3213c4708d1d05f23b9c1e88e5d153a2ce455943d1909e22b48338ab7157232b454442f991c23474427885105ea006417c89a7158e2ba45868e5d15ee2a7458d8b150bfa0f4217cc85105ea238424c884f115a41a455e8a89157e412c46f82f914ad238642788e11dce238c5868e5d153a279458d48e39dce213c456906920ce2adc55e8ab921362a22470c499093e1d3c2d1884f10a20bd427e90ef002222ec46f8b0d1cba2a743ae8b1a91bf22b4834886b11b32adc55e818315110f463948bb925ba0f4464290851e022df401947859dce32b455942f9893e1d6c2d18663117648ec46a869300220be4614883b21561e1246ac6c50d96480c32048bb8cc61faa24cc84f10ea214400c84991176269c5638ae9161a0f9c72e8af7153a2c6c542873d0da63724185884b1e0232141c888d4917722b48348ab721ee22ea46ac86f047522ee55e8ab915124b8c538480f8d2217ba372c80f11761b92461cb81114622ee40180369147133c39146e5901e1b945c0480f899e3a6c45147b98c2a1c942bd8b2485c7203c3dc82e285271d4c11b829281531d1438b86a90152124468948b78a96153465e48b38d260042454c4cf1696228e01b8ec091333b9c58b91871502258455748958daa1652449c23b1175222e33e8eae85c7198c3de880f0d22190427f853107d20a1c0b0801101de0ec4171923e90fb212c436d2a5173920062ca823b19611c4e331871310021a5c349908d040a00441f5815b0639203e5ca86910f7a1904295815b00f520064018801101e208634b80108e27198c407908d0e25203e40188010f9700440b086408ba321b42e847c98b5212447464205935a0812389c6630e2614ac29890ab00f60d340ad8d448f8b36543e0c5130f7b1a4438947bb95aa2c5c76a8b108a2f120428d8ea088574aec0608d98810f1cd4043895508550bbe18782ee88eb145c23a479d9dce212a2f5caaf15e62c4454c85eb10e60eda3b9c6d30dd11d764378c588eb31e74649443f887e2e2237bc52b008e0b4616881611c091a8611982688d1b16bc8c4464794e629dc53e863b8b5e429a30cca5d20a637ea1b7c36f01710a0e425801d90e6174200bc07b21560a0c00b83b10d22007429a83e48bdb0c2c6fd4093916a024a2aac7950aa90e7618d839d170e146c28c89c2896b12d433f8d8681273b9c5848aaf162e2a640498af28bd72b0c55745d595b21cf4586407f8e522c3200bc283251601fc00b418f90862124319416982d2063a2aac1f90ddd14e62aa853885cf074c30e865080e70b9c31a8219215201cc2298f668ba710740e98b5f0c3a3c543288301101e0eba2cec0351c5e2d7a2ccc6d316b22aca2cbcf7b163515fe5258c6d1491156e2d48ec28aa71bdc4a144ff8a5e0f92147c5530a7106162cd8c2b17260a3c0c283df0b023d0436544f9803630ac5c980770a6513ce330880b217e0c043d7827d08c9099e13282670eb60142168c15b050230ac07742818a621e02130c7a303fa1bba0eec75106060a2c7c88e1d175e350434e82d0831707741454059885a01340e986211b4a01641408fdb0316) (ReplayFast.packedGroup 6 0x212c7228bb723e5024e21685a905ea024c56087731579024e049842c86e3005c6ec88511a46222442783711cba44548bd4371909e005c19a8dd91dce0be219dc69f1a36010481543099c8a212a17ccae3077e2b7a0d5c6d903550b860688768850f2af445a8b08842f2f3c3968809008107565b585a90b8a122479a88f100f901be2ba806e80fb16a403e41bf8b5a16ac32c809b125e20dc5ce82c6835f12ec432879704ee1f7c49c8c0c8357212c19d8cfb174213420a6c6d30aa901f62e3814d1e1d009e64283e8804b19b403e4023804e008c0128fc312e504060808716822307f42ca40b98e4a3064781401b819a017a00bc017109e214442680b9161a2b1c5748a85003617f430581ab15ee293c559811111c1006e00d80b9093e21345868f0b10a22a1492d884f15d22b1c4d387ab0eca005c40c8875037e2acc08983bd1c7e0dac8a0830914d608540888b1515ee06bc45b88d0837f213c24f801b10a202e492d884d161a3c2c5428ae9158e269c3d58765103221d41cc88df0dee2c542d487c907a21b440d788d1052e0c2480181fd172a210c5ce86f1110e2b6423f84890b8642ac2d182ef0ac623bc289819a835f1b4437786ed0c7a265428e83110c923a9205cc49f0036213442887ab002e213c10b80b90bf2181c0df81ab115a2af455f8a9f14e214b436881af0b521ba20d7c6630d220b8444341ab893e006c3d581ab172a221414381ae83571eac80085f9109e06aa0dfc49f00362134428801711be2f4c433874f005e29cc5678ab506d6296205cc49f002e006c10b884d10a206fc0ea85d1115a25fc55e8abf153e29c405c87290da20c3471289e1142207f40fd8e3f0b52169c41b865914ae198c55c8e4102221a4487a8df485633cd43e4835883ab085c42688510f561d9440c88750dee400443585a9115a25fc55e8abf14e202e439486d11e6a212c3e483d106b20c44443863d077642ac468829d054216845ce86f106622ad424480d305621d9c51d81f70fe20be431083dd14ad06fe24f80170036085c42688510eca206443a88df17a6219c6f387250e9e00bc456897f157a29c452b8ab51c7e07ec71383711c8e394c921805f11a106ae44390ab07d616840d586cf0d8a072401b8e050562020200dc84d003506662d48045037e075428385c51fd615140cc41d5891612040ccc81d0cb104ce36386d90b5212e428b89c120de1a0c308401b80362c6c4278ae9158e005c24f8b0d0da606642fc85fd0c0e2bdc56c81331dce2acc428925b02262a141de85bb10950666427801b15d22c6c58681d5162a066477388510721102e4d48729190a16a4369840b0de217242e281770da6026c1b08642881712243018797118a193c4db8f0e87232acc39486d3134e496c0898a8510962784155cc851e0238fc41b86588333006c58681d5162a1ca458d86d3109e2ba4428925b150a321478082ab0b5221bc37f83d113c20c4430181988557127c4288a8524b62c344278ae9158e269c00b887505562b641f38b9d03ea231c11d839101aa30ba0eac01b161a2b1c00b849f042a29ac0ea8ab306d62144542416b8f162d54376816b0c05075624f80170036213c5748407042a29ac6e98b0d1636075442882031509101e2fe860715ee2d0456c420383f621bc2d486d3077e0c3c1888f010de20f44301401b909a006a078cdc90c923bcc443401b909e03c468e801b040622b455b8ac10b52214490f44058fb61a041cec86b109640dc44b8413082a0e72101c01b01e2347400b849f109e0e6442888ad12fe2adc5608abd157e29c405c820304f617e43038133156909ee3ed87290b5221ac42589e11e020f442028311192e0d8446d827b170d080e3948ab70b5225fc4358ab90a5a362425d884b1e0232141e882ef0d5904ce41485a308ee004421782030d9e04cc5aa88831ab9080e5ca8885040510161e887c907d33c0432c43d18b52193c7d243598c922e541a785c5052e12242ca42d98f162d5437786ed02d622f20bfc08115c22b6c6d88ac8803703c468e8017093e214433182d90d221ef432090f51c1e144c044805123fe17dc3bb86cb023200442d0853500360d64773817f110e1e2c91e882b105e1a8493c88ad134a2b021acc66300664ada16cc85101e2347442782d91dce22b455b8a71153e264455c42d9893e03c400b82ab115a2b0455e8abf15722ad43ed872919e90aae3318033110e42ac2d088bb11aa1a4c0998010834f034416c40f1893e005c0d380f1109e21444568ab707a22b020c7c51b031d069e07888510cc60aac0d386910f7a383c320847b23fe17dc3bb81191045069e07888511dce213c4568ab715822af45388a9f25622ae2078c85103aa21ac10b85a9115a2b0455e8a710da603c45a08ab5091e181c39e886d172d03c6369885114e225fc2d4884f157214b40788a570e7e07ec1df830f06223c04378874b136503c680280f108622eba078c751200a08dc6c28baf0e3e0d5466c80f1034e0d2479f8b951699085e42788ad156d0756428884f0cc622ec5d790050066221c1f490ab103e085c2d08a0f0b7e208c2058715186243742938562806722ec3318b551106056c18e88b30c81005e24f884f0066005c428801903aa0c944268405158e2ba454e8b15150a2c342d4830b0da20d6459a8ab286b32c343688851150a)) (q (ReplayFast.packedGroup 6 0x2a1457480b91c7e1f241588a6b03f6490c1434217802610746be8b95042d0a1e54289a71566044c00e8e27050e212a10bc0131392030c10b8385195d0ac65428b0d15d2269c1c1802d052644245598113003a0f9c07982b5109502e60098737150a269c43a86630e2600945598113017238fc00281fb0e76389c921823b0cb2372446083cd0ddd069658f8b0d150a004c58d86d316b23bac559802d14d5006e0108851109e004c00d82b1034a22ac1ab8ae515e62a043408373046e259c2138eaf078d0ac600d884f004221440d283ab11560ac215ac0bd118216f2158c86b07222b945798a810562267c00987c907a23fb4079910914ce07ec9218217155e284471382879182196210bc01322120f8420e8d7d110e48b418381d59ae226b20d2c3ab0036213c1c8802110a222ac06ac01315ca2a0458b80d50c92051c0d2838518e2292a00dc02110a2006c10b81d50755085e3318013004a02e41b982f483ab008400d8851109e22ac00983570186226200dc3ab0042214442788ab003502e61c182372212259c21283c70a460d2427f401b8cc6004c4cf8ae5230e2bcc54080d5162e1c4c0128aaf0ba22ff418680b913c2212c71f86d500362b542c18a6703f6389c19692431366180c2ca854d1c61006e3898aaf1c7e0c342478dc91e8a172400d821681ab004c3698147034a0c341c18aaf1e06299c1f081fb2482221a02fc74315aa123c43e402190a2213c009844310ea006401086490cc62e541c8829700be269c5748a9d15ee2c34542830b1f56372406a80cd0922180c33786e71e6a248c43983d880bf213c0108663172a19e400990d10c92214402f82b51531017e14b805f135a0eac00c88ab10d6004c5728af31502332c5b58a4b06fe3c0c7d58dc901aa2784301405f875622ac4358ae51502060c58b402190a20064427801300be00841438765076e269c5748a9d15ee39745868a851e160f740ea883f003a0f841b8888701d21e2c7bf8a6a83ab42941e887c90616212c4f086d5077207f43cf8329065a490c37983c30b861e5c0ea88ef127219fc49643dd9e16269c27088750e262acc71f802501d200140fd873b1c4e0d7411d86ad1366086c4678e60804b009400943cd8f161bac1decdf9110d0ede4558020872316a46d042878042214400c884f10ea22ac4d38ae916362a7457b8e5d161a2a14369878d0e6e0c2c425919f25723214780886f013b2df4449402180be214400c884f00262c7c5728b091532461c5798a810616051c58b828700423c0c0748371013a12c40da8dfc86e3004c1f08421110e0ecc0a989ac80431a0443580130616267c2708021005e212c1f083d10f921b548528341110e0ee4260878b03fa1ac4379428780262c243898aaf00423c0c07480258d2e0094320910302aa26b2010c99f09c2110c5088dff24e203cc0818a4b104a12c4466890f14ce00840fd8e271d99051e43483be80bf2144427801310ea1d0c0a389a715d22c7c54e8af71cba2c3454283e715b20c2c65e85c91e8a05dc066805f0b7a230442586ed0f161e7c443823b07c200720a3c14710a2213c45582868683040c7f642f9908e0c2c3768e2d14e90a1e00c8743133e2b945848a99230e2bcc5408ad50616123c7418cbd0b923d140bb80cd00be085c4358681214a14dc4128745082e0b3444b4217933e21d4389823b155e07f41e18328828f213c959884f10a2051c4558b1f16122c5c54c918710d2316207cc04502ae04a40e180f90f61027658f8a99155e2bcc82d8a4a81271544299407d8b52171c2e28b6b10de01f4242800a80fb21bc2d48b6b0b8e1e5c1b088ef033501c603e8b6b11e1005e8e88b108027213400b885105ea004c81284330e4e0c3410b8d1d1ef63b9c216884f109616a48bd4013802e214417a842d1112213c00980710bf2024c04e801d182a397414385fd154a226c6f64287937637b4551409380e217e400b8c15002601c4428801705ea10b4444884f1cba0284049830b0bfa2bc437f8aee80e3004c428801705ea0dbc2168889109e0be41078b25013a348c00e83711ace444c03887cf050e212c2d4865b15be27dc5704287850e1b441a08b1086e32c941268e5d0bd6212c44d834115262c142e783b686831b448e9430993762cd4551409da052320c68d809c85f3004c428801705ea10b44278d1d05f21a6c6b3911307fe1f3c1848d231dce2e5c56f8ae10e5227dc16f4309802e0be46b383ff22261a6c0098d1d10a20bd41b7842d109e2d845bc8b250aca161c12682df0b520f44076884b10de2b0458b8a97160e2c3c1e6834102c602a407980fb0bea185c52442df85be2a3217cc0131a3a214400b82f5085a22244278e5d05f215f4691879c85f3347404983d101da212c4378b17116a2b02076cb25234e0c2c18891c50c7a2a52049cae3151a246c5704013802e1cb46ec86b9012617e4076869b2226004c88a8d41087a2e0431840ed8126214400b8dd91a4603b42fe842d0b520cd4773830881db17e400b8c15109e005c19a8dd91dce222472e82f88127005c19a8dd91dce1c9c4288d230e5a1ae417a836f085a0dc42d480930d36444c00991151a8210f45c086310c2e212c48b83bd18de0cac076913d0a3a15fa049c017085a0dc42d483351bb23b9c39388511a461cb435c80930fea2f5c7fa867d1826) (ReplayFast.packedGroup 6 0x17c0028013109e03a42cf814683ab17e48fe8d931052037a0a3c8ab095502760098425006d01a673a895a80bf01a4002814700be027445581d483bf030c34c8dc504961b220eac84f15322c445338ae50c0e2b5423b80c31c0200ba04ec05f000a22ac04e41a5948e291451a826b146d0276009884f0bf22b942558607071e2b5402682d50999017e04e80691156017a04ec005109e22ac2fc801315ca12ac30381e5099a2b52034c005013a06940a388ab0bf2004c16b884f15ca12ac30381d305b62b5440184cf1146373c406911d05a61e0c034846081d303a400241a5800a051c427885111560692054c0a915bd06962fc8b0915322c5c5728a8110d21b4c303830b15aa133c5cb880e828f001442780e9915607aa061c01313e235f47de8b95076d02fe33187bd0d22203c362854f08f502e62fc8013010202e48fe409d800a22ac42781eb15ca12ac30383c115a900164268004811f1a047f68fe9112d017e54c8b17162233e453340278326209c7744021871e02fa00dc30d0d02284475a83d11c4e172c37088a50d52231428c876b10260e9a002c84f0026006c0108851013a017c5748b0d150a009c58a808f0b3e077c52780d3069e199c06188871566044c3c58e3f000a16b431e408f80be2c340138b150da2004c0108851150a2c7c4278ae9134e006c04e844310ea00641588a9d0b521f24185884b003a21cc69b83d107c21b9c491814707b218f476e866e804f213c02f80130042214400d80270b3e0aec372910c804f006c0108027002603a400e808f172a22042778d7c81d3213c02f8ae9003600840138851150a027400c83d1161a1f2454e830b0b522c7c4d38f3510960d6404780e907ce1ac43e1875316d60a1c53540e9834a1722047c84f00be2ba400d8021004e004c4288a85013a00641e88b0d0f922a741858b1f134e21d41cc83e106e2221c3c5808f14d607ec921835d0652391c176408f95d2009c2d4801310a22a14074820707ce43fa02fc3ab011e006c010884f060e0dfc455805e8187004c1f0841d01863ef44438383052a075202fc0130b3e02744288a811622292c15a86d101a60d3c02f85a92466009414981fb00221094533405f80262144540859f1496034c1a782171422017c5578477083a3ef41dbc37117890dfe4278d4c860f085c4288d4d056216a445582e395322a041358b108563004c33187bd0d220a4c320852b0a623bd46788c1a842f21ac17185d0811f0eac00d802100262144427808f0b3e0aec3728d4d11564a6c540408f813a22ac04741a58b7a0334460408f811e2b9204ec7b90e85023e01385a91532004c4288a81061621ac00c89e10f920d640478cdb067e03cc10c88c315aa123c2e480c701a6292c0e9861722d604ea047ca9900260ffc2088aaf07c20ec41b883b3110e35cc14689ad006e140c04740278026198c3de8691052614ac76085a516a22d22010c01b109e00840138ae9163e2c3458d86d3013a21844288a85034a21042d487c10bfd077e84883750562293a04ec09d004f0eac455802681ab285472b8ad2804f008400d884f0026267c5728b1710d2085c59287d310a22a0415a80d5109216a42d589e10cc61a446428f01106e45c42ca80271d1e077a15ac37506e6292c158c1d3211e1c8210bcb1715ca267c43a8851150203542d486911c1e3b04525874315aa034c6428f010c260a0c82440218036213c43a8021134e2ba458f8b0d16362a7439b878d042e2c544288019150a0c2c8cf8c8525723c0428e832b056221042d487c485631bfc2e3828382f208ea10bc021013b2c3458f8b1b109e006c4288a85233e3bac1f38a6b0c2a1d4c2bd4021915602743e98d1d164a006c427899f15ca2c2454c8b1710d2214400c8a81061638940108cfb13c207f42d485ab190a1d9c8b885950cb2198c34881df078a494204ec8ab0139051e009844310ea0334921832b053e0f62054cae314ea06548b1409d8036213c4cf8ae516122a6458b886910a20064540830b004216a42d586911d821d0c56a848f13c232147808837118e1654013817924a100860a38b088037213c009801b164a0084428809d15d22c7c57b8e5d161a2c5454286d10152085c089800521220dd42128a4f199200441418292800b1b44009884b003a198c01282930022109400281fb17e20f3437840a98da22a144d38a9d00320c2c4258d3716fa058c5dc80a9020a067466d409d8042006c42788ab013a085c4288b09230e2a0458886d114222aba149c663020d085e00983e1083a27240618fbd1ae60e141c1828d04864b3a04ec85111562c9400c824d002621d45728b091532461c5798a8116220c2c368884b213a21ac2e88b7d07c20adc3c586ed132a124411d402180362c9442788751a3a00845748af71cba2c3458a8b1b10a22a1404e81a5963e004c5ac8eeb156629ac1c180c2813b2a145868b1f16361e344d38a9d00320c2c37f884b233e321495c8d3701390086427802110a222ac584918701a902e60f284cc8043213c01088ab1795008600d884f00262c9412688ab0fa62b9454c918715e62c443dd8b17014e21a4525899d0355006e427801310a2008400d8b1f15ee397454281a5042e02e41ab909106ea08dc1498967149e109c29181d317fa0f1c2c285791de21b2c4e88b9481732acc0098b0d0e6e))))) (q (q (q (ReplayFast.packedGroup 6 0x5fc0768013003e0c0c04e88510cc6213c00c8d23005e188c10287511b0a029400881558d2e0552076c0ed002508164448d1d109626d42d38dff08221414875418b80260f8415a89f11aa60042077c17f1112004c002809d109e21443d5826303162b845778a9514fa17f4012886b0a6e03b4077418b82fe004c0028851109e098c3d5809d003e47e4126802511c6062c061c0c32412166c3f8907083170e4443580191a4600bc184884b165a226c11386811299009600987ab0cc60adc1fb802507ea3814102417f8026001404e884f034a062c0f2801f04ca05fc555885105a905fe427818b000a079404e801304ca0e4468e81a5070605fc5788aa516b233a20bfc84f031600140f2809d0026007c132817f072234740d285cd15a62a84567898308090b560bf8647061a0b5a132c01306060e0c0ee801f013a198c21280110b361a4c5ea41e5a20a004a0efcc0307690696009838307c210745e1418b85060012076c1d30316285a04ec851109a0014076884f013903b600981d3094a0e3c30b8e9f1e2e440a04ec0050026007c07680af034a027468e8a85161a2ba41f38a4f23f20aec761837501a6198c2d682d90cce221a057c231002502760d280050026007c0768303015e0e0c04e81dd03be198c3de8641011217dc21282df1f2e1ffc00841df815e0274009838301da001400f81a523f23474028830303ca29d40ca8adf15c62b840ef8aa3061a327c64b84af043217bc13290d903da1bc41e68b9a83cb004c181838303ba007c6c982d7084a079400886770b3641c447c83ad0d950796009838305be007c8fc845105aa0794290830d06360c6453d897314e629f469787930f2a16a464f84b30ece19643278cc085bf004c1f0816685ab16a40098383003e47e468e824d05aa2c145838a7b192e2d6410c90a915510b562d48013003e0c0c06a82d50f9216a4435801313c22d641ac827b24122aaa16bc5a910d63f8a16aca7314fa2e7464b82d383da086413341e583ca29fa057c0ed000a004c00f81a523f234746c9832510d6093416a85a905a6212c3c591a705f202ba16ac86b003222240ca8ae311ce2a345708a3f1546348c706833f18222dfa169c0130b52212c8d38d23241219241a785c5091e28120d2c0050026007c0768303185a0a0c19281a505772a1457483e70ab6293a141c0130f560c0c1c1842503ba381410bcbf7002107760e5842708c5069610b801323f21eac6c9824d01de069470288390f0216842cd85330112440c48286bf0be506960098019042e1eac04b81cb0d3a030c4508d23005e434442584610b5216d41ff8ac9151a2b8451f8c050fca2dfa077c019108a211c71d89bb034a034c195834f1f6903b6427800503ba004c1818751003e03b400c826305fe03bc574898714ea065456f8ae3147e239c5648a8d0616174455186d30e7a3c0445c8f8d1bfe2cb4079821901c607b437887e10dde225c3c583cd0cfa431435f85f081df004c17f828301de2c3205cc75101723012141c0050026007c0ee8d9306061d44076826305fe21d407789a7150a2b641f38b1b153a293c39e80d3190a3c042e48613126e16a414141dd802612941c781dc81df004c00283030ea2007c076801904c6091c6c28913006e00440e5879b073e05540778a93148a29ec06982b5005e10441a788a108a228c438d42b580260f84158c9f108c102e61ae821901710a4e2d48c710c9e192c1ae8937053e10220aac0130396198c32088a102aa2d52077c86b0b520a4c15880ef14e6439454540ef8b521cf424780ef174232145d485c50a6e193c23542b1952e14dc53f42938da60352076c3830b82014462640b983da038a054c15b1fbd0016428884d000a004c17a888901520a4c05c8d1d0a523b9c7ba8727061a213c64e40b9802600148a680a9800a0bd405c8373002610b463f82b101522a645338b1716220c2c111886f07fa33cc6b340a98026001463f82b11a3a0bd4216888901da213c0548e5d01420c2c7c58bbe82c7186c28840ed800a0ac40098c7f1ace04fc34d91130152311480985f913e902e600980050f66001417a842d01722c2454c830b05262c4436880ed162e21bc4278b9715c903b61588004817300144278293056202a42fc8c15017102a600282b11a3a004c17a842d11120ad472e80a907a203b4425886f160e2a5c5788b0f0f922eb48528d3702c6234a054c0a91a460c2215ac2b100260bd42168d670d360ffc2118c4505be348c7738b968563004c6508fc51f390a4e0028c7f00250a1e8c48b1a84d7148c1824259894614bc33d424b8a464072103c013083a3ef20f2c3751491077e51f837514e904c63bf813082d33b1452441478a620ed2098c4ff0f9502be5468a9314da28dc54580d3190d017e04483e4809b20943764005909a017c0028013109e2ba430585fd149e2bdc2cf805f000a213c57485fd15ee004c3058a4f0c0e2b644928a8503a62c342fc8a9d009a051c23b82db015e43445ca888105e6468c23040af802611dc16d809503a6077c60b86c916a2440c34889ad04b200742d490e50da22c542678e5b17fa373c0988169015d051e02f80050bf2213c574860b149e181c56c804d14d617f457b8013124a2a145868b1f1dd62c6a026c013071e013426682d503c9017e426805e81d32b943038ad480bf) (q (ReplayFast.packedGroup 6 0x469c56f85a9013a2aa41f080f503a63f340778aed0bfa1a047f180bd089e2b3c5cb86df0dc20f442e590a506823a0c2b887a5079e1d14194821f049d03d600983e10672469c00f8395148a11e47f180a50b361fdc47c867d0d323d8c57640a593e200440e5845e813b264c67c8b05013a02f4567860710d62e5c37086df082202941e88e27091630445968dff0d5a196410f81010f2d02f631080bc813b264c009844300022912039c023067200644358013088621d439f809d0246074c039839907c23f3417a81fb061603bc1c88c59177e266c5718e250f920f44921832911821c7432c829b1c8e07da077c01303a6185c1cf80370b36371447c40738046027419c801910d6348c0398ae314fe2ab42d480a10bf246e405e8fe2814307ec2d4873f10d6278450887c91c4e225419640738672348c009809d03a60064435801f00e64ab45518cf901422b8206ac84b03f61b4c0a686f11a320cb424683c511d6059205ec01303a600d42d1874f14362e542288e78814307ec43583bf0722185c734832d1bfe014c09a409d8672006443588891032004c00f8395017a02841f08ce908f20c2c9568987147e02742d180d50bf247f423b8037002223e45a2903e81ab138400983e1077e044c1c8814508ee20c205ecae302d229fa050c3391a46007c027886b10321b4c9568a3f19f237ec04e8ae115b6168c3a7825280e729d44948a6e804721ac00f80130046074c0398a6114ca294c5288a5b0da60e1474f803500a6113c76c8b970c320c4416c920880e7004c01181d310d6007c039899314f62c1c5498adf070a16a474f803500a62b3c76c860715da006c16f8aa880e7004c01181d30e7e01cc1f08fcd017a035454680a104062a5a050ca8d0bf2181c05082db08ee2a2a06ac38502cd02f60098a6d070a33a2039c73f0026008c0e9886b003e01cc5718a7f152e2ab41b981fb070a0c3474f803500a62b4c76c848f172e3914078878b16d901ce39f80130046074c435801f00d20d5c00c83731d9e3a7c53a8a6f00e600d42d48a73091e1fec5cc848f002600d40e9831906363324008859b0d9616043698013029a3214378816b0136440c233903080d3004c0e980690bf201cc05e8a8d070a3b3c74f80350d9200dc04040bda55a181c2fe8d23061a2a8495a8385007d01ce00981d314da29d41c286071d3e00d453940698da61cfc00981d300d207ec10186f10dde2a345518385061a3a7c1e640698da61cfc00981d3003e29b453a8a6f070a16a46428e9f077e00d418d805314e63b642478e1f14ee171428b864f0135008e435801f0026008c5308a6514a6294452d86d30b52212c829841d1392007c519804f02a6280a011c01f00d201cc0118b0715c629fc5568a4903f60c34671402380e621ac0118a3f146a29148fb8a38804701cc00f80690026110c011899314f62b7c5548001861a034c30585a918e2193c3258e0d0b92389c1968827079e23d405e800101ea070c3044023803e01a402788190e7e027401185f923fa182c23e850115c21b4c378847f24ee4a1a011c4e10e7e008c06a82f481db1b4c34085e10fc60e7206ac73f029a1b4c0fd82030de21bbc5518793061a22e4706892b0d59027639f801f00d2364c0a68023013a29d453985a9190a123c0228cdf034e172204ec73f029a1b4c009844303f6080c07686f1159222e4246809c80e7007c027801300e62c1c5718a7f152e29242d4860b083a27240a980d480e7004c1f08073147e28d45228a370e7e081c101910f03aa168c0c5407380e629b45498a8d0e7e182c1014073803e013c009841d139203bc53d8adf0b5201cc0a9c5a30c16034c00983e118e21924904845116aa172433b81d102a611fc7e68461002220b42c2850a80e72b7c009841d07c22b3c6388649241211445aa867703a23f34230803700e503be103801307c2007c034881901de168c0bf81d503173f343fe81d116a905fe270873f002627240a2802305ea044e369873f00260f841cc844310ea080c0fd86ef0f161e4c443871d0c92063c15740ef8e7e004c1f08399003e01a46c9802301da29d453985a906c6123c76e85c481db1cfc0a686d30026110c43a820303f61bc456486ef174a37542468483057e0bc438e82ef122102962d48ba11c1a17242e28e27093102763738045122a3b3200fc84d000a027400980a50226214400f8af7151e29dc2be8c2d109e31fc1858ee71cba3f8a00fc113000a004c05280ef0b5e007c0bf857d18fe3b9c8b0401f8026007c4278c2d01da0aea077c005014a02742168393004a00cc542884f1cba03ba089c005014a3dec141818b10a2027457b85af000a079458a8b1b034a044c37f418b909e09920bfc5af161a2a7458d875d150903be2cc8b1a814b001404e8013111205fc077801f01da48c44288019040a0e6442781950c4600cc05283911a3a191c131898b15da2bc413d8aee814b004c18187511b0a1b0c0c588810149098e34092311cd900ce00983e100660ada102c17f000a004c00f888901da214400c809d01de3b9c691820513162bb45478af1154a391453b8acb14821cf442588b91bfe3e34131884f0721098e05d884f1af632144f085ab09d1081610286810b5e03bc77380050026007c04e888902fe03b49188d23109637743699150840b03bc77380051112) (ReplayFast.packedGroup 6 0xacc41d8baf039600e2067c00514d21e2c3c9879501aa2b5c0298043800a268c22188190b7205bc02182071536058c32f80cf03de1834526422b800a091c21687031aca2c643778f0103ea094c42485af0b6e16d445f8af50d5e2f8c13280f315ae1d64356827b156206b454d89a1059208aa13dc013000a1a6c21688c5078a22e41d18a4d07fe411c1cf4253802600141298b1884cb1a6c66b4263841e15f4556425390962d64127c30b10ed08de0028233827e2bd2117c6811fa1081630782048437001454d8b8f0f6a0cfa098c78b03060212054c18302621eb45b3841f051a02a210bc0051346110c18582ef153624447b88a4d008a375414e8ecc840f25d40ba8be8819f001432f81ef019e293466980451ffd08163a88c9b0fda38a49658c3921be00dc08a85f0833727fc00841798ea2186c2d18cfd176a0814454417183a63f341cf40b3a48a00da031c01300c6152c2a685410de23f0c42286d70daa066c31988ef01661e5a0b7c005134605e41034163802600140678331065a05bc0b888490c5e055c3408f06819f001406380cf149a187478a40d58e9e07942d18e7920fd010e0028013163a16e446886e70d5a1b4c48a86f11d9a11fc021816315ae3fc402282ef01aa1c720b1c74f0b46058a0bcc17702f20cc2103c5530cb908165d38115175d080e6eb8807181107de0e880ae83df0e140e9861d1d9e1ddc505801083cb1d3c30d80351f92013c5d7822f1aa2075617d8010834f1a9c0dc41a58b461d3c419418f915e2c22045c627102100ee2c1808b0075062e00f8051046e0fc42138cd883071fb417b417f83a63b3c390416b860630241c181dd04ce08cc7a48037201105a604587f882cf004c425408b86060e3c045416587aa38f2033c0670cb225043b38593090612cc275409d800a02720b0c2f5234e0c340d68aa882ab12a487d801082a7056c5b382d0828b229c58a41359b1e1ab2089c6150b4643d4367827f006d0446181838303ba099c7028233042d04060098caa81eb000c55440f18fea083c3a786210b46028c41d88331a360acc5b286c481df1a442f840c3914e007205fc64d1f4502f63488ec0815f0f7c15840a18fda1d3c2d18d510a1a218c17d807b101607442568777104102764538ae680e7195c3014069800a3962019c1610fd63cfc4054025800a2162011c8a71509007e1818751189d00760028b21161a29ac8db8b1a802b01745424013802a00164268851109e0014009801f004630b43d580250142027405e803314c229ac5288a5b20a616a400e864921a22e540348c71060228cc13e846123461104077845514ba483459b8dc8803b00942d48013014200bc00e87ab110e440c1dd853d13c2284468c832b0daa0442019c013004630b404e80a1005e00943d5807314f62b7c58685a9006619248688b9500d231c414b83011526291413e846123461104077845515da48346e48fab159e122c240859504362cb2019c013185a2c34050802f004a1eac443910300660eec29e80ae817b007c3928867213d02be2fc85a9061a264c50883d11a32389c1958ead0d5a07bc0668a450f2e185c2388d8915d9027600f8373013a2a12039c0130046028401780250f5630b403982f515d207ec05785a90c9243445ca806918e20c04527827d08c2468c22080ef08aa2bdc90683e701e101ce00980a1005e00943d58c2d003e0bd403981fb130e02bc8688b95060209f4232846107fe468c0348a8d23ea0e541cf8123072202c61868d19065a0f1405880d911d22304508406980262e5418090d10f5609f423080690d6a109c35f8e0511f102be050802f061a07ec3d583bc8143004c3d580c280e7004c17a80250f5630b400f8399061a02842fc803321a22e54180827d08ca11848d1806923ea11041ca839f08aa4834040406980261ad4366859b0a4500ce3d58013110e440c2d08f170d8a072c13f845712da0042011c01f004610b40198ee7005e055405f806914c229ac532895b12de29440578a5a80d3008c03980331dce10b400f806907260bd44d38ae916360dcc78c80bd0f160ada05fc725213e44ec22740af8da627841558a1080d3008c04e815500e600cc7738663002601a44c98a7b160e2b7c05e82b7015e11445aa8a9303a233e43bb8b0500220bec2309289182620ac39184ad0d9e12bc2f4867d1dbd02f6019802f002621d41dd8b510a7a0c347138e3f06520cac0f7823b0b2a201472740af8cc6004c15b845116aa07443bb852308c219dc17d8820813b007c009835706e633a2034c73f006600bc773806915c629fc4f08e3f03f6389c68c92430776180c77082b680d31cfc019802f0cc6007c369806914ea14041868fc080e7198c00985f9017e47f401a808080d31b4c39f8033005e3b9c17a830d2445008e00f8013004601cc0348a6b14ca296c2be8c7f10de16a48298fe280e7008c0098b0715be2c3443785a90afa3dec63f916080d3008c17a801300d20c2c0398ae3163616a42be8c7f003a3f8a039c30b002621bc9568ae9015e15f463f8e5d061101a600f82f506e601cc0348597152d01ce0098ae91eda2a32034c86f0e7e0bd400982030c1617f403980690afa2a742cf8af680e728dc7bd8a4e8047007c435802300e629845328a510306296a039c023067200644358013003e01cc4c98a7b160e))) (q (ReplayFast.packedGroup 6 0x22ac54182470f9e223c0678c1d0432001c0218a9b06163e3466d8a4d01e6285c6af8fa88087009401d830307062fe40618267011207b44b186f91735001e0098735008624040038d1f061608a2067c005095e1c1c061915d1535030e30785ef006e09fc8474043800a004c368872913461c4439a894f05de212c84e88bf03ea1e9c5cd400f800a007458986d10e52268c0128af50086030c74c9285183a3624446888f0432197c2f285df01e621242d888dd1536003c0838522818700143028601149a05a456b4063800a2c6400e8b21235639648c08b130e522a0c0058025065e12bc02180b700c6183c15e80370bdd018e39480628177168c3fc83470f160de205bc60f101d018e00285d901560864035806309da1b1c3c587f915ad01ae00980050d0e225c1ff841918922a6a031c00500263c0436889a30e221cd43a2893300c62b5c25982ef109622fc014806b03c21e4c0ba86a880c713843fc862b19cd010e00284af003a2c4c3688729004a472c30d85a30ff20f8c1a3403b822642dc3fc40238c3630247e48e0480170074012803b0086008c0028013114e29ac0fd8b151cb246040018bf11cc639fc559878b10f221ec3d080630652334c424830b061e0c4454e800b13563fe433e8a4f241a014c2e940638cbe018c3f587610153381441988350b360752011c0230075018e32f87eb1e4e375c349827f0021010e01d80c3004500ee002801d213e00945418b131e5a2c848c08e59115a22ac02180a900c600ea058c27d0b1e3812031c0050c1e2ac45348b1313462fc473f878b0a961c741858a9b1052381450480b709f61d8466a403b800a2bd458988ab01522ac44568a69134616e45f88e7f0a961c74424830b1536107405880630076223482040a9800a1d940548a68816f168c3c7811281630014300860515ae293490680350b3a41fc29187af060225b2054c00513462fc473f8e271a32152c1e288d08087001459088ab115a3964796801d15060094002804301522ac458c8a691626268c84f85b917e21e4c38e800516322c4c5f887931cfe268c1978469042e0aba054c00516322c848d58a691626427c57a8005134616e45f887930e3a018e36884f70d160aba021c00516322c845898a6913460c343688a1117e239fc4d48d19065a11b43c983c5016e1ab470b87968077001457a830b153611fc4d185b909c2186c2ce82af009e29342338469250e18146c484df1b7e197c27f401d800a00745858a7b114e22c44578b0d157a2c2459780f4803b001400e8025066a460472c87ed00762f4c3a88303123e302412d883b16ce1ebc45382050b360744057922b23c6285c073828a8077001400e833523021fb472c80250072113c01d88a7150a29ac56c800315664a6483f804315ee1abc002860f03f6229c4d38e590886460440c8ff100c61b5c79d83bb07a605c405d8a4e80c707ec7c086f110f6124a021c005066a46043f688a715664a6483f81fb134e396422188191fe2010c42386d71e760cb41e9887b018e02ec7188a4f08fe08e2021c0050026229c55981fb23021fb472c8f810de23aac3c5887910f61e8c098878106520cc42d78513061e0c44319816d001500ee002801d066a00945418f2d000a3e0c53491811cb22c8440c87ed00722b5c029803b0c1e010c558929920fe02a47f880630dde38c4423847f16ee0cb2031c0051562110c4d1821700c61c72021c0050732183c2218819134616e47f88e270086211436b80bb149a074c6728a9b245602c205dc045145207cc766403b800a2b5c22187ed0eca16e457a8ff100762ac494c907f0176211c79d832d0776031c067818316ce056c91b40cf800a05d430088451d061b5c4d186811fda39ec46088e9123a03641ec8dd505d2016a05dc6011f021bc4021878b053a060c12a84e51b1100ee0028ad715ea110c40c89a30e060c34713832d018e00ec32f8043108a02ec526861d03a60b9c31b8f150bae04ec34b8fa7094d02ee3008e83174a37544ce82bf1191010e7c086f10a96010a01dc0130c021a042d78dfb1cf63a0c412881312a2225c72887e8803b007401d80bb019e03563a88054817700ec00e82f50176033e63f9082817715f40018263236e295201dc005003a0bd401289a31aca00ec05d8b1d1d2e4b1411540bb802610b4012857d089a08dc6918dfa8077001458c8d65003a0bd40128a6900763bac58e403b800a29a42be8ab1061a00ec1b58ac48077004c00287f5085a37ec57a86af199a246201cc61b0071007600280252302396401d88a7150a007418180bb0e7a2b6430d82508177007410a8a9d06162c6c067801315b2085454e830b0ea22c6c36989a710963c046da90151d5626140f681f501c6086419f89a107fe02ec1458797026a293a067c0130da605e41018af71bf6197a01dc0051cb246040128b211aca2c6406791051536035439e885b15ae05e4101803b15ea197c1b68a4c81ab00148c08e59220a2c84541802501aa1e2c002801315062a6c185875110961bbc0f6816301c6086411a821b1342183c01b8e2a82c700140bc820315ea16bc32f40d5800a2a6c18583030ea23e4441e87cf175e11cc558922b0026001442588971bfe19f407985db15ea272c2f840cf800a2c845418e59230200947968f83019e1bba01cc74f0b46079406a907f0572) (q (ReplayFast.packedGroup 6 0x1ccc3988a5885ef214c00342e5914e0702140c003156502be1818b83215a1e1c3e381d10eee02ba122c7770a46118a054c7a90151024e3a487ed0ae61ea417b8781139a49ac3808b330125002e0a9824507be42b41af852b0fe6002a122c24506120bec3bf424582a60c246a286730efe09144f887f305c9066e0a98dcb0f061e041af8281051a14bc1ef819a8613054c1da852f10610b9e20e81d305ce0e1492a430781321fc44f142ff883a0ec217ccb67123d004e0098fe2811f004c047401b8026006a038c01300e106be00981ae8357004c0d5419980260662179c013081501e6009881c800b001403c42f180261dc202cc00500b10bb600986a485d3001432240e1800a0382162c00505890b8e0098bb085bf004c1d442db8026286216cc01317410b5e00984a085ab00144e542d1802640da15fc00523950aee002832e8573001425f42b7800a1112018c00500610ad60098dfa856300147af42af800a10da155c0131a3d0a76002915a853700148964283800a15da13fc005231d09f6002920484f7004c75a4279800a4522132c00517e9098e009894c84c3001493f4251800a3592127c013077d08e600290b8846f004c9254233800a1caa109c005042508ae00292c48453004c1eb4227800a287210dc0052035085e0028fb0842b00147fe4207800a47ea102c0131819080e00291aa83fb00148c041fb800a41020fac00523d107ce0028e9683df001491541e5800a478a0f1c005249d07860028f8283ab004c5cb41a1800a34aa0c7c01319f5060e0098f0e82f300147a74175800a268a0b8c0130ee905be0028b1882db004c44b4169800a2a6a0b1c005158905860028a8282b70014526413b800a2b9a09ac005163904c60028b128223001459040f5800a2b5a073c00515e9038e00283fa81b3004c1d040cf80262e42061c005161502c6009876e815b004c3b6406b802621fa02fc00514d100a60028ab0803b1e8c6594007800a001c585818f000a001c5859217000e00a4107801d1a3a058402f8013085a37ec576405f846200a600280072339003e0a983b3063a27c43bf852f0769002e3bf83b4800f001400791fb001e001c17a800b005200ee34d8fb7000622bc55740298016001c007801d085a22bc57985af000a0bd40018029035a406a014c013115e0b8a005c005000e003c012801d05ea002c394802300521a6c3af860f0bde3d7c4fb40298026001436888710859008e002830d049d003e00e800705ea002c007802300762d8401440438082166c316403b85ea10b401481ad00261b4401d884b0b5e42ca01dc30b174500a600186f48047001c012801d05ea002c002842d004616bc1194023841e1b4412982f4801f001c012801d05ea003c11880130046179c10780851032002c3688729085a000c1268b9b0cd600a442585af15e22b2c55280c3015a2902014c01303ea07f41078085085a0c2c188832310fe09e432986590ece10fc55081ad1515008e10780850016004c368842d00062fc452a8231035a29742f68a52801f001c012801d05ea002c3688729001e00142f38ad7041e2c644d1842d04a621242d785b70b6a1b1c57a8be316c2138c0798ab11536336c21a8342801f0014003801d05ea3cb40028a69041e2c64221800b0da21ca45f88f010f26001458c89a3085a094c42483290e3a0f140f1877c801700147d8800521720014009820f1a3a2c4c2168003155608c40d68aef0bda2a52003c0052302001472c8007001600740128303001e01ac0678a850052197c0118ad900862bdc0018ab320861fac0a987cf016100a60678a8500d6003c0058007004a269c36887290606000c55980ad149e036457b860f0076017c56c8eab0c1a038c130802881c7293c6c78ff9061607b40888a9c8053004c36888190d5a00a479a884b06220bbc0338483096611d206cc0130da21ca418182470b5e18144258f35177217841858a9d13be0e0c25c81dd15b2381460440cf914e001a05bc83913c61684146849c81631904023905f0d2614ac6c1406b800e00740a2405f8c1e2d9c33a81d107be02cc3644029917e07d401486f1018e11fc80085d713c619c4058400f803a0094007806b0cbe1a4405b8f2700bd01ae012800f003a001c4538b1516362a140428d1d0016183c39489a71032000c5cd8f01156607b40fa80ad149e030c56c8c0902d61f3c54e8b8b0616145403540c380261ca45cd81f509da3c04755860d00d60c4419180670ca621fa035cfb91b1e1df2031c5a3181232ec1a3400f803a001c4538b1516362a140428d1d0016009457b800f004a197c57b8b150e522c6c54280851a3a000c3358b9b156611fc0f681f500c62b6477684b90c0210fc36387df183a086403580ad942e0b9c856406b95ee0c0c527826700b60e0c2f292a303421a3a031c005004a186c2d18c090ff205a41a385d70b0e3d3c05684de801f004c39482470b5e13b4425859906160c3c54e841d0516293c30285e113be12bc25c8ad90c3602ea003c00500162c848c08e5900c60014012801d001e00ec0218b130da21ca400387e7059602ac257822701862a6a021c65f0d22017c05b4007800a0094007803b15ae007458987290da21f943b288ab1506010c394824701560864035800680870014012800f00762b5c00e8b130e521b443f2860f0eca) (ReplayFast.packedGroup 6 0x5d4098813b007e039c1138681019a1ea405487f90d7a064402f87cf0e663afc75e868b095e01c407e864908fe00d40f140cd800e00fc073868110a6089c09d85a9026205d4101816f019a017c39986ff1b1212f425d8291033a05b2066cb830ff203e418190ad0f8e0744232846107060ffc0f2403f81121d54066813d0336013c01f8197215a114c2ac419b819a185442987550b46143c7f984cb05d2004417d81f6832f48340e98fcd006d04f6066861510a62e0c1818c0905d207446e281f6804f01a40de802700b902260e585a302ad009e01381cb0886064404b800b000e1b8c0cb830d10a6000c0ba8131027616a409e80f50c76181c0ea80e70dba1b6434e816f07a21ea40c5815b0c2e043c36485f5000a022412f84da8317034c7618ce30656122c14f86a90dce23d447f81c30c12080209ec8530006072c2d18157044e039c09d813102ea066c324818b1962332c3d480c702b61fe435e8621241a017c3e781b5058204f41c281688337072c2d1815701ce1d5409d80351b9a1b2c0cf815b036e1ea47a28a2f08fe013c285870121aa26020abc69d0c2a1b32013c00b000e009c324815705ca0584098802901ea0c3403482f7027616a430381d50db61b7436c816f0b8a171c3d48e05091623f42ca8e2700bd062e014830d0335055e00388530016055c58a8a8515662ba42d480690eaa02a41434157800e002c4538161005201a4429813b0b520c3409887550152041637f816e804f002c082802702ae191c54241578316055c0e0c13101ce18ec07a415780062aac552863b1541009e03480150316110c082800b000e229c0ba8131005203d41868853027616a430381d50db205bc1e880a90eae014c02f8e0102d23b640ad80d31d8601140ab848b004e125a082c069020a001c4298755015200d400a819f833e04440d3cab31b36293a0cfc197061a000c0cdc13101ce04ec0b786d90201065e453802883170a040884105800e01a4066c6150b46373436281d1006e1f1c17d87cc8017001c00580cd020a01a2094c23523b904160828033884200ca082c749175e04140e88128820b1d245d7810502531f1c41988350b4232d2082c66507be1ddc3ec40f9970642b450b40cd837a01740058069000e110c0578129114e05d4073802902de0bdc09d827d044e066c07a80cd02b603e402f818b032d03e6069830d18e209ec6c68c63133a03e2066c8a7000e04a407380af00520bdc09d819b01ea089c13e830d02de05d406c805f04f6284471f8e270dc23a0c0d386490476122c0cf85c902d203346ff8b2d0f4a041410f8744834f3eac65e848b0d45067e1c281d30eee092a06cc029000e02bc0b780e702ea1b8c123818b142e05a40f783bb1eae0c3413d82d91a3203643ea829916a5066e3a485a309fa43bc00881cb0d2e1b2c332880b0f8e39e20cbc16903de3452094c007114e00a40cb81ef000e065c0b4874910a604ec094830d017a03d434888191bfe2cb4079821901de17dc7aa82690c2e12bc3e78baf00be056c0b681910e8e011410f85690191065e3a489130d22441440b852309aa072c08c8d43034d04a605e85f91b2633b408580ee815f1d2460585728017065c17b800700162a14034811115d22c54371819b163602bc36c8a6b0e6604a457b8e5d0bfa3ee4187831121f22ee40e08ad913821a3c0cf8b3c8383397457b811115d213840e78a4f191a034c7a28655024e17743478cb882531ccc0cd8b1b134e04445748819064a070456c8d93149e034c0228c6321f21b1c3048129032603243a287350966217c1778fb880170174034800b114e04c2005c007032e066c0058259114e0c8a0c4c41d03a60e148918ecf0272117c12181891401096617b8197000e066c057809d00161b8c27081cf23fa229c0ad80e704fa017c101816f01a61ccc36c82b902ce078c63183110d1615242ee41cfa41a074c01a86930d2e202c24d801083371ea40e789f1033638143f5866104b2202a005c19705ee001c3488325013a002c0e08d93015e229c0b7815b00be03d40228733193e343c24b40af97061d5c05790ad0cca1f1c3f741c18d22074c82686170d9216842cd880b215a27c4788400b8d221ea40a9800b075e19843204197832e06f60e08110832f0bdc0cb81bd0102229c0ba8161026204ec07a80e704fa00a415f873114223b6c71f86db0dba2704448832d078608ec2ca82b8865b38fc18681751a32200414c80d8837b065c17b8069000e229c0b0813104fa00a40de918902dd06f63aa85a30f5202a43e681cb0d2e0c0440586ca832f01a402e8007064a06f417b88a702ea04c409d80f50052080c0b786d90e620c3450885ab0b5a1c2c3f2821904d2014c02f81f50c223b6420a815b02da065c3044269864a1a443ab830304d2074c30b838f0d92457c405426980a2056c13481ed19c50c9634890f5064a19943e341bd837a0172142c691020e0f9404485310bee04641428116837b001c3d4832508861a4417b88a702ea04c409d80f500521cc43038e3f037a014c02f8e271c0205a476c815b0c12011424b80f3032617dc0e184af11ea047c24586a8837b00a4186813b0f521d5c18181bd228602a441e81cb073e056c0698ce3065607b41dd870108c20fe432d43258d2243d43e6830110150c8e09880f501ce080c776816e863b)))) (q (q (ReplayFast.packedGroup 6 0x7aa000c00105ea0dbc00a80011eda006200ac01500020dd41b9836f0036293c000837506e60dbc00d88a702b5006e181800100320a2c50b81d30a46331c2cd8757004a18746e286cf1ea620e2000c01b00021fd400387491f41009e3fa81250b4605f40518c5a8037009c00082f5041e006c010402f8e620b7a00dc001085a083c17a801b004e0bdc0178391116208e4355891b151100be013800100360bd4107842d035a22c411c86ab15721a3454f40278002006c0038b61007e009c3fa844b123208643b181a0804f000417a803f041e05bc21681310db200bc013403f80022d8400d82f5007e01f204ac5a3029e330c0ab407d805e22c455b8a9f1cde28ea01fc0010d36185c40a402f827e0002010c0210859009e09d85a904a5006e013800105ea006c073802f18fe04c2017c42d0b5e008c03e401b800231fc013801b00020bd4107842d05ee0e44017803f012a2b847f78a46812b0e4404a891b015102be069864d1f5502a65468fef146d02565718fef149100fe2168391041e00fc4cb8f05161e2bbc5708a950bfa1934185816501522b440ea800305b61e6404a40a983a6168c31080350ef63d4c59f8460807f10b41c8803f00e20c7437f8311061625dc547809f951a2a2c0998a5280e3074c2d18621006a48343bd8f530d3e346c0ac81e6807f083c571899b15e22a5c049830b241a19f468d82bd04c500be17b80270036000417a820f085a15f46918097005e01c44a3803e812f3c141454093961e266c5788a9715a6097453240719a461bfc2d7807080fb083c082403f95561b640ea8aa2805f2ab45718a151e5d009e1188000804304c4073816f0b5e1b64129401b9eda0002005c4a90c1e20a2000c0690016000417b802102222a14574864d191a00840888a850016000417b8391005e2a741858ae915ee17f40b2864d134e006c1cc8007004e03e40498b1b03aa1b8404a879900f9008601782f70002008401f88a71122039c09d815b1ec605a2010c01b005e002c00082f7004e001c07c80930041025632682d900fa0f4c03540218722001c37188a702ea05840738227027605a402f816f06161a0401080f503aa1b7c37083d10b9642941a08e83090e1a8c3d28745059a087c20b8d6304e60b3a010c6810616138401a864905da040200dc02f05ee0004010801b00d100860548d23114e017200dc007004e02bc005800105ee00840de8391114e05d40b0802901ce089c00d4021804e002c00082f7037a0e440038021114e03640b0402f80d20bdc0008007004e1d240059105012a025c0e58427016e188c01780b9031a0ba415685a10aba1b3404f81b51a8502e60e58f17169a06c41d740b7800e009c00082f7012a025c2139105009e1d242d1822d005e024c6f78d43023a32bc8838f1d075d00be0038027220a025400082f7001602bc01780a98222069c542402f805e47f41c888a702ea0584073801b827605bc00d805e812f1d245d790cf20ae4bb4311801109a6161486486c50d9a20cc0c387c6812b44140e983851d9e025404b8446812b1d245d780110e364bb42cd823d09a620cc08487c701b63932038c003154900fe01f88a702c20c2c0b4405d822207bc01fc8a701ce056c5b98168800301a4003800b004e214c01f8071000204440548a8480030174003803f0d3a072c04a88530e92244c00089f10f6e060461f80930a7602dc1ca80a507be42b42d0855701721f1c5fd40b9914e04ec7d1815a816f04646a1815c8003001c01f808910a6110c3a486e3015e229c0ba8029027605bc05b87c700e2056c07e81ef02d202e4000805e81fb1a740e59105084e046461f8d4302a206e205bc007007e02243a48853114e03d409d86070b5200a4186807102b6034c2e48c3719c501c604a874912260e7a01fc74912262ebc008881724ea4a246258e930e321c6c87782fb1b0a3eec2d080530f8e09844be83950c2e042c0bd402780d2009c0058007103201c458a89a7150a00fc57b85af016e06443db8a6b0e6603f456c80530972180412e8a9d175a2cf407980bf149e0b9c0c440fd8b5e04442d1875510a62ba432685fd1b9231c423f8a4f01fa222c90640b795ee16bc4d38111162a02dc56c8b3d01e6214c574864d1f56323406381d301f23934535838504ba2a7205fc6bb008a0884161870e816f04444298ae90c9a3234088885315d219343aa85a315ee483407c86250b0a3d1c07e403f80e22a140888027001600fc21080b7030202a657480bf149d00fe03880070016009c01f8ad9150a04444298ae90c9a16a43038c71149e3dc40e980f911da0f442b78b6b0b8a2a745358fcd09020c2c1dd83cf065101c602e800b00e202a445381c0815301c422180270016001c37180a903221edc21080b70302229c0ad817501ea017c09d80d30b5231c4761864f0902318c09e860883031a740e58617021e413436481b90b42060417440b78d3a072c30786510d9238bc2c740a980e2110c013800b000e1b8c4538175026203d43988853027616a430383d1016e01440ad80d31d861204054805f0c1201146318497032604f60e1818b05de23da054c757060602a40b786ff192e0c2c10c8169070609b205bcf7101f223b40fa8099016d03362578f24816f381400889f105f607dc3e380b680e3009c1cc800b000e168c3aa8853114e) (q (ReplayFast.packedGroup 6 0x22690b87290471001603882390012083c03880850032001404440938d360252044c009085a093437a88b1157a28ec55b829b00fe02ba002c0190012083c0388d1d010a10b40698089012600141c880b8800b1a6c4a980048127024c37a831311623d2c0b340058d36083c21685a321ea2f840028b6503920552069c085085a3a2c1c881670dea0c644588abd156e0a6c296866b11ca2d74151806a819b43e417940b982ce1bd41898ba2813f0004041c33b129501c600480710106427a038c0190012083c68e842d00e22aac57085a91eda02e454a40718012083c0428019019a3db468e842d01120934038809f072247f40b3895901a60c4c51b8a8d14a6398c05740d3950e2ab455190a50355027e118800881272eac546407180123db4107842d00e208c41c8809302ce256406983130636027a069ca87005e2a82066c0090002025c18183891eda083c68e842d01122e6c0f6826704320e1c38540b98626059a044caa9152631ec56f4087879601aa041c5e723f101de17582a104a901be00081d30716185c0a0400980022154004406180020df403b81d10cca342c3bb852280970304320403b90aa0002004c069000200ec02581310052044406180e70da200240b4927102b6215c053827d005e03d2004c0010096030c09887290da200ec0738111005205d41be8019027609f4113816705a20c6c94281fd143e018400487970f4a24ec409806f0d021f240b687e70fb61cd428f81490a7d01be000813101ce1b4494281750f4a204c004893b0f2e089c13e808309e601bc93781fa8107080c0b7863f04ee0812037c6d1250a05d401a815b133a1cd43f39125059605b402f81af0cfa1fe40b784ad16cd018625d868b111a3aa2025c0010076229c4578b15134e2bdc5598b0d0da21ca40258a9d00b2293c42b80a71cba00bc56c40598626181407f81670b6616c45b98fcb0592103c11285fb10ca1c2469f87dd00dd012e00088a7161a2c5439486d1156600ec57b81fd06fa287c00c8e5d15d217f4822816705a2239424483e7009619247d5805900c21e8c03fc3c900d501860b3831b134e112417883a5149d01660008649101613cc14b808512ca01aa025c7290bfa1b4416889a7091208a447988cb02ce0c6c3d28bb9091e23942218035149e0164041806700c2398c3d183c90386012c03585c30259019e32c86570891016624784890bfa016c3a28ccf064e150c068804b1cc6180a01dc019007601640988029018604ec0b486d10626075400181690626030c09886d1027604440ba8167165a37fc11280f3106e23ec03380f504663154150868480cf1a446074059807600644538b1515d22acc5868a9d0da20c4c0ea8003114e2acc01d8a9d06262c3458a87290da2269c00c8ae903fa01a40b38067180a2dc41128a6b106e23ec02c8ad918aa2e743d1868480b32c343688ab3153a0c4c0b3808900b2319c6044067961a2c543688ae9031e0c4c0b38729134e20641ff840f081a016456c83e707da36cc954808680b3000458686d111ca1a444d385d900b243d4324880b00d60a5c94f83cb037e29aa031c0010d22074c1c5861709e61b2202cc0010d22021430a85a30112044c366807f08b213ca01dc0010032016409880290222030c09d872900d207f4455837d02fe287c0ad860b007619ac5cd847f04fe07b430a808902d627b4858403b80020df40bf815b018604c4368811102ea00ec2d487c905a2059c18d806301ea0a0c11987e501a20a84033406380021f242d4878b06fa05fc0ad8a1f0da205d430a80890ff227b4027850908fe1bc42e482a101a2057c468867d0fb60e7201dc00100061e2c1be817f02b6030c09886d1022205d403e80f504fe08cc150803b04060aec0b780ab09661e4c0eb822911f624f471a81fe8077000403e837d00750166034919b028a000400c80b706fa07f4453817f15d2269c5598a4f00c629ac73180af00fa01641f3866a80c71b44181808b0cd611fc1f3861500c502de592909f23f2109404480de815f182c2d4864d16ba0b44054c0cb0891022e0008a1f06fa077403fc78b03b2021203ec0010c2a20a44f6880e80b30004042837d00b213cc089405980020df43c58085007713cc142402392620b1a010c07f1629006642b800080070c7c000c0010006081a00bc5ef095e09e2003c42912cd000e0038c7f0005001e00081fc80070004001817502c204c409a81fd004610b400b80e70b5e001c1b9805f004205a411182c102ce1f5c1908342800f00040fe842d0006005c07385af02c2008c09a813102ea091c010801902d2001c371801501ea0164429815b02760a4c36e81668043000c00b800103fa05841578020802f00040fe8003026a04c4397875f042a1b6434d842d02c2000412985a904f2033409d401585561bf2001c01500020a744578a4b06ea001c0fe842d0006086c0128af310a602bc5724015800222bc0fe842d053a00ec57985af002a3b5c54c830b0056005a01fc7cf0581005600081fd085a22bc01d8af30b5e074c4cf8217053a0e3c01f80191532001c185801500b22b54001821b175a31dc21182d70cfa35dc19e4059871e214c02c403f800207f41578429035a3194847845f05fa316c68d803e8077000414e803b03f900fe04580e2804b108c6b3401b8fd6041c008401590a6) (ReplayFast.packedGroup 6 0x3d4300885701ce04ec03b827f0c9232f2004c03b0002002c00f81fd00d200140888029001205a4053831300b90026061801904fa089c09d80e702ea160c1ad800900be07840ad816f049e0c6c18c814d190a112402080ed0c9e1962020c64906b600643a7804106a5007e005811100d207f40148005003e05a40f7803b002e03d40268313103204440ba80c30e7a2cb46ff821901e60154036805f00a6087c037815b1f1a03dc022807b027609fc2d487c902ce38d4412893e80f7183c2f885f30cfa12bc0b684f10ad60322036c00101ea030c39e87510712024479081ed02de006415b40558002030c00b80f50bb21a4407785f705aa185c257813b02b6014413f874100be0e24817404d8002181c42b813a803f000400b80f50b3e0df4028801f00be1d1c0268749122609aa026c0170b3e014400f805f0032364c0ad813b01ea030c13f8741095e015414187c901a2013202ac00100da203c330880b0d8242fc1808c94802b001c00a404d84fe03d4061881902ea056c02880cb003e017c71a893d127e230402686a90542387a01ec74900a9005604a80008017000442a8093210601ec0058093085a005404f844f010a1aac4588a9f12fe2ad455e8a570da647ac0fc81f11a923aac24180870d5a026c45f803c814322c455e8ab712522a2204fc00501aa01ea04ac37d0852309430f8d90812701ec63f8004810f194c043407f80020df41a88be50bee109c11f407b8016005400c88a7161a2b641f3873d1b6901e6000838b038a074c17d83010eee117c00881b30d2e04e45ea80e517bd01de000837d143e2f5434b86931e9901ce1f38db480db0004348837d143e1b2c0e58baf00ca0c1468585251eed0196878874c80170014005833503f9018e0408049914e009e57483e704ae2bda005c019041e009c00a88a715d22b641f3800a804f10b40fe8001021a00042168015009200640318053004e1eb45b387af217e01b40398623114e074433286cf15b229ac1f38065149d01ce000838b039a039409c845f042206cc090406d80c22d9a013c049002a001403187ed0f021e0c0138ef103d21c8a031c005114e096a024c001103210b400a80050e06176400c8049089e229c0318691161a2ba456c8a6b07ce293c08d80450a0e1634953811f19be159c273893d037624bc36584c30c9216ac2e240658b1a141a013c00106fa009c0a1824a80931fb43a88d85187238a438c90df022a1a9c06280e105f1005600a9083000a31fc00a81fc807b0c6c127402780020df40a185230ada012493d8305195e08f4008803d036a051a00ac001000a1d3c2d1801500ca083c3fa8125004e028c45481a5107616440788d1b18b60acc3c8843d03522d945a6406580d200560028c7f0002001400c8015014e005c4538ab315ee39745278a9d00ca00ec5864065862601941278b1a80cb006457487ed014206943268fab0f16372406880cb05a201fc30140438e9e2ebc46b8d5102f20bec180807b0022157c88c404183961a5c5a64039800230244038bc6802f3b047b58036802b00142c1800916820d6c01c91fd0076229c4d38ab3163629ac72e8a4f15d22c346e991eb0da6093c0fc81f1063641140398448801300043a7837d023a38a427e8353099200f42b6400580ca005400b80e700120014014820702b6181421685af026201040b480ff00ed01060008131184a4534020401780ca00140148009040e000409a81310e5e10b43af82b102de010c3af869b0c1e005a021c043062605a44e98264802b01940028009026200a4103813502ea10b402c806d00ea03d40b4801501cd01de18985e30e0a059a032c00110aa019203ac1d3098901960028065210501c621688af16122b9456a80e9049101b600081d3071610a43598c6480cb001400c800900ca22bc0028019001210b45848b11155e2b941998a9880cb0004216837d0852453435981f308ba0eec4578ae50c9a01aa02cc001014e023409b401586260052020c21905620992005c64d00d90016004842d1032083c0028131005205bc0388163012a017c04f815b015e016407a8065042603d4098820f02de002c07383970f9e1f7c3ee842d01ce16bc09882bf02b603d43068733041e05bc36c870d03f62cf410c821d0cfa03cc02d835508ce010426e859b0b160a3c29c807480cb011430687330db205d409d85a903321b1c032827505d601dc11b863502e21c1c28d84f100f2251202cc15b00be1ccc0b1820f02de1b640ba8819085a22242d180930eaa214c07391fd1cba010c02c8319063605a40d190f910ca1c3438485e304321f3c07983550872439a057c005013e056c098809500be1ccc03881630012083c0b786d9005205d440c842d018602bc07a860d054a1b1c0cc82130276002c07382bf034602fa057c0c302b604c402f873302c6083c0b786d902ea206421688890b46024c07385af0c0a0164009816906320c6c0d190f9019a219409d8c1d0bc6361c30d821901e619f41aa843b2401027e01d80050262025402f8071001200a410980c30e66083c0b78175085a0064745813b044e039c02183190636033204ac00502620024107816f0db200a4216809f02d20c4c00c81d5027501c60028131001200a47b6816906260004107816f085a215c021c4950275002e021800a800b000442a8071000a))) (q (q (ReplayFast.packedGroup 6 0x83442b838b07b60024029800b03a607147e6845f084223b4024807680170004001885707b602040e9806f1f9a043c47640098002000c1c080a6800f0004001838b07b62f32002c00107b6003a001c00110aa00540018005000e002400390828007001400380150012000c216820f0062006400586f511621aac4bf8abd0da619342d4808700d6059c1e4831b06320e6c1b08738802b001c1038005002a001c01a8003085a083c75c801901421bd200ac015000e081a00ac0010106000a003c003000e001400a8ddb00963db44578026802b00ec0038003000a005409b8036802b001c0018005026e00544578050802b00140038019000604dc031805900ce113c107803110ba0d9c54992c9152d001e0008855000a001c014804d002a000c0028029000e465c0268019007a083c63f85e7010a01546978061147900a601d800100f2023400c8007000610b43a180710052030c09d816904fe0c4c03a80e705c604c431481f304a21bb2038c001011a01e400c8071000501e604b8002800f000442a80010006001c7b68b25184a08644a48429042e0abc62d82150f9e2fca001c00303f9002e0058ab680cf29641b38a8a80c71bec52d405195320d9c533402794960dec5334015915e206a001c0690006009c0288004800700540138003000a0d5c03189b1114e0132031c00106061d44046885705162f3485f85a11ad615646288bae80c30da45454015804e001400a8051a102229c01bc05f06ce05a200ac001000600141ab875100760c0c00a801700a20e34094826f107620f401b87ed175e05e4200913e809b05a41b4815a802b009c00283570029009e034800110aa0064001800506ae0174882804d02220104574835b00c2101c013404d8006001488280630032000c453800102760d6c13f80f5000a0d5c02e80e70186018412587f7013244140298081143e013465e864917aa0d248e38ca9069604246858dc309ea00c41288c5480cb44ac0264063914e012a02ec00104d61fdc26b8699195201fc032811721a6342a025c05f06f6056a001c00300d100d60b1836502d1002e1bb8a5a8013058c1bb805e800700040028357001204c4001815b06f60da402f816910aa030c394800b00022154098811101ea006409d830303ba287c061803502de325c10c826703da08ca01ace0510721e2c697400b8002002409880050006056c1bd805f10aa030c368872906d205a41818111005205d41ab81dd0ff230243c587cf1c0a05bc00c813b0c16002c073827d080a1b44025868916ea00d2025c6d10bbe12f425d803582ce1bb4056831b06320a9a005c42501bd000e0008009005200141ab800302d20d9c02f885510ae005413e82c480070024098800506ae00a400180f50222167c030863b01cd000e0008123026205d4053803b01861b4442b8925241a00d4030813b01ce089c13e867d0c921de400181671f56060c18d831901ad002600280090096000402e800b10ae019c42a806280cf000402e800b10ae0e440e98009000a0d5c5f0803b006a19f432488a7162a269c5598af7161a2ba436885fd0ef2019c03c853d00d60f2417840798002074c17480e507e63932033c0350c92074c5f0867d0f461e84178405d80120014033805c80ef000442b82fb0602007c4058f7300f1019e004800506ae012c030c001143e074c767801f0d96198440590bf0602071200fc69310410026000801f0012215400588a7162a2acc54e8af7161a0c4c1714055948e0da454a401f80aa0014004801e80ab0004004800b000a0d5c053885705162f341f790bf0cc216845ea8697088243ec5b388a70f09002600088550606002c0028357011607740048055114e2c544d38ab315ee2c3452786d10b5e1ca4302801915d234bc56c8c090ff21f3c7028b1b02f2405c03384c680ab000442a83030116023442b88a7162a2c3456c8d2f15d1002600088550606022c4538b15161a1b44394801915d2002462b8ad880130004002835700aa0c0c00c80610eb61fe400486611ea615842638bc70a46030435b81de8013000400588a7060600141ab81dd1812381458d87cf10aa022c58a8af7161a00645748e5d00aa293c30287290da22acc4d3800900cf14f482281670162122418d831904ea1d9c033406d8da22e6c169870c8013000403092a100121a4c291405580020c0c0e98bcd048a198485f400b800a002c02a805d914e420202ac00b000a167c025c8a7008329ac1bd8a4e801700141ab800b002a007a01eca8d06d228fa00ac0010c2e074c1458bcd002a06dc22090bf0b421efc78b401f914e26c200ac0010f122f32005c00110aa0c0c00283570032022c0ee80b7084a037c4538b15161a0f9c07540098002012c2634005800a002c0148009003e039c01e8207000218a442a842d0b5e09440b38313002a05a201ec0090016007c0738005005200f4107842d04a20ad4189844d02d1007e0028009003e31fc103401f8012445400240098002001400481fd001600a40348111003e2154000800301ce03d43008175018601040b4831324e237fc0818857027609f413f8167197a172446081772295010600080e701ea1804061873d06fa441402f80530082023c2d78681096a3fb41688eb101e601340ad80450586016a026c00110ae074c09d8139018e0a0a020c00101ce) (ReplayFast.packedGroup 5 0x54c0a58008800b000c00e8005001e420c211872c801f003c00ec005000e229c03481fd161a269c527801d1636008c00c804715d219342d4801f14d647ac0fc81f101522d72011c01d114e07f40348005000e000c00c801f009e01cc0198042803f000c01380070ea2014c00a830302f210ac23c80a5007a1fdc6b5401d800601a401381fd114e001400387ed04b6002c94c8009003600640238ae9002619341208eb707ce1d3c790401b830a13e2009c0070006441c17f803101820aa401440118006001c00986910c823404678834d0bee135c4f8801105120142009c03100b90016001801b000a004c00e908308460144650889f0b120b74408401d800615f40024013915e000c1079083055e085c533899f0846002c0128a9918b600fc579400583fa007400c8023000a006c003801f0c9a16a44538a6b161a269c5278b1b002647ac0ed81f9089202d45ae401d80320072011c069003600140428019003a3474003804f003e229c5358b0d162a293c0208b1b23d607e40f886ed00e643e423f84890046397457b8bb900b6333c34782e1024d008e30a807d250e12bc31c401f813a2ba200ec8a7000e008a002c1fd0032001400f88a7000e47f400d8ae914d62c344d38b15149e010457b864d1b923eac368849109120344065809b0dde11bc2018bad003a1d1200fc0690006009c005801f0611001600280688047082c57440058bb2006400d8007000600144538ae914d62c344d38b15149e16a4368860b208a059c73188e516ba123c06880b50c06008c356401b803200bc00d8207001e00ba00dc003000e009c00a804b0846030402880370052006c0158d3b113900be0348019000e000c0138015032a01848fe80591a3a229c0fe8035000239744d38b15149e2bdc58d83030376107454e89b101fe00bc0d58ad900ae1d6c09582190835018600c8015000e016404288a703fa2c3458a830300da12bc03986150175016600a8003004e002c0fe8055806a0c0c05281d116ce0c1a005c41f051a0142003c0070016081a000ccb70001014e334800080a32c8c000404b97ce0002024cc8b0001011e08d8000807b131c000403799ba000201acbc7000100c61be800080530cdc000402787b6000200dc209000100561c480008017002c007c57d0005002640580088017001c03440098002054c023801b0a56271a003c00110aa000c003800903fa00041c583db085a2f9c2118b2305520a5419b845b01ca071c06e40098002000c1ed8009084604ba004c1fd000f0004001838b07b6001c106800f02220024029800b03a607147e6845f084223b4073806500ed003e0008003000e)) (q (ReplayFast.packedGroup 4 0xe2002c03b00020014044800123f2427c59285e7000a229c0108000800b000406187290261000601d80050002001c09a820718fe04c40618003004e108c1d8827100121f4406740098006108c0b7800b2041001e001857d000301a40fe8005001205bc00a8111003204ec061800d0b52003c02f824f190a0534003800102d1001e0028019027616a440c800702b6182c0618175062a0c5c117844901ce193c00b86030d52402c07a400f800a006409d82510006009c061803900a603d43c58c56801b2064002825102de001c0ad80190276182c0618175000600cc007801f02d2013402f818f190a053400680bd002203d413f82b70c92011466f81f10b8a20dc49e400d800e056c09d860b02ea039c13e82d9089208ec0b980d10019002600481fc801f000c013802d0025002600a80030016009c0028111000e056c00c87ed0012003c000801b02d2090411780e700921c8a00ac01903fa0004002813103fa00740b78111040600640618007015607d410c80150606099c0f682b717361e2c3fc401d8006001406186d1004e044400c813b000e056c0ba80090b5200040b4804d02ce063c18a822f01ce02cc007805f224a088c6708c1d111e12bc1a280f301f617d425b861501e9003e0058027002a0152000c003004e004c20e80008013) (ReplayFast.packedGroup 2 0x40038003007608aa001c0030afa01a401d800700060014013800103c2030c39e803901e9001e01d80070002000c781857d000e00044538dd2800f0024003820718fe0012004c1fd000f00ec001857d00d2000400388a70ba9001e0018005004e)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1313 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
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
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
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
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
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
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h58 h59 h60 h64 h112 h122 h125 h188
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2438093 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2844,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z868,Z3986,Z868,Z868⟩,Z1535,(R u60 Z2231 60)⟩,⟨⟨(R u7 Z287 7),(R u122 Z3201 122),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1034,Z4059,Z1034,Z1034⟩,Z1695,Z2394⟩,⟨⟨Z486,Z3501,Z486,Z486⟩,⟨Z1204,Z4138,Z1204,Z1204⟩,Z1837,(R Z2590 u113 113)⟩,⟨⟨(R u70 Z668 70),Z3914,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1404,(R u71 Z1999 71),(R (R Z2747 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2888,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z905,Z4004,Z905,Z905⟩,Z1563,(R u112 Z2267 112)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R Z3261 u125 125) u128 128),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1076 6),Z4078,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1730,(R u112 Z2418 112)⟩,⟨⟨Z526,Z3602,Z526,Z526⟩,⟨Z1271,Z4167,Z1271,Z1271⟩,(R Z1876 u5 5),(R Z2645 u123 123)⟩,⟨⟨(R u7 Z706 7),Z3932,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1450 u157 157),(R u112 Z2051 112),Z2770⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u57 Z2924 57),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z945,Z4022,Z945,Z945⟩,Z1586,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u65 Z399 65),Z3323,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1118 7),Z4097,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1769,(R u112 Z2474 112)⟩,⟨⟨Z578,Z3696,Z578,Z578⟩,(R (R Z1345 u59 59) u155 155),(R u6 Z1915 6),Z2663⟩,⟨⟨(R Z761 u48 48),Z3950,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1485,Z2126,Z2793⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u57 Z3106 57),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z992,Z4041,Z992,Z992⟩,(R Z1637 u128 128),(R u112 Z2357 112)⟩,⟨⟨Z453,Z3385,Z453,Z453⟩,⟨(R u71 Z1155 71),Z4117,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1799,(R u57 Z2506 57)⟩,⟨⟨Z622,Z3897,Z622,Z622⟩,Z1380,(R u70 Z1951 70),(R Z2697 u124 124)⟩,⟨⟨(R u1 Z806 1),Z3968,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1511,(R (R Z2193 u59 59) u171 171),Z2820⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2849,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z882,Z3990,Z882,Z882⟩,Z1540,Z2238⟩,⟨⟨(R u71 Z301 71),Z3211,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1041,Z4064,Z1041,Z1041⟩,Z1701,Z2399⟩,⟨⟨Z503,Z3521,Z503,Z503⟩,⟨Z1213,Z4149,Z1213,Z1213⟩,Z1847,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R u70 Z676 70),Z3918,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1412,(R u71 Z2004 71),(R (R Z2752 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2895,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z919,Z4008,Z919,Z919⟩,Z1567,Z2285⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u64 Z3266 64),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1089 70),Z4083,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1743,Z2422⟩,⟨⟨(R Z551 u140 140),Z3632,(R Z551 u140 140),(R Z551 u140 140)⟩,(R (R Z1291 u58 58) u154 154),Z1884,(R u60 Z2649 60)⟩,⟨⟨(R u71 Z720 71),Z3938,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1456,(R u57 Z2070 57),Z2780⟩⟩,⟨⟨⟨Z163,(R u57 Z2928 57),Z163,Z163⟩,⟨Z953,Z4027,Z953,Z953⟩,Z1615,Z2329⟩,⟨⟨Z424,Z3328,Z424,Z424⟩,⟨(R u7 Z1127 7),Z4102,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1775,(R (R u112 Z2484 112) u128 128)⟩,⟨⟨Z596,Z3757,Z596,Z596⟩,Z1353,(R u6 Z1923 6),Z2674⟩,⟨⟨(R u112 Z772 112),Z3954,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1490,(R (R Z2141 u58 58) u170 170),Z2802⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u57 Z3116 57),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1000,Z4046,Z1000,Z1000⟩,(R u1 Z1644 1),Z2361⟩,⟨⟨Z463,Z3412,Z463,Z463⟩,⟨Z1164,Z4122,Z1164,Z1164⟩,Z1806,Z2551⟩,⟨⟨(R Z632 u69 69),Z3901,(R Z632 u69 69),(R Z632 u69 69)⟩,(R u60 Z1385 60),(R u7 Z1967 7),Z2710⟩,⟨⟨(R u65 Z830 65),Z3972,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1516,Z2201,Z2829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2855,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z894,Z3994,Z894,Z894⟩,Z1547,Z2251⟩,⟨⟨(R u71 Z309 71),(R u64 Z3221 64),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1051 u69 69),Z4068,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1710,(R u112 Z2409 112)⟩,⟨⟨Z510,Z3547,Z510,Z510⟩,⟨(R u57 Z1226 57),Z4154,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1851,(R (R Z2620 u59 59) u179 179)⟩,⟨⟨Z686,Z3922,Z686,Z686⟩,(R Z1423 u124 124),(R Z2033 u48 48),Z2758⟩⟩,⟨⟨⟨Z88,Z2904,Z88,Z88⟩,⟨Z928,Z4014,Z928,Z928⟩,Z1572,(R Z2300 u173 173)⟩,⟨⟨(R u1 Z370 1),(R u64 (R u60 Z3277 60) 64),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1097 70),Z4088,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1748,Z2434⟩,⟨⟨Z556,Z3645,Z556,Z556⟩,(R (R Z1295 u58 58) u154 154),Z1895,(R u60 Z2655 60)⟩,⟨⟨(R u71 Z727 71),Z3942,(R u71 Z727 71),(R u71 Z727 71)⟩,(R (R Z1476 u89 89) u125 125),(R u57 Z2078 57),Z2784⟩⟩,⟨⟨⟨Z189,(R u122 (R u121 Z2979 121) 122),Z189,Z189⟩,⟨(R Z975 u148 148),Z4032,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1621,Z2337⟩,⟨⟨Z434,Z3372,Z434,Z434⟩,⟨(R u71 Z1139 71),Z4107,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1783,(R u57 Z2490 57)⟩,⟨⟨Z607,Z3820,Z607,Z607⟩,(R (R Z1372 u89 89) u123 123),(R u70 Z1938 70),Z2680⟩,⟨⟨(R u112 Z781 112),Z3958,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1494,(R u122 Z2160 122),Z2807⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u57 Z3123 57),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1004,Z4050,Z1004,Z1004⟩,(R u1 Z1656 1),(R u112 Z2366 112)⟩,⟨⟨Z473,Z3446,Z473,Z473⟩,⟨Z1187,Z4127,Z1187,Z1187⟩,(R Z1824 u164 164),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u6 Z647 6),Z3906,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1389,(R u7 Z1976 7),(R Z2723 u181 181)⟩,⟨⟨Z849,Z3978,Z849,Z849⟩,Z1520,(R (R Z2219 u105 105) u123 123),Z2835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2859,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z898,Z3998,Z898,Z898⟩,Z1553,Z2258⟩,⟨⟨(R u71 Z313 71),Z3257,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1063 6),Z4073,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1721,(R u112 Z2413 112)⟩,⟨⟨Z519,Z3553,Z519,Z519⟩,⟨(R u57 Z1234 57),Z4160,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1866,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u7 Z697 7),Z3928,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1428,Z2043,Z2762⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z2909 u128 128),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z935,Z4018,Z935,Z935⟩,Z1578,Z2306⟩,⟨⟨(R u1 Z379 1),Z3318,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1103 70),Z4092,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1754,(R u112 Z2466 112)⟩,⟨⟨Z574,Z3665,Z574,Z574⟩,Z1322,(R Z1903 u69 69),Z2659⟩,⟨⟨Z735,Z3946,Z735,Z735⟩,(R (R Z1480 u89 89) u125 125),Z2117,Z2788⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R u122 Z2998 122) u124 124),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z981,Z4036,Z981,Z981⟩,Z1630,(R Z2351 u48 48)⟩,⟨⟨Z443,Z3378,Z443,Z443⟩,⟨(R u71 Z1148 71),Z4112,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1794,(R u57 Z2499 57)⟩,⟨⟨Z613,Z3854,Z613,Z613⟩,Z1376,(R u70 Z1946 70),Z2689⟩,⟨⟨(R u1 Z798 1),Z3962,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1505,Z2170,Z2813⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u64 Z3172 64),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1022,Z4054,Z1022,Z1022⟩,(R u65 Z1673 65),(R u112 Z2371 112)⟩,⟨⟨Z478,Z3472,Z478,Z478⟩,⟨Z1196,Z4133,Z1196,Z1196⟩,Z1831,(R u122 Z2582 122)⟩,⟨⟨(R u6 Z653 6),Z3910,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u60 Z1394 60),(R u71 Z1991 71),Z2729⟩,⟨⟨Z858,Z3982,Z858,Z858⟩,Z1531,Z2223,Z2839⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2845,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z872,Z3987,Z872,Z872⟩,Z1537,Z2232⟩,⟨⟨(R u7 Z295 7),(R u122 Z3202 122),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1035,Z4061,Z1035,Z1035⟩,Z1696,Z2395⟩,⟨⟨Z490,Z3505,Z490,Z490⟩,⟨Z1207,Z4139,Z1207,Z1207⟩,Z1839,Z2594⟩,⟨⟨(R u70 Z670 70),Z3915,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1406,(R u71 Z2000 71),(R (R Z2748 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2889,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z907,Z4005,Z907,Z907⟩,Z1564,(R Z2273 u124 124)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R Z3262 u123 123) u128 128),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1077 6),Z4079,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1731,Z2419⟩,⟨⟨Z527,Z3603,Z527,Z527⟩,Z1274,Z1879,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R Z709 u143 143),Z3935,(R Z709 u143 143),(R Z709 u143 143)⟩,(R Z1451 u157 157),(R u112 Z2054 112),Z2771⟩⟩,⟨⟨⟨Z141,(R u57 Z2925 57),Z141,Z141⟩,⟨Z947,Z4023,Z947,Z947⟩,Z1587,(R Z2326 u125 125)⟩,⟨⟨(R u65 Z405 65),Z3324,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1120 7),Z4098,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1772,(R u112 Z2476 112)⟩,⟨⟨Z579,Z3746,Z579,Z579⟩,(R (R Z1346 u59 59) u155 155),(R u6 Z1918 6),(R u60 Z2664 60)⟩,⟨⟨(R Z763 u48 48),Z3951,(R Z763 u48 48),(R Z763 u48 48)⟩,Z1486,Z2135,Z2794⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u57 Z3110 57),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z996,Z4042,Z996,Z996⟩,(R Z1638 u128 128),(R u112 Z2358 112)⟩,⟨⟨Z454,Z3386,Z454,Z454⟩,⟨(R u71 Z1156 71),Z4118,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1800,Z2541⟩,⟨⟨Z625,Z3898,Z625,Z625⟩,Z1381,Z1952,(R Z2699 u124 124)⟩,⟨⟨(R Z814 u145 145),Z3969,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1512,(R (R Z2194 u59 59) u171 171),Z2821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2850,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z884,Z3991,Z884,Z884⟩,Z1541,(R u60 Z2239 60)⟩,⟨⟨(R u71 Z302 71),(R u64 Z3213 64),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1043,Z4065,Z1043,Z1043⟩,Z1704,Z2401⟩,⟨⟨Z504,Z3524,Z504,Z504⟩,⟨(R u57 Z1220 57),Z4151,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1848,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R u70 Z677 70),Z3919,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1413,Z2005,Z2753⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2897,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z921,Z4011,Z921,Z921⟩,Z1569,Z2287⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u64 (R u60 Z3269 60) 64),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1091 70),Z4084,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1744,Z2424⟩,⟨⟨(R Z552 u140 140),Z3635,(R Z552 u140 140),(R Z552 u140 140)⟩,(R (R Z1292 u58 58) u154 154),Z1886,Z2650⟩,⟨⟨(R u71 Z721 71),Z3939,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1457,(R u57 Z2072 57),Z2781⟩⟩,⟨⟨⟨Z164,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z164,Z164⟩,⟨Z954,Z4028,Z954,Z954⟩,Z1616,Z2334⟩,⟨⟨Z425,Z3351,Z425,Z425⟩,⟨(R u7 Z1129 7),Z4103,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1777,(R (R u112 Z2485 112) u128 128)⟩,⟨⟨Z599,Z3813,Z599,Z599⟩,Z1365,(R u6 Z1924 6),Z2676⟩,⟨⟨(R u112 Z775 112),Z3955,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1491,(R (R Z2143 u58 58) u170 170),Z2804⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u57 Z3117 57),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1001,Z4047,Z1001,Z1001⟩,(R u1 Z1647 1),Z2362⟩,⟨⟨Z468,Z3415,Z468,Z468⟩,⟨Z1174,Z4123,Z1174,Z1174⟩,(R Z1820 u164 164),Z2560⟩,⟨⟨Z633,Z3902,Z633,Z633⟩,Z1386,(R u7 Z1968 7),Z2719⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3975,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1517,Z2203,Z2830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2856,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z895,Z3995,Z895,Z895⟩,Z1549,Z2253⟩,⟨⟨(R u71 Z310 71),Z3226,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1053 u69 69),Z4070,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1715,(R u112 Z2410 112)⟩,⟨⟨Z512,Z3548,Z512,Z512⟩,⟨(R u57 Z1229 57),Z4156,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1852,Z2627⟩,⟨⟨(R u7 Z691 7),Z3925,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1424 u124 124),(R Z2035 u48 48),Z2759⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z2906 u128 128),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z929,Z4015,Z929,Z929⟩,Z1573,(R Z2301 u173 173)⟩,⟨⟨(R u1 Z373 1),(R u64 Z3279 64),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1099 70),Z4089,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1749,(R u112 Z2462 112)⟩,⟨⟨Z559,Z3651,Z559,Z559⟩,Z1312,(R Z1900 u69 69),(R u60 Z2656 60)⟩,⟨⟨(R u71 Z729 71),Z3943,(R u71 Z729 71),(R u71 Z729 71)⟩,(R (R Z1477 u89 89) u125 125),(R u57 Z2080 57),Z2785⟩⟩,⟨⟨⟨Z190,(R u122 (R u121 Z2980 121) 122),Z190,Z190⟩,⟨(R Z976 u148 148),Z4033,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1624,Z2339⟩,⟨⟨Z437,Z3373,Z437,Z437⟩,⟨(R u71 Z1142 71),Z4108,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1784,(R u57 Z2493 57)⟩,⟨⟨Z609,Z3823,Z609,Z609⟩,(R Z1373 u123 123),(R u70 Z1940 70),Z2683⟩,⟨⟨(R u112 Z784 112),Z3959,(R u112 Z784 112),(R u112 Z784 112)⟩,Z1499,Z2161,Z2808⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u57 Z3124 57),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1008,Z4051,Z1008,Z1008⟩,(R u1 Z1658 1),(R u112 Z2367 112)⟩,⟨⟨Z474,Z3469,Z474,Z474⟩,⟨Z1191,Z4128,Z1191,Z1191⟩,(R Z1825 u164 164),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u6 Z648 6),Z3907,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u60 Z1390 60),(R u7 Z1977 7),(R Z2724 u181 181)⟩,⟨⟨Z850,Z3979,Z850,Z850⟩,Z1522,(R (R Z2220 u105 105) u123 123),Z2836⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u64 Z2873 64),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z900,Z4001,Z900,Z900⟩,Z1558,(R u112 Z2260 112)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R (R (R Z3258 u123 123) u125 125) u128 128),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1071 6),Z4075,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1722,(R u112 Z2414 112)⟩,⟨⟨Z521,Z3555,Z521,Z521⟩,⟨(R u57 Z1235 57),Z4161,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1869,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u7 Z701 7),Z3929,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1434,(R u112 Z2045 112),Z2764⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z2910 u128 128),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z937,Z4019,Z937,Z937⟩,Z1579,Z2311⟩,⟨⟨(R u1 Z383 1),Z3319,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1105,Z4093,Z1105,Z1105⟩,Z1760,(R u112 Z2468 112)⟩,⟨⟨Z575,Z3670,Z575,Z575⟩,Z1336,(R Z1904 u69 69),Z2660⟩,⟨⟨Z739,Z3947,Z739,Z739⟩,Z1481,Z2121,Z2790⟩⟩,⟨⟨⟨(R u6 Z258 6),(R u64 (R u60 Z3069 60) 64),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z983,Z4037,Z983,Z983⟩,Z1634,(R Z2353 u48 48)⟩,⟨⟨Z448,Z3380,Z448,Z448⟩,⟨(R u71 Z1150 71),Z4113,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1795,(R u57 Z2502 57)⟩,⟨⟨Z616,Z3866,Z616,Z616⟩,Z1377,(R u70 Z1947 70),Z2692⟩,⟨⟨(R u1 Z800 1),Z3965,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1508,Z2183,Z2817⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u64 Z3173 64),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1025 u5 5),Z4056,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u65 Z1679 65),Z2380⟩,⟨⟨Z480,Z3488,Z480,Z480⟩,⟨Z1198,Z4134,Z1198,Z1198⟩,Z1832,Z2583⟩,⟨⟨(R u70 Z661 70),Z3911,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u60 Z1395 60),(R u71 Z1993 71),Z2730⟩,⟨⟨Z860,Z3983,Z860,Z860⟩,Z1532,Z2225,Z2840⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2846,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z873,Z3988,Z873,Z873⟩,Z1538,(R u60 Z2233 60)⟩,⟨⟨(R u7 Z296 7),(R u122 Z3203 122),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1037,Z4062,Z1037,Z1037⟩,Z1698,Z2396⟩,⟨⟨Z493,Z3517,Z493,Z493⟩,⟨Z1210,Z4147,Z1210,Z1210⟩,Z1842,Z2610⟩,⟨⟨(R u70 Z673 70),Z3916,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1407,(R u71 Z2002 71),(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2891,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z913,Z4006,Z913,Z913⟩,Z1565,Z2276⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R Z3263 u123 123) u125 125),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1079 u150 150),Z4080,(R Z1079 u150 150),(R Z1079 u150 150)⟩,Z1741,Z2420⟩,⟨⟨Z533,Z3610,Z533,Z533⟩,Z1277,Z1880,Z2647⟩,⟨⟨(R u71 Z714 71),Z3936,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1453 u157 157),Z2060,Z2776⟩⟩,⟨⟨⟨Z161,(R u57 Z2926 57),Z161,Z161⟩,⟨Z950,Z4025,Z950,Z950⟩,(R Z1608 u160 160),(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3325,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u7 Z1122 7),Z4100,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1773,(R (R u112 Z2482 112) u128 128)⟩,⟨⟨Z580,Z3749,Z580,Z580⟩,(R (R Z1347 u59 59) u155 155),(R u6 Z1920 6),(R u60 Z2665 60)⟩,⟨⟨(R u112 Z769 112),Z3952,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1487,(R (R Z2138 u58 58) u170 170),Z2800⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u57 Z3111 57),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z998,Z4043,Z998,Z998⟩,(R Z1639 u128 128),(R u112 Z2359 112)⟩,⟨⟨Z459,Z3388,Z459,Z459⟩,⟨Z1158,Z4119,Z1158,Z1158⟩,Z1803,Z2547⟩,⟨⟨(R Z627 u69 69),Z3899,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u60 Z1382 60),Z1958,Z2700⟩,⟨⟨(R u65 Z821 65),Z3970,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1513,(R (R Z2195 u59 59) u171 171),Z2823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2853,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z886,Z3992,Z886,Z886⟩,Z1545,(R u60 Z2243 60)⟩,⟨⟨(R u71 Z303 71),(R u64 Z3219 64),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1045,Z4066,Z1045,Z1045⟩,Z1705,(R Z2404 u48 48)⟩,⟨⟨Z506,Z3545,Z506,Z506⟩,⟨(R u57 Z1223 57),Z4152,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1849,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R u70 Z679 70),Z3920,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1415,Z2011,Z2754⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2898,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z925,Z4012,Z925,Z925⟩,Z1570,(R Z2297 u173 173)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u64 (R u60 Z3271 60) 64),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1093 70),Z4085,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1745,Z2425⟩,⟨⟨(R Z553 u140 140),Z3641,(R Z553 u140 140),(R Z553 u140 140)⟩,(R (R Z1293 u58 58) u154 154),Z1889,Z2651⟩,⟨⟨(R u71 Z723 71),Z3940,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1462,(R u57 Z2074 57),Z2782⟩⟩,⟨⟨⟨Z187,(R u122 (R u121 Z2977 121) 122),Z187,Z187⟩,⟨(R Z972 u148 148),Z4030,(R Z972 u148 148),(R Z972 u148 148)⟩,Z1618,Z2335⟩,⟨⟨Z431,Z3352,Z431,Z431⟩,⟨(R u7 Z1130 7),Z4104,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1778,(R (R u112 Z2486 112) u128 128)⟩,⟨⟨(R Z601 u5 5),Z3816,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1370 u89 89) u123 123),(R u6 Z1925 6),Z2677⟩,⟨⟨Z777,Z3956,Z777,Z777⟩,Z1492,(R u122 Z2155 122),Z2805⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u57 Z3118 57),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1002,Z4048,Z1002,Z1002⟩,(R u1 Z1649 1),Z2363⟩,⟨⟨Z469,Z3417,Z469,Z469⟩,⟨Z1181,Z4125,Z1181,Z1181⟩,(R Z1821 u164 164),(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u6 Z638 6),Z3904,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1387,(R u7 Z1971 7),(R Z2721 u181 181)⟩,⟨⟨Z845,Z3976,Z845,Z845⟩,Z1518,Z2214,Z2833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2857,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z896,Z3996,Z896,Z896⟩,Z1550,(R u112 Z2254 112)⟩,⟨⟨(R u71 Z311 71),Z3231,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1054 u69 69),Z4071,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1716,(R u112 Z2411 112)⟩,⟨⟨Z513,Z3550,Z513,Z513⟩,⟨(R u57 Z1231 57),Z4157,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1860,Z2630⟩,⟨⟨(R u7 Z694 7),Z3926,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1425 u124 124),Z2038,Z2760⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z2907 u128 128),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z931,Z4016,Z931,Z931⟩,Z1575,(R Z2302 u173 173)⟩,⟨⟨(R u1 Z376 1),(R u64 (R u60 Z3282 60) 64),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1100 70),Z4090,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1751,(R u112 Z2463 112)⟩,⟨⟨Z563,Z3661,Z563,Z563⟩,(R u122 Z1313 122),(R Z1901 u69 69),Z2657⟩,⟨⟨(R u71 Z730 71),Z3944,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1478 u125 125),(R u57 Z2081 57),Z2786⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u122 (R u121 Z2981 121) 122),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z977 u148 148),Z4034,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1625,Z2346⟩,⟨⟨Z440,Z3375,Z440,Z440⟩,⟨(R u71 Z1144 71),Z4109,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1786,(R u57 Z2496 57)⟩,⟨⟨Z610,Z3824,Z610,Z610⟩,(R (R Z1374 u89 89) u123 123),(R u70 Z1941 70),Z2685⟩,⟨⟨Z786,Z3960,Z786,Z786⟩,Z1500,(R u122 Z2162 122),Z2811⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3158,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1013,Z4052,Z1013,Z1013⟩,(R Z1661 u161 161),(R u112 Z2368 112)⟩,⟨⟨Z475,Z3470,Z475,Z475⟩,⟨Z1193,Z4130,Z1193,Z1193⟩,Z1826,(R u122 Z2578 122)⟩,⟨⟨(R u6 Z650 6),Z3908,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u60 Z1391 60),(R u7 Z1978 7),(R Z2725 u181 181)⟩,⟨⟨Z854,Z3980,Z854,Z854⟩,Z1523,(R Z2221 u123 123),Z2837⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z2882 u184 184),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z902,Z4002,Z902,Z902⟩,Z1561,(R u112 Z2262 112)⟩,⟨⟨Z315,(R (R (R Z3259 u123 123) u125 125) u128 128),Z315,Z315⟩,⟨(R u6 Z1073 6),Z4076,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1724,(R u112 Z2415 112)⟩,⟨⟨Z522,Z3598,Z522,Z522⟩,⟨Z1237,Z4163,Z1237,Z1237⟩,(R Z1874 u5 5),(R Z2643 u113 113)⟩,⟨⟨(R u7 Z703 7),Z3930,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1439,(R u112 Z2048 112),Z2765⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z2911 u128 128),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z939,Z4020,Z939,Z939⟩,Z1581,Z2317⟩,⟨⟨(R Z391 u137 137),Z3320,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨Z1110,Z4095,Z1110,Z1110⟩,Z1763,(R u112 Z2470 112)⟩,⟨⟨Z576,Z3689,Z576,Z576⟩,Z1339,Z1905,(R u60 Z2661 60)⟩,⟨⟨Z745,Z3948,Z745,Z745⟩,Z1482,Z2122,Z2791⟩⟩,⟨⟨⟨(R u6 Z259 6),(R u64 (R u60 Z3070 60) 64),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z986,Z4038,Z986,Z986⟩,(R Z1635 u128 128),(R Z2355 u48 48)⟩,⟨⟨Z450,Z3382,Z450,Z450⟩,⟨(R u71 Z1152 71),Z4114,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1796,(R u57 Z2503 57)⟩,⟨⟨Z618,Z3868,Z618,Z618⟩,Z1378,(R u70 Z1949 70),(R Z2694 u124 124)⟩,⟨⟨(R u1 Z802 1),Z3966,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1509,Z2185,Z2818⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3178,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1027 u5 5),Z4057,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R (R Z1687 u105 105) u113 113),Z2382⟩,⟨⟨Z481,Z3491,Z481,Z481⟩,⟨Z1200,Z4135,Z1200,Z1200⟩,Z1833,Z2586⟩,⟨⟨(R u70 Z664 70),Z3912,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1402,(R u71 Z1994 71),Z2736⟩,⟨⟨Z863,Z3984,Z863,Z863⟩,Z1533,(R u60 Z2226 60),Z2841⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2847,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z875,Z3989,Z875,Z875⟩,Z1539,(R u60 Z2237 60)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R (R Z3208 u125 125) u128 128),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1039,Z4063,Z1039,Z1039⟩,Z1699,Z2398⟩,⟨⟨Z501,Z3519,Z501,Z501⟩,⟨Z1212,Z4148,Z1212,Z1212⟩,Z1846,Z2613⟩,⟨⟨(R u70 Z674 70),Z3917,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1409,(R u71 Z2003 71),(R (R Z2751 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2892,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z916,Z4007,Z916,Z916⟩,Z1566,Z2283⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u64 (R u60 Z3265 60) 64),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1086 70),Z4081,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1742,Z2421⟩,⟨⟨(R Z550 u140 140),Z3613,(R Z550 u140 140),(R Z550 u140 140)⟩,Z1286,Z1883,Z2648⟩,⟨⟨(R u71 Z717 71),Z3937,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1454 u157 157),(R u57 Z2067 57),Z2777⟩⟩,⟨⟨⟨Z162,(R u57 Z2927 57),Z162,Z162⟩,⟨Z951,Z4026,Z951,Z951⟩,Z1614,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z421,Z3327,Z421,Z421⟩,⟨(R u7 Z1124 7),Z4101,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1774,(R u112 Z2483 112)⟩,⟨⟨Z590,Z3756,Z590,Z590⟩,(R (R Z1348 u59 59) u155 155),(R u6 Z1921 6),(R u60 Z2667 60)⟩,⟨⟨Z771,Z3953,Z771,Z771⟩,Z1488,(R (R Z2140 u58 58) u170 170),Z2801⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u57 Z3112 57),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z999,Z4044,Z999,Z999⟩,Z1640,Z2360⟩,⟨⟨Z460,Z3390,Z460,Z460⟩,⟨Z1163,Z4121,Z1163,Z1163⟩,Z1804,Z2548⟩,⟨⟨(R Z628 u69 69),Z3900,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u60 Z1384 60),(R u7 Z1965 7),Z2707⟩,⟨⟨(R u65 Z824 65),Z3971,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1514,(R (R Z2196 u59 59) u171 171),Z2824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2854,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z892,Z3993,Z892,Z892⟩,Z1546,(R u112 Z2250 112)⟩,⟨⟨(R u71 Z308 71),(R u64 Z3220 64),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1048,Z4067,Z1048,Z1048⟩,Z1707,(R Z2406 u48 48)⟩,⟨⟨Z507,Z3546,Z507,Z507⟩,⟨(R u57 Z1225 57),Z4153,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1850,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z682,Z3921,Z682,Z682⟩,Z1418,Z2023,Z2755⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2901,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z926,Z4013,Z926,Z926⟩,Z1571,(R Z2299 u173 173)⟩,⟨⟨Z368,(R u64 (R u60 Z3275 60) 64),Z368,Z368⟩,⟨(R u70 Z1095 70),Z4086,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1746,Z2427⟩,⟨⟨Z554,Z3642,Z554,Z554⟩,(R (R Z1294 u58 58) u154 154),Z1892,(R u60 Z2652 60)⟩,⟨⟨(R u71 Z726 71),Z3941,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1468,(R u57 Z2076 57),Z2783⟩⟩,⟨⟨⟨Z188,(R u122 (R u121 Z2978 121) 122),Z188,Z188⟩,⟨(R Z973 u148 148),Z4031,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1619,Z2336⟩,⟨⟨Z433,Z3353,Z433,Z433⟩,⟨(R Z1132 u151 151),Z4106,(R Z1132 u151 151),(R Z1132 u151 151)⟩,Z1780,(R (R u112 Z2487 112) u128 128)⟩,⟨⟨(R Z602 u5 5),Z3817,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1371 u89 89) u123 123),(R u70 Z1935 70),Z2679⟩,⟨⟨(R u112 Z778 112),Z3957,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1493,(R u122 Z2157 122),Z2806⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u57 Z3122 57),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1003,Z4049,Z1003,Z1003⟩,(R u1 Z1650 1),Z2365⟩,⟨⟨Z472,Z3445,Z472,Z472⟩,⟨Z1184,Z4126,Z1184,Z1184⟩,(R Z1823 u164 164),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u6 Z641 6),Z3905,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u60 Z1388 60),(R u7 Z1973 7),(R Z2722 u181 181)⟩,⟨⟨Z847,Z3977,Z847,Z847⟩,Z1519,(R (R Z2217 u105 105) u123 123),Z2834⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2858,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z897,Z3997,Z897,Z897⟩,Z1552,(R u112 Z2256 112)⟩,⟨⟨(R u71 Z312 71),(R (R Z3237 u59 59) u191 191),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1057,Z4072,Z1057,Z1057⟩,Z1720,(R u112 Z2412 112)⟩,⟨⟨Z516,Z3551,Z516,Z516⟩,⟨(R u57 Z1232 57),Z4158,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1863,Z2639⟩,⟨⟨(R u7 Z695 7),Z3927,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1427 u124 124),(R u112 Z2042 112),Z2761⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2908,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z933,Z4017,Z933,Z933⟩,Z1576,Z2304⟩,⟨⟨(R u1 Z377 1),Z3317,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1102 70),Z4091,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1752,(R u112 Z2465 112)⟩,⟨⟨Z569,Z3663,Z569,Z569⟩,(R Z1316 u89 89),(R Z1902 u69 69),(R u60 Z2658 60)⟩,⟨⟨(R u71 Z732 71),Z3945,(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R Z1479 u89 89) u125 125),(R u57 Z2083 57),Z2787⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u122 (R u121 Z2982 121) 122),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z978,Z4035,Z978,Z978⟩,Z1627,Z2348⟩,⟨⟨Z442,Z3376,Z442,Z442⟩,⟨(R u71 Z1146 71),Z4111,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1789,(R u57 Z2497 57)⟩,⟨⟨Z612,Z3825,Z612,Z612⟩,Z1375,(R u70 Z1944 70),Z2686⟩,⟨⟨(R u1 Z795 1),Z3961,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1502,(R Z2165 u105 105),Z2812⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u64 Z3160 64),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1019,Z4053,Z1019,Z1019⟩,(R u65 Z1670 65),(R u112 Z2369 112)⟩,⟨⟨Z477,Z3471,Z477,Z477⟩,⟨Z1194,Z4131,Z1194,Z1194⟩,Z1828,(R u122 Z2581 122)⟩,⟨⟨(R u6 Z651 6),Z3909,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u60 Z1393 60),(R u71 Z1988 71),(R Z2726 u181 181)⟩,⟨⟨Z856,Z3981,Z856,Z856⟩,Z1528,(R (R Z2222 u105 105) u123 123),Z2838⟩⟩⟩,⟨⟨⟨⟨Z35,Z2886,Z35,Z35⟩,⟨Z903,Z4003,Z903,Z903⟩,Z1562,Z2264⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R (R Z3260 u123 123) u125 125) u128 128),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1074 6),Z4077,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1725,(R u112 Z2416 112)⟩,⟨⟨Z525,Z3601,Z525,Z525⟩,⟨Z1269,Z4164,Z1269,Z1269⟩,(R Z1875 u5 5),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u7 Z704 7),Z3931,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1440,Z2049,Z2766⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u57 Z2923 57),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z942,Z4021,Z942,Z942⟩,Z1585,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u65 Z396 65),Z3321,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1116 7),Z4096,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1768,(R u112 Z2472 112)⟩,⟨⟨Z577,Z3690,Z577,Z577⟩,(R (R Z1344 u59 59) u155 155),(R u6 Z1912 6),(R u60 Z2662 60)⟩,⟨⟨Z751,Z3949,Z751,Z751⟩,Z1483,Z2124,Z2792⟩⟩,⟨⟨⟨(R u6 Z260 6),(R u64 (R u60 Z3071 60) 64),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z990,Z4039,Z990,Z990⟩,(R Z1636 u128 128),(R u112 Z2356 112)⟩,⟨⟨Z451,Z3384,Z451,Z451⟩,⟨(R u71 Z1153 71),Z4116,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1798,(R u57 Z2505 57)⟩,⟨⟨Z619,Z3896,Z619,Z619⟩,(R u60 Z1379 60),(R u70 Z1950 70),(R Z2695 u124 124)⟩,⟨⟨(R u1 Z804 1),Z3967,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1510,(R (R Z2191 u59 59) u171 171),Z2819⟩⟩,⟨⟨⟨(R u7 Z286 7),(R (R Z3183 u58 58) u190 190),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1032,Z4058,Z1032,Z1032⟩,Z1693,Z2393⟩,⟨⟨Z484,Z3495,Z484,Z484⟩,⟨Z1202,Z4136,Z1202,Z1202⟩,Z1834,(R u122 Z2587 122)⟩,⟨⟨(R u70 Z667 70),Z3913,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1403,(R u71 Z1997 71),Z2742⟩,⟨⟨Z866,Z3985,Z866,Z866⟩,Z1534,Z2227,Z2843⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438093 ok2438093)
