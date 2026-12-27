import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s1835083 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 46734412161093) (lf 1769656) (lf 141841429446674)) (node (lf 50031738707987) (lf 102762974726248130400632900) (lf 3375445) (lf 50031738707987)) (node (lf 1053944579064422562) (lf 123709890977949) (lf 1376296) (lf 1053944579064422562)) (node (lf 12416639129) (lf 15638012073) (lf 131955623329876) (lf 12416639129))) (node (node (lf 1695919) (lf 1035945575865442498) (lf 1720439936224313406) (lf 1695919)) (node (lf 10671579287) (lf 47834326425623) (lf 3408231) (lf 10671579287)) (node (lf 16040452263) (lf 123710025195735) (lf 131953475846196) (lf 16040452263)) (node (lf 103916399665325) (lf 1135037413930401964) (lf 131956428636256) (lf 103916399665325))) (node (node (lf 117110136316053) (lf 13758980293) (lf 3383707) (lf 117110136316053)) (node (lf 6644129827) (lf 48934106505241) (lf 3391869) (lf 6644129827)) (node (lf 93091568007182266614972436) (lf 123709890961569) (lf 116560715481146) (lf 93091568007182266614972436)) (node (lf 4228341807) (lf 1974385) (lf 4228341807) (lf 4228341807))) (node (node (lf 963870386017198226) (lf 8781650092566125297862) (lf 3506485) (lf 963870386017198226)) (node (lf 56628540153895) (lf 12765570287955625001034) (lf 119856968712216) (lf 56628540153895)) (node (lf 104465886920854) (lf 108203214782563847118798886) (lf 138551351017536) (lf 104465886920854)) (node (lf 106115557171377) (lf 811091) (lf 106115557171377) (lf 106115557171377)))) (node (node (node (lf 40134926082057) (lf 954875284611965122) (lf 2072811) (lf 40134926082057)) (node (lf 10805813403) (lf 102762974726246480931749908) (lf 3539285) (lf 10805813403)) (node (lf 15906250925) (lf 123709890928845) (lf 138549740404776) (lf 15906250925)) (node (lf 12953526441) (lf 1941613) (lf 1753174) (lf 12953526441))) (node (node (lf 82814444134824463330082835) (lf 128106595147973) (lf 925793) (lf 82814444134824463330082835)) (node (lf 14966841503) (lf 103367511432038939215052822) (lf 3539303) (lf 14966841503)) (node (lf 132504104607913) (lf 123710025162911) (lf 109963377180726) (lf 132504104607913)) (node (lf 139101174472885) (lf 62129856929871) (lf 1966192) (lf 139101174472885))) (node (node (lf 954862087519248530) (lf 15906480325) (lf 3162383) (lf 954862087519248530)) (node (lf 1351717) (lf 123709622509781) (lf 3383707) (lf 1351717)) (node (lf 103366442524836) (lf 1013431976714764448) (lf 126456320278586) (lf 103366442524836)) (node (lf 106115691372719) (lf 132507057856689) (lf 106115691372719) (lf 106115691372719))) (node (node (lf 84628054252196339615170568) (lf 132506252353743) (lf 3424567) (lf 84628054252196339615170568)) (node (lf 127005875298467) (lf 999920078253801626) (lf 128653061865496) (lf 127005875298467)) (node (lf 35737953558569) (lf 130857454854310) (lf 123158724870216) (lf 35737953558569)) (node (lf 869299194305118384) (lf 8389566549) (lf 869299194305118384) (lf 869299194305118384)))) (node (node (node (lf 147339658756124) (lf 116561924391109) (lf 1925307) (lf 147339658756124)) (node (lf 12684894365) (lf 119311307415701) (lf 3473751) (lf 12684894365)) (node (lf 8707709976289488486564) (lf 139103053717709) (lf 109963242962996) (lf 8707709976289488486564)) (node (lf 11584834534455804051482) (lf 68726792478765) (lf 138552827412566) (lf 11584834534455804051482))) (node (node (lf 1220629) (lf 8560262142083443753096) (lf 3162371) (lf 1220629)) (node (lf 123705863954589) (lf 118761685827734) (lf 3424627) (lf 123705863954589)) (node (lf 3959857203) (lf 1008928926708973726) (lf 123157516910646) (lf 3959857203)) (node (lf 139100905971869) (lf 7449927727) (lf 138553901154406) (lf 139100905971869))) (node (node (lf 47832447000599) (lf 14027448523) (lf 3375385) (lf 47832447000599)) (node (lf 99517413499043) (lf 14564384921) (lf 92369177608216) (lf 99517413499043)) (node (lf 93696104730989123407855654) (lf 6913024067) (lf 116561118134336) (lf 93696104730989123407855654)) (node (lf 864796144299262110) (lf 1085498367919390896) (lf 864796144299262110) (lf 864796144299262110))) (node (node (lf 101715631349909) (lf 1080978823360118984) (lf 3359035) (lf 101715631349909)) (node (lf 128104447402149) (lf 51133398294605) (lf 100066832859176) (lf 128104447402149)) (node (lf 35737953542169) (lf 62129454243913) (lf 131954818023496) (lf 35737953542169)) (node (lf 869298094524989600) (lf 974935) (lf 869298094524989600) (lf 869298094524989600)))) (node (node (node (lf 13691617436) (lf 127008023109831) (lf 8389501021) (lf 13691617436)) (node (lf 10805829787) (lf 118761551593620) (lf 3391835) (lf 10805829787)) (node (lf 12819243183) (lf 6510338139) (lf 123157382692916) (lf 12819243183)) (node (lf 33539064504365) (lf 139104396091565) (lf 131956025983066) (lf 33539064504365))) (node (node (lf 46732801155093) (lf 1053955576194228418) (lf 3326211) (lf 46732801155093)) (node (lf 864779649745649816) (lf 48934106603593) (lf 3252619) (lf 864779649745649816)) (node (lf 1482805) (lf 123710025179345) (lf 131953610063926) (lf 1482805)) (node (lf 35738356244535) (lf 132507192058031) (lf 35738356244535) (lf 35738356244535))) (node (node (lf 118209782145171) (lf 16040714443) (lf 3244331) (lf 118209782145171)) (node (lf 98967590600869) (lf 15101272265) (lf 105563317338136) (lf 98967590600869)) (node (lf 93696104730988573316399126) (lf 13060772241828601151522) (lf 1572928) (lf 93696104730988573316399126)) (node (lf 106115691421873) (lf 958563) (lf 106115691421873) (lf 106115691421873))) (node (node (lf 7969822190145161560200) (lf 5704933395) (lf 3342661) (lf 7969822190145161560200)) (node (lf 8560118009301034123400) (lf 68725987057749) (lf 116559507521576) (lf 8560118009301034123400)) (node (lf 12416639157) (lf 15638257865) (lf 123159530176596) (lf 12416639157)) (node (lf 13624713411) (lf 7986667575) (lf 13624713411) (lf 13624713411))))) (node (node (node (node (lf 1335443) (lf 1459208065542299714) (lf 15571026104) (lf 1335443)) (node (lf 837756402579759250) (lf 102762089264516544363790356) (lf 3391829) (lf 837756402579759250)) (node (lf 3020251173) (lf 121510733455565) (lf 126455112319016) (lf 3020251173)) (node (lf 12953526453) (lf 1080992019110232232) (lf 138552693194836) (lf 12953526453))) (node (node (lf 13825851550) (lf 1646665) (lf 1024113) (lf 13825851550)) (node (lf 12819095707) (lf 103367511432038939215151174) (lf 3424615) (lf 12819095707)) (node (lf 16040583343) (lf 123710025195727) (lf 138550545711156) (lf 16040583343)) (node (lf 103916399665309) (lf 1957999) (lf 138553498501216) (lf 103916399665309))) (node (node (lf 117110136348821) (lf 14832738507) (lf 3178765) (lf 117110136348821)) (node (lf 11208532131) (lf 53332287332425) (lf 3416479) (lf 11208532131)) (node (lf 93091568025196665124454420) (lf 123709622460577) (lf 117660227125306) (lf 93091568025196665124454420)) (node (lf 4228341791) (lf 132507192107217) (lf 4228341791) (lf 4228341791))) (node (node (lf 963870386419851410) (lf 62127843434569) (lf 3522869) (lf 963870386419851410)) (node (lf 127005875314855) (lf 12765570287955625000986) (lf 123155503644696) (lf 127005875314855)) (node (lf 1515577) (lf 108203214755541699262988326) (lf 116561655005256) (lf 1515577)) (node (lf 106115557171361) (lf 811059) (lf 106115557171361) (lf 106115557171361)))) (node (node (node (lf 11275534473) (lf 112163609419970) (lf 2072795) (lf 11275534473)) (node (lf 10537361557) (lf 102762974726248130400518164) (lf 3359063) (lf 10537361557)) (node (lf 12684992677) (lf 139103322218709) (lf 100067638165556) (lf 12684992677)) (node (lf 12953526425) (lf 68727060930667) (lf 126458199326806) (lf 12953526425))) (node (node (lf 10134659219) (lf 128107132035269) (lf 925761) (lf 10134659219)) (node (lf 8191210140627843104918) (lf 122610110881991) (lf 3482023) (lf 8191210140627843104918)) (node (lf 864788446912544936) (lf 122610245099727) (lf 116560447045686) (lf 864788446912544936)) (node (lf 139101174472877) (lf 7584211047) (lf 2064508) (lf 139101174472877))) (node (node (lf 1237015) (lf 8707854109071898132676) (lf 3211535) (lf 1237015)) (node (lf 29139809902627) (lf 14564384981) (lf 3408255) (lf 29139809902627)) (node (lf 103366442524820) (lf 1013431976714698912) (lf 128655343566906) (lf 103366442524820)) (node (lf 106115691372703) (lf 132506789224625) (lf 106115691372703) (lf 106115691372703))) (node (node (lf 84628054252200188107194376) (lf 132506252353741) (lf 3473719) (lf 84628054252200188107194376)) (node (lf 819750800968704162) (lf 1810525) (lf 131951596797976) (lf 819750800968704162)) (node (lf 35737953558553) (lf 127558852591782) (lf 1638472) (lf 35737953558553)) (node (lf 869299194305118368) (lf 8389566517) (lf 869299194305118368) (lf 869299194305118368)))) (node (node (node (lf 1417373) (lf 1630279) (lf 1794235) (lf 1417373)) (node (lf 14832378013) (lf 121510330671253) (lf 3490135) (lf 14832378013)) (node (lf 3154468903) (lf 8265136760400524181660) (lf 116560312827956) (lf 3154468903)) (node (lf 855787295844155546) (lf 132507057873101) (lf 123159932829786) (lf 855787295844155546))) (node (node (lf 29138736029715) (lf 58829979623499) (lf 3195139) (lf 29138736029715)) (node (lf 123708011454623) (lf 122060220711062) (lf 3473779) (lf 123708011454623)) (node (lf 3557187603) (lf 1008928926440472734) (lf 1490998) (lf 3557187603)) (node (lf 9298023808194401632412) (lf 132507192090855) (lf 131957099724906) (lf 9298023808194401632412))) (node (node (lf 47832446984211) (lf 14027448519) (lf 3490073) (lf 47832446984211)) (node (lf 94569275629730) (lf 15101272277) (lf 98966247473176) (lf 94569275629730)) (node (lf 93696104730989123407855638) (lf 6913024035) (lf 117660629778496) (lf 93696104730989123407855638)) (node (lf 860289795624386718) (lf 1085498367650955440) (lf 860289795624386718) (lf 860289795624386718))) (node (node (lf 119307817394325) (lf 5839167571) (lf 3391803) (lf 119307817394325)) (node (lf 128104984289445) (lf 68725718605909) (lf 102265856147496) (lf 128104984289445)) (node (lf 31339638497305) (lf 62129454243881) (lf 138551887888456) (lf 31339638497305)) (node (lf 4765294659) (lf 974903) (lf 4765294659) (lf 4765294659)))) (node (node (node (lf 148439304618014) (lf 963883583378350274) (lf 14020088509751603462204) (lf 148439304618014)) (node (lf 10805829783) (lf 120960574849172) (lf 3514795) (lf 10805829783)) (node (lf 16040468655) (lf 6510338135) (lf 1474612) (lf 16040468655)) (node (lf 33539064504349) (lf 1135039063399416012) (lf 1835104) (lf 33539064504349))) (node (node (lf 46732801187861) (lf 1679437) (lf 3416479) (lf 46732801187861)) (node (lf 1008894837821505688) (lf 48934106603545) (lf 3449251) (lf 1008894837821505688)) (node (lf 33538661834773) (lf 123710025179297) (lf 138550679928886) (lf 33538661834773)) (node (lf 4362592315) (lf 1080995317913796814) (lf 4362592315) (lf 4362592315))) (node (node (lf 118209782210711) (lf 14966972615) (lf 3375413) (lf 118209782210711)) (node (lf 1368103) (lf 15101272217) (lf 109961363914776) (lf 1368103)) (node (lf 104465954168998) (lf 1892455) (lf 126456722931776) (lf 104465954168998)) (node (lf 106115691421857) (lf 958547) (lf 106115691421857) (lf 106115691421857))) (node (node (lf 1269787) (lf 6107619411) (lf 3408201) (lf 1269787)) (node (lf 8560118009301034107016) (lf 68725718556749) (lf 117659019165736) (lf 8560118009301034107016)) (node (lf 106115288719513) (lf 15638257833) (lf 1736788) (lf 106115288719513)) (node (lf 13624729795) (lf 15638143161) (lf 13624729795) (lf 13624729795))))) (node (node (node (node (lf 1597587) (lf 117111478853827) (lf 15571026104) (lf 1597587)) (node (lf 1946378261) (lf 102762974726248130400632852) (lf 3424597) (lf 1946378261)) (node (lf 11879686309) (lf 139103053766869) (lf 128654135607336) (lf 11879686309)) (node (lf 12416622761) (lf 61030211084363) (lf 119861129461846) (lf 12416622761))) (node (node (lf 1812111379) (lf 40136939708425) (lf 1024097) (lf 1812111379)) (node (lf 12819095703) (lf 103367511432038939215151126) (lf 3457383) (lf 12819095703)) (node (lf 132504104607919) (lf 123710025195679) (lf 102266795671606) (lf 132504104607919)) (node (lf 106115557138605) (lf 62129856929895) (lf 1884262) (lf 106115557138605))) (node (node (lf 810733705035423890) (lf 14027432133) (lf 3195149) (lf 810733705035423890)) (node (lf 11476983971) (lf 53332287332377) (lf 3441021) (lf 11476983971)) (node (lf 103916265447573) (lf 1013431976714764496) (lf 123157785346106) (lf 103916265447573)) (node (lf 106115691405495) (lf 132507192074417) (lf 106115691405495) (lf 106115691405495))) (node (node (lf 1253401) (lf 62127843418185) (lf 3359031) (lf 1253401)) (node (lf 100617059360931) (lf 14967087323) (lf 1245208) (lf 100617059360931)) (node (lf 31339772813353) (lf 108203214782563297027211302) (lf 117661166649416) (lf 31339772813353)) (node (lf 106115557105825) (lf 679987) (lf 106115557105825) (lf 106115557105825)))) (node (node (node (lf 13423018121) (lf 116561655931074) (lf 2072763) (lf 13423018121)) (node (lf 12684861595) (lf 121510599237829) (lf 3408215) (lf 12684861595)) (node (lf 15906218149) (lf 139103322218701) (lf 102266661453876) (lf 15906218149)) (node (lf 12416524441) (lf 62129722712141) (lf 128657222615126) (lf 12416524441))) (node (node (lf 10403094675) (lf 128107668906181) (lf 794689) (lf 10403094675)) (node (lf 1318945) (lf 122060287959238) (lf 3359091) (lf 1318945)) (node (lf 1080961229026328744) (lf 122610245099679) (lf 117659958689846) (lf 1080961229026328744)) (node (lf 139101174472861) (lf 7449960551) (lf 128658296356966) (lf 139101174472861))) (node (node (lf 30238247673875) (lf 7449731147) (lf 3490067) (lf 30238247673875)) (node (lf 29140078370853) (lf 15101272279) (lf 3441023) (lf 29140078370853)) (node (lf 101167217803412) (lf 1013430876934635680) (lf 138550948364346) (lf 101167217803412)) (node (lf 864796144299327662) (lf 1085498367919587536) (lf 864796144299327662) (lf 864796144299327662))) (node (node (lf 101715094462613) (lf 132506252353737) (lf 3506487) (lf 101715094462613)) (node (lf 1035923583082487970) (lf 53332555817045) (lf 138548666662936) (lf 1035923583082487970)) (node (lf 31339772715033) (lf 130857387475110) (lf 126457259802696) (lf 31339772715033)) (node (lf 869299194305052832) (lf 7852433461) (lf 869299194305052832) (lf 869299194305052832)))) (node (node (node (lf 1679517) (lf 47834058006599) (lf 138554170359994) (lf 1679517)) (node (lf 12684861589) (lf 120960776315076) (lf 3539287) (lf 12684861589)) (node (lf 7449468971) (lf 1826911) (lf 117659824472116) (lf 7449468971)) (node (lf 1548349) (lf 132507057873069) (lf 1785946) (lf 1548349))) (node (node (lf 46730922074131) (lf 58829979639883) (lf 3219847) (lf 46730922074131)) (node (lf 123708011454621) (lf 1777753) (lf 3506547) (lf 123708011454621)) (node (lf 3959873587) (lf 1004422578034032798) (lf 126456051843126) (lf 3959873587)) (node (lf 9298010295745849426076) (lf 132507192090799) (lf 138554169589866) (lf 9298010295745849426076))) (node (node (lf 47832447049751) (lf 14966989007) (lf 3522841) (lf 47832447049751)) (node (lf 98967322140834) (lf 14564368585) (lf 100065759117336) (lf 98967322140834)) (node (lf 93696104703966975552176150) (lf 7181459523) (lf 119859653066816) (lf 93696104703966975552176150)) (node (lf 1581121) (lf 1085497268139327664) (lf 1581121) (lf 1581121))) (node (node (lf 7969822186296669536392) (lf 6107603027) (lf 3350935) (lf 7969822186296669536392)) (node (lf 128105521160357) (lf 51133398294557) (lf 105564391079976) (lf 128105521160357)) (node (lf 35737953443865) (lf 57731273269289) (lf 117661971955796) (lf 35737953443865)) (node (lf 5033730115) (lf 7986798679) (lf 5033730115) (lf 5033730115)))) (node (node (node (lf 1433759) (lf 1035941177416278210) (lf 16980484285) (lf 1433759)) (node (lf 12819112095) (lf 1761367) (lf 3342691) (lf 12819112095)) (node (lf 12819226795) (lf 52232909938767) (lf 126455917625396) (lf 12819226795)) (node (lf 68723570860085) (lf 1135039063399415980) (lf 126458870415456) (lf 68723570860085))) (node (node (lf 10182836931263069331474) (lf 6241755205) (lf 3514795) (lf 10182836931263069331474)) (node (lf 2885984291) (lf 53332287348809) (lf 3187075) (lf 2885984291)) (node (lf 93091568025198314593337380) (lf 123710025113761) (lf 105565599039546) (lf 93091568025198314593337380)) (node (lf 4362592311) (lf 1080995317913796782) (lf 4362592311) (lf 4362592311))) (node (node (lf 819742003801809042) (lf 16040714439) (lf 3391797) (lf 819742003801809042)) (node (lf 56627600613411) (lf 14564270233) (lf 116558433779736) (lf 56627600613411)) (node (lf 104465954168982) (lf 61029808365607) (lf 128655746220096) (lf 104465954168982)) (node (lf 106115691389089) (lf 958515) (lf 106115691389089) (lf 106115691389089))) (node (node (lf 50031738724379) (lf 6107586627) (lf 3375437) (lf 50031738724379)) (node (lf 58827831877675) (lf 123709890978005) (lf 119858042454056) (lf 58827831877675)) (node (lf 12953526455) (lf 16175145161) (lf 126458065109076) (lf 12953526455)) (node (lf 1613893) (lf 1900760) (lf 1613893) (lf 1613893))))) (node (node (node (node (lf 1597603) (lf 117111747289283) (lf 15571026104) (lf 1597603)) (node (lf 6241361947) (lf 102762974708232082422267924) (lf 3490133) (lf 6241361947)) (node (lf 12685025453) (lf 121510733455517) (lf 131952670539816) (lf 12685025453)) (node (lf 12416622745) (lf 61030076801099) (lf 123159664394326) (lf 12416622745))) (node (node (lf 3422724115) (lf 99135754527523827993837576) (lf 1024065) (lf 3422724115)) (node (lf 14966579351) (lf 103367511405016791359471638) (lf 3506535) (lf 14966579351)) (node (lf 132504104607917) (lf 123710025162959) (lf 105565330604086) (lf 132504104607917)) (node (lf 106115557138589) (lf 7584211051) (lf 1917034) (lf 106115557138589))) (node (node (lf 954848893111279762) (lf 14832738501) (lf 3244301) (lf 954848893111279762)) (node (lf 93469629776035) (lf 48933972287513) (lf 3359103) (lf 93469629776035)) (node (lf 101716973625493) (lf 8302034753247350751392) (lf 1523770) (lf 101716973625493)) (node (lf 106115691405487) (lf 132507057856721) (lf 106115691405487) (lf 106115691405487))) (node (node (lf 84628054252200188107210772) (lf 132505178595533) (lf 3408183) (lf 84628054252200188107210772)) (node (lf 127005338427555) (lf 14967070875) (lf 126454038577176) (lf 127005338427555)) (node (lf 31339772813337) (lf 130857454854342) (lf 119860189937736) (lf 31339772813337)) (node (lf 106115288670369) (lf 13651122103079349665842) (lf 106115288670369) (lf 106115288670369)))) (node (node (node (lf 13423149193) (lf 116561924366530) (lf 1925339) (lf 13423149193)) (node (lf 10805813397) (lf 121510599237781) (lf 3424599) (lf 10805813397)) (node (lf 15906349229) (lf 139103322218653) (lf 105565196386356) (lf 15906349229)) (node (lf 11584834534455804051498) (lf 68726792478797) (lf 131955757547606) (lf 11584834534455804051498))) (node (node (lf 10403111059) (lf 8560262142083443769480) (lf 8389402689) (lf 10403111059)) (node (lf 106113677910173) (lf 122060287959190) (lf 3391859) (lf 106113677910173)) (node (lf 3691421747) (lf 1008928926708973774) (lf 119858981978166) (lf 3691421747)) (node (lf 139100905971885) (lf 7449927759) (lf 131956831289446) (lf 139100905971885))) (node (node (lf 47830433718291) (lf 100949364644900102929465414) (lf 3178773) (lf 47830433718291)) (node (lf 1315075283132653602) (lf 14564384969) (lf 3473791) (lf 1315075283132653602)) (node (lf 103366241058964) (lf 7181492323) (lf 109964048269376) (lf 103366241058964)) (node (lf 864796144299327646) (lf 1085498367919587504) (lf 864796144299327646) (lf 864796144299327646))) (node (node (lf 119307280507029) (lf 1008921229322191048) (lf 3522871) (lf 119307280507029)) (node (lf 1035927981531652258) (lf 53332555816989) (lf 98967321215016) (lf 1035927981531652258)) (node (lf 35737953542185) (lf 1908841) (lf 128656283091016) (lf 35737953542185)) (node (lf 869299194036617376) (lf 974951) (lf 869299194036617376) (lf 869299194036617376)))) (node (node (node (lf 1679533) (lf 56630687899719) (lf 2072701) (lf 1679533)) (node (lf 14832345237) (lf 120960776315028) (lf 3359067) (lf 14832345237)) (node (lf 11879702695) (lf 53332690034775) (lf 119858847760436) (lf 11879702695)) (node (lf 35738222026805) (lf 139104396091597) (lf 126458467762266) (lf 35738222026805))) (node (node (lf 46731190542357) (lf 129207314784459) (lf 3227907) (lf 46731190542357)) (node (lf 123708011454617) (lf 53332287348821) (lf 3539315) (lf 123708011454617)) (node (lf 3691405347) (lf 1843297) (lf 128655075131446) (lf 3691405347)) (node (lf 1564735) (lf 132507192058063) (lf 138554572243056) (lf 1564735))) (node (node (lf 100615582834835) (lf 13893198023) (lf 3178789) (lf 100615582834835)) (node (lf 98967590576290) (lf 14564368537) (lf 102264782405656) (lf 98967590576290)) (node (lf 93696104730989123407757334) (lf 7181459491) (lf 123158187999296) (lf 93696104730989123407757334)) (node (lf 106115691421881) (lf 974965) (lf 106115691421881) (lf 106115691421881))) (node (node (lf 7969822190145161576584) (lf 5704933443) (lf 3547567) (lf 7969822190145161576584)) (node (lf 8560118005452542083208) (lf 68725718605901) (lf 109962437656616) (lf 8560118005452542083208)) (node (lf 106115288719541) (lf 16175145191) (lf 119860995244116) (lf 106115288719541)) (node (lf 13356277955) (lf 7986798647) (lf 13356277955) (lf 13356277955)))) (node (node (node (lf 1695903) (lf 1035945575462789314) (lf 139104060407996) (lf 1695903)) (node (lf 14966595743) (lf 52232641470487) (lf 3359079) (lf 14966595743)) (node (lf 12819226791) (lf 6376087639) (lf 128654940913716) (lf 12819226791)) (node (lf 106115557187765) (lf 1080994218401956012) (lf 128657893703776) (lf 106115557187765))) (node (node (lf 117110136283283) (lf 100344827939109294114947140) (lf 3547567) (lf 117110136283283)) (node (lf 3422871587) (lf 53332287348761) (lf 3219847) (lf 3422871587)) (node (lf 93091568025198314593337364) (lf 123709890961617) (lf 109963645616186) (lf 93091568025198314593337364)) (node (lf 4228341815) (lf 1080995317913600174) (lf 4228341815) (lf 4228341815))) (node (node (lf 963857191877664914) (lf 16040845519) (lf 3424565) (lf 963857191877664914)) (node (lf 56628003282983) (lf 8265118743802991411352) (lf 117657945423896) (lf 56628003282983)) (node (lf 101167352037526) (lf 108203214782563847118798918) (lf 131954281152576) (lf 101167352037526)) (node (lf 106115691323553) (lf 974931) (lf 106115691323553) (lf 106115691323553))) (node (node (lf 50031738740763) (lf 1744981) (lf 3539279) (lf 50031738740763)) (node (lf 10994736874783114616866) (lf 123709890977997) (lf 123156577386536) (lf 10994736874783114616866)) (node (lf 12416639145) (lf 16175145129) (lf 128657088397396) (lf 12416639145)) (node (lf 46734143692867) (lf 1900728) (lf 46734143692867) (lf 46734143692867))))))
set_option maxRecDepth 524288 in
private def p1835083 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xc7c22046c186fa1012352c2db0d491afe0a681d7029d17562378154887709d401c85d4874b0e941a7843a8d7b06f40a846bb859a179a35cc18d08011a5e34b80688b7b085c1a785bc8d6f0fe42e046b58702100a222c2b704e6122c222860e8c1b0fd430645bd874a16f2359c2c9052d0e8600a801307411ac61fa82a70ba60d8a357c37d046106c60d781b100311ab623783e68d5709cc15d8039090e0a1a354c26d045d08860fb8220813f027c05c46a782f2056a2eac3ed033a0bcc07bc13f0baa0a12071c0e302fe03da099c033026604fa2dfc34f0b7d1a9605b80788d470ac412d85f28d430b4c2e743c7878e0d3234fc31f0b1105ee05b817b00f11a7609381ec8d3709d41714699824e0f4207fc0bd020603fa34bc45509291a5623b82e08c1710f423e417182e2182a349c64505320c24177469185fa0a5a347c2d308011a3618582968d17038425b468983f20904105468782e6182a342c273054511d616e847485df07dc114820a80fb0bbc03e82e28b73012c03440e581ca056a0e1c08b005a01120e0c1c3038216e2332c1350cc91a0e16b84008d03032c221467f894a10e213cc59d075a167a13bc27704f210ca33ec1c90045186e243861a8cf70b442e346798656008a33bc2cf08f119d62d483a70b4d19c60dd85588333062c338413d8332033409e419b84e60a9201dc131033600ec09f467387660d9a338c2d108010e1e1c382e08c1f0b14307466f8812169a336c3190b2919ae16583fc84fb09f423d40dd81be03742dd44b181c212c2334c6690af20ae42b44669856e0af42b14667842e18ea203c18b080d19960df81528c9f122c29c464386ee169221ac1c3038210d230ac2d70b8f0604200459385ae130a23cc37907f9080e101800108f11326098847a8987062c20044bb87e2162225cc4b90b260c7c2c344b986320c6c2c244b7826a054225ac051055112ce04f80ba81cf039c1b644b1869e0fbc30a438b837606fc2934331871616a2197c331003e0cba256c0a700bd05a60b484f102d613420b4c17502d213521c5c38b0b4d127627080510a5d126e14c8097052900fe001803e8933005404142a18542055201fc03f092f05340a5810b01a511d61bc8402800311d40004437897210da226c4bb089911ee261847a8927130c24c4473898611ca223c4c9088d11de264849688ab11dc22a4029893600a223fc49b09250f9e25b83e688fb12d41f3444d89620f9a223c4ad07cd10e625983e686b312741ac424f88fe093a11fc47d047d00a622680288023111c00840018872000221bc437000112f61fc864e88af0fac2e344318482190a067c001019e10c425e84568cc702d40f84661884a15e222fc4bb08bd112604481ea872b0e4c1ca80188037112400d4633842e18ca32fc31f04f60a8a32ec34307a910ce21980008cb700c409f465985ba101a32bc05109b9195604c8089017515de0f781e9012202ea1cec27b0aed0e6e1cd80170739194e09a81bf032119461f983f10a5918e61f8858a873f0054009839e839f0f741ed83d700a218e432741cd839e00740e6464f80a20b04153430d861a0c3c00c464d829a052404a80468c9705a409a81b902a112be1bf861c88f712bc1f3422788f6089a1afc3f701c218fc1af4649859e0a2a323c131025e1492322c2cb052d112625e84488c8707e411c462387ce188c15146418a360fb42bd413d826204f231dc3f50c7518fe25581508c7b04bc2e0448589761212237c47708dd18ee151835f0ba712942484487890e174c09f46398c4a054a31bc62b02a518d60be81ee8c670d3c1af463185a217f2317c039028118b60708360887703841f38361087612ba315c4cd08d312ec2344629899a128e25d84a28c4f06fc21046258926126c2364623891a130c25745f98bf2186a245c3f9091518861f6861089170144152444189020fe4028844109160a9230fc273050118760c283fe8c3709cc1424619875a0d7a30bc179029118561d68360897f05dc0f8446586ee0ffa228c46509921142112c2a7044a01a2219c4bf086510d621a801a8c270c541a5461184e6183e01c82848c1b085c151460b807204fa304c1f90482083a2ebc1ad0bad0826123820887730d9c1b583b901d5181e2cd82cd0b1118163028569059a1592302c2cf05b2161a301c247041d18061dc83d28bff06a40a545fd830e10022fdc18707fd123e25d848e8bf3111415145f78992122a2fac21706bd17ce0fb821c8bcb0e5c2f245f1838a05722f7c25d07a517b608f80228bd70ddc1fe45e982f210022f3c18308011176261845c8bcb0e6400c44538936114a145c37d07f90a0e14183db0515178e0d4817703d517860bc815c8bbf0dec2eec18907fd130626184c08bb70b341fe45d98596100221dc43b0941118e0bb815c85670cb4159443f887e118a2ebc1ab003110f621e84868bab121c2e9c49b08c111ee23d84838986120a263c4c9098d17460be83fe88e3110423845cf82fa10022e6c421091e12ec26645cb83060ffa2e4c17902bd171e098819d0279127e264849e8b8b069400c45c385960aba255c46b094b12ac25245bb8b7600022e0c05102a5112e0708150888b122c2208480886b112c0088435088916fe1d28360888700040088431097a110a2dec3f506bd16ee00d8433097e112a2dcc44b0035) (ReplayFast.packedGroup 6 0x6dc1b7802f062a173c11682cb06ee09e42d5402f81060df41bf83770d121b2c2e782e9052200ba114c22905cd16fe0bf8400893316ac1ddc4270ab1020e00f808284df028c010801d08620ba4120829704de0b4c39a42e783ee086a017c64505ae0fec0af802f00bd09be051801d04820a5c08c812300420b4c0e8c3d1022308ac122826e81ab035408840e784e618ea06cc2c30b0d02a607085be8147104c20580d9023a039c30480a901460b9c0a3802304c20df41bc83ba8153036430482e90152074c0e88499045a173a24cc0d90c120ba405481d103a6011418a811d0422008c00b832b0646097c39a817d0e5a0dfc1bb83d10b9e034c39981d9056a0524199c3330cc2160a199c74f0a9a15cc2c885b10a4604c4155c2170e350aa639d85aa848300b43aa40d9823e048c00e811d01ce102c1b682410552072415583150e6a0c8406c822d080207760ee834c81b31cd41c1818908020b6c39d80d88557047430482e9028e08b43ab42a988161cc2120c123023204741e8420f87de16920a3c20d0422001424c411d8456091410840f5802a005c0d940e7845207dc1064045882609040418045004503662b985b50b6216442db84ed0a76014415440c78556086a041c0a901460ba42078430808b103c08e811f041e000c041822d018e0e0414b8401028e03640098701008a06040e6408381ce090421881190246007410780070006082c00a824501060ba42f683d1070603d420082cb05a60cca073c1230eba08a4073475d848210c4091801d041e001c001820b002a005c2f6808305d2039c10d82ab052e0dec06c814708011d6e19885aa841f104c10747318b56108c3984757868a1cd23a0c6290961083e1208741045a001c10786090bda005c3ab81cd0702179c06c475987de0fcc29a47578bd20e0406c472d8e5a16aa3a0c007041917b62f680a901460ba22f6c0230bda0474063424188260904116801f00421d023aac08b01051d4e12c83d08483007c20980070006082c00a824101060ba420583230ea316ac3a7c4250b351d36212851884f318e413c474b800e082a3a4c58104e6163a3a3c1a70e8b05dc0a44743845a08a4156474183a6173c0e842f985f215ea13cc4a3099a108421282788947128c39fc5a70b1216942b583bd842e0ef239ec5a7075a169239ac73b0e6a16da39dc4230b511ce62c8831b0b451cbe39785888e6f163c18d85a08e6b10a42d1463987de18e2399c5a7069e1692398c4270abd1cbe18d859a8e5b0fa42bd42c5858a1cb426e82bf0af11cb615b82bb09c50b162c38575058a137a17cc2f90b351cae39583f907ee162a395c52d07ea14d219ec3f3067906d600a801703691ca6122824706991c9e0e481ee8543123423382a08e4b0bb4307449b8532126c022467d839619f2391c3d3079a04240954721812e011a38fc64d008e004c0694105820a04b238ec25304351c6e13983f10c45171608b812c834f069c2e2471985960ab204fc34d013e0d12183c37907fd0c0e18383030031042e08580d68e2f00ac02e42bd857a1832369c0e106ea0d8a2e9c1890da50aa610b82c107ea16f42e982a88e2b023c05c4713875a147a1cac12703e10cf60df813502b102d619e80b5072a0f42113c009044d1b3e16682ac8a1f11ec265842084430b6421384230a1e14841be826d0d82062c0c4800b044108be1be826d05b21b041a2818b0312002c357822f03ee180a229c50d026a142a033c12f04e6014401c82bb02ce1adc233846d0906114c23f828505d6019a31ec12100450e961b983a4837b05ac0de461982ce18f21dec3ef0c310eee1dd802107790e961fb83a4837b0fc40de443b826210ea243c3ed090d1aae1f686aa888b0fb4222462f87da18ba35ec3f30d7918f61fc863c8c1f0fb4307468787da1a1a25ac3f9096918661a786188b7b0dc42de468187d21a02346c3f10d9d00ee1f6803a85930b24346471188aa1222387c0c306d51c3632686f700061bb2385c00501051c2601c8167027d0a86150848a8e0f175425447058006030c3264155825e0552381c00704351c062c985e700891bfe00280448dfb173c0cc805c84431abc110822e8df7030c06945c187e60c6c15f85c10c4a12d237cc27b063e183217dc3e905f6080414041bd837a170237bc14d0056193237ac2730ccd1bce09a867e80c701e403b802b00c508c6117822104611bc61bf86ef82fe0ffa150c3f907ca0a82292c5250962152a376c15f0d960572104c0970412001402346eb8342068c00c46e9830a061c0054621857618821dfc12303a6007c1df46e78582199a372c2cb0529022617484130132022404140af8dc607ac05780188dc7049c0f446e1812a011236fc68b07f205440a980e100a2139a345c58b0a860fdc34542498492082a36ec1a903ba023c0a546db811e07b2049c0930175184e0a5814f030a034a033c2a50c26019a36cc37d05b20ff236bc2d908f11b5616c86c08da70dfc20246d1822e07ba367c27b063e0a9218bc27b062e0a9230fc2f90c3d038e1bd80e28d9b174c15346cb823e03b2364c625054d1b1e0ff84428c2702b430946c58576122a340c27505e60a12066c0cd0d011b0e04d80628c230dec201422584e60aec01c83ed0d5604fc22d84610bee114c112448780720aec2438610888309d41f682bb0c22)) (q (ReplayFast.packedGroup 6 0x47614e8639046e090408e83ad04e6085c28282070a6d09061d6856e846f0eb42bf422d8a8e084609a8532840f04d433f86d2840b157c29c864b0a0d06e60dc86b683f3192c25586d283db15ac0ebc5a50af609542c44091811e02440a541d18262111a05ac125076a02d20e3c46f02ad06ee1cc81ab083d06d62a281310a3105861358393005e0e4c11b82ff0495051e33e815c823b15241d6854a820f0674098818e82030384258812f09561af2073c2ff020102e60e381b481430ae4333408d875a18ea038c4ff0b3e12c4298402f805e091c0388377011a0c1417e873480e3102c0388241005d006618083410d3a006204cc4f901c214aa038c02f05fa0c141468071048e0bbc38c840f08260db42e785930bce1d3c39c80e6811b0de4108408988161cd2038c2e5005d019e29f84f70ada14a4325854e805f00bc033800503f2103c2058071011a026439a8089023a0d2a04cc08d03f2104c0028089040a081c39a82d303a20d1a046c1f9000e104c17481f706fa0dfc1bb808d028e047400e80a101da0acc0b0809906fa0ddc39687330e9e03642a685730b6216442d1853b0b06085c18d81350e3502360fc800705d20014044820701720db41bf859303ae070c14b83fb011a07ac0f78107003102e6169834880e30aa4205841300e20ddc1bf837d00ce103c0fb8007000a00bc0dd80b9042106d609281ec8173005c069836d0e660c541b780b90306193424b85e705a201bc3a7863908c60c0a05cc01506da1ccc0da822d0b9e02e2116c72d062a0ad41fd81eb09660b4419940b986da0c54200818b01ce0cb405c41bb86da07dc0038005040e0dfc0eb81bb0b9e05f430a82cb095a05720ebc1a703061b8c069814883770ddc18a81bb05ae0b2c07341bb86ee0c5414b8401031610c409280e7065a075a073c759045902e637e82b080e3102c0338325081e00bc1bb832106fe0df418a8007000a0dbc20980710422005c06980b907f60b6c19d864d036a097c07340b984221ca405c80e680e30ddc31c837d000a0dbc169829700e20d341e58431077616d42b985b10b2206ec1d685af0c6502e605b85e70b9e0aaa038c005052e1004047870100e202e2155c453055510c604a870081cf1ccc1dd85b50ae6160c2d880e70b210efe1a28565058e137a1a2c2b90576136a155c2ab065715ac2bd82c709c90aae39687330ad615ec2c482ab0b490c0e2da85b1075a16fa073c3ad01cd0b9e181854684bf0c8c0f681250045039e10b82b901cd0956139860c8457095412f83d080cf104c03342218b520876214859a841b14cc3168500829b0fec16d864c8223129425840678816083403383770e69019e1068067005e08841be81110d120054123814d036a087416b83fb06da08ac0f5421d852e103c1b685cf0e02164c3ac802d043a0ba418a822d8e9e0b9a0a6c37d0222005c1bf836d0306100414882d70596053437d86a70e9e15342d885730a1214ec2b0859109da168c10b8135065508ae259865505d1088639a820d841a0ddc154420d80ce0b4c34883bf06de0aa41be81110d1200541228345069a10c418a840f0c721004038809f0d42079c1e883a30946133403a842080cf08341be87350a4a08341bc837d045a0474301872d03fa17042c5863904560d3419180b70b9e10040b182210b0614ec2b080670b21088622982210846151c2c0858f09d6067435542e78ac20b9a2e0c20d06fa1cc2292c20d06fa1cc411685e6843b070c10e82e888630c84292425185d20d141288430865705b42e0421d865a0cac38b821d05610746138801f04aa0742334c2db0bcd0366334856501b215d2338c14f0292061c023464b81c2192a323c25b0439162e19087428143029c05082e881330c941748099069511262c5848b09cd023604684488c57150c29685530372028a314c5290c1a14d204ac0950db5114e32384528b7f15cc2d885910ac217d42d7c629084115862a681bf0a7501d629981bf0a8d00fe03c803f0d8601d2115c22d04560d12292c2e9068e02640e845238ce2151a0ddc54d037615821dfc2fd0c050e9e00180d2860706e42ac426f84de0eac1d385ac84df16bc1d685b2805f104c01741d78cf21c62088c37d04150406180801881ab150c02884d680cf148c03384ec805f103c017826f060a0bf41df8111005e091c137828d060a0c0c17e820b000e1cd4080837f06da049c20085e703ae03521b6c1230b4610b42b04123884e10942ab4111805e091c177826f051a0c1418182fd0042048c08f811902221494102836d0b7e1a6439a45bf839a0f442df83828a4b00bc13782fd048e0c1410583bf86fa1cd2137c40b005e0906123821106fa0aa2114c6eb029d00be207802e83bb07742c183ed0a4507761f583e90a25074e2a4852509e5028e296868b09f500be209802e81070eb4210402f8816028c0418499005e09040e983bf0042047c1378735064208a4169836d080206240ee822b070509e61f9853284831a8439a41d184820ba2017c083036e0dbc01781d103a60084091811f023209bc1e88315064208ac328827909461334304c73d084117b6389851c85cf16d429d85230b2216c427683ad0c3218ac210427984520db2120c241052d074601784990d42028a022c177092d00be041802f03a60084091811903a100be24c80a3008a) (q (ReplayFast.packedGroup 6 0x13342428469036206820d9c421063e10c20d8c3d5050a16ac29982f302ae12742c241af8d0216aa0d0c52b0372055a095c14f04520684095410f821e053c0d781b1025709ac095410f828a011c04b841e81630e8c1bb83ff02c60ff416982b501f6176c08f85cb0786043c20685e5061e02c41a583150ca2151c1c58421099a11a419c8532821f0e24001872d074219c40ca810f0366104c21885ab084e136429385550aa20bcc18f82a108350fe61db8722873b0f541ce4339871612da0d1c1170c01064e0d18192862f0ca416682ae80d71c4403543118a620c64297400585620ab40538004803f007c38b405d859601720d3c2cb062105fe16581a70cd6100419c837b030a05fc02ec2ed00ba0c4635185c280bb0b2c002801f803e029c2f98718800b1c5c02e8297000a0c4410542ed8532126c01580050b86191c15842bf80a20fe415f831684af15ec2ca82ed0b3508e612b823887ab09d4139858487a716642d083170b1d0ec615a847901b10ebe1bd861c83df15d42a0852b037207bc1fc86c8854f11fc153439384aa1672173c2e70a650d7609a83f90c4502662d6858d0ade02642824353805e100a150c4c50982123c15084b486730b5c35c43238ab613642a9854f09ea0c1429341a785aa069a190c305042e0f8425e4305842e0fd4070816d00a21c1c1a1428d8e3e125a08dc18708e9045e08d811706d1096619c83fc84330864367405580aa146a12bc25904ae0d9a120c03909c904a6120856c81170dfc094404987f6012419084130115015e16c828d0216015a0efc2730d89039e134832307a6049c0ef80e70695014e029856a81af0dfc06b81290019014e18285a480930fec209804903ba146c0298546867b023c0f8433b825e0e4a0a1c03902850cce09281c90aed0a4e0b3862e84ab15142ab8531052613fa095c3d5079a046c09542318ab214cc1498500834f0e041fe41618c16183a07cc37f0bb903be266848f03d902d613985f88133085c1a14077830e196202ac12f0a65014e029840b0551014e2d2808b064a0c8c02a80530af501560c185cf0cfa056c19d86d10045014e2c4808b064601dc205872d0c720c54139809904aa123424a848f08de13342998135037e11ec210835106a60d741d783b1067a015402985ba8133102c0c1808b06460c942948023037e03bc092836f06fe026405a8161034e07c203bc37d05b209b420286e90461018e27285330916189407c404981160fec03b854706460c9418a81dd0b4a102c1f1857b00c60aa409c8049001a04e42d585890ad613940ce8255091a117434384490a01018e09c806305510a360c486b483bb102c24c407780ee169205bc37f066501de2a3840b00ed02561d5842080ef04c404583fb0c720c8c19283150272077424c857b00ee1644139847d08f611fc26582550ae60b64031828d0842173c2b0406380920df40314077864a0c8c18a873b027212642bd81dd026218e4024858904e611f423f825500ee01e61be856a80ef018c31c8273068a11f423f81ec80c70b6413685d300af002c1184049821602dc0c582db080e0dfc007806300f201dc02b8023009204940e4809488930dfc06bc18901ae174a218c553084e16420b8c55902e21392203c18b05ba1b021fdc40b0ea10ed61c086ee87270fb4384430380060c0a054c37301510d2615b8348837b0fe40de429f87ea0a7a17fc3ed0c3507e61fb81f8820305bc080401985fe00620b8c3ed02e10db61fb862c81530fdc054434987d2187a1a1c3f70da5095615c825485270fdc325425b84ea1c92128c3f30cc905de0bb85fe818f096c063420985260822117c2c50e92163c27587370c9d0896224853483df15d42a884dd01f214aa0e3c4290b51022e205808a8373195c2ba416b895612c2094c2db0665047e16d81870809022e2d5808b0e75042e16d840681f705e41ff40f9826a05ac0dc408b8ea2094404581630af60eec0be822f0306062c2ed84530e56151c29985890a3613942b58051033a0892077c405059a18e416d82d9001a0cdc077811f0b49035e09480f901f6030c08580d703e2043432e411f8af6181c29984e50ad6140413981bf042e071a077c12901f203ec06180ef0242047c1e9834303dd0d1e2a381310a3506f609a847b08ce06f2045c25107fd00b6016808b008d0cce0c68402865b10942d5430586ea1402128c40b04a10c0e02c86ec86031564172c42d0b350ace2bc842d0aa10aae0b2817309a90a7e33f85f4851b0eac2db425f85fa0b4c14a41c781c2071a128c5ab00821cea11bc2d90bcd0476212859c8083103c08e403f8082061c16b803e845b0b6c2fe41c7897a01440b681c70929081e16d85c683870ae416084dc823b16ac3a784990b4a047419b81c3023a0dfc1b78589059a1aec367840108a6084c0b187330a66151c280873d037e0d7a0e1c6070b9d0536002805c823b053408e85a4829b0bf41698593052e179c14a81c304a104761bf837d06de1cb408e837d0e7a15ac2e782b502fa0a7431c873306fe0dbc10b857b04e617d425084a708fe0a9c02586ed02be000c061814d02b3151c264851a823b01d404cc29d0c721ccc396811d013213dc2b785630a7e14a413986f3096102662fa84a10952129423784cf08420264139822d08f502662a0852b013204d40ac829f0871) (ReplayFast.packedGroup 6 0x406205800106fa0ddc1bf8593020206f40e185150087060c2f381a902960a3c02141c38b2600041be83770596179c02e41bd87ca0f8413d856709fa138429783050b2d04062c9840b00020df41bb813900ba0404296827b0a5d04061f2810083731ccc23d41978a360154299810180020ddc2d283f706fe14040b280e1020205440df840d0a8d0406000836f06ee16941bf850108d61294258866e80ef00041bb837f06de146c28085330ab21694080866e80c710243994001881610341fe82b500020b2c16982d7097201dc2ee86f10b12018c055c27b0b2901de20583fd00020b2c16984b905ae0ad41ff840d00ee05f428085470b1214cc27280ab0b29058627785170a2a142c28684d3015709ec03d407787fa0004169830080030ff41ff800105b6062c180400187fa0ffc0b18409081a102c00082cd02c205e425781830af602ac2ca85470a6609d409a807682c30ff400082cd07fe1024206840b02c205c62ca82750af50586180817d08a614cc2bd859507e6139400d8547037e166c28d85a704ae004412d81610902131c23b838708410006272840b037216241ff816307fa0ad42068547000205f4229853300520144236847f0d1a1652014c1bf0d6d00060b8856b081a0ffc0b183fd056a102c03081b90a8e006c28d857b0b12148c2ac84bb0b2a061c0988039032e04ac17f86ab0052116c0ff84710bee000422341b9881601840b883fd05be006c1ff8163081210340bc802d095e14cc0c186510e66014c2ac81b30a8e04d40de847b08ce18aa0d9c4d709be13a426d84e7026a0eb414f417187fa0ad41ff840d08160b3c36c8061097205c436c83fd059e0ffc20584b9060205f42c4851b0b3615ec29984e504ae11120d8c50509ee0ef427d40778eb21ccc173801b07ce11bc2cd81b106320c4403b859683631d64399801b089a13341738608833706fc04141878d3e1652092c01d0665037e0ae85e3013600da06ec30d03560e5206ac41f03b208aa040c1250e4d01fe0d4841e8037006c03e864100fe15ac00d85e705b2087203fc57b0c821cb4206854700360f041ed822300fe162415c80810ab2060c0d484290816166c2ca831f0b96179c33480ef09ca14041c1807b0a6605dc06a8149039204140f886dd0682011c20f8003010d0206215801a80ff190400d807f0d76087203fc01b00fb10ac2ac407b80a205b4245862504a101de22584fc803716a42bd872d0c82102c0cd859b00360df43248589097201ec03b84e480f70adc07d8533081a151c205859507b60f5c03282bf02e2123c2048465099a1cf4313401b8c821cb4205819b0b3606c4257801b05a201ec2e58183035200f420f814b0292025c39083130006005c069403d835217941e4833d0295006e2bd872d0c8212bc28081b10336166c2b582c30816095c20685470b2a0fb41ed83d907ae162416f84b900ca061c2fd846506de16940eb86f5042e123424884830926129434d82e100fa0d8c03f8081049a037c00d80dd089e07d401e82828363066c2cd86410bce01ea0cdc57b0e5a19042068547081616541ec83d7066e00b42d28409095e1cf436c856b00a602842c486070336083425286bb08d608c20d0c0130625066e2f4864083230f240f8412d83d607c408c812c831f086c38e85ee830b0a9c23e40f1826a1ab425b40ef86f60dfc0778409053a0b4c024806105b60ad414e872b0b5215ac2d284e50b4e14cc10b85bd00a21b32077c2d305b6061415a80ef0dee03c40c740ef86f60a74169863900920dfc15a85e1036e1024137819101de10820c7c29d06f60124030837f0d4e17240db804b0812063c0c8c31f0b29063e14e8639054a09bc2e6410d825e0a4a07ec2bb0d2e066a01bc091017500d61f48275058e1a0414082fb006e00d436340c186a209f2043c10d01a50046336859a800308f40c8818f010e03041018001086e183400880fd06b1064e1f882a303860d142b1417182f2060c03141578a8604d429641558c4a1a320a7c43304ee07cc1434145828a010a050c275063e0282046c31f011904ce0c184048257065c0b8857a80c716242ac80630a8d00a6098827b0102013c01981330052118208fc0e102ca04bc02883210c4a0552087c2d5051503d616c837d0d5103560c186a708c603a401540c586160b24370841e81630afc272402b892e00ac1464043883e0e642f2839700860a6c3a5861281570ddc01685cb0601023e216853c80f710b42ac402d86ee172c08f85db01f618741fe83ff056a0b4c0b1802d000e0ee4109865100f6103420582e700c207bc2ca85890772084c18f80ab091e133421083a306d2036c04740ab863e1a12047c49508de023c299407b86ee172c24c402d86ee0ff416c861d0bb6172c03d802d0e1e0ddc07d861d0b96176c1fe82d9077201ee10d871d00420fe2016c3770c3a03ec01683b880c30e741ea8574805b0ddc33983ff02c60ff4169861d01f6176c08f85cb000601841b3836b07460edc31e80db018a02c4087812b064a104c0e6802d029e065407a8239015601ec17386510a66023c23384730ca60352055c32505d20d0405540d58a7a109c2a6408f896e03540ab402d805a011c04780aa82570ddc1fe82d30b96047c30e83ff0006043c39685db01f619440b182b5082a04ac018802d008e064c0db85950366)))) (q (q (ReplayFast.packedGroup 6 0x1242b5831b07ea09cc10b85950156010405a848d0922009c2418493094a0d241708067070a02fc1b240c58b4a14cc1fb8683009205c42ca87330a0215ec00d83310e7a0eec203856b00a602841b68589094218c402a847a815f176c085809709ca02bc36b856a815f15ec198802d0a3600e42c484170446035c0018501001202bc2a38413097616540c382f301fa1104025853302fa17c2057c417000616240ce81310832121a020c0d900c2006c23e847f0155000e0b1875b08ca000c020875b02c61a0c2bd84070ad6066402980490b2a01842d385890b4a0ae4040c217010102ae25c81ec808316ac00185010ab205bc28d822d085e166a001c50109ca05d42ac80dd0a66139428081730a36058c3ad83890006010400b81a5015e02aa020c50109ca1d6c0b980dd0a6617441be856b02c611942d2851b0712000c2f0804b0d4e036c39985cf056a0dbc06a80c50df604940cf870d059604040208588800707240e58023038a11942e780ab0006185c35f87470e1a0764133828f05221d4c125400381a61bec2e480030596012420a40ab88ca005c0d281270e8e12fc06880370dda1a840154041842e010405586b081bb14040b684e481ab1a8435386fb0e19031628084e502da14cc35386fb0c2d02ce0be8404814b0b4c2f5409785a60ff201fc11b007d024e0bc80e902b61724048c0a50005023e16e84c2811b09c41298327055901ae0358284808f011c28e4071853a01c2040c34f011900a609a802880f30fdc225407787ee047a02fc3ed0285000e001805e80e70bc414240718e56089431482a50c1a014426d406f83e207ac08c8104807f003c318803e80cf0b8c170808503ea110a02cc38300b2102c1cd87350e620b4c12f818906a5016e16b818d0c21016602c80f903b90166024837b08161774398403d83e207a404e80928027006c2c084f90afe15f41d2852a8023139c2cb859d0e4a1472002c4090b6610a42cf400180020ddc2d2840b000a00442e7803d05960b4c25c80010812164c02d837d0ad60ddc399836f09ca004c2c4404789a614542f686e680230014008804700b217a416582cd0565016600280470cf60044000837d06ee15ec1658058808f00442bd840b0b2a00041bb85a500020ddc02d80790b12001430a836f063e102439984e500271cf43734005808e00f4000837f06fa003c0028013007e01da02ec31f09f9011e00280110087164c2bd4013837a00160028643000100162998013007a010c00083770eb21024206837d06fe0dbc002806709ee05ac2b74005802600f4206804305ce00041bb84090e66016c205837d06fe0dbc002804707ba0c8c2c48169042e073c26881f909ad010e000837d0085011e3998759008e038439981b302da017410b8543037e03c202ec7330686128425381b908fe12f40ab404789fa13ec26884f3042e0b0418f835c800b00041bb8013007a10243998759081a0df41bf836f0596070c200800505ce058c0a2821300e209540e680e1096e023a01ec0110af5004e008800106fa0ddc1bf851b0a0215ac2d2857b0a66139402e83f7023e1622008c0130022065a009c00106ee00443ac80c504fe006c02d837f06de10340c18409035200f4399841f02960bac2f38031056a0a14240849f088e08440e94011818a09fc205800106fe173c0be80b3002601bc00881a902ee05240488073074e011a008c0b300020ddc204840d018a05f402d840b002101be20580c50166000403781a9081a10240be837700b600461b7808101b6056c0db801081031694107873304fe006c39e836109420d1c0dc406f800203140be80d5010202cc2e7827f08160df41bb837f083e07ac0f881cb07960f1401180dd012e0c4c121806f05be0c0c023406f816603140be85cf081600041be837706fe0664037832f0dda0984003821e81bb03140be81eb036e00040598409081a016c205837702ee0046399820f0e7a004206ac41d032102ce062817d000202cc2f2841d0792198a059c0c50b9e05f406e82cd040e102c000837706fe107c2eb826b016602041a581010396035419a410182ba056c08084ac816707940ed80b307a205740ad805f0242040600180ec81bb0d0406e4011802209fc00d842102b2132a03cc07900010316000837d0ad609fc062840d0036016c000837706fe15640948101040e0b92080c40b00020df41bb836f065604040c381d709221024252873e825316941f785470a6608c409a8467081206e2080c29d0bd210b430340c584fe006c02d800106ee01dc080867b0a3615642d283ef081a151c09880c508b6018c223410188161654206800106ee01dc02d8589063e040410383008203169415c827f0c1a123422e851b0a8e1564062c1310255016e205805b02e1004e00b8013062606ea02dc40b00b604042e782cb03dd016e080861500020df41bb8129059617a402cc2ed034e016402d830106160b240628715078d04a620581ee8203102c0808129037a07be0558588837b18c403b412980020df41bb836f06fe1034080840b037a162402e8409059610040b18005042605140948531085a149a094c5a505ce0f941f081ef09ee04a41af414580020df41858145059107be17383e507be0f84038844b039a0e4a038c46b094a0d0c03881cd885a13d2002c2ad0562001405387170531) (q (ReplayFast.packedGroup 6 0x14624284e50c421622026c0b10b110096012842b00f100ee20685aa804b16ac20685ab00ea01f400085470ab2102420586750b2a009401d85db059a01041b7840108a6058c0c4851b09ca15ac299801504f214040df801b0af60cac0b8800900a200e402b82130096013406982af03fe080418a8421099a021422f80cd0219015e0a9845100d1014616686cf05620c540258637084100ee2d5840b0b2a00ec027c27b0b1100ee2d580750a8e1564012840b0b2a01f401d851b09ca15ac2c4853302ce00a402882c102a900ee2a385590d42006c2d585d106de173c15a8075004a102c2ca8001081219d403e84bb0a36139403c856b0b12061c2d3857b026200e404085a50bbe1404004817301fa013c02b8141027a00ec0398355019a0bc41c682330d2a028202bc01b08b6118421f84c70bee074421e80570842064c1ab814f038100962058595081201f400080ab0bce172c35d8183056a0dbc030856b0b12169c03f808101de009403785a480ff0ad403e853309ca16240c3807b01de1402037c06f01260d04043807e81430bc41008265046608fa039c31f0262074438d850f09020854039843480fb0b6c200818b0002028203ac5ab000216a403382d90b9e01f2033c067081a01d2033c0010dae0b641fe83810802058c3ac80d90bce10242d2836f00ce16cc28385390a4212c4070812f0c7d019e20485a705b20ff41c080d90a021b5c16c840102c6179c2d2805500ce14ca06cc6d705b210040b183fd07020dbc000840d0812151c2d282e701b21d6421585b3040a141c0b5853881b315742af85270ab613d409a8066810b132c24984cd090a0bd4142808505c503561658027014e0ff2069c2c7044e0a1a061c0c301d902a60bc802d015208b4386401f8dca007c32240d18e82066a05bc09b02b902760008179004a027407980b6803f007c0d340cf8822151a054c2d30bd1029e12382ef014d019e03380a8816316540588532819715a41ba859c8193145413d851681830eac214859c817b13e426e85750ac602d61ba80b480f316a400085aa80bb13ec02e84ef09a213dc30c862500f102d610b80e100a20b040b684bd0d6212541f185d4813f142421284fe8123085c15c80b4811b057c048815a8117172435382070121017e0f881090259014e299844109c900ce2ab80f90b4100960d48744801f0f341e7836906ce09a413681170e0603aa006c73b084e15643a7800d014a0b4c239845d033a0fac09886a10ba61d642c9800f08ae04fc01886910066165402985330ca606fc012810680a703042d2402588ba0fac35082d30ba6164c007813f004a02140658031014a1d6426080cd086e08ec17b845908360e3c07f8113022a054423484cd08420b4c34886a10b26061c2ed8649013e029a019c45d033a0fac098800f027e115c3ac847309e2134428184fd037e00cc0608107020602f4067400f8272014c278816709a100363a7857b0776003c024845d011600341bb873a801b0674098810b080a139416c808d00be1a1c00685330192038c280408b833a0fac09881630316090409f400f8b2a15ec2138423084a16a40ce81310b36156422e848307d604e4045853302fa1b542b580d70a02003c34384e505b606640bd858900620ae4340408b867613940c584070116003c28086a502ca196a062c2370e6a060c0478037813a06a40378149006e007408240af8a0e13ac29c807b0b1d01b603681a6804f0b2c2f58026814f0b2c38c82b1014e02ba04ec183035207a40f8809d0dba02ea05fc2bf0c4a1ada05bc0df00de072c01b40ab85a6179a046c19d067501be0d4806f029101e610b82c10969019e2558078802b02ac16680150d9e0ac4194808d016e1c5c033408d802a1b3c1948041017e02ac16686e50d661c541a68729011900563358015013d02fe1858730813f0b343494015859a100433580ab017e07dc10482ef049200543948245013e078c20f82a8817f0b3414a830b055102de16686cf05620ca4057c717029a082c14c40ab8332028603e85a880af098c1d48215046a0c7412740538556134c0b6850a80830b342e740358d421d3a001c0030775009e2f382ec8007000c3a7400b87e2197a001c33100060ddc057400386621ccc2d2802709ca000c00d857b009216540b882f3006a146c01c80410a6601541fb844709021a0414482b5065607f42e9826d00161aba020c0350006006c198817d00821b5406b8052806b000c02481710b2a15ec00d802709ca169439983310b4e0e4435d81830b121b541fa856b042e00d4299804106de03ea01ac2bb05e6014425e8185091a04dc24180348007009c27285a50e660cc435082d30a66174c28080e100061aec0c181330b121b541b780510ad60c14160821707ca1ac2001c417004e0cc416985d30016140400186a10a6613942d285a70712146c02a80a10b1201dc2b5837d04da03d402b825d0799028607083f705a619ac32482ed06de069c258804b0e0d019e1848644808315ec20b80490b2a0bcc0b8802709ca16943998337066205f436a856b06561cf405085890c0e1aec2e9851b0006140401c843b00120a142a384890be211542dc40278662009c03380b70081019e0c0802708010106062818b0775009e2d287330b4e0e3c1c882b505b60b4416b82dd0b360be42c4801b0af6) (ReplayFast.packedGroup 6 0x6428a85130a3a147c064806f063e025c1a7836f008d006e2ce8007044600ec0ea80cb06e200cc27f4017802e146c00cc025002216540038223007600242a3800d091a006413d831f003615f42c986a109ce0b04038401b802215ec00380090a8e0094006848d0b2a004400c86f9056a119c09882230076164c35084010a66058c0c481bf0dbe017200cc0090a8e00940068467007615d42c986a105a6137c2998401037e059c0c480a2802f00442ca8007007600242a385790a3216742c384090b2609ec2d584e30e5e0034160848d0c19004600180250b36000c2148078800f15ac00e802d076a00ec2e8802b007218e401f804900c2006c01d837d000e105c04780250972004400b81ab035a171400c81b7007a102439986750a1d00f60048547026206d42148520803300ec0be815d003218d200bc417004a00ec0be80170812107c02f839f0176072c05b4017807a171400b81a080230b1402480610b2a00ec0be815b02be06dc025857b00221a341e980418852161a008c049091a123c24184cd002202542d4403f80760ed4062837d0ba100e601d817d060d00b600e802b005a001c1bc8533003a00ec00485470002102c36b808f0bbe0ec41fe8061097202bc214860509c601ec27f402d805600ec01a8007011e019c03180490972018400485470a6606fc09a8651003611ec287848d018208ba015c02b00021b642d580030cc100ae015800700ce0882015c2cf0b9e00ea00ec02b0ad6162400e85ab084a00b200ec03b021e19dc16a80090a8e105c205817f0b9e009400e8595005a14cc3ac83190b4a001421480d10a0d00ae01d80090a8e00ac0168569004a1a842c980ab05a614cc20084db08a614440df8163001a119c35b402d821e008c2cd402b807600ac2b582d50b9d00ae0158593007500ae29980090a8e15ac16a802b081610040b181bf0b2a14cc0048547026a02fc272402b821e007e19b87348027185402d803e801f002c05382ec80170b2c14b86e500da007a004c009081a0cb2004c03b005a10342d580030072004c0078533005604bc004800b0822161c2ce859f0af213fc1a7810f0b2615a418284e28073004c01c840d0ab203e439a4013804a0eec00180130af6062434740138826002c2d285950012013c00580250056004c04b836f07d6003c299812f00121cac20887330872129439d810f013212c40d8401380820094001800b0056003c299812f00121cac208841300c215f405e86d900250106012800300860eea015c0390ab200ac28d8025000602ac2bd402b806200aa01dc559007307541808427004900d60008006801300b400085ab000615ec01680010b56109c2ac802d0c92002c0078199001100b620682a88017002c016803180021d42016c00b0057103439a400b80160294011c73b00490086026859a801f003c01d401d80f216941b985008033026c05d400f801e00d4005400f8246002c35083ba80171034003c0070b55002606a801e800f15ec001c4270ab21d3c21180570006007402240038e9e0cdc007802300061d3c00782db0012108c02b8337005a165400c86510a36060c2e5836f000e002c2d4850109ca14cc2c48465016a1692005c4db0ae213dc302852908ca0c7c0ef856d02221242003c007084616cc232800a8033000c28d874f02fa003c16d800904fe1cec00c8021039203940158146805b09fc024802d0a35000e3a7800f05b60024211827f0b52162400182f30b2a0124209837708ca151c2e88163001a119c27280290a65000e13f80090e9e003c16d813900ae162421185a9056a001c001841707d20144262841b033a151c2098595063e00c409d8055035e05f424084650bee07b2018c4170e9e0fa4003800300ae002400782db00a2131420d819d0a8e104c2ca858907e2108c2d4805302fa11943998030804709cc303400f8012001c3a78057082e0fa42f380230b2a003c39986390a3601bc2e78074801f108c0074023884616a413f85eb009100263a7842304fe0b340048049001f17ac2d440098e9e1aec28d85950e9e015c35d82cd000e108c20b83e90082003c03985a906ee101408580b302c609e403a841707d21d3c02b84230b520bcc13a827f07c615ac280832b09ca002401c843b00d606bc07b8547015a12240ca80b908aa008c034804b062d01d613a827f0656139402a8039088e12040d7407383121842022c0d70b51010639985950d7601bc2d283ef0062010402a403184ea09fc27284470072120419581ae800f1d3c2118073000e002c016c02d0b51002e3a783bb0d76179c0c1822d00ae0cdc1f4827f009218e42ca83d505e615ac27285a50a02181c0c380b5012214cc01880450e0a0232003c74f084e001c0378558800f146c02b8073084616a4003827f0092165419584e50a0205cc21d80ce800f119421185a9077605f40c5807300ae1d3c20b83b306ee0d9c10980070b2a10442ed85470b120efc18f800b091a00340b04007876605f4209800680e700743a7842700ae1cec06b8558803b108c25785a8803308b4257802d0152030c2e4808b0055003e1938218800f0ddc2f582cd081e11941b38369001e0e8400c800703f603ac00e81a30e16096419f82e880330b34063821b0e3a063c07381e103ce00641a5406f85b6130a02bc74f0db21cea029c0530b11))) (q (ReplayFast.packedGroup 4 0x9ec0448594800b0014004c0030076000400880ab03061764020858e800b01940048547000a06fc299800b00060aa2005c03b00020044055809d0b95001e01d8001002202ac2cd4005800e0b041ad803b00020044055800b0036000c01d8001002202ac0038735000a102c040859480170fd4001803b00020044055800706360af42478735000a133404140038076004400080ab0061000600680250002000c00584230b010036110800b806a0006005803b0012151c00785930002102c2d58425002e02941bb84650ba21d342c384e302c614cc006846700510006005803b0b26003c00b8001014a0ddc2e885ab002a146a00bc023044100560048547001a1234010400f8596002c00382230bd60054110400b801600741fe400b8076003c2058017001601242c980f90b56001c00e85cf003214cc17e811d0e9a109404f858700ee138a00ec00f0092102c2d582d30e9d006600780490076164c205800704460a5c14a802f0492103c1d086fe8017012401d8593000e088c16580270bb219ac2e780a70015005e00b840f001d005e00780170b360124003822300b2025a00bc00f08160cb2007c00f002e00040e34017865a003e00b859b001e0046008857a801f0b3401d8007044617642c9866b0d42003a00bc0110b2a001c01d80170b36) (q (ReplayFast.packedGroup 1 0x1c001801f000200440028013000600ec0558183006d00162d28005000616a401d8001002202ac2c9842909c500160028009000200ec00880030156) (ReplayFast.packedGroup 0 0x28001075e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1835083 : (runProg 5 (evenMask 217) (s1835083,get4 s1835083 0) p1835083).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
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
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h50 h60 h63 h64 h114 h122 h123 h125
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u63 Z3211 63)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3925 u50 50) u114 114)
  have u66 := (R (R Z3926 u50 50) u114 114)
  have u3 := (R (R Z3965 u50 50) u114 114)
  have u67 := (R (R Z3966 u50 50) u114 114)
  have u8 := (R (R Z4001 u50 50) u114 114)
  have u72 := (R (R Z4002 u50 50) u114 114)
  have u124 := (R (R (R Z4150 u50 50) u60 60) u114 114)
  have good : Claims4 f s1835083 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z1704,(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z599,Z2138,Z3707,Z599⟩,⟨(R Z1056 u69 69),Z2359,(R (R Z4041 u50 50) u114 114),(R Z1056 u69 69)⟩,⟨(R u124 Z1411 124),(R u124 Z2693 124),Z4119,(R u124 Z1411 124)⟩⟩,⟨⟨(R u71 Z313 71),(R Z1798 u67 67),(R u63 (R Z3237 u61 61) 63),(R u71 Z313 71)⟩,⟨(R u71 Z723 71),Z2185,Z3786,(R u71 Z723 71)⟩,⟨(R u71 Z1155 71),Z2409,Z4059,(R u71 Z1155 71)⟩,⟨Z1512,(R Z2804 u114 114),Z4143,Z1512⟩⟩,⟨⟨Z463,(R u70 Z1938 70),Z3341,Z463⟩,⟨(R u1 Z811 1),Z2232,Z3874,(R u1 Z811 1)⟩,⟨Z1293,Z2474,Z4079,Z1293⟩,⟨(R u63 Z1549 63),Z2859,(R u63 Z1549 63),(R u63 Z1549 63)⟩⟩,⟨⟨(R Z524 u67 67),Z2005,Z3569,(R Z524 u67 67)⟩,⟨Z907,(R Z2297 u61 61),Z4023,Z907⟩,⟨(R (R Z1374 u89 89) u123 123),Z2616,Z4100,(R (R Z1374 u89 89) u123 123)⟩,⟨Z1624,(R u57 Z2926 57),Z1624,Z1624⟩⟩⟩,⟨⟨⟨Z161,(R Z1741 u66 66),(R u125 (R u121 Z3136 121) 125),Z161⟩,⟨(R u70 Z661 70),Z2142,Z3715,(R u70 Z661 70)⟩,⟨(R u70 Z1099 70),Z2366,Z4046,(R u70 Z1099 70)⟩,⟨(R u124 Z1419 124),Z2753,(R (R Z4125 u50 50) u114 114),(R u124 Z1419 124)⟩⟩,⟨⟨Z391,Z1828,(R u64 (R u63 Z3272 63) 64),Z391⟩,⟨(R u71 Z732 71),Z2195,Z3792,(R u71 Z732 71)⟩,⟨Z1207,Z2415,Z4065,Z1207⟩,⟨Z1520,Z2809,(R (R Z4149 u50 50) u114 114),Z1520⟩⟩,⟨⟨(R Z472 u66 66),(R u70 Z1950 70),Z3382,(R Z472 u66 66)⟩,⟨Z845,Z2250,Z3881,Z845⟩,⟨(R (R Z1317 u89 89) u122 122),(R Z2484 u128 128),Z4084,(R (R Z1317 u89 89) u122 122)⟩,⟨Z1565,Z2898,Z1565,Z1565⟩⟩,⟨⟨Z551,Z2045,Z3575,Z551⟩,⟨Z939,(R Z2324 u105 105),Z4027,Z939⟩,⟨Z1380,(R (R Z2642 u113 113) u123 123),Z4105,Z1380⟩,⟨(R Z1635 u128 128),(R u57 Z2952 57),(R Z1635 u128 128),(R Z1635 u128 128)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R Z1745 u66 66) u114 114),(R u125 (R u121 Z3149 121) 125),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R u70 Z673 70),Z2158,Z3721,(R u70 Z673 70)⟩,⟨Z1105,Z2372,Z4051,Z1105⟩,⟨(R Z1451 u61 61),Z2762,Z4130,(R Z1451 u61 61)⟩⟩,⟨⟨Z421,Z1851,Z3317,Z421⟩,⟨Z769,(R (R Z2220 u105 105) u123 123),Z3837,Z769⟩,⟨(R u57 Z1223 57),(R Z2431 u127 127),Z4069,(R u57 Z1223 57)⟩,⟨Z1526,(R u63 Z2824 63),Z4156,Z1526⟩⟩,⟨⟨Z484,(R u71 Z1988 71),Z3432,Z484⟩,⟨Z876,(R u124 Z2259 124),Z4015,Z876⟩,⟨Z1344,(R u57 Z2502 57),Z4091,Z1344⟩,⟨(R Z1584 u127 127),(R Z2909 u128 128),(R Z1584 u127 127),(R Z1584 u127 127)⟩⟩,⟨⟨Z565,(R Z2060 u72 72),Z3589,Z565⟩,⟨Z981,Z2334,Z4033,Z981⟩,⟨Z1387,Z2653,Z4109,Z1387⟩,⟨(R Z1639 u128 128),(R u63 (R u57 Z3011 57) 63),(R Z1639 u128 128),(R Z1639 u128 128)⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1789,(R u64 Z3172 64),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R u71 Z714 71),(R (R Z2167 u105 105) u122 122),Z3735,(R u71 Z714 71)⟩,⟨(R u71 Z1144 71),(R u63 Z2385 63),Z4055,(R u71 Z1144 71)⟩,⟨Z1486,Z2794,Z4136,Z1486⟩⟩,⟨⟨Z437,(R Z1901 u69 69),Z3327,Z437⟩,⟨(R Z786 u72 72),Z2225,Z3854,(R Z786 u72 72)⟩,⟨Z1269,Z2466,Z4073,Z1269⟩,⟨Z1535,Z2839,Z1535,Z1535⟩⟩,⟨⟨Z516,(R u71 Z2000 71),Z3521,Z516⟩,⟨(R (R Z897 u66 66) u114 114),(R u124 Z2266 124),Z4019,(R (R Z897 u66 66) u114 114)⟩,⟨Z1348,(R Z2511 u50 50),(R (R Z4095 u50 50) u114 114),Z1348⟩,⟨Z1615,(R u57 Z2916 57),Z1615,Z1615⟩⟩,⟨⟨Z579,(R u57 Z2074 57),Z3641,Z579⟩,⟨Z1002,Z2341,Z4037,Z1002⟩,⟨(R u124 Z1405 124),(R u124 Z2681 124),Z4115,(R u124 Z1405 124)⟩,⟨(R u65 Z1673 65),(R u57 Z3015 57),(R u65 Z1673 65),(R u65 Z1673 65)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z1716 u2 2) u50 50),(R u124 (R (R Z3102 u122 122) u123 123) 124),(R u65 Z31 65)⟩,⟨(R Z627 u69 69),Z2139,Z3708,(R Z627 u69 69)⟩,⟨(R u6 Z1063 6),Z2360,Z4042,(R u6 Z1063 6)⟩,⟨(R u124 Z1414 124),(R Z2696 u114 114),Z4121,(R u124 Z1414 124)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1799,(R u64 (R u63 Z3266 63) 64),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u71 Z726 71),Z2191,Z3787,(R u71 Z726 71)⟩,⟨(R u71 Z1156 71),Z2410,Z4061,(R u71 Z1156 71)⟩,⟨Z1513,Z2806,Z4145,Z1513⟩⟩,⟨⟨Z466,(R u70 Z1940 70),Z3372,Z466⟩,⟨(R u65 Z821 65),Z2234,Z3875,(R u65 Z821 65)⟩,⟨Z1294,Z2479,Z4080,Z1294⟩,⟨(R u63 Z1550 63),Z2888,(R u63 Z1550 63),(R u63 Z1550 63)⟩⟩,⟨⟨(R Z526 u67 67),Z2017,Z3570,(R Z526 u67 67)⟩,⟨Z933,(R Z2299 u61 61),Z4024,Z933⟩,⟨Z1375,Z2618,Z4102,Z1375⟩,⟨Z1625,(R u57 Z2927 57),Z1625,Z1625⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R (R Z1742 u66 66) u114 114),(R u125 (R u121 Z3137 121) 125),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨(R u70 Z664 70),Z2143,Z3716,(R u70 Z664 70)⟩,⟨(R u70 Z1100 70),Z2367,Z4048,(R u70 Z1100 70)⟩,⟨(R u124 Z1420 124),Z2755,Z4126,(R u124 Z1420 124)⟩⟩,⟨⟨(R u65 Z396 65),Z1837,(R u64 (R u63 Z3273 63) 64),(R u65 Z396 65)⟩,⟨Z735,Z2201,Z3830,Z735⟩,⟨(R Z1210 u72 72),Z2419,Z4066,(R Z1210 u72 72)⟩,⟨Z1522,(R u63 Z2811 63),(R (R Z4151 u50 50) u114 114),Z1522⟩⟩,⟨⟨Z474,Z1952,Z3384,Z474⟩,⟨Z847,(R u124 Z2252 124),Z3882,Z847⟩,⟨(R (R Z1318 u89 89) u122 122),(R Z2485 u128 128),Z4085,(R (R Z1318 u89 89) u122 122)⟩,⟨Z1566,Z2904,Z1566,Z1566⟩⟩,⟨⟨Z553,Z2051,Z3577,Z553⟩,⟨(R Z945 u67 67),Z2329,Z4028,(R Z945 u67 67)⟩,⟨Z1381,(R (R Z2644 u113 113) u123 123),(R (R Z4106 u50 50) u114 114),Z1381⟩,⟨(R Z1636 u128 128),(R u57 Z2953 57),(R Z1636 u128 128),(R Z1636 u128 128)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z1746,(R u125 (R u121 Z3150 121) 125),(R u70 Z277 70)⟩,⟨(R u70 Z674 70),Z2161,Z3722,(R u70 Z674 70)⟩,⟨(R u7 Z1122 7),Z2377,Z4052,(R u7 Z1122 7)⟩,⟨(R Z1475 u89 89),Z2782,Z4132,(R Z1475 u89 89)⟩⟩,⟨⟨Z424,Z1860,Z3319,Z424⟩,⟨Z775,(R (R Z2222 u105 105) u123 123),Z3839,Z775⟩,⟨(R u57 Z1226 57),(R Z2433 u127 127),(R (R Z4070 u50 50) u114 114),(R u57 Z1226 57)⟩,⟨Z1531,Z2833,Z4158,Z1531⟩⟩,⟨⟨Z490,(R u71 Z1991 71),Z3437,Z490⟩,⟨(R (R Z894 u66 66) u114 114),(R u124 Z2261 124),Z4016,(R (R Z894 u66 66) u114 114)⟩,⟨Z1345,(R u57 Z2503 57),Z4092,Z1345⟩,⟨(R Z1586 u127 127),(R Z2910 u128 128),(R Z1586 u127 127),(R Z1586 u127 127)⟩⟩,⟨⟨Z566,(R u57 Z2067 57),Z3591,Z566⟩,⟨Z990,Z2335,Z4034,Z990⟩,⟨Z1389,Z2654,Z4111,Z1389⟩,⟨(R u1 Z1644 1),(R u63 (R u57 Z3012 57) 63),(R u1 Z1644 1),(R u1 Z1644 1)⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R Z1794 u67 67),(R Z3183 u61 61),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R u71 Z717 71),(R (R Z2168 u105 105) u122 122),Z3763,(R u71 Z717 71)⟩,⟨(R u71 Z1146 71),(R u63 Z2388 63),(R (R Z4056 u50 50) u114 114),(R u71 Z1146 71)⟩,⟨Z1487,(R Z2800 u114 114),(R (R Z4140 u50 50) u114 114),Z1487⟩⟩,⟨⟨Z440,Z1905,Z3331,Z440⟩,⟨(R Z787 u72 72),Z2227,Z3861,(R Z787 u72 72)⟩,⟨Z1275,Z2468,Z4075,Z1275⟩,⟨(R u63 Z1538 63),(R Z2853 u127 127),(R u63 Z1538 63),(R u63 Z1538 63)⟩⟩,⟨⟨Z519,(R u71 Z2002 71),Z3563,Z519⟩,⟨Z898,(R u124 Z2268 124),Z4020,Z898⟩,⟨(R (R Z1370 u89 89) u123 123),Z2594,Z4096,(R (R Z1370 u89 89) u123 123)⟩,⟨Z1616,(R u57 Z2917 57),Z1616,Z1616⟩⟩,⟨⟨Z580,(R u57 Z2076 57),Z3653,Z580⟩,⟨Z1003,Z2346,Z4038,Z1003⟩,⟨Z1407,(R u124 Z2682 124),(R (R Z4116 u50 50) u114 114),Z1407⟩,⟨(R u65 Z1679 65),(R u124 Z3098 124),(R u65 Z1679 65),(R u65 Z1679 65)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z1721,(R (R u124 (R Z3103 u123 123) 124) u128 128),(R u65 Z32 65)⟩,⟨(R u6 Z638 6),Z2140,Z3710,(R u6 Z638 6)⟩,⟨(R u70 Z1095 70),Z2361,Z4043,(R u70 Z1095 70)⟩,⟨(R u124 Z1416 124),Z2703,Z4123,(R u124 Z1416 124)⟩⟩,⟨⟨(R u1 Z373 1),Z1803,(R u64 (R u63 Z3267 63) 64),(R u1 Z373 1)⟩,⟨(R u71 Z729 71),Z2193,Z3789,(R u71 Z729 71)⟩,⟨Z1198,Z2412,Z4063,Z1198⟩,⟨Z1518,Z2807,(R (R Z4147 u50 50) u114 114),Z1518⟩⟩,⟨⟨(R Z468 u66 66),(R u70 Z1944 70),Z3373,(R Z468 u66 66)⟩,⟨(R u65 Z830 65),Z2236,Z3876,(R u65 Z830 65)⟩,⟨Z1307,(R Z2482 u128 128),Z4082,Z1307⟩,⟨Z1561,Z2892,Z1561,Z1561⟩⟩,⟨⟨Z527,Z2023,Z3572,Z527⟩,⟨Z935,(R u125 Z2305 125),(R (R Z4025 u50 50) u114 114),Z935⟩,⟨Z1377,Z2620,Z4103,Z1377⟩,⟨Z1627,(R u57 Z2928 57),Z1627,Z1627⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R (R Z1743 u66 66) u114 114),(R u125 (R u121 Z3138 121) 125),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨(R u70 Z667 70),Z2154,Z3718,(R u70 Z667 70)⟩,⟨(R u70 Z1102 70),Z2369,Z4049,(R u70 Z1102 70)⟩,⟨(R u124 Z1421 124),Z2756,Z4127,(R u124 Z1421 124)⟩⟩,⟨⟨(R u65 Z399 65),Z1839,(R u64 (R u63 Z3274 63) 64),(R u65 Z399 65)⟩,⟨Z739,(R (R Z2217 u105 105) u123 123),Z3833,Z739⟩,⟨(R Z1212 u72 72),Z2421,Z4067,(R Z1212 u72 72)⟩,⟨Z1523,(R u63 Z2817 63),Z4153,Z1523⟩⟩,⟨⟨Z477,(R u7 Z1974 7),Z3408,Z477⟩,⟨Z856,(R u124 Z2255 124),Z3883,Z856⟩,⟨(R (R Z1319 u89 89) u122 122),(R Z2487 u128 128),Z4088,(R (R Z1319 u89 89) u122 122)⟩,⟨(R Z1582 u127 127),(R Z2906 u128 128),(R Z1582 u127 127),(R Z1582 u127 127)⟩⟩,⟨⟨Z556,Z2054,Z3578,Z556⟩,⟨(R Z947 u67 67),Z2330,Z4030,(R Z947 u67 67)⟩,⟨Z1383,(R (R Z2646 u113 113) u123 123),Z4107,Z1383⟩,⟨(R Z1637 u128 128),(R u57 Z2956 57),(R Z1637 u128 128),(R Z1637 u128 128)⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),Z1751,(R (R u125 Z3155 125) u127 127),(R u70 Z278 70)⟩,⟨(R u70 Z676 70),(R (R Z2164 u105 105) u122 122),Z3724,(R u70 Z676 70)⟩,⟨(R u7 Z1126 7),Z2382,Z4053,(R u7 Z1126 7)⟩,⟨Z1481,Z2783,(R (R Z4133 u50 50) u114 114),Z1481⟩⟩,⟨⟨Z425,Z1866,Z3320,Z425⟩,⟨Z781,Z2223,Z3840,Z781⟩,⟨(R u57 Z1229 57),(R Z2434 u127 127),Z4071,(R u57 Z1229 57)⟩,⟨Z1532,Z2836,Z4160,Z1532⟩⟩,⟨⟨Z493,(R u71 Z1993 71),Z3439,Z493⟩,⟨(R (R Z895 u66 66) u114 114),(R u124 Z2263 124),Z4017,(R (R Z895 u66 66) u114 114)⟩,⟨Z1346,(R u57 Z2505 57),Z4093,Z1346⟩,⟨Z1587,(R Z2911 u128 128),Z1587,Z1587⟩⟩,⟨⟨Z577,(R u57 Z2070 57),Z3613,Z577⟩,⟨Z992,Z2336,Z4035,Z992⟩,⟨Z1392,Z2657,Z4113,Z1392⟩,⟨(R u1 Z1647 1),(R u57 Z3013 57),(R u1 Z1647 1),(R u1 Z1647 1)⟩⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z1795 u67 67),(R u125 Z3193 125),(R u71 Z311 71)⟩,⟨(R u71 Z720 71),Z2170,Z3774,(R u71 Z720 71)⟩,⟨(R u71 Z1150 71),Z2393,Z4057,(R u71 Z1150 71)⟩,⟨Z1488,(R Z2801 u114 114),Z4141,Z1488⟩⟩,⟨⟨(R Z442 u2 2),(R u6 Z1923 6),Z3337,(R Z442 u2 2)⟩,⟨(R u1 Z798 1),Z2228,Z3866,(R u1 Z798 1)⟩,⟨Z1291,Z2470,Z4077,Z1291⟩,⟨(R u63 Z1541 63),(R Z2854 u127 127),(R u63 Z1541 63),(R u63 Z1541 63)⟩⟩,⟨⟨(R Z521 u67 67),(R u71 Z2003 71),Z3564,(R Z521 u67 67)⟩,⟨Z902,(R u124 Z2269 124),Z4021,Z902⟩,⟨(R (R Z1371 u89 89) u123 123),Z2607,Z4097,(R (R Z1371 u89 89) u123 123)⟩,⟨Z1619,(R u57 Z2918 57),Z1619,Z1619⟩⟩,⟨⟨Z590,(R u57 Z2081 57),Z3671,Z590⟩,⟨Z1013,Z2356,Z4039,Z1013⟩,⟨(R u124 Z1408 124),(R u124 Z2690 124),Z4117,(R u124 Z1408 124)⟩,⟨Z1693,(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128),Z1693,Z1693⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z1724,(R (R u124 (R Z3104 u122 122) 124) u128 128),(R u65 Z33 65)⟩,⟨(R u6 Z642 6),Z2141,Z3713,(R u6 Z642 6)⟩,⟨(R u70 Z1097 70),Z2362,Z4044,(R u70 Z1097 70)⟩,⟨(R u124 Z1417 124),Z2712,Z4124,(R u124 Z1417 124)⟩⟩,⟨⟨(R u1 Z376 1),Z1823,(R u64 (R u63 Z3268 63) 64),(R u1 Z376 1)⟩,⟨(R u71 Z730 71),Z2194,Z3791,(R u71 Z730 71)⟩,⟨Z1204,Z2413,Z4064,Z1204⟩,⟨Z1519,(R u63 Z2808 63),(R (R Z4148 u50 50) u114 114),Z1519⟩⟩,⟨⟨(R Z469 u66 66),(R u70 Z1949 70),Z3375,(R Z469 u66 66)⟩,⟨(R (R Z840 u89 89) u113 113),Z2238,Z3880,(R (R Z840 u89 89) u113 113)⟩,⟨Z1309,Z2483,(R (R Z4083 u50 50) u114 114),Z1309⟩,⟨Z1562,Z2897,Z1562,Z1562⟩⟩,⟨⟨Z550,Z2040,Z3574,Z550⟩,⟨Z937,(R u125 Z2318 125),Z4026,Z937⟩,⟨Z1378,(R (R Z2641 u113 113) u123 123),Z4104,Z1378⟩,⟨Z1630,(R (R u57 Z2929 57) u61 61),Z1630,Z1630⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R (R Z1744 u66 66) u114 114),(R u125 (R u121 Z3148 121) 125),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨(R u70 Z670 70),Z2156,Z3719,(R u70 Z670 70)⟩,⟨(R u70 Z1103 70),Z2371,Z4050,(R u70 Z1103 70)⟩,⟨(R Z1450 u61 61),Z2761,Z4128,(R Z1450 u61 61)⟩⟩,⟨⟨(R u65 Z405 65),Z1850,(R u64 Z3280 64),(R u65 Z405 65)⟩,⟨Z768,(R (R Z2219 u105 105) u123 123),Z3835,Z768⟩,⟨(R u57 Z1220 57),(R Z2429 u127 127),Z4068,(R u57 Z1220 57)⟩,⟨Z1525,(R u63 Z2823 63),Z4154,Z1525⟩⟩,⟨⟨Z478,Z1979,Z3412,Z478⟩,⟨(R (R Z868 u2 2) u50 50),(R u124 Z2257 124),Z3884,(R (R Z868 u2 2) u50 50)⟩,⟨(R (R Z1320 u89 89) u122 122),(R u57 Z2499 57),Z4090,(R (R Z1320 u89 89) u122 122)⟩,⟨(R Z1583 u127 127),(R Z2907 u128 128),(R Z1583 u127 127),(R Z1583 u127 127)⟩⟩,⟨⟨Z557,(R Z2059 u72 72),Z3579,Z557⟩,⟨(R Z950 u67 67),Z2333,Z4032,(R Z950 u67 67)⟩,⟨Z1386,Z2647,Z4108,Z1386⟩,⟨(R Z1638 u128 128),(R u63 (R u57 Z3010 57) 63),(R Z1638 u128 128),(R Z1638 u128 128)⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),Z1754,Z3158,(R u70 Z279 70)⟩,⟨(R u70 Z677 70),(R (R Z2166 u105 105) u122 122),Z3733,(R u70 Z677 70)⟩,⟨(R u71 Z1142 71),Z2383,Z4054,(R u71 Z1142 71)⟩,⟨Z1482,Z2793,Z4134,Z1482⟩⟩,⟨⟨Z434,Z1886,Z3321,Z434⟩,⟨Z784,Z2224,Z3841,Z784⟩,⟨(R u57 Z1231 57),Z2435,Z4072,(R u57 Z1231 57)⟩,⟨Z1534,Z2838,Z4163,Z1534⟩⟩,⟨⟨Z503,(R u71 Z1997 71),Z3488,Z503⟩,⟨(R (R Z896 u66 66) u114 114),(R u124 Z2265 124),Z4018,(R (R Z896 u66 66) u114 114)⟩,⟨Z1347,(R u57 Z2506 57),Z4094,Z1347⟩,⟨Z1614,(R u57 Z2914 57),Z1614,Z1614⟩⟩,⟨⟨Z578,(R u57 Z2072 57),Z3620,Z578⟩,⟨Z1001,Z2337,Z4036,Z1001⟩,⟨Z1402,(R u124 Z2678 124),Z4114,Z1402⟩,⟨(R u65 Z1670 65),(R u57 Z3014 57),(R u65 Z1670 65),(R u65 Z1670 65)⟩⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z1796 u67 67),(R (R Z3210 u122 122) u128 128),(R u71 Z312 71)⟩,⟨(R u71 Z721 71),Z2183,Z3784,(R u71 Z721 71)⟩,⟨(R u71 Z1153 71),(R u63 Z2394 63),Z4058,(R u71 Z1153 71)⟩,⟨Z1508,(R Z2802 u114 114),Z4142,Z1508⟩⟩,⟨⟨Z457,Z1926,Z3339,Z457⟩,⟨(R u1 Z806 1),Z2230,Z3868,(R u1 Z806 1)⟩,⟨Z1292,Z2472,Z4078,Z1292⟩,⟨(R u63 Z1547 63),(R Z2856 u127 127),(R u63 Z1547 63),(R u63 Z1547 63)⟩⟩,⟨⟨(R Z522 u67 67),(R u71 Z2004 71),Z3566,(R Z522 u67 67)⟩,⟨Z905,Z2271,Z4022,Z905⟩,⟨(R (R Z1372 u89 89) u123 123),Z2615,Z4098,(R (R Z1372 u89 89) u123 123)⟩,⟨Z1621,(R u57 Z2921 57),Z1621,Z1621⟩⟩,⟨⟨Z596,Z2117,Z3688,Z596⟩,⟨(R Z1027 u5 5),Z2357,Z4040,(R Z1027 u5 5)⟩,⟨(R u124 Z1410 124),(R u124 Z2691 124),Z4118,(R u124 Z1410 124)⟩,⟨Z1695,(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128),Z1695,Z1695⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1835083 ok1835083)
