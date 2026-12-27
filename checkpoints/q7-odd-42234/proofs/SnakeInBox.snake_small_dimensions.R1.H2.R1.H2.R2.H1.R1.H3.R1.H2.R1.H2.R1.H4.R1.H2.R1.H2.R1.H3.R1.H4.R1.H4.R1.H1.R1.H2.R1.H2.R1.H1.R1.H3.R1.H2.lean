import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s2453519 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8658067517) (lf 155653) (lf 155653)) (node (lf 30239321546787) (lf 10200743941) (lf 30239321546787) (lf 30239321546787)) (lf 35738356228129) (lf 123709890977949)) (node (node (lf 1433759) (lf 9482770506747171569856) (lf 1433759) (lf 1433759)) (node (lf 102815948431523) (lf 10201735192) (lf 102815948431523) (lf 102815948431523)) (lf 113812943986883) (lf 141302345490649)) (node (node (lf 31338296188951) (lf 3375401) (lf 31338296188951) (lf 31338296188951)) (node (lf 12416491669) (lf 128655075131446) (lf 12416491669) (lf 12416491669)) (lf 7315628109) (lf 15638257833)) (node (node (lf 2080595991) (lf 3359067) (lf 2080595991) (lf 2080595991)) (node (lf 1414164371881811994) (lf 136355146301546) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 122610110881943) (lf 16040911055))) (node (node (node (lf 172037) (lf 2089087) (lf 172037) (lf 172037)) (node (lf 100617059360931) (lf 15033171973) (lf 100617059360931) (lf 100617059360931)) (lf 141300197744825) (lf 53332690034719)) (node (node (lf 1812127763) (lf 3195149) (lf 1812127763) (lf 1812127763)) (node (lf 90673421238059478307651620) (lf 15033573472) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 48933703852103) (lf 1876069)) (node (node (lf 7969822190145161576596) (lf 3309873) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 105015777091751) (lf 117660629778496) (lf 105015777091751) (lf 105015777091751)) (lf 7449747535) (lf 61030211084363)) (node (node (lf 8191210140627843104918) (lf 3424613) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115557187741) (lf 53332287234073) (lf 17248919785))) (node (node (node (lf 40134926082057) (lf 140203773386943) (lf 40134926082057) (lf 40134926082057)) (node (lf 89464347790445215167578120) (lf 1187975) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 5033746499) (lf 123710025195679)) (node (node (lf 10537345173) (lf 3227925) (lf 10537345173) (lf 10537345173)) (node (lf 7449485359) (lf 105563317338136) (lf 7449485359) (lf 7449485359)) (lf 128107668906181) (lf 61029808136231)) (node (node (lf 120407194820755) (lf 3375425) (lf 120407194820755) (lf 120407194820755)) (node (lf 66524279136281) (lf 138551887888456) (lf 66524279136281) (lf 66524279136281)) (lf 16040845519) (lf 13429720636300764741676)) (node (node (lf 106113677893785) (lf 3277173) (lf 106113677893785) (lf 106113677893785)) (lf 69823350956091) (lf 16711885001) (lf 204517485248612))) (node (node (node (lf 1679505) (lf 17249067257) (lf 1679505) (lf 1679505)) (node (lf 6789194545579406164104) (lf 14630838362) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 13758963909) (lf 9371950412022486253726)) (node (node (lf 87421443301523) (lf 3522845) (lf 87421443301523) (lf 87421443301523)) (node (lf 1450033) (lf 119858042454056) (lf 1450033) (lf 1450033)) (lf 120410416455883) (lf 66527500755045)) (node (node (lf 10805813403) (lf 3457353) (lf 10805813403) (lf 10805813403)) (node (lf 12953526441) (lf 139652607492186) (lf 12953526441) (lf 12953526441)) (lf 14832836757) (lf 9298226494919463764140)) (node (node (lf 24741763391523) (lf 3473789) (lf 24741763391523) (lf 24741763391523)) (lf 106115691372703) (lf 1558297154224209946) (lf 136904768684216)))) (node (node (node (node (lf 1204357) (lf 14020102025498287898684) (lf 1204357) (lf 1204357)) (node (lf 56628540153895) (lf 12214255621) (lf 56628540153895) (lf 56628540153895)) (lf 70922862469153) (lf 15101305037)) (node (node (lf 1187857) (lf 3219847) (lf 1187857) (lf 1187857)) (node (lf 837765199746654370) (lf 12215001142) (lf 837765199746654370) (lf 837765199746654370)) (lf 127007486189767) (lf 141302345474265)) (node (node (lf 84628054144109948558278664) (lf 3506473) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 12349374612) (lf 105565599039546) (lf 12349374612) (lf 12349374612)) (lf 15906480331) (lf 16712016101)) (node (node (lf 6375858207) (lf 3490139) (lf 6375858207) (lf 6375858207)) (node (lf 12819341499) (lf 139654620758136) (lf 12819341499) (lf 12819341499)) (lf 122060287959190) (lf 140203773485287))) (node (node (node (lf 1220741) (lf 69826438225983) (lf 1220741) (lf 1220741)) (node (lf 6715398561535624495238) (lf 15435874309) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 141300197728441) (lf 69825498701903)) (node (node (lf 10403111059) (lf 3326221) (lf 10403111059) (lf 10403111059)) (node (lf 12684992683) (lf 15436226662) (lf 12684992683) (lf 12684992683)) (lf 99135164195684672269221896) (lf 13134568226422339960868)) (node (node (lf 1269787) (lf 3473719) (lf 1269787) (lf 1269787)) (node (lf 855785096552431766) (lf 126456722931776) (lf 855785096552431766) (lf 855785096552431766)) (lf 6375989319) (lf 1630363545496281162)) (node (node (lf 53330676293663) (lf 3457383) (lf 53330676293663) (lf 53330676293663)) (lf 12953559213) (lf 14564384969) (lf 17248886993))) (node (node (node (lf 7379454313395251101828) (lf 70927023841377) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 97318121824421) (lf 11275395112) (lf 97318121824421) (lf 97318121824421)) (lf 13624729795) (lf 140202833862863)) (node (node (lf 1237015) (lf 3227927) (lf 1237015) (lf 1237015)) (node (lf 7449600047) (lf 123155503644696) (lf 7449600047) (lf 7449600047)) (lf 8560262138234951729288) (lf 13208364209916567142438)) (node (node (lf 981886983818403986) (lf 3547567) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 66524279021593) (lf 125358687682646) (lf 66524279021593) (lf 66524279021593)) (lf 53331750395977) (lf 15906726093)) (node (node (lf 8264866511433774596240) (lf 3408249) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 69823350956063) (lf 123709622395033) (lf 8658034745))) (node (node (node (lf 918828892453732484) (lf 17249067201) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560118009301034123400) (lf 15301927012) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 8412634141899923931268) (lf 70925010329633)) (node (node (lf 118208171548823) (lf 3522847) (lf 118208171548823) (lf 118208171548823)) (node (lf 11215908654132681342992) (lf 128654135607336) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 981897982156300482) (lf 66527500754985)) (node (node (lf 10805813397) (lf 3195211) (lf 10805813397) (lf 10805813397)) (node (lf 16711622825) (lf 136354475212896) (lf 16711622825) (lf 16711622825)) (lf 14765719700) (lf 61030076833839)) (node (node (lf 11342749859) (lf 3408255) (lf 11342749859) (lf 11342749859)) (lf 105015911309487) (lf 999920078253801626) (lf 2072795)))) (node (node (node (node (lf 1335431) (lf 16980484317) (lf 1335431) (lf 1335431)) (node (lf 56628540203047) (lf 12885426181) (lf 56628540203047) (lf 56628540203047)) (lf 96718788228421268019740704) (lf 139103322218653)) (node (node (lf 663569) (lf 3350935) (lf 663569) (lf 663569)) (node (lf 1417261) (lf 12886089792) (lf 1417261) (lf 1417261)) (lf 127008023044291) (lf 141302345441489)) (node (node (lf 84628054252200188107194376) (lf 3260715) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 34638441930775) (lf 123157785346106) (lf 34638441930775) (lf 34638441930775)) (lf 14832738501) (lf 136904835899561)) (node (node (lf 12819112095) (lf 3375457) (lf 12819112095) (lf 12819112095)) (lf 1548349) (lf 1777753) (lf 140203773452463))) (node (node (node (lf 73735) (lf 14093889002892771967038) (lf 73735) (lf 73735)) (node (lf 1384489) (lf 16643981317) (lf 1384489) (lf 1384489)) (lf 7121298999747529801888) (lf 52232909938719)) (node (node (lf 1243008891726479364) (lf 3260687) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 15906250925) (lf 16644186232) (lf 15906250925) (lf 15906250925)) (lf 99135754527527676485861384) (lf 130307497435301)) (node (node (lf 10404224882845128286226) (lf 3359035) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 855785096552431766) (lf 139650862661696) (lf 855785096552431766) (lf 855785096552431766)) (lf 14027448519) (lf 15906726059)) (node (node (lf 53330676293657) (lf 3391851) (lf 53330676293657) (lf 53330676293657)) (lf 139101174472861) (lf 136904298930391) (lf 1153052362330144944))) (node (node (node (lf 237573) (lf 70927023611969) (lf 237573) (lf 237573)) (node (lf 101716705222823) (lf 12483354682) (lf 101716705222823) (lf 101716705222823)) (lf 55530505150531) (lf 122610245099679)) (node (node (lf 30238650343447) (lf 3424537) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819243183) (lf 136349643374616) (lf 12819243183) (lf 12819243183)) (lf 50032947060803) (lf 128108608413863)) (node (node (lf 1946378261) (lf 3195205) (lf 1946378261) (lf 1946378261)) (node (lf 12416639129) (lf 138552827412566) (lf 12416639129) (lf 12416639129)) (lf 14027448525) (lf 130307900350637)) (node (node (lf 2617548835) (lf 3506553) (lf 2617548835) (lf 2617548835)) (lf 69823216705583) (lf 1794139) (lf 13872528070709319761976))) (node (node (node (lf 647215) (lf 141304224751809) (lf 647215) (lf 647215)) (node (lf 32438613270563) (lf 15704580202) (lf 32438613270563) (lf 32438613270563)) (lf 56629748359235) (lf 106390194929471084095471648)) (node (node (lf 118209782145171) (lf 3391779) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953460911) (lf 102266795671606) (lf 12953460911) (lf 12953460911)) (lf 1679437) (lf 57731139051561)) (node (node (lf 14832345237) (lf 3211601) (lf 14832345237) (lf 14832345237)) (node (lf 136902151184537) (lf 128658162139236) (lf 136902151184537) (lf 136902151184537)) (lf 1761367) (lf 69826438291503)) (node (node (lf 15369281699) (lf 3539327) (lf 15369281699) (lf 15369281699)) (lf 140200551833759) (lf 53332555816989) (lf 2089147)))) (node (node (node (node (lf 1597603) (lf 141304224653501) (lf 1597603) (lf 1597603)) (node (lf 127004935774371) (lf 14362001413) (lf 127004935774371) (lf 127004935774371)) (lf 106115691421857) (lf 1826911)) (node (node (lf 1712273) (lf 3514795) (lf 1712273) (lf 1712273)) (node (lf 4094042157) (lf 14362484822) (lf 4094042157) (lf 4094042157)) (lf 8486466154191170060422) (lf 9445746397716005191840)) (node (node (lf 119309428007063) (lf 3522863) (lf 119309428007063) (lf 119309428007063)) (node (lf 1396149973103861782) (lf 136351925076026) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 1695823) (lf 15638012073)) (node (node (lf 14966579355) (lf 3514795) (lf 14966579355) (lf 14966579355)) (lf 68723839311917) (lf 66526426882121) (lf 16040927441))) (node (node (node (lf 1122439) (lf 17249067199) (lf 1122439) (lf 1122439)) (node (lf 57727112241161) (lf 17046683653) (lf 57727112241161) (lf 57727112241161)) (lf 9445602264933327044768) (lf 69825364418591)) (node (node (lf 10268876947) (lf 3424531) (lf 10268876947) (lf 10268876947)) (node (lf 8707709976289488486564) (lf 17046839422) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 110514274869385) (lf 129757741613220)) (node (node (lf 120407194837147) (lf 3506491) (lf 120407194837147) (lf 120407194837147)) (node (lf 35737953558553) (lf 125357748158536) (lf 35737953558553) (lf 35737953558553)) (lf 14966972619) (lf 59930565189709)) (node (node (lf 123705863954589) (lf 3285391) (lf 123705863954589) (lf 123705863954589)) (lf 1564735) (lf 136903762043033) (lf 1153051262549885104))) (node (node (node (lf 630813) (lf 70926620958785) (lf 630813) (lf 630813)) (node (lf 128104984289445) (lf 13422878792) (lf 128104984289445) (lf 128104984289445)) (lf 125907571876035) (lf 8265145767599913156766)) (node (node (lf 47832446984211) (lf 3162395) (lf 47832446984211) (lf 47832446984211)) (node (lf 16040452267) (lf 102265856147496) (lf 16040452267) (lf 16040452267)) (lf 58829979607107) (lf 127558852591782)) (node (node (lf 4093878293) (lf 3342663) (lf 4093878293) (lf 4093878293)) (node (lf 136902151184567) (lf 126458467762266) (lf 136902151184567) (lf 136902151184567)) (lf 15101206733) (lf 16980484301)) (node (node (lf 11476967587) (lf 3375485) (lf 11476967587) (lf 11476967587)) (lf 106115691405495) (lf 1558297154291458122) (lf 136904835801273))) (node (node (node (lf 1695889) (lf 17249018081) (lf 1695889) (lf 1695889)) (node (lf 10994520702001000833058) (lf 16912539772) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 56630687948871) (lf 123710025212113)) (node (node (lf 7896026202252887867526) (lf 3211559) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12953460905) (lf 119858981978166) (lf 12953460905) (lf 12953460905)) (lf 7315497035) (lf 128108608659657)) (node (node (lf 2214846491) (lf 3424599) (lf 2214846491) (lf 2214846491)) (node (lf 34638710399003) (lf 128658296356966) (lf 34638710399003) (lf 34638710399003)) (lf 1540279456911376406) (lf 17114718443)) (node (node (lf 15369347237) (lf 139269) (lf 15369347237) (lf 15369347237)) (lf 9371810785588751483038) (lf 12839492374438441746460) (lf 1144052859522465978))))) (node (node (node (node (node (lf 286725) (lf 8389501021) (lf 286725) (lf 286725)) (node (lf 56627600613411) (lf 10201636888) (lf 56627600613411) (lf 56627600613411)) (lf 35738356162593) (lf 14832853197)) (node (node (lf 1695903) (lf 3162371) (lf 1695903) (lf 1695903)) (node (lf 129204227498147) (lf 11274616849) (lf 129204227498147) (lf 129204227498147)) (lf 118210990497987) (lf 123710025179297)) (node (node (lf 48930482233367) (lf 3408169) (lf 48930482233367) (lf 48930482233367)) (node (lf 12684927125) (lf 136351656640566) (lf 12684927125) (lf 12684927125)) (lf 14027432139) (lf 136904835915977)) (node (node (lf 4228112411) (lf 3391835) (lf 4228112411) (lf 4228112411)) (node (lf 11584834534455803985946) (lf 138554169589866) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 119311441649815) (lf 16040911023))) (node (node (node (lf 303109) (lf 70927023726687) (lf 303109) (lf 303109)) (node (lf 127005338427555) (lf 15033475168) (lf 127005338427555) (lf 127005338427555)) (lf 106115691323553) (lf 53332690001999)) (node (node (lf 1234000593027235859) (lf 3244301) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 97318390292645) (lf 15301640209) (lf 97318390292645) (lf 97318390292645)) (lf 57729796874311) (lf 7315726437)) (node (node (lf 7969822186296669536392) (lf 3359031) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 105015777091735) (lf 119859653066816) (lf 105015777091735) (lf 105015777091735)) (lf 5302214727) (lf 61030211084331)) (node (node (lf 1318945) (lf 3359079) (lf 1318945) (lf 1318945)) (lf 12685107373) (lf 66526963769369) (lf 15906709713))) (node (node (node (lf 110512261243017) (lf 1153061708313116862) (lf 110512261243017) (lf 110512261243017)) (node (lf 89464347826474012186542088) (lf 10200743943) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 1450199766641705027) (lf 123710025162959)) (node (node (lf 10537345173) (lf 3277077) (lf 10537345173) (lf 10537345173)) (node (lf 3154468903) (lf 109961363914776) (lf 3154468903) (lf 3154468903)) (lf 128106595131529) (lf 1612349146718330950)) (node (node (lf 837756402579759250) (lf 3408193) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 35737953443865) (lf 139651399532616) (lf 35737953443865) (lf 35737953443865)) (lf 8781650092566125297862) (lf 13429788191944442740780)) (node (node (lf 123708011454621) (lf 3342709) (lf 123708011454621) (lf 123708011454621)) (lf 35738356211759) (lf 14564270233) (lf 2039929))) (node (node (node (lf 1417373) (lf 141304358969569) (lf 1417373) (lf 1417373)) (node (lf 8560118009301034123428) (lf 15033171975) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 125907840344261) (lf 1843297)) (node (node (lf 100615582834835) (lf 3359007) (lf 100615582834835) (lf 100615582834835)) (node (lf 35737416622121) (lf 123156577386536) (lf 35737416622121) (lf 35737416622121)) (lf 120410282221763) (lf 57731273498697)) (node (node (lf 10537361557) (lf 3490121) (lf 10537361557) (lf 10537361557)) (node (lf 12953526425) (lf 125359358771296) (lf 12953526425) (lf 12953526425)) (lf 14564237461) (lf 1957999)) (node (node (lf 55528357437477) (lf 3539325) (lf 55528357437477) (lf 55528357437477)) (lf 140200686117047) (lf 14967087323) (lf 1153058409375531192)))) (node (node (node (node (lf 1335429) (lf 17249050861) (lf 1335429) (lf 1335429)) (node (lf 30239724199971) (lf 12214902838) (lf 30239724199971) (lf 30239724199971)) (lf 96718788228421268288241712) (lf 16980386013)) (node (node (lf 139273) (lf 3227907) (lf 139273) (lf 139273)) (node (lf 1053937981860438178) (lf 12482723857) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 127008023060679) (lf 141302345474257)) (node (node (lf 84628054252200188107210772) (lf 3522857) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12617810068) (lf 109963645616186) (lf 12617810068) (lf 12617810068)) (lf 14027432133) (lf 15638241481)) (node (node (lf 86441664369572614550798358) (lf 3178845) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12819325099) (lf 139654889193596) (lf 12819325099) (lf 12819325099)) (lf 118761685827734) (lf 131407411994831))) (node (node (node (lf 1351813) (lf 1720445434923434078) (lf 1351813) (lf 1351813)) (node (lf 8486285992611741450374) (lf 15436128358) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 106115557105825) (lf 69825498701855)) (node (node (lf 84672462880915) (lf 3162383) (lf 84672462880915) (lf 84672462880915)) (node (lf 15906218155) (lf 15704342545) (lf 15906218155) (lf 15906218155)) (lf 99135754491495030974873608) (lf 130307766132933)) (node (node (lf 50031738724379) (lf 3506487) (lf 50031738724379) (lf 50031738724379)) (node (lf 104465954168998) (lf 128655746220096) (lf 104465954168998) (lf 104465954168998)) (lf 7449731143) (lf 1630363545496281130)) (node (node (lf 35736342732825) (lf 3506535) (lf 35736342732825) (lf 35736342732825)) (lf 12953559197) (lf 16711885015) (lf 17248886961))) (node (node (node (lf 237585) (lf 70927023841345) (lf 237585) (lf 237585)) (node (lf 101716168335525) (lf 12214255623) (lf 101716168335525) (lf 101716168335525)) (lf 111063963566275) (lf 140202833862815)) (node (node (lf 17044108140563) (lf 3277079) (lf 17044108140563) (lf 17044108140563)) (node (lf 91277957943850287122169894) (lf 125354526933016) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 8560262142083443769480) (lf 1612349146650951718)) (node (node (lf 981886983952621714) (lf 3424579) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 11511308765289750265880) (lf 126458199326806) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 12396576851988690042896) (lf 15906726061)) (node (node (lf 8265006124671624773776) (lf 3424633) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 34638576148527) (lf 136904298930329) (lf 8121032793))) (node (node (node (lf 253969) (lf 141304358772929) (lf 253969) (lf 253969)) (node (lf 8560118009301034107016) (lf 15435874311) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1630279) (lf 70925010313249)) (node (node (lf 118209782161559) (lf 3178785) (lf 118209782161559) (lf 118209782161559)) (node (lf 11879702701) (lf 136350717116456) (lf 11879702701) (lf 11879702701)) (lf 1053955576194228418) (lf 57731273269289)) (node (node (lf 12684894365) (lf 3342667) (lf 12684894365) (lf 12684894365)) (node (lf 16711622809) (lf 138553498501216) (lf 16711622809) (lf 16711622809)) (lf 14497120404) (lf 69826438324303)) (node (node (lf 125905424130211) (lf 3441023) (lf 125905424130211) (lf 125905424130211)) (lf 105015911309471) (lf 1810525) (lf 2072763)))) (node (node (node (node (lf 1597575) (lf 16980484285) (lf 1597575) (lf 1597575)) (node (lf 88859811084653856798556166) (lf 12885991488) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 96718788228420168508112928) (lf 16980353229)) (node (node (lf 1187977) (lf 3416479) (lf 1187977) (lf 1187977)) (node (lf 3288703019) (lf 13422362641) (lf 3288703019) (lf 3288703019)) (lf 127008023109831) (lf 123709622460577)) (node (node (lf 88520954929301) (lf 3440941) (lf 88520954929301) (lf 88520954929301)) (node (lf 31339772698647) (lf 125356808634426) (lf 31339772698647) (lf 31339772698647)) (lf 15906480325) (lf 128108474212521)) (node (node (lf 14966595743) (lf 3408225) (lf 14966595743) (lf 14966595743)) (lf 35738222026797) (lf 53332287348809) (lf 9372022478413690945710))) (node (node (node (lf 188423) (lf 1720444884026638398) (lf 188423) (lf 188423)) (node (lf 26940786663433) (lf 16644087928) (lf 26940786663433) (lf 26940786663433)) (lf 9445602264933595545776) (lf 69825364451407)) (node (node (lf 1243008891927830532) (lf 3293455) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 12684992677) (lf 16912449553) (lf 12684992677) (lf 12684992677)) (lf 114912455614661) (lf 129757943210180)) (node (node (lf 10404368998033204142098) (lf 3391803) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 104465886920854) (lf 117661166649416) (lf 104465886920854) (lf 104465886920854)) (lf 14966989007) (lf 1071986469458493610)) (node (node (lf 87045020344130017658339344) (lf 3441003) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 16980091053) (lf 123709622509721) (lf 1071986469257216176))) (node (node (node (lf 368645) (lf 70926889590881) (lf 368645) (lf 368645)) (node (lf 128104984289447) (lf 12885426183) (lf 128104984289447) (lf 128104984289447)) (lf 11953940561512599404548) (lf 140202699579599)) (node (node (lf 47830836387863) (lf 3473689) (lf 47830836387863) (lf 47830836387863)) (node (lf 16040468655) (lf 138548666662936) (lf 16040468655) (lf 16040468655)) (lf 58829979623499) (lf 131407143297191)) (node (node (lf 4093878299) (lf 3162439) (lf 4093878299) (lf 4093878299)) (node (lf 16711622839) (lf 139652339056726) (lf 16711622839) (lf 16711622839)) (lf 14027448521) (lf 16980484325)) (node (node (lf 2886000675) (lf 3539321) (lf 2886000675) (lf 2886000675)) (lf 69823216705567) (lf 52233044189259) (lf 141303956185305))) (node (node (node (lf 9961593105864873607174) (lf 17249050849) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 58827831877675) (lf 16643981319) (lf 58827831877675) (lf 58827831877675)) (lf 47834058006599) (lf 106390194929471083827036192)) (node (node (lf 118209782210711) (lf 3522851) (lf 118209782210711) (lf 118209782210711)) (node (lf 106114751766697) (lf 105565330604086) (lf 106114751766697) (lf 106114751766697)) (lf 5436448843) (lf 66527500509225)) (node (node (lf 14832607389) (lf 3342673) (lf 14832607389) (lf 14832607389)) (node (lf 136901614182553) (lf 136354743648356) (lf 136901614182553) (lf 136901614182553)) (lf 1540282755513507910) (lf 13503584176538449985582)) (node (node (lf 11611218085) (lf 57349) (lf 11611218085) (lf 11611218085)) (lf 7084410014100092207262) (lf 68725718605853) (lf 1925339)))) (node (node (node (node (lf 873787397950718084) (lf 141304224522429) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 100617059377319) (lf 14362386518) (lf 100617059377319) (lf 100617059377319)) (lf 141300197744829) (lf 53332690034775)) (node (node (lf 1204243) (lf 3547567) (lf 1204243) (lf 1204243)) (node (lf 7315267629) (lf 14630469649) (lf 7315267629) (lf 7315267629)) (lf 8486466157489704943750) (lf 9445746397716005126304)) (node (node (lf 101715631349909) (lf 3178801) (lf 101715631349909) (lf 101715631349909)) (node (lf 1396146674501730326) (lf 138550948364346) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 5436465227) (lf 136904835670185)) (node (node (lf 12819095703) (lf 3539297) (lf 12819095703) (lf 12819095703)) (lf 11658900734477227884572) (lf 48934106505241) (lf 16040927409))) (node (node (node (lf 1237127) (lf 141304358756543) (lf 1237127) (lf 1237127)) (node (lf 57727649128457) (lf 17046741118) (lf 57727649128457) (lf 57727649128457)) (lf 9445602263833815416992) (lf 105784551419033653416149022)) (node (node (lf 10537312403) (lf 3490067) (lf 10537312403) (lf 10537312403)) (node (lf 1433647) (lf 92369177608216) (lf 1433647) (lf 1433647)) (lf 119311039013061) (lf 1062977070777794724)) (node (node (lf 102814874558611) (lf 3522875) (lf 102814874558611) (lf 102814874558611)) (node (lf 66524816023607) (lf 126457259802696) (lf 66524816023607) (lf 66524816023607)) (lf 16040714443) (lf 59930565189677)) (node (node (lf 106113677910169) (lf 3309935) (lf 106113677910169) (lf 106113677910169)) (lf 35738356244535) (lf 15101272265) (lf 1024121))) (node (node (node (lf 9887797121271134814212) (lf 141304359002361) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128105521160357) (lf 14362001415) (lf 128105521160357) (lf 128105521160357)) (lf 13758931139) (lf 9371954918371161194654)) (node (node (lf 47832447049751) (lf 3195163) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819226791) (lf 105564391079976) (lf 12819226791) (lf 12819226791)) (lf 12175256455500821782594) (lf 1071984270166769830)) (node (node (lf 6241361941) (lf 3375433) (lf 6241361941) (lf 6241361941)) (node (lf 101717107875993) (lf 128657491050586) (lf 101717107875993) (lf 101717107875993)) (lf 15101206729) (lf 16980484269)) (node (node (lf 11476983971) (lf 3391869) (lf 11476983971) (lf 11476983971)) (lf 106115691405487) (lf 1558297154291458074) (lf 140754200363224))) (node (node (node (lf 1302663) (lf 17249018049) (lf 1302663) (lf 1302663)) (node (lf 10994736874783114616866) (lf 17046683655) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 98531217785703672605851654) (lf 141302345490653)) (node (node (lf 7896026205551489900678) (lf 3227943) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 7084346957107568115856) (lf 123157516910646) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 5436448837) (lf 128108608659625)) (node (node (lf 2214846487) (lf 3473751) (lf 2214846487) (lf 2214846487)) (node (lf 33539064422427) (lf 136354877866086) (lf 33539064422427) (lf 33539064422427)) (lf 12617996333166656798742) (lf 16040943823)) (node (node (lf 8412490009117514285188) (lf 1187845) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 9371810785588483047582) (lf 15101305051) (lf 2072701))))) (node (node (node (node (node (lf 548869) (lf 8389500989) (lf 548869) (lf 548869)) (node (lf 30239724216359) (lf 11274616837) (lf 30239724216359) (lf 30239724216359)) (lf 35738221944865) (lf 16980353243)) (node (node (lf 1695919) (lf 3187075) (lf 1695919) (lf 1695919)) (node (lf 102816082649251) (lf 11275477032) (lf 102816082649251) (lf 102816082649251)) (lf 127007083520195) (lf 141302345490641)) (node (node (lf 48932092846103) (lf 3424553) (lf 48932092846103) (lf 48932092846103)) (node (lf 12617973924) (lf 138550679928886) (lf 12617973924) (lf 12617973924)) (lf 13758980293) (lf 136904835915945)) (node (node (lf 4228112407) (lf 3440987) (lf 4228112407) (lf 4228112407)) (node (lf 1414163272302936090) (lf 139653681234026) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 122609976533143) (lf 17114718415))) (node (node (node (lf 565253) (lf 70927023726655) (lf 565253) (lf 565253)) (node (lf 127005875298467) (lf 15301640197) (lf 127005875298467) (lf 127005875298467)) (lf 106115557171377) (lf 69825498701911)) (node (node (lf 10134659219) (lf 3260685) (lf 10134659219) (lf 10134659219)) (node (lf 11879686315) (lf 15302008932) (lf 11879686315) (lf 11879686315)) (lf 44535120453641) (lf 7315693605)) (node (node (lf 7969822190145161576584) (lf 3408183) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 101717107859607) (lf 123158187999296) (lf 101717107859607) (lf 101717107859607)) (lf 6375989323) (lf 59930564976683)) (node (node (lf 35736342749209) (lf 3408231) (lf 35736342749209) (lf 35736342749209)) (lf 12685107357) (lf 66526426767385) (lf 17248919761))) (node (node (node (lf 6198790635083801870468) (lf 2105473) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 89464347826477860678582280) (lf 10201653272) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 13356277955) (lf 140202833862871)) (node (node (lf 1253525) (lf 3162391) (lf 1253525) (lf 1253525)) (node (lf 4228243495) (lf 117657945423896) (lf 4228243495) (lf 4228243495)) (lf 7969930299079227113608) (lf 1612349146718330918)) (node (node (lf 981871590655615122) (lf 3440961) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 66524816023593) (lf 119861129461846) (lf 66524816023593) (lf 66524816023593)) (lf 1712209) (lf 15906726117)) (node (node (lf 123708011454617) (lf 3252619) (lf 123708011454617) (lf 123708011454617)) (lf 69823350956087) (lf 16711884953) (lf 8658034793))) (node (node (node (lf 1679517) (lf 141304358969537) (lf 1679517) (lf 1679517)) (node (lf 8560081976655523119240) (lf 15033491552) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 15369576645) (lf 53332690051105)) (node (node (lf 118207768879251) (lf 3408159) (lf 118207768879251) (lf 118207768879251)) (node (lf 35737416605737) (lf 125355600674856) (lf 35737416605737) (lf 35737416605737)) (lf 129206375243971) (lf 57731273498665)) (node (node (lf 12684861595) (lf 3539273) (lf 12684861595) (lf 12684861595)) (node (lf 16711688377) (lf 126458870415456) (lf 16711688377) (lf 16711688377)) (lf 14832672917) (lf 69826438324327)) (node (node (lf 10773348923200854310916) (lf 3359103) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 140200686117039) (lf 14832853147) (lf 2089213)))) (node (node (node (node (lf 1597573) (lf 17249050845) (lf 1597573) (lf 1597573)) (node (lf 56628003266595) (lf 12482723845) (lf 56628003266595) (lf 56628003266595)) (lf 96718788228421268288241696) (lf 15101304989)) (node (node (lf 270353) (lf 3252619) (lf 270353) (lf 270353)) (node (lf 1053944579064430763) (lf 12483436602) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 118211393151171) (lf 123709890896033)) (node (node (lf 84628054252196339615170568) (lf 3162411) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 103366442385556) (lf 117660227125306) (lf 103366442385556) (lf 103366442385556)) (lf 14832771277) (lf 15638241449)) (node (node (lf 10805829787) (lf 3318163) (lf 10805829787) (lf 10805829787)) (lf 12819325083) (lf 999917878962077846) (lf 131407411994799))) (node (node (node (lf 1613957) (lf 1720445434923434046) (lf 1613957) (lf 1613957)) (node (lf 8486322024707362447494) (lf 15704342533) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 141300197728433) (lf 52232909938767)) (node (node (lf 1220629) (lf 3211535) (lf 1220629) (lf 1220629)) (node (lf 11879686309) (lf 15704662122) (lf 11879686309) (lf 11879686309)) (lf 99135754527523827993837576) (lf 130307766132901)) (node (node (lf 50031738740763) (lf 3522871) (lf 50031738740763) (lf 50031738740763)) (node (lf 104465954168982) (lf 136352327729216) (lf 104465954168982) (lf 104465954168982)) (lf 7449862223) (lf 1630362445917274154)) (node (node (lf 53328528777241) (lf 3539303) (lf 53328528777241) (lf 53328528777241)) (lf 16980123837) (lf 14564384921) (lf 15638077617))) (node (node (node (lf 368657) (lf 70927023808609) (lf 368657) (lf 368657)) (node (lf 92919941079177) (lf 12214919222) (lf 92919941079177) (lf 92919941079177)) (lf 1613893) (lf 122610245099727)) (node (node (lf 30238247673875) (lf 3375385) (lf 30238247673875) (lf 30238247673875)) (node (lf 11879702699) (lf 126454038577176) (lf 11879702699) (lf 11879702699)) (lf 8560262142083443753096) (lf 131407277777095)) (node (node (lf 1286173) (lf 3457347) (lf 1286173) (lf 1286173)) (node (lf 12953526455) (lf 128657222615126) (lf 12953526455) (lf 12953526455)) (lf 12396644407632502292496) (lf 139104127639781)) (node (node (lf 8265006124671490523280) (lf 3449251) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 34638576148511) (lf 136903761928345) (lf 8121032761))) (node (node (node (lf 385041) (lf 17249050873) (lf 385041) (lf 385041)) (node (lf 1400875) (lf 15436144742) (lf 1400875) (lf 1400875)) (lf 43435608825923) (lf 106390194929471084095537232)) (node (node (lf 100615985488019) (lf 3211553) (lf 100615985488019) (lf 100615985488019)) (node (lf 106114751783081) (lf 138549740404776) (lf 106114751783081) (lf 106114751783081)) (lf 1053962173398221003) (lf 66527500738633)) (node (node (lf 14832378013) (lf 3359055) (lf 14832378013) (lf 14832378013)) (node (lf 106115288604825) (lf 139653010145376) (lf 106115288604825) (lf 106115288604825)) (lf 14765555860) (lf 69826438324271)) (node (node (lf 11611185315) (lf 3473791) (lf 11611185315) (lf 11611185315)) (lf 140200551866551) (lf 53332555817037) (lf 2089195)))) (node (node (node (node (lf 1335443) (lf 16980353213) (lf 1335443) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 13422362629) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 106115691421881) (lf 16980353181)) (node (node (lf 1319057) (lf 3449251) (lf 1319057) (lf 1319057)) (node (lf 7315234859) (lf 13422960712) (lf 7315234859) (lf 7315234859)) (lf 7896134315035445444742) (lf 9445746397716005191888)) (node (node (lf 101715094462613) (lf 3457325) (lf 101715094462613) (lf 101715094462613)) (node (lf 34638307581975) (lf 126456320278586) (lf 34638307581975) (lf 34638307581975)) (lf 15906611405) (lf 16712016073)) (node (node (lf 10671579287) (lf 3440993) (lf 10671579287) (lf 10671579287)) (lf 35738222026781) (lf 66526963769431) (lf 17248936173))) (node (node (node (lf 319495) (lf 17249067247) (lf 319495) (lf 319495)) (node (lf 57727649128487) (lf 16912449541) (lf 57727649128487) (lf 57727649128487)) (lf 9445602264933595545760) (lf 69825364451359)) (node (node (lf 86321931657363) (lf 3326223) (lf 86321931657363) (lf 86321931657363)) (node (lf 15906218149) (lf 16912621692) (lf 15906218149) (lf 15906218149)) (lf 119310502125765) (lf 129757943210148)) (node (node (lf 87421711769747) (lf 3440955) (lf 87421711769747) (lf 87421711769747)) (node (lf 1515577) (lf 119860189937736) (lf 1515577) (lf 1515577)) (lf 16040730831) (lf 1941613)) (node (node (lf 87046200935750735069642768) (lf 3457387) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 16980091037) (lf 136903762043081) (lf 1153052362329948336))) (node (node (node (lf 630789) (lf 70926889590849) (lf 630789) (lf 630789)) (node (lf 128105521160359) (lf 12886007872) (lf 128105521160359) (lf 128105521160359)) (lf 112713432342723) (lf 140202699579551)) (node (node (lf 47832447000599) (lf 3490073) (lf 47832447000599) (lf 47832447000599)) (node (lf 11745452199) (lf 139648178307096) (lf 11745452199) (lf 11745452199)) (lf 50033081278531) (lf 130857454854342)) (node (node (lf 6241361947) (lf 3227975) (lf 6241361947) (lf 6241361947)) (node (lf 106115288719529) (lf 123159932829786) (lf 106115288719529) (lf 106115288719529)) (lf 15101206735) (lf 15906676941)) (node (node (lf 1306066984232058915) (lf 3187075) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 69823216672815) (lf 51133398212635) (lf 141303956185273))) (node (node (node (lf 1302673) (lf 17249050817) (lf 1302673) (lf 1302673)) (node (lf 58827831894059) (lf 16644104312) (lf 58827831894059) (lf 58827831894059)) (lf 56630151028807) (lf 106390194929469984315408416)) (node (node (lf 6715326495144419672198) (lf 3195173) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11879686313) (lf 109963377180726) (lf 11879686313) (lf 11879686313)) (lf 5167996997) (lf 15638257893)) (node (node (lf 8117414157133615939732) (lf 3359063) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 9150449853405433495704) (lf 138553766936676) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 12617996333166656798742) (lf 13503584176538181550126)) (node (node (lf 125905692598437) (lf 1105925) (lf 125905692598437) (lf 125905692598437)) (lf 9371810785588751548590) (lf 68725987057741) (lf 1925307)))) (node (node (node (node (lf 1089541) (lf 139104127525053) (lf 1089541) (lf 1089541)) (node (lf 127005338443943) (lf 14630469637) (lf 127005338443943) (lf 127005338443943)) (lf 106115691389105) (lf 53332690034767)) (node (node (lf 1543675923) (lf 3383707) (lf 1543675923) (lf 1543675923)) (node (lf 4094009381) (lf 14630920282) (lf 4094009381) (lf 4094009381)) (lf 1646665) (lf 9445746397715736690848)) (node (node (lf 6789122479188201341064) (lf 3211569) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11437260579666835849238) (lf 139650460008506) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 5436465223) (lf 9150634525732254580904)) (node (node (lf 14966579351) (lf 3375461) (lf 14966579351) (lf 14966579351)) (lf 12953559227) (lf 66526426882073) (lf 17248936113))) (node (node (node (lf 1368199) (lf 17114718399) (lf 1368199) (lf 1368199)) (node (lf 89462576903014139050622984) (lf 1187847) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 1597507) (lf 123710025195735)) (node (node (lf 10537312403) (lf 3178773) (lf 10537312403) (lf 10537312403)) (node (lf 3288719399) (lf 100065759117336) (lf 3288719399) (lf 3288719399)) (lf 128107132035269) (lf 1892455)) (node (node (lf 120407060603027) (lf 3277117) (lf 120407060603027) (lf 120407060603027)) (node (lf 31339772715033) (lf 128656283091016) (lf 31339772715033) (lf 31339772715033)) (lf 14966972615) (lf 68726792478797)) (node (node (lf 123705863954585) (lf 3342703) (lf 123705863954585) (lf 123705863954585)) (lf 35738356244527) (lf 16711950553) (lf 991333))) (node (node (node (lf 1286289) (lf 17249067261) (lf 1286289) (lf 1286289)) (node (lf 128104447385737) (lf 14362402902) (lf 128104447385737) (lf 128104447385737)) (lf 125907840311491) (lf 9371954918371161129118)) (node (node (lf 84022336846697872777953286) (lf 3244315) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16040452263) (lf 109962437656616) (lf 16040452263) (lf 16040452263)) (lf 12175328513094859710530) (lf 130857387475110)) (node (node (lf 6241624093) (lf 3408201) (lf 6241624093) (lf 6241624093)) (node (lf 136901614297257) (lf 136354072559706) (lf 136901614297257) (lf 136901614297257)) (lf 8265082710607389065360) (lf 139104127590605)) (node (node (lf 93469629776035) (lf 3416479) (lf 93469629776035) (lf 93469629776035)) (lf 106115691405471) (lf 12765570287955624935450) (lf 140754200363192))) (node (node (node (lf 1433735) (lf 141303956119745) (lf 1433735) (lf 1433735)) (node (lf 96218878664867) (lf 17046757502) (lf 96218878664867) (lf 96218878664867)) (lf 98531217821732469624815622) (lf 123710025212065)) (node (node (lf 7896026205551422750854) (lf 3260711) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12685090981) (lf 125356540198966) (lf 12685090981) (lf 12685090981)) (lf 6241787981) (lf 16712016103)) (node (node (lf 4228128799) (lf 3490135) (lf 4228128799) (lf 4228128799)) (node (lf 34638576050203) (lf 138553901154406) (lf 34638576050203) (lf 34638576050203)) (lf 1540282755446259734) (lf 16040943791)) (node (node (lf 1368103) (lf 1089553) (lf 1368103) (lf 1368103)) (lf 9371806279240076607646) (lf 123709890977997) (lf 8658067565))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 8389369917) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 56628003282983) (lf 11275378728) (lf 56628003282983) (lf 56628003282983)) (lf 70922862567473) (lf 14832853149)) (node (node (lf 927837191354318982) (lf 3195139) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129204361715875) (lf 12214255633) (lf 129204361715875) (lf 129204361715875)) (lf 118211393167559) (lf 123710025113761)) (node (node (lf 84626873552489231146975240) (lf 3457321) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12617973908) (lf 139650191573046) (lf 12617973908) (lf 12617973908)) (lf 14832738507) (lf 128108608430249)) (node (node (lf 6375596055) (lf 3473755) (lf 6375596055) (lf 6375596055)) (node (lf 1414164371814563866) (lf 138555109113976) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 122060287959238) (lf 17114718383))) (node (node (node (lf 1122437) (lf 70927023595583) (lf 1122437) (lf 1122437)) (node (lf 127005875364007) (lf 15301910628) (lf 127005875364007) (lf 127005875364007)) (lf 106115557171361) (lf 53332690001951)) (node (node (lf 10403094675) (lf 3293453) (lf 10403094675) (lf 10403094675)) (node (lf 11611234469) (lf 15435874321) (lf 11611234469) (lf 11611234469)) (lf 99135754527527676485877828) (lf 6778560549)) (node (node (lf 7969822190145161560200) (lf 3424567) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 105015642742935) (lf 125357211287616) (lf 105015642742935) (lf 105015642742935)) (lf 7449731147) (lf 61030076604459)) (node (node (lf 53328528793625) (lf 3424615) (lf 53328528793625) (lf 53328528793625)) (lf 16980091067) (lf 15101272279) (lf 15906513073))) (node (node (node (lf 7379382255801213173892) (lf 70927023841401) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 89464347826477860678565896) (lf 11274616839) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 13624713411) (lf 123710025162911)) (node (node (lf 1286293) (lf 3211543) (lf 1286293) (lf 1286293)) (node (lf 7449468967) (lf 119856968712216) (lf 7449468967) (lf 7449468967)) (lf 8560226109437932765320) (lf 1612345848116068390)) (node (node (lf 981886983952629915) (lf 3522881) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 66524816023577) (lf 123159664394326) (lf 66524816023577) (lf 66524816023577)) (lf 53331750412361) (lf 16980484331)) (node (node (lf 7084274890716363292816) (lf 3375481) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 69823350956079) (lf 136904298930377) (lf 8658034777))) (node (node (node (lf 1679533) (lf 17249067233) (lf 1679533) (lf 1679533)) (node (lf 8560118005452542083208) (lf 15301640199) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 15369609413) (lf 53332689952801)) (node (node (lf 100615985504407) (lf 3440927) (lf 100615985504407) (lf 100615985504407)) (node (lf 11215841098488869093392) (lf 126455112319016) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 129206509461699) (lf 66527500755017)) (node (node (lf 14832345243) (lf 3162443) (lf 14832345243) (lf 14832345243)) (node (lf 12416524441) (lf 128657893703776) (lf 12416524441) (lf 12416524441)) (lf 14765719748) (lf 61030076833871)) (node (node (lf 95119098552483) (lf 3383707) (lf 95119098552483) (lf 95119098552483)) (lf 140200686117023) (lf 14967070875) (lf 2072811)))) (node (node (node (node (lf 1204359) (lf 17249050813) (lf 1204359) (lf 1204359)) (node (lf 56628540137507) (lf 12483338298) (lf 56628540137507) (lf 56628540137507)) (lf 96718788228421268288176160) (lf 139103322218701)) (node (node (lf 401425) (lf 3285391) (lf 401425) (lf 401425)) (node (lf 1053944579064422562) (lf 12885426193) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 127007486173379) (lf 141302345474209)) (node (node (lf 84628054252200188107210760) (lf 3195179) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1499191) (lf 119859250413626) (lf 1499191) (lf 1499191)) (lf 15906513101) (lf 136904835899593)) (node (node (lf 10805829783) (lf 3342687) (lf 10805829783) (lf 10805829783)) (lf 855787295844155546) (lf 122060220711062) (lf 140203773452495))) (node (node (node (lf 1105927) (lf 1720445434923302974) (lf 1105927) (lf 1105927)) (node (lf 8486322024707295297670) (lf 15704563818) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 106115288670369) (lf 69825364451415)) (node (node (lf 15944596496403) (lf 3244303) (lf 15944596496403) (lf 15944596496403)) (node (lf 12685025453) (lf 16643981329) (lf 12685025453) (lf 12685025453)) (lf 99135754527527676485877768) (lf 128108474179749)) (node (node (lf 50031738707987) (lf 3178809) (lf 50031738707987) (lf 50031738707987)) (node (lf 101167352037526) (lf 138551351017536) (lf 101167352037526) (lf 101167352037526)) (lf 100949364644900102929465414) (lf 1630363545428901930)) (node (node (lf 53330676293661) (lf 3359083) (lf 53330676293661) (lf 53330676293661)) (lf 139101174472877) (lf 123709622509769) (lf 1153052362330144976))) (node (node (node (lf 630801) (lf 70927023808577) (lf 630801) (lf 630801)) (node (lf 128104447402149) (lf 12482723847) (lf 128104447402149) (lf 128104447402149)) (lf 55530236715075) (lf 140202699612375)) (node (node (lf 47830433718291) (lf 3408153) (lf 47830433718291) (lf 47830433718291)) (node (lf 11879702695) (lf 128653061865496) (lf 11879702695) (lf 11879702695)) (lf 1663051) (lf 131407277777063)) (node (node (lf 2214830107) (lf 3178821) (lf 2214830107) (lf 2214830107)) (node (lf 12416639145) (lf 136353804124246) (lf 12416639145) (lf 12416639145)) (lf 123709085573325) (lf 130307900350669)) (node (node (lf 1335331) (lf 3473785) (lf 1335331) (lf 1335331)) (lf 69823216705591) (lf 9150593986187843141784) (lf 8120901689))) (node (node (node (lf 647185) (lf 141304224751841) (lf 647185) (lf 647185)) (node (lf 58827026571307) (lf 15704342535) (lf 58827026571307) (lf 58827026571307)) (lf 47833655337027) (lf 106390194929471084095537184)) (node (node (lf 118208171532435) (lf 3277089) (lf 118208171532435) (lf 118208171532435)) (node (lf 11879702697) (lf 139649252048936) (lf 11879702697) (lf 11879702697)) (lf 1053962173263995074) (lf 66527500738601)) (node (node (lf 12684861589) (lf 3178833) (lf 12684861589) (lf 12684861589)) (node (lf 136902151184553) (lf 126459138850916) (lf 136902151184553) (lf 136902151184553)) (lf 120960776175764) (lf 69826438291535)) (node (node (lf 125905692565667) (lf 3506559) (lf 125905692565667) (lf 125905692565667)) (lf 140200551833775) (lf 68725987057755) (lf 2089179)))) (node (node (node (node (lf 1597587) (lf 141304224653533) (lf 1597587) (lf 1597587)) (node (lf 100616656707747) (lf 13422862408) (lf 100616656707747) (lf 100616656707747)) (lf 106115691421873) (lf 9298167940976811278492)) (node (node (lf 1450129) (lf 3482023) (lf 1450129) (lf 1450129)) (node (lf 3288703013) (lf 14362001425) (lf 3288703013) (lf 3288703013)) (lf 8486430125394151096454) (lf 8302034753247350751392)) (node (node (lf 119307817394327) (lf 3440943) (lf 119307817394327) (lf 119307817394327)) (node (lf 1396149973103861798) (lf 128655343566906) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 8707854109071898132676) (lf 16712016041)) (node (node (lf 12819095707) (lf 3490145) (lf 12819095707) (lf 12819095707)) (lf 68723839311931) (lf 53332287348761) (lf 17248936169))) (node (node (node (lf 581639) (lf 17249067231) (lf 581639) (lf 581639)) (node (lf 57728185999399) (lf 16912523388) (lf 57728185999399) (lf 57728185999399)) (lf 9445602264933595480224) (lf 69825364418639)) (node (node (lf 10268876947) (lf 3391763) (lf 10268876947) (lf 10268876947)) (node (lf 15906349229) (lf 17046683665) (lf 15906349229) (lf 15906349229)) (lf 128106595147973) (lf 127558718357668)) (node (node (lf 102815008792731) (lf 3473723) (lf 102815008792731) (lf 102815008792731)) (node (lf 35737953558569) (lf 123158724870216) (lf 35737953558569) (lf 35737953558569)) (lf 13893198023) (lf 68726792478821)) (node (node (lf 87046201075363972919820304) (lf 3342701) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 9298023808194401632412) (lf 119311441666201) (lf 1153052362061512880))) (node (node (node (lf 368669) (lf 70926889394241) (lf 368669) (lf 368669)) (node (lf 101716705222821) (lf 13422362631) (lf 101716705222821) (lf 101716705222821)) (lf 13490495683) (lf 9371954918371161194702)) (node (node (lf 47830836371475) (lf 3522841) (lf 47830836371475) (lf 47830836371475)) (node (lf 12819226795) (lf 100066832859176) (lf 12819226795) (lf 12819226795)) (lf 58829979639883) (lf 130857454854310)) (node (node (lf 4093911069) (lf 3260743) (lf 4093911069) (lf 4093911069)) (node (lf 106115288719513) (lf 125358956118106) (lf 106115288719513) (lf 106115288719513)) (lf 14027432137) (lf 15906676909)) (node (node (lf 11208532131) (lf 3219847) (lf 11208532131) (lf 11208532131)) (lf 69823216672799) (lf 52232909840411) (lf 141303956054201))) (node (node (node (lf 1433745) (lf 141304224555201) (lf 1433745) (lf 1433745)) (node (lf 58827831861283) (lf 16912449543) (lf 58827831861283) (lf 58827831861283)) (lf 56630687899719) (lf 123710025212121)) (node (node (lf 7895918115861830975622) (lf 3162407) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953460909) (lf 117659958689846) (lf 12953460909) (lf 12953460909)) (lf 6241755211) (lf 136904835916005)) (node (node (lf 1302559) (lf 3408215) (lf 1302559) (lf 1302559)) (node (lf 1531963) (lf 139653278580836) (lf 1531963) (lf 1531963)) (lf 1540282755513507862) (lf 16040943847)) (node (node (lf 15369314469) (lf 1089543) (lf 15369314469) (lf 15369314469)) (lf 9371810785588751548574) (lf 68725987057693) (lf 1794235)))) (node (node (node (node (lf 73733) (lf 1153060608667254972) (lf 73733) (lf 73733)) (node (lf 127005875314855) (lf 14630821978) (lf 127005875314855) (lf 127005875314855)) (lf 106115691389089) (lf 69825498701915)) (node (node (lf 1812111379) (lf 3178765) (lf 1812111379) (lf 1812111379)) (node (lf 7315365933) (lf 15033171985) (lf 7315365933) (lf 7315365933)) (lf 44535120453701) (lf 9445746396616225063072)) (node (node (lf 7969714099905612644488) (lf 3260721) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1396149973036613654) (lf 109964048269376) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 6376005711) (lf 1925227)) (node (node (lf 14966841503) (lf 3391845) (lf 14966841503) (lf 14966841503)) (lf 106115557187757) (lf 66526963769417) (lf 16040730801))) (node (node (node (lf 1630343) (lf 17114587327) (lf 1630343) (lf 1630343)) (node (lf 89464347826477860678582308) (lf 1105937) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 5033730115) (lf 123710025195727)) (node (node (lf 1220755) (lf 3195157) (lf 1220755) (lf 1220755)) (node (lf 4228259887) (lf 102264782405656) (lf 4228259887) (lf 4228259887)) (lf 114912455598217) (lf 61029942616103)) (node (node (lf 102815008776339) (lf 3350935) (lf 102815008776339) (lf 102815008776339)) (node (lf 66524279136297) (lf 136352864600136) (lf 66524279136297) (lf 66524279136297)) (lf 16040714439) (lf 68726792478765)) (node (node (lf 123708011454623) (lf 3482023) (lf 123708011454623) (lf 123708011454623)) (lf 35738356244511) (lf 15101272217) (lf 1024101))) (node (node (node (lf 1417361) (lf 141304359002305) (lf 1417361) (lf 1417361)) (node (lf 128105521225897) (lf 14630469639) (lf 128105521225897) (lf 128105521225897)) (lf 15369543875) (lf 9371954918370892693662)) (node (node (lf 84023517546408279781031942) (lf 3277083) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16040583343) (lf 117659019165736) (lf 16040583343) (lf 16040583343)) (lf 113813212455107) (lf 1908841)) (node (node (lf 85837127663781805736280084) (lf 3424585) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 136901614297241) (lf 138553095848026) (lf 136901614297241) (lf 136901614297241)) (lf 14832836805) (lf 139104127590573)) (node (node (lf 1351717) (lf 3441021) (lf 1351717) (lf 1351717)) (lf 106115691372719) (lf 1558296054712582170) (lf 140754200232120))) (node (node (node (lf 1695879) (lf 17248821441) (lf 1695879) (lf 1695879)) (node (lf 102816082665643) (lf 10200743953) (lf 102816082665643) (lf 102816082665643)) (lf 98531217821735768159698950) (lf 123710025179345)) (node (node (lf 1253401) (lf 3309863) (lf 1253401) (lf 1253401)) (node (lf 12685090965) (lf 126456051843126) (lf 12685090965) (lf 12685090965)) (lf 7315529805) (lf 15638257865)) (node (node (lf 6375612447) (lf 3539287) (lf 6375612447) (lf 6375612447)) (node (lf 1414164371881812010) (lf 139653412798566) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 122610110881991) (lf 17114718439)) (node (node (lf 25841275035683) (lf 1187973) (lf 25841275035683) (lf 25841275035683)) (lf 1581121) (lf 139103322218715) (lf 8658067549))))))
set_option maxRecDepth 524288 in
private def p2453519 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x28345f28a1110f60e745fe4c0385c2068c1c88405142221ec5fec36508752fbe2d5898b8dee1f6a23ec0c90302040408182050412247c5148a19121a285423e89f9004a007c00289f300e622ac4578885111a2f644aa87d108fe27444b6c4ad0a5f22644b1447d840a0c540818101030201440008bd712c2225c4e787d117b21eec4428a3511b204c4099847d0fce28b213dc1fd01920b0c2978bef0412282413d86e917d111e62e087da8653218451c427b941206040818101019201444fc8023003e27cc1238901120e227444b89751302268c4e78be714621f443dd8a3504f611e403988ab110a23ac4878a11036e0d34426832907c628e2487c84f0bf31f9451c447988f215cc29686c284f728240c080c900aa014c02889f9000600044f98a1901be231446388c9065e2214444888d069a262c46d890f115e2844099827b00e606c426b896d0bf217625f7c52f03020b0c13c837d03fa040c08080c900a601444fc8003000227cc5148bef1412085447b88f911f623f44428889111a223c4c588db121e22bc465813304f601cc06f84d70c5a2ff4600c6df0dae1b643b1877f08d628e42b9883317ff25e44e689ea97fb01540288023003e091c4808907113a225c4c089cf0bb22f9c51887d10cd61eec2fc4bef945207f40818101034603244fd89f500aa27e4012801f13e6035450c891f0dbe2f74518866997aa285436b86d90ec61dfc3c1846b147219a43c0808713ca22744ad84a917de01cc455888512de15340d88bfb94222fe61b28bf390f61f72334c82d1066211433487db0b6228825f7c5450a8e28842d888790c8e1a725eec6df0de6285424586d8923f286451489f9004a008c00f800513e6091c484889912c6243450a8bd7095a01cc23f88af122327144aa452f83020b0c13c837d03fa040c08080c900a2000411a8911026614bc5048bdd1432247c5f7889d12ea2fc45f98be897ef285423b84ac97e727e44f98073115622144b78bd90fa2273c44b89610f7a1eec5128a3517e60cba5fac76510592fce02a89f9004a007c1a68a11036228842a6860b0ea621cc258881f142a0bf423286b897e318b423c857297df0b840d189c717ce28c43e8884508121eec5088a3517db0d345e8491f94120b0c0fe89f9000627cc10a88f711f6221444688af00e614643168be913f627d45ec87d1138e0ccc44e89e5105e247a5eeca09058607f4064805313f2000c00089f30ae2037c46288c71192232c4428889111a223c48788af11fa09ec03982150a321d9c5ee8be997ce28c25efc5eb0bb12f764fd89f517b21f444e38333113a2794416891f94720fc41f780868a5f01440c08001058609e44888133046a0df40fe8103020203244fc8025003e00144f980d504122864514891f146214bc03988ab115e22144468bd912aa1f4423f89cf112e25842568953942a243624587898b52162a297c0d5143208245148235058607f408181010192014c001847d145a09ec486888517b21f444e389cf113a225c4f2896117ae28542458be90dba20bc3c48a3888fb035450c8209046a07f408181010192135c5ef888512a611f44228409142214bc50a8bd712b622744c087bd0f76289451a83ad12da17642f58bd38ea6207a4b6c6190c3a16242d38a208a5f2864514848b0f7a289437c86d888fb135c50c8a2905c200144f987d1138e273c44e889712da27944b08bd7142a11f42458be9105e28e45ee852f17da2f4c5084bed8a8a21a437f8beb8efe1eda5f4c6190c3a16342d78a20923f2864514827906fa014c4fc89f317aa285448f80731156221448d8be505d1247e02989f90006247c5f2827b121a221448d82e897af009400f8bd6923f135c17081a300a227e4012801f17ca28445ed891f111e23bc0db85470c3a12c44ad895f113a22544c089e5132a2fa433585d897d30d94336882f0bde28e451a886517a30eb421d4911846a0b0c0fe81030202032402989f9000627cc46c88db11be2214444888f115a231c47c891100e609ec5ef8a0917a2268c44e89c717ce28c45ec87d097cf0d4c1974bdf923608d40fe810302020324012801f01aa082450c8a2917be28545f38a3117b21f444e7889712c22f5a5f3cbdb17cb06c451085b117c71bf45f0c8790fb52f7e48d848b17aa28c45ec87d1138e22744f28bdb17a62f763b186ff0db52f6e02989f905d12f6648d805313f210241744bd7895a14742584bd589161c0c36c4bd3836210245108ba30b5e28e4322858c97a3000c00089f301be085423c87670d8509e6029805100060004098827911be26e44884bcf93ce268a5e6c8630b961f7a5e5c0bf0ad12f26233856306160eac5e3c3a900d12f162d5858892cf259c4ea894e97871adc35a85130eae01a25dec53f17792f0616f8781010d2efe39b8728935f279c4d74bbd85be021a5ddc9a313ce24025dcc3170d8a2ede4948bb5937e26a2107c20f04222e7e5cf80069767035418c4bb184120c5a5d7c5b70b152eb645688a180b6222445048839106001a5d5c00700b6220c4ea889e9753279c4914ba78eb601a25d2c75900d12e8e1e7882c9743122c2c34b9f80e6221c4eb88ac973b22b40394b9b93ce271a5ccc0eb0b152e5e10f86d8972b03142b54b9395e62e461a28ad6971f2e3c5a3859f16652e3e2ca8599166d2e365a4859516c5) (q (ReplayFast.packedGroup 6 0x30560ec828a97cb286406481b11442276c6138a3893b70604028800113e60f041e2813101be236c4eb88c691d70be421c43e993ba276a002ca1900060404064800514620fa451488eb062e28245f28a1113f627d45f38c2f044e0f8404384930b56162a5fdc6f70da923ae4758bfb14092fce43e87da91d71c1460a43e9800a28c450c8003020206040648051000227cc35e8c1b1412037c46288c711922214444888d11d6236c457813102660fa45f98a210362314c5084bf38b62313a1f4c3771432313451c89fb13ea01444fc835d187a28440db861f17e614641f4821b010e0f846174bf393f227cc0398771106627ac44a89a717e61b1261ec3ff0362311c5104c1b8046007c18b8923113a240460d8a05187a090a62bc5ab0fc13156160823c98a70d644fa8be7185e0b6c11581d7060a106c628c5ab0fbd313e1a988790fbd31366138a210362312e5088c4986b20f8c1964c478b620d745f3832d04360fe43238588988b1bf43ed4bf38dbe2fca621c6f70fc12fee011801f12462274480824317ca1b7c5fd4c4190ca30fe1b287dc987b1b7c3758a150b6a1f6c43c8a21187706c461cc87b142130de38b8c0c984f16c43228588800b2864001810302020604064805113f200044f980051412037c46288c7110a222447588db02661eec6168a35140a309c44e87e513ca28e460081b7186b2134619c61f105d30060d8884f18022882618c6190b1130be1a6832c985b27ec00e87bd0f76289451a834f03ee0c141d983b500d2119c3ae86b89857090c6148900800b00145028c27185322744918316984f008c00f89010486309637486f312a628a2611c6510b1d304e4278a38800b27ec00e83171246249c44e8895138e27ac00286df182628443de87bb144a28d40fb8361075a1ad4186875d0ebe031c0344c2185f210ea609c1b11442236451c884f180320bc30c8070921f11940fb87530d7523e63b186d691b31914038c5a70b1100163e887bd0f76289451a81f7121e28441d683610609000e002800301aa01c2109c875146901c65048a0503fa032460e4003800a28140fe80c9000630745044003980228640028a0502060604064830f062a000c51886df1829000e36f8a0503fa03fc6098c21034606c451083ff14521b7c0fe812913f627d402a805113f2009400f8003000227cc36c86d708d6122c2498763142a1e0c3bf80871472191c42781a1105a0fd44f28377113a04c44ad88d911b612a4442888912de23e42a680710425304e36f81fd01fe1b843738a25142a304c610cc071421307e1d78068983b0d3c1974c01943200145028103020203246008a3118371c5c60a4c1988d6162a60acc1514220dbc5f94c15836228842d88c0d86d21f82601c5b117c130065028a1901fe300c0d88a21180207f460687bd144a30544fa87bb146a169c30585890b16190c24b8c1788be159a60aca190f7a2894609c1b1144230462d787bb146a303e232860b0acd30364868a15004a007c36c86d708d612b44b08897139e1f44427877f1471302e4e38c0993ce2792601ca11140a07f46018c0793f627d400e87bd180a289402381f717d130163de8a2503ee0d841334c03940a30063de870d14492ff617c826297d3119435b4bdd85f209a25edc9cf0fa119a623a86c284f71ef4512400583fa040c08081810192001433480d5141209ec5f448f78b7a1f6a13dca09046a1b7c0fe81a313f627d437486f31452285436c86d709121d8c3bf878304f6021c51c8a0d11ee2f64162833307c228440d8884f144220b42ad89e5113a25042058397146a21cc30585bb0d3d2f664fc800313e601cc10a88af11f7271447d48f78dd228a450486df03fa1b5c3bf8a390de6285436c848904f628344fd89f50f06021c2b881a3025201444fc8003000227cc0388637042a23dc47c8885111223ac46d81330ba230041dc83c1034206dc33186568cd300140fe8181019228640298a310cd22f9c5044bd786b21f72334c1fd00a628c436f8103034627ec4fa805513f2009400f89f3062a082410286691451255e43d89558b561f6a029c6e917ba28a2002c1fd0192001406a8a0900a62fa247ec7090fb9223e44e893084f709ec19943e993f627d41ac833107c20f7c0434053800a035450481fd020604040648023003e255400280d5020604040c0805113f2000c00089f3057a014c506813111b2236c442888917b222b447c87d100e608544e3889d12ea2fc43fb8a1c84f727ec4fa83eb07d2021a029c00501aa09ec081810100a6100c20284090fa2271c44e893106fd014e50481fd019228441a6832e800b09ec0fe8103020206040648051000227cc0298a0901be231446388cb110a222444788db11fa255c098800517d1247e1ac87de800b28240fe8023003e0014103891f12ab091c4838897139e1f443dd8a35065e243c1a68a10923f246c5ec87d1138e22744988bdb080610141bf447d88ca1332002ca19004a008c00f8005000627cc5148215121a01c415e8a1508fe091c256852f1211014e50c827b03fa040c080818101920c5410482051452247c23e8a3117aa285450c8a2900a601444fc8025003e001400089f317ae01cc45588ad115e2214444888d1236236c4aa813108fe12b44ad889d12620dfc20282e897af0b840d18bd712b622744988c0306fe) (ReplayFast.packedGroup 6 0x255436f8c86980f28442c88bd4980b008c00f86df0e36317a5eac3650fbd217e43d8a310f7628d442f87eb14720f3c50643138006060407f8021003e2f5461583131916044446688d5113a22644f289d1180a28e463982a31461014e4fd89f5003a1f4402986df180e0112602cc731462330c51081fd13f627d400e8cbd008e014c4238a350f7a28943a9860b075a207a029c7d10dbe014c6028a04998721346614cbd999a213465e4ccf8c7a1622666ccc3197b30445104c8b991628c4651c5a30b4a288450a8c118f7a30445124c8b8b22322a615cbd5000630ac6148335067a0d045028a31192f1c5c3ee4c2b97aa03242c88105185628c46518c971471328e2c88c2b14621f1c6514c2b8046007c3ef87db06de1b7c6158a0499632ea44804bd5800606040648021003e211465e831317aa0444466889d13ca32c45108ccf198701444fc800113e620bc41686290c3e0b1c6474cb190ee21f46664bd5984e28542c88cb10f12122c5148209140a2f541b787e0997b000c65e8cc2999f28e442f8865199b28d4665c7bb146133260888cc793a233164cc88d4998730a41a0887b14613306012801f0b562f14606858b0c321b7c38d846b197f20bc50a896d13dd30a6010801f022230a44664cbd8192041465e8a3910ca325c5184cbd8b2221146514cb19462168c43f8a20994732c42c44c278b421694510887d146109e65048a190006032461382791946276c1dd8c99993228e2653cbcf1321328e5048a191946329c65dca39192e28c42c888d90fb628842d087151429329e1ff8cbb194e28c265dc591067232d265cca15196f1c543ed4cb593ea2f143ed86190b1614f4657882f1953212c4288a3514421c5437e860b092e11142b34ca39412328c50c49538b42254a651cca914720ce44228ca3146232ce5e28cb18c3220bc657c9eb112a249c18b46cb8eca1b2a654c339194628c44368a35108a326c6544cad88c2159a654c317081a328649189e7128109e650c8c271412000c0c080c9062a09e25eac1fd17aa3282653cca918f1329644a89ca915b164441d858884f3164419c88ad194e28e46528279146932ae4e589cd128909e642582790b12250430c8c74994b16441ff8ca91949327e37e8717193e28a2654c59101fe27ec2d185a51442285430585670ad21e242c484b30c8e1a7c0b481c6994f164464b8ca5991628c2650ca290e36327e1048a04915b164419c8845194228e46518a31193e28d413c8941113a27944178619178909e602889f9000227cc2068411072e0af4506813104f2236c44487f70fea22b42c48a1d145a01cc30c876b09ae20bc4f4889313621cba64fc1fd0b2221bc64f4ca38b4628844398c78994307f42c88c971462218c64fca210b4228545ea8a290412281464ec71b1819325e2d188d91441309e50483390006008400f8c2702213256417852d105931ce2d58c8a984f233444e8923019231cc64b8a35192a234444a89451936309c20683bb1931309e42a8857184e28c264dc39719331fc45064c978fca325651c8c91878a0c5a081c2c1020531ce0c080c9062a31cc51a8c9110aa212c42b8a311472309e6138a20992716c42c44c9191a222544a288cd113a279402889f9000227cc2068411072e0af4506813111b622243f887f5115a28e451680730ed620b2639c8d5113227444688895128a233444e89e500a227e400089f318e61f9451c8c7b1462322c2d88a2110a21044417882d057a14b430f8c8f80e604cc4568c8d93ae236a645c7df0fb6322c1b48a0499170824644c6fd145131ee4278411105a1f4417087630dbe1ef451287530f6131ce4228411057a040c632c85d1471040e422805113f200044f9882f105a14b403988ad1112236c099861f000b21cc5104003819204040818003000a03546328a111412068c4fd89f50046007c6398a2118f60ee41f183df07c228e40438625190628c41ac8c85146a212441789e5113a240443d87bf0fba289436f871118bd321e1218717140932161ac88710fba00741d68be7060a10ec0eb824f055a1c240fd4c838c4a27ec4fa801d109a20bc4f5889512f21ef43dd8573144a28d423583ad069a0c1c18280bf018e07e40f8801b00d2320622f8c7d89be112a63dca0918f6306c5184c7b9422282463c887518e131ce5088a09034631cc63d8c7d18f131fe605882e98fb068c43b89fb13ea0f7c1f08087003a0eb41a6843b060a0cbc15681d7049207ec11587530aaa1bd45e087ae98e728445048c7318f728c4634c35910fa31a2639cc7318f31eec51a4c778ae614ac4154c75913a27944174c739422282443b8c71875a31be1a6843498db28341f68a3898cb06c4510800501aa28246328c67146131ae1a987de98d316f43ef4c678b7a313a632c1b1144227ec00e87bd0f76289451a860b10e61d4c40f83b3076a01a4631c4670ada318618186b898bf090c5024c5d90f2288262dc4ad140a11dc10f8a28988f119c0344c1b86a60cb25f2c897120d0a8e3dd87e51469001650c81a30252032400283b9183628c45f28a11189a28e41518c46989b21946264c5988b6159a626c36518a1306e00283b901921eec51a8c1b14221f9451c87eb188f28341e78c2f141130f63af80689837286406481b113b6288446c8a3885470d941ce8431071e0c143fa82a3059a))) (q (ReplayFast.packedGroup 6 0x284438b86fd140a314c19e8a08991716ac61c89fb13ea0ce41a18a09140a306c5f3821b0b16162429e819f010d09e650c85ab04f2322c5ea8a10991709e450c80030192008400f8bc50b1618643ef853d1946225c46981110362288446c8a3919320f146454ca38fb61b7c2c5846b004a007c4b084ad1971326623587db13ea32a464c4c9f888a125a64cc7db0dbe009400f8cb7197d322e1a98a0884f330e44228a1900060324010801f04f228e4431885b144228d40d8811111a222544ca8bc50c32193c33785ef143909e613c83b901920f1460d8a0886531dbc4154279987209e41944c8986a61f8213cc8451432000c0648021003e2f1430c827898f731d44664279905e279444e88cd022206c462e400384f2000a63cc75500d1242e48589d28007000c6518a309217090c456c89b1215000e2c880031422014643d8bd4800701445048003115924164e68904980b20bc604899c915b1644635400380a2282450c81050192322c00188ad1471254e1ae80538e2e1f82001cbe706a616443f086df03fa2114011801f000628141218901113a2794618882e80a32864028805307760f1464c4053819232ec082859101921f6c64f8cb480a3286408280c900a20f14194405186520144514895318b901460018a05108a082465940038b2230da000c0030302032402980d5141209e40008a3100a2301413dc349068e2814508833504f5301600f80210222234c44b8907077230b45028c0503fa0cca602c023003e090c36f86f30dde285451287bb146a1d4c444c4650d6501460288a11180a2222625c7590f712f063aa87b89113014450888890042007c08888d3112e241c6258a05069a27ec4fa8023003e30bc19783df07c60f840fe8a39010e090c11e8c830dbe1ba41708a21145215545e087b698970d5413d4ba78eb22e9a444c889180b0cd41a4827b14092fde1f18c2e84f709ec1d68c7884f70c140fb827a91132114010801f0222233444e89e505461eec51c8a35105e21dc60240518042007c1a38111119a234446a889d112a22644f2894513a2014463d8c5e80a321143dd888918ca28d2000c05301aa28240648c8b00a60354504800304f206040648051000228e44308c4b13f30cd4012801f068628145f3821f0fba28a436f871b142a25b665e8477048325b44d5400181920604001805301aa282413c8051066a27e46398a11191e22744d189e5030203245f38c1b18d60f7c3ee86df197a322450281fd13ea008c00f86bd17ee08ac4b181d711320c1448483ad048228d40008849198316f45104cbd8dbe07f410f871b1452285464dc4770d8d323e19a895b18d61f7436f8c5b99122fde012801f0b822fda4fccc39108a01441a18a0517ce27e44178879180b189451049f9843e28a443c89eb112a25e451086250e2e30342e08a1513e711dc2b949db90da28d2028c021003e044446688d111a6227444a889713ca2514483896100a2223246dc3d90659231e10f86d6911b0094011801f17ce0d4c0fe87dd0dbe30141218c5b14292226000841080a321140288a1110fa21945108a39062718944174051908a103420880011472216c64d8a34800301444fc800113e620bc41686370c5e0b0464742798b2216742cb859b1462288450a810390f232da029c00303020324028800113e6286413c830f01be231446388c9110a2224446896f11b622bc0988133062632f40818053077203246178a110546276c51c40539982014a62ac53f0f6d014e07f8021003e044446688d111a6235444e8895112e22644f28945120e25844e88ccd142230bc1f18a3900a6213462a4ccd98f628e43f28a3510aa0e5c2064c55944227ec4fa805513f2009400f8c2f07be0f8404385190c8615342c7846b090e12a450a405393f2008c00f89f3105a20bc0298c2d0c6607f45028c5500e531ee63d8c78820732f41898051030200044f98279061e037c463888911b604cc09880030192211408183b9199a0cd41964ccd8772286400180c90042007c08888d5113230bc4e8832d14221f441a789db0dbe281451c86e90de628a450a877f1987122c36a4103820633061a48c2d1409040e010801f02222334468889d112a27944a281031422317c422882f0f76187c51a88771441040e422840d08220e5c51a8c65108a040c4164cbd8626328e6518a18862709e40648a310626322e1dc8c1a90bf21ec64b483b98122642189ca3100a2060400089f304f20c3c06f88c71112236c09981311432000c064885f06260cd441d8c50990f0b6c0434c73866a0d0c64b8a04985722544ca483b862621ec4228a110686281460d8cc1147220ec5e243138042007c08888d1112a25144ca8be718360b6c1898c278b5631aa189c84506260f8c43e88711472288451a861f0bde19ba189c84506ee28442068397146a216c189485f946201440c0800113e609e418780df118e222446d81330ba204c450c80c90b22217c1ac87df06b221f44328c27142a1e245e2853d0cba0f84196485f8b2228c450c885f18d5301e319876b1065217e456885f147122b64568c1a90bf20841bb8be718360b6c189c3f90623067c5e242799432000c504827914220c4c188831510be301c5188c2b18bf0a8c51c4c2b879e28343dd87eb14691486290882a980f008c010801f180e04444698897120e) (q (ReplayFast.packedGroup 6 0x34864e689269a3f27ac68ec9cd134d346e3a387929a3303ac1ab81249a2f025c04a807700ea2fb41fe843697db025c04a8bec9a2b1d4c35a4d1392fa26644954d1184122a12687c81d086d30ae61589ca9a1b00144e34d0b86a62a22684ca891a0f03542bb4d058772306c5444d038ec61b0a680c09701260d7460f489390a2224a67accf51502171466e4cf599ea339a67fc3690fb933ee0d3867299eb1f9407f8aad0b22026404b807900ea29040308ab919e633d455087e9153a13b430f85630f7a2ac42e085ab017e2a5454c80f719f625e44bd8895112e27ac4d48cfd0f6e1f743b18365105621445484cfd8dbe1bf46768aa899f729044ff85730aee11ac23b80d508962aa4544801b044a2f9a67cc2250db933de11286d899eb16f466e4cf390da3372678c7eb0fd22a3454e8cef878230ca4a3c9f1081a226e44d894699db11dc675c7650d8533a6312882a99cf1efc55a4ce5836201041a1811099c70d4c1824ce18eca1b1266fc34d087525864b08cdd8f7a2ac266dc0d519b30eec18c4cd78d9e0cca66ac5eb197311342b64beb84121b1a4b0ccb9150a077c3538beb199616442e085bd0b8a2a545508a810de201043df8ab5061202b418283ad15220d0c0d8811111a6225c4b084ad08ee2aa4669c6fd10da1f72668c10f1247248c4f388cc999b02b41844beb97d6332e2d58a9897d70dac540836515220d4c54487d9066a1a842c880d50b8216f454a8aa1008206c408788cd113a25d42bb85790c4a11dc55c8beb1551221e4eb8886998306c420941af835e2eb65d6807297d7026404b806100be1dfc5f587618ec21eca65fc29d052e104a65ec85b094d32e60ef8cb899771d941e2882c9973025c04987bd15621c5c65ac36904d52fae04c809710ba2faa44fc89f00b532ce30c8832995321d421b48858f261eca441c8851105328e1f18438993309cc13b85db0bb204ac09784d909a62eaa647c615174d2f062ac8bc0983f087c13443b18762307a645c50f0a161aca642c78304461b5a641c355065528562498a149903145403486110ec131ce09c85e898db006424886d50db21e0c1144c658f061eda62fc09501322a6455085b10d3931765a186f116ed316e020811098a716ac5a94c3b98762cec3788ae698771b8c3728adc98731f943f48b890c3e2d72616c18f033610da614c3ad060d309624486d498431dfc36a4c138b5a162a608c6430d29300637f86d6824303142df812097b30be42194bbb8ab6132a5d2c217065d28864df8960942b1e0436a4a0d8e021b5a502c1fd0db927e63bf86d693eb07f418b49db879e0c4a4c7ca2d0e6e28924b6c36b0fbd24c61b587dc84830904361490783fa0cba475c89d12ea15ca46ac7150fc1224e312854f878a20ba202c625062609ee5ff857284f327344bc401d9776090a002c9e712e9000613c8a3104f60002001c1f70e1a1ad2000c00501aa282413c8a31000603240008a11003a2fdc51c401d942227ec4fa801d0f7a1eec5128a35185e0d341d683b907be0f841978307060a021c06380bf03ae07e4641801b00d2288422e875d0c26137c2a785168003001406a8a0901a609e4518800300021eec6168a35140a317c42780230042007c3f487e70fd628745168a0d0c5e0f0441789e513d2227444988cd1202271c499898302221f441c383810bc21ba413a840509ae2f6411e4899876a0ecc5d242a388ee1b0a002ca1904f228c406489fb13ea00740028a0905462844617834d07be0f8404387bd0f76289451a83ad060e0c1406380bf03f207c400d8069091a3202290c1f70e1a1d1435a42a3800a282450c82791462000c00080c90046008400f8347185a281461282a3138e273c4e8889d112e226449889e5120e235412382430222100c20281fd18020e04636833285471f441518c128427147c290400584f228c400180c913f60074002821314221ef43dd8a25146a0eb4475875f0eba01a430a80c70ad215b43588bc891d727ec00e881f0c26185403481f90d7222462b2830a8d7f0d8447545f986c23082109ca190f7628d42fc8025003e0f1435f81a30362300451089e51822169c305889d142a162c34f895b04251afe42783410042007c08886bf11ae1f4444d89d2842711ac2a284a8800b001450888910425258e1ce8304912309e4665400584f2332c51a8005108a09e451883410006008400f811111aa22644e887d118ca1afe36f801f00420444466889d13ca0f14614882d03fa1afc3b186d7145100160d88004911b263c1f6c073112222d213cc0c904f2035450483ed066a000c44689f91422323c44e87df01fe27946608c1b07c628e41f083b913f6198c1898849146a0eb4642830702d20722446c88d18720cd407f8343140a1f4c4ed89fb13ea00743df8a250b8207dc0238309060a09ac2b180c7055e31e435d488d866a1f845f3888d140a0d0c61c488d8dbe009400f8c9d0e0a28544b68a2890b7268c4f3895a87db09e406a8a090192000c1f6885b111a28441ac87dd0dbe007c0118be703fa325c5028243121222644b18c5a911b22340d88cc0911b008400f811111a6225c48389611119216e6358a0887db31745048c3b1872007c010811111a222544a288cd113a279460d8845077210341898a3910b60fb451a8397141909e650c80c904f2322c19a87dd18e6) (ReplayFast.packedGroup 6 0x2542f5875319e21c7c3bc877715722aa451e8ab119fa2a8445a859f152a345e385888899fb21cc34e4a3d8ea6026404b886d13971c243dc48b58c3e28f404b80930112213441589eb13d227944e689dd13ce269c4e58983132219b43378cfd0fa20cd436286c30bb2176c0fe851d088213cc0bc84dd12d624fc45a8073040e2a14386826899fb1b7c37386b308ca2a52678c7530ec6100454e8099012e025404985eb19e21bd43bf86b30f722ae4422886d10ea21cc5588a911542187c232856510562a544f589e50b3e27344f389cb132219bc0d88a81024e0cd43e886f306ce2a12678c07700f21f943c94bed88d6161a5e8c1f70df61ada5cdc3c11059127e3a98099012e1ed2200c401093e16f4558499f81aa0ce468383c512eb344c18c4961812e02541b28bd091970d4c47e449f893e1002457c8af00e5207623b8578902f1bd4359449f8f76182c55a4401953a0254049805d00c22a8430b8561102e207408e83351082171455885ad1532170c54a80ff080221342f585910c362584189818510560b243b18a3d011234bc36f87d11392271c4ee89e7130625d42ec85db0ae6148c050847700e62aa4458849f137221d44658a910a9e03724b0c9eb13ca27344f38979139626442b987d10947128c336449f909a164404c809717361b7c37a87d1154a27244e589c713ba27344f3899f132a27ac4ba866d105615cc24f87630f6a1cd43a389610d512e6e04c80970f721edc3a98763154a20ac37689a993ca2e6c3e8481d9542026404b881d156217042d58a951532186c3f2886d13521bf440887b8935321b455c85910132025c55484770ae625ec4be89bf133226a44f78bed1a5e1ed43a38cfd15592fb64368ab90132025c04a807700f21d8c3c9882b10661d1c42883b90f722a443ec8438903b2074420c7e515712076540855f154216442f5861f109a20742d48a95108227344e58cf1132e26644f78bec99e3025c04a866f03622a4443a83ad087617e419a8a8519531bcc3e84bed909a187c42089cd139620ac3b18d2f0dbe1f443de8349154a1c345424841909a026404b80950bd626544f5866f105620bc0d8876307722a4443a8cf0903b2a84426861f0f862a042c88a990b9e21044e6899513d62072420c099012625e44e5857308d6131c36f87d10f7a0d2455287131509207630f884d0cde06c454883130772025c04a83ad1951205e06487e51572205c200c61f0b2228f404485eb01fe16b42e28a99156221342bb897712ea25f44ee89e71332260c4c889c713de176c337866d062620ac0a7817904261d8c1648d2f00e61b7c45887d11372100447781b2902f1f9455c861f0192164404c8097012a01d452085eb1502205c54c80fb0aee25d44be89e7133226444f78bed15622104422885115220d6421c843b077220744198d0f8ec61ed2420c097012a0c4c33783b903622a44438884097db025c04a884d062619bc1dc81b115220eb41a68430902f2a042af85910bd616a42d58a9515622fb440b8875152234ec61587bd0dbe1bcc55286bb03ee2a125f6cab915622a042f58bed0fd6205468b8307061634cc1ba4cf19a1e1ed25f6c84d17da2a440d88cf11a9b20ec3374c2b836221643378c2b0fa134ce0fb8d329a8326644cb4ca788be1acc366844a93470254049836b0b8a354244ec1b11a0e225664d866e90830d6421c464f9a9a2ad444a864f10c2353a327cd411a9a2ad444a864f153218642f58841152222745448d531562352404c80970fb61f743db85910b8a17042de835d0ec61dfc5408a9515422a1455481b108ee1bac3378ca70d8522762f5864f153222546a68d4110822a4455a86191a9e2ad444e877f1552268c54287170fb616442e285c10b7a2a0454a8aa101aa06c423b866f0af6326e0028990934708246a487db0b2217142e085bd15022a5455081b108ee1bac3378ca70d8d227655a8099012e35243db4841956a026404b80951aaa2a246ab8439087621041c887b70f6a1b7c39a880913b222744d187bb15621bf438b871515522a1454a82091935355e1b28d4e9aab2ad404b809507c610e41ac8d4e9a83353455a8d4f108a353455a8d411a921f726a0cd4d156a35042de8aa110ae0d945484d4d8c9e01e403a86050c1619626a0c8451a992256327807900ea197c2fd86608c9f193c55c8d41156a22544228849108e212c5508ab1152216f45ea4895912a193c6a08ab51a9e16ac6a6cd490fb5249e03a8a41022a029407a48959a9a2a243278ab91a822ad430c85eb0cf62a846aa8ab10b561efc55287090fc20cd41b2836906d62a445428a81078a153c0d889e513d6227444a8991124e19bc18b83190b4208240648a95121a2aa26aac64f1a82354e3dd8ab49aa303140934d4d8c9e350455a8d4d1a9f1eec5584d4d8c9e35046a5cab50b560d4c3f08d498e12351e3df8aa49a8b025404980eb1a870d7c0924d4180f201d4302860b0cb934fe0648c189a0711ac6814d3d817e0c2a69dc09501260cd419d834715122a0407585ad0249193e02e80610c8a193c3f28616982703ac6094d39818a0dd269bc44d0ad5225e4d4889712520c5a69acd2d19b934ce3de8aa49a6316e44b64d2f8132025c3db88170f6534b604c809710da34ae37e87b69a53122c38185b50995349e0d8866e9a4b08243624d2393d6)))) (q (q (ReplayFast.packedGroup 6 0x2774051491793ba260a48ac9dd126522e64f388b89227279c4c042cb92920b2a45dc9491175062e4a4818a82bf25240af48f3929224ea46bc94911ad22a64cc88a891e326644c448e9933225f2221c9bf08850a864df82a08f8327043e048e793861f02221c94d088523964a584428597246416548e3922e0b2a150c9150541238648982a083ab23c40ea48bb91e607520c5c8e9031522e6471818a916f23940c548b391ce062a0afc8e102bd028e45b80a2916322e405148a99176028a039c8b300e52296458807280b722a402d48a39146016a445c8a500b5001e4458006979300b45e44c6d802631b2107c035041d344601f8d7a91331d4c44c447f8b823442174c3571aed0b9e04782e883cb023c17341b3811a06ca0dbc08d036d06d604681b48163008405840238046079206fc03301bd037601980dc842b00d410a447b806e11fa229c03708f50096012845281670084059454d812215322a5c0910a95364e1b289629b1b0d846c64d71813235c26a2c5b91a89327e01f8c9e9a031c14680449b807e126a24ac03f0929126601f8498892f00fc24b4049807201222aec0990ab90bee04b82fa838f02540e34045807201120e6c0950399011e01c8046839302540e44bbd807e2ef207ac03b01e903de01d80f681f700ec07d40f9807603e2116c03d045908a601e822881fb00ec07e41cb812a072a117c03d045d08ae01e822a88d300b423441fb805607ea6bac0951b25279628289e49ae735d46b94db98e221f826dbc59d1a0d36d60e2869e8a6b1ec429a87b89b6720ec33949b5937e26d26d8c043024d36be0fe846b0db126c64ee89b09b5b118c35d4dab8ab21a6a3a4c7490e9601a2455c8ab00e536a6155828a9b4f0b2416383169b4b18ac41748a780b626344534da38c5e15ca287c7b10a1e1eda6d0c1c3086d221e44380069b3f0afc15e831692a3275c4a84d9d8bd619ba6cdcbff1a0d36660fe831a9b2f1d944154d95919a043a6c9c18d02c207226c8c7110fb9139e273844a9b1f21fc2ad87b69b1b07dc4b14d8b88c61aca63cc75718f1362610f832a9b0f0f3c1c04d85974620b46c1c3c115e525d6112833287ef03544ba8d7e8623066c18843f587ee02041fa4d818c7220ba6bfc0d50b3615e24d3c9a7139a27ac4164d7d821a042c0d88ae300822cda6bdc4950a6214fc3d94d798c2a184c03446118c1e184403446238c4619cc28e8572885310a420d832a9aef0f84073832c9aeb1fbc3fb8b1c9ae72d843f88b0e9ae3143c2ae4d6f866e35b61dd83169ad71c5c67f4d6983d61ad26a4c2091771225e10488970d85351e3848954990f00f46434d09805200b42b54d058b6a32da62fc5ab0ad122ae4ea88aa93cb111c275499796ba170459a4979805205bc5d34899944e22624b0c87112c11a26200860508022ad42fd8aa10d12211442b8a910f7e2a943848c3e8d1310042fd8aa1156a317c3448aa90bd627942c885c50b822a0454a8d4908ee2ad43f78ab90c4a342443d8a91036219bc4ca8997139a26644bc89ef0af60c4c2a780c91a09342604c80970f7235a46a349e59a121c244f28ab91a6721843ed49e58bd6100462f86890bf62a846848709155215c46888a9508ee164c04c8097012a024c3128d690f721ecc43d8763152233a44f589e50d6627344f3856512f226442bd866f019206c46994d698c4a1d14556876504f633a2688c7151a2135663bb86d488fb170423e46898dfa1a2462f84010bd61f6c422887910c221ec5508ab9152218946ac89e513ce26444d18a810b2e349a6acc8791542218455c887b152221146ac83129a13339c55246899ab62ad434486f71a8d1a262c88c5f080217ac68488450d122a842e28a8110c221ec55c8a910c4a06c43378997133227bc4178d598782359a684cd5b1a11355e12586d8934327344d04d098fba100404c80970f6e1dfc55c8d090bf62a82684cc5f012e02643db8763156a16443128849105617144f58a81139a0d4c4bc8d0898bf10043028c5e9a9727ac468c9cd11a1332e6ac89ec98bf355c55884010c9e2ad46658d4b108a317c4248d689997355c6658ab09acb21943ef4d4b880217ec5508d571562193c54c8d4b13462a046b28d698fde2ae26b2ca891aca0f3c6b3c7f7151935962c480c9156a01445448a9103620ce43fb8a8d072e103465083189a972a646ab8d4b1561358e1a98d618e121f824afc9cd12bd357e2d48ba09abb348418c4d5b8c0a1002496c949125935665da86c29aaf10043028d529aab11ac064858e893f159408f4401893e2a942008cdc9a5f15cc3618d1b976a25ea688c0990126290403c84cb099a115c24d48b58132025c3b187650f6a1d1c55644019a222104688860b15422a7430f88211aaa10042f58d57188a2aa46ac8a9110a220ac4f589e5139a279c4d389911a3622d45448d5b0fbd346e04c809700ee01e46978d1b0f7122d636f87171169356e1af87db15021c540d88a950b4219ba6accd5512c234426abc099012e1d8c3da8d2d0e8e2aa43b28aac9aab21b46884d3b9a3e20aa699c11f1501344655a849f1a8d33c62d287d0893f0174030849f0c2e193c04c8401012a1a746788ab488fb1c3c23e4cf18f7621e4558449f901a127a3bccd0d0fa1127e3bc849e88fb0264049847c916b344436247798ec6100454e864f0132) (q (ReplayFast.packedGroup 6 0x15e26fec87b1bf9311e2b4856b02e6311a5e3cdc5178d1ab635686af0a2d3b262308e809d8f0044009803a982315546084ec58b1614f464f4ec38b4a166c5a74ec18dea2dea75fc467102d3af6048808b09622a4a75dc63310553ae62268e829d6f18bc5a44eb58ab21a7a759c5410f253ac617b87b49d5f1d4c5ab4ead8c1617ec5af4eab821e3aa646b897e9d4f071434c4ea5896e1114234488d8bf615a231dc88d0c753a8e68e82a29d3b191c3218e22987b1d7461e464f8c9e3a72750c029005a182c2b7464f812a0264327869e9d3f182c2b44d19838a16cc68c4e9d812a026434e4e9b8a8a1a7a74cc60b08ca22242b7875d0ebe030c0344c0f8b5e303a74bc5bb0bf638f25d0c5af17413a5637e87e09d270d0c72d42c785820b1c1224e91848a090c14b82e69d1f0d0c0d884109d1b080c3624e8b888e14142344e89917e02c272ac3c11ca93a1e37c88889d0b11bc2b94e83815a15b2740c5a90acd39fe2d68568857f0afc12248a58c0a15a20dac8a5036927162e689c499971dbc23a8ccb065139f6232856a9a8703ac2dc8d429cf716d45d04e799226264273bc3c1105d39d62e08e3c9ce714dc2754e718e8a1aca737c8871cb9345637a8d149cdb17c409585da9cd7010425648ef833202aa0d9c1b3114b229447744fd8ce613f43374e69844e1b72733c221065539961c08e63922a250a730c6f91985397e46889949cbb0f4c1e88b9c9cb70f0472b4e598b8638f272bc3971cab06c42064e5382da049a728c18502fa043a727c011127d393600889829c872c0c7218ad09c9724541c04e058bea3812724c2f70f71391e3b28b7a9c8b151c3394e438c3218947078b4e804316ac2e28ac4803f008400f80010219390623286ba9c7f2a4c71ec4650acd0286050857698ef18dc63b4e3b8dce2b9a715c6291c5538e637f8cc29c6f1d945b34e3583b60a22618c92513d20c6441780c9186138ce59883bb160d16de07585b70916162a718c2250926388a717c08b011e091a716c44d0d7138ae109866c9a8b2a245408d45153138a63848b269c4f035455d4e25832610da711c013001e00f2710c0410489387e3a886b89c3b01042584e1b8dea1ad270cc8f313e1385e30c80c917892a9e5538a6b175938563798b389c271684708c0410362043a707c5ad1c1b03ac2c44e0b840e080c5cf4e09913e381e2f68e058a9219b2701cc8b0ab93806075832c842b091c12281d1042937fe1048ce09bfb1c245eb4dfb9a8219b26fcc935130a32641bf4df797fe20aa6fac89b13e137ce23b8d2e9be31c2435a4def84122ca26f6c3710fc537ae1e783189bd327a4415453f8a7e12526f3c45f0895379637a86d49bc714c42ae4de187a60f445d642a183c60e4c17282730541377e2e28ddd86be1f7a5d5c12f175532362e28c8c9bb71bf43ee4dd9812202343394dd796c62d2430d8b56953b2a74009800f002224ca646c3710fbd26be48989af19321caa098cc8d02610a8639d82a09bab0d7c3ee4c8d991a2e726e7cdcf1ba22d546e9c62f168d374630f86251689373e5b68b530c362d8261ccc3916d137365b485ef16b9372e329865500253726299853d0995371e1dd83970815371606383ab060d370e06a857a9b83370456b8349157937061a0833f157536fe580873715f936f61a48041048d36ee5b685ef16c1360e63c80691af7119c35c4cf585b20b740ee422384461b725f5c70b0d6529f637f86d494f300fc01d858a94eb06c43384a6194da2982538c3c1079e2bca536c82f14ba360a534cb850e6e2dda532ccf515492986584854f15e129761e7882e94b32bbc5bf8beb160d196e01580290611195e32d80830cad295603f807b0cbd29460ce80f6949b344c18d4a1f943e2926524859f0b4a2b22524cb370b462b0a50fcb6915a2168459f49fd943e27f2024c093009129165228ad706722aea522c343066e2af2520cb630b462b2a51fcb630bde2d5a51bcac701aa2be250fca1f168e16745644a2f8ad605c42b34a2b81e20cb250fc5950b462b1250bc9890b2a006a501c9330bde26224f3c01513cd27f65b48b4f0b2e2b424fbc03f007a1b724f3c0bf13bb0c2418382b303f5275e2e087030fc127561dd8337081527362e089c58e1e1f824e1c1b10686104a4e0c3bb066e082418b8ca1081526fe4248ce88037286c00d49b9942627024ccca0b137d263651b89b89313288c4cc4983946626324c0ca3b131125f6517898292d3285c4c0494d940625f24a5ca2b12d12526513894c927f281c4a5493b941e2522499ca1f127d021e4ff893a807327f44994027804e00e2017c9f7005d01260138048808b009c0224047804e011a009c013010d00460088086801f003c043401b94ba006a4e0ca55003526fe526801a937329e400d499994ca006a4c6ca750035262653e801a930729c400d498194b2006a4beca45003525a6536801a929b29a400d494b9492006a4a4ca51003524fe530801a9277290400d4933947e006a03ec07d003501ee03d801a807f00fc00d403d807a006a01cc039003500be017801a80ff01fc00d403b8076006a02dc93f00b501ce4c68072914b26e4452488b9372222a003c9c5000d23264e288c891832714460491993ae25a247ac9d711e922fe4eb88be918b275446248e5939a2392458c9cd116107564ee81d48147) (ReplayFast.packedGroup 6 0x26404a869b0c9e01d403c87e90b4e1982200c5ff08013e1e0d3866e9f0b25c42a54d2d8b3237ca3b0cbb513da26fa030c099012e017c0308d2d0ec13e0e4368ce69f030ee44174f7f8a9619ca7bec0c50ad13b662658ed9099930561ec834d00c63dec0b18169071e10c43fa82cd182a0c127bdc34d060d3de617c87b09eef2bc458e8dff162d3dd6197802d06593dce1dd89d51cc7398c1bf4f6b86120c140b78f6a9ee30c147b7c3a3074a01a27b6c309060a1ad435b816f0a263dae15b80688e0b1c146064f69979e1b0a7b3c36906d601127b2c8f113dd3d8e2cd8df29ec316ac2b34f5f8a2a05cc03441618bd21fdc0c6816102853d763c086430a8504c62f085d9030605540984f5b903e3d662b686b106153d5e2ad85bb0d293d563808f53843a1b5a7a8c87b05ee10ca7a7ca890022003c00989989e9b357c486819d01e93d2e2fd87509e933d1c597884f17153d1e423885516613d165978b1b1ada2c127a1c55b10fe1a7a3a0c05b136e1d027a0c3cf17460c5c79fc7631409253654080110026003c4a64f3d833603da79ccbc7062e0c6410480d515992f1e5d88b4a801300245e34edb80123b6a74ec0091d393b1e0048ec6987b002461e474f80121d3a74cc0091d313b460048ed0988f00246234e31801238c2711c0091c45360e0048d8280fb002403e4a558012295203dc00900f500ee004803a80ff002403f403d801200f253cc00914f100fe004803e93ef00244fb4d79801235e263cc00918f1184600486108e9300243a44c81801232025d3c009174d0ec600483b0978700245e14069801201a279bc7bd12913cd628984689e3318bc4154f138b86047a786c2e104c9147e0b28142883f0eb420f8f0c829700241d6807b00fa21d428f814b06c60d3478980630eb6207c64784370c160722789c0090a3e0d341b0814b10ea0eb403d807d010e3c4c40f8ba70ea61f943f581fb07fa0c2c0b484369e2700240438d78991f1f943f583fc885f05b40e4414b8a3e1fa443a83ad05ee10bc3f5800900f6021c0a58f13174e323c06381749e2700240438f188a3f00240438875075a01ec01e803b00fa147c17c82f71e263c666bc881e9e271d4c788c1fb0609147e43a83ad0fd6147c2194f0d82d20c1a28fc7e5065e0ff20c4c51f0311323e0048087191d3c2e183830b06d207ea782c6250cd9325e06a810a94770d7464b4a278b8e3c8a463c7170fc522660ca80f68cb71c04463418b8c3615ca014c12d077e062a006c2e503c608fa005c04114750026004800d0016196c0148a2711320d4c50d4f0381e60cca750c18f0871241e06489069abb18bc2bb4d098aaa1eba51dc471095928ce317882e9447186c2bb4a1388ee3b82507c8650fb9282e0be817f105d281e0e3869c93ff08ac04080f6805b0b6c1154029805a00a4519402b85ba08aa014c899005200ac1a98308805b00340058009005a00ac35c87531e1522664ff8029001a002c004802b141e260c5118a270616282c5038f1311323c2a505c00d0012002c51d894b1446289c79b8a0b141e260c68485911e0a3c6450987d1138e2ea45d84a3b9446289c016802b1e35284e006800b0012283c4c18f03142621544278f351319288e006800b0012283c50dc7bd1305147628e854c941f0034004800b005200ac184836b129a0c2c7828a0b1aba28ec788898d074e3c3450d8a0f1d42288a788c00d0012002c7888f3d1a12189479c4f3d9e06284c4258a0b078a0034004800b005200ac184836b129a0c2c1c88d090b223c142a789eb13e209e444d840d0362288c2d88d07143535766848d5d1e7316f45114d5d94163c14014802b06123c3450d800d0012002c1b5894d01aa3ce46ae894506160e447818a130362103442b8f3b8fca263279ccf031426282c006800b00120eec3f8893a9e6f0024006800b14163c0c50983bb12760f143f88a3a9e6b1f9451d4f3390da3112795c0c91e553cc614b840a9e5f16b42b545298a521b0a655ccab08193cb631b84730ae53cae0d1811e9e53063c07e463b905e325431d4f27821a248c18d4f2586e21734791c87b0e2a1f8a790c28b1e3f1e0c16a86d69e3b1dac4554f1b8dea1ada78cc02d00561b7c35b43d787ae0c640c3882e9e2f0f5c06883189e2b34342bc4f13805a00ac38686ba927b222c49e4bd990ea2f62788c01b1e1b16ac6844a0f941e0f3c3128f0c9d4316f47504415861210541854f0f925a0c6a786c5971dd13c2606d85769e07003400580091e06260c006800b00123c24785c7bb13193c0e014802b1e053c26014802b1e0f0eb41854f05866a196a781c36506113c061e98da49dff10440ab840a87ab0f546d3882c9dfb1e0436b4efb8346047277cc5b110fb21f45ea4ef78daa3bd636c878304513bce07481ca9de3020c24b4eef85f209aa776c5c7196d3bae0938123031e072a774c0d5063224ac4748d069dcf21443128a608ea3169c2b4474f8ea21d3c0344ee586d63b8e06283069dc315e476fcd1b0d8d3b7610480d508ee1bac0208d7f12f625fc5f288d7125a0914087840306393b6e1d983b500d13b66222849a9daf035456a4ed583ee1ad20c9c193038d3b4e1a9835113f93b460fb87510e9e0c14184816f00d126265508011001e2622767c35306553b360ca80f4831306245ce42c586320b1418d4ecb88de))) (q (ReplayFast.packedGroup 6 0x174552807517d62a5203bc8d1120a043c483824280eb021c04a8aa1012e2a4402e8aa5147a2ac442c892700ee01d403c87e50fd21fac55c8a9d151a187c73b89eb194a272c36f86f31daa2a124e5c0951542025c54888590b3e249c02e8aa50fa20d140018a84835f06a40d7409988ee32f204bc927155221ec554805d154a026404b89ca9553249c55887bb156a0eb46ad847e953301041a182469513164c4f94a818c4a268e2bd8bff062525860758351065d249e02e8aa50ea6021e0438ab488fb1c245fc40938e1234ca043c7bb1562021c02e8aa50e22025c049847c91f30314344c367061111f60fb8cb4810f353c542808713462aa436f805d154a258455c8927151237f4548847d18860d7c680447d812a2a84424805d154a11f4542807700ea01e42c885c50b562a0454c83430362189434484950daa1d8c41589ef13e2350444d866f1cb623e2344ca8500ba2a9423e8a951502010454c8689012a2a8403a801708be03dc2b68c1b015a0ee40888d4b0625249e04386df150a268c554805d154a11f44b08ab9061e249c03b8079197e1d8c5fd86d70452006424a85ab1a55249e3448095154218643128a9918be16ac3f08927178932fe542808713462aa44b08ab9012a2a84424882b13d609e469585910b8a16ac5408d071531268e02e8aa50dd21bac558847d1529021e0438d4e91f317bc67940898dea1b5a043ca8500ba2a9404a8aa108fa2a544d18a810b4234ac2d58a9919ce2aa437b88f908d61b543b18d3508be021c5448961157218946cd89be810f017455286f70daa1d8c36c81fd012a2a8423e8a9513462a042d0804119ee021c04d89611572212431289bf13d627bc4f88dfd11a224146a0889b152206c41a181110cde090c65f80889a6b01745528a851a56339c55486f711f211ac36c80770d6e075c6a2822891f32a146958ce71552017455286f70b562a6404a8aa108fa2a544d18a810b4201044b08ab90c4a34d4256844d0d6e077c6a28a89067a370c4bd827917ca27ac12189bf03fa23e26a2c05d154a1bdc35989a3150237f45488d450f2a359e1a987dc9a8b0d0c04a8aa10362017455286f70d6e077c23e8a950b42010434486d703fa090c2b68909015a33140884d35812a2a843128f8e99cf0174552847d152a16ac54c847713462a0404c80970e12339c548887b1bfa1f743db8a89066a1d8c10480d50d92342e78789ac99cf0174552870908fa2a5423b89a31502010434480951542026404b81b1068634d455c88610fba1edc3b186c3135633146738d0a9a6b02545508343036211dc2d080410c4a34d2695c05d154a358402e8aa50e12268c680c05d154a026404b807700f234cc6808a9110f6262c3dc87b70e8a1e4a680cab9012a2a844248335150a0174552847d152a2a04020807700ea01e40d883531512339c46688d1181225147ca8e5b19e7359c54e4ce7812a2a8402e8aa508fa2a542d086890222043c05680d518be2a6266ec87b1bd932c62ca8a22927b07640fd439b927a0e6a600c0c50ad92ab6062830a93f7085c195484186ce170c0628db080bb339c02e884081130254550808913f617d42fb88c39116230c058496190c234aa45ac77f1801017602e8cdc88ff21d440f405d80ba2a443df89611569018618d805f9962090a02eccf300be337423f8cdd19e6018454c805f07fe1a842d5835300ba3a54554405d86a620843b288b5155a1fd402e406180c2337402f8cf308ff340455488b519cd018666e847f152a02545508f9d150206c4312857119e6017c6a286890ec60ffc41086a1150a0d0c02086f100c22aa423b8d3591d623344ad81111d7212b2030c6890132025c03b807500f21bf43db80610daa125422280170fea03dc2b383f90fae0cb223fc57119ba33cc69a847e9f3f03dc7ba4f9d934633727cdc5c51d29351604a8aa11a8a15c42c98597152a2a041af89d708fd35162c8830f012a2a846a285a1152a391638a8c8885370a6c14f8412983f140427f86748c5318a4722405f99ba33cc02f8c1f1a022a143788a951a6b0d4c4eb4c1f99e6017c60f8aa90dc611fc54a4c1f8dbe025c0498d3515621bbc3708a8515520d3c60f4d358dbe0d4c3f085b5152a1b8c3788aa91a022a12532c5ab1d29017e02f83c11f362a3202fc7bd1562017c5548cf31a6a27ac68e86c503fa29947cdc7eb19cd29961ff882100ee01d41fc8ece80bf33cc02f8a851a02337202fca6519cd017603b807500be01741db83f9060a0cac7c1c1d703f529963508cf304621ef4558882107fe01dc03a805f0fce1fac1fc8353065608940fd89dd060a299440787de9a6b02545508851105933ce5448f83150a33cc7cc8aa91a6a33727ccc3370dca082436289ad1f2f24b46484d3599ce33cc5448f83150a0cdc1e28095154221444d1882d150227ac6908bb3153216ac79948b590da22d2679ccf31552339c3b18d3499e7339c67988b49f2b214430f854e9f0733747c18d6a9aa72644339464f8c4a165c5d98d131b8502563278ab1012a354a327c8790c9d3e4e31789f28c9f025455a864f0b7a353a7c8c33b063934ae04c80970efe34aa7c7c8eb12b53e360648c1a9f17034c31c857698ef00146048c769f1307c41854b9783be090a1ccc3990815025643980948bff0f145d944018df62e5a04ac7e50802) (q (ReplayFast.packedGroup 6 0x4216423884d16d531fe63f90829f1f0d8c7714c7f9b8231fc3e844c7898e3e3a841cb730f7e2e1a723ce47170142065b8876516dd41fe5c487bb171541f63de8b74a0f72e2483cc7bd16ed41de4248b68a0eb0bec839c8810f6941c61b48304a0df2e2c5a8862516d5419e8338b48a0db2d943128b4aa0d71d946975069969e18945b44b8d971a2dca833c62516c541963dd8ce6a0c7181c62f4c218dfa3082830c3cb079a2e72186c1f706c20c3282fc1a70cde061c087505d840e1da43625031802240c275ac87f1d69416e1ef84389e8f10cc21b83570391140e3bd877d1a01131e7a38b2d10962e2222ac455098e140c2254ff580d23fc47fa4d9b83d2366a82cc5111fe1415e3868fbca0ab186c2ca8572a0a716ec81c4ff981ea3fe400a86d50dba1bec114505181de163a827c5ad1ef941362d69049018a15a42888d791db6412e0f9830ca093031479750478df61b5a5d5c12b1755411616d8228a087044c7d350398df23d72811c84320720ccc8119014a06f089c19990370b0a088a820c0eb0b66162281fc6810cf6159a81ecf03206e0fbc41e901d0db9372e009848d1b9528363bf8a0ca077124401f503981e63fe281bcf0306663b747fc903300753c0e1f88f02a06b06c45b6502b89260f841ef902aa067124436e4a398762207a461c2d10f69056e5a18ad519e227446a08cc50b222adc51c8b6d03622a9408884fd02b6230a818c00f0026260214ec29d05ca091a817c0f10b1d40b61f08097069a0f7c680832ea057004480e478b8f1a1e2c68050298f021e0c6805027974e207a812c7b70f5e0ac417d50238caa03cc369858ea04331e43d94ffd8efe3ff280fc34f1b1140762488493001e00fa80dc16b038d006e009800f0022006a7f9c34f1fe540665908859168d405e4338842a02b089c718858ea027027406f50118f0a32d2807c3ab03911476256851d096133ce1a78cf2a01b01a42338566a0170d2402087d1198e0432804c3490082242c3e8500787c63ff2802c5310929400e17d8d10a00316fc7d085689fff07c41844ffd90d2210a7fdc22707de0caa7fcc78f0f2234027fbc1f91ed61ae26e5cdcb0b1d3c763b68f1c95731d9455c4ff581820c1a7f9c21f065d1e863d587a105713fc61d583a900d13fbe06180689fdb187c2cb899e9fd716ac2c34fe98e3617041ae87e09fcf0d3c7b54fe59fca2b0419d8abc9fcb0d1c1a08af283271a7c0c986949fc7170438a8d329fc30aa41464d3b8eca34ec6704fdf83d20c127eec5bd10f914fe36b853f0db10a1e14380109fb70d346e243a18f521a621cfc3a1073e01a27ecc6f913953f5e2698bac9af730f46bd4f31860a34e4185429d853a3cc27eac337040232427e9c33506113d7e7af8ae50dd22dba7afc6e10dde2b9a02ec05d1ebd3d9e02e8f669ed701747b54f7180ba3dc27b6c05d1ed93b6e02e8eda9d3b017474e4c3d80ba30f23a7c05d0e9d3a6602e8e989da301747684c4780ba311a718c05d1c61360e02e8d8280230174008400f80ba003a009c05d0025372e02e8dca9af301746bc4c7980ba31e2308c05d0c211d2602e874892f301744bc4c8180ba32025d3c05d174d0ec602e83b0979301745e44bc380ba2f0a022c05d0089011e02e8046977b01745de406980ba01a27e8cb5f14662e2a7e7c05d0c0e180c0344fcd8c3627ca7e5c16b1dc53f261a3859d0fa120762cc881c9f8f0d44004c0c500113f163f287e916c13f0e15a830a9c9b01740098e4c9f8314f42a08cf89f7f01747df86550ca6003a7dfc05d0caa194c0088dcb13053ef602e81f71daa1adc2898f6a9f772f3c7aa4fb995f608245b24fb7878a0c627dac8791a093dbe02e8f6e80130174771830900123ece1598fb182e60eda7d7c2b7056a0c327d6c0c106c60c1a727c05d0026393a65fc05d065e1b6465f86d69f5707dc1844fa98b123e9e05280f49b270f141e78b2f1b262c6a7d2c4750a8e12ba7d1c5690ada16ec2344fa180ba182430680689f3b0f14418428985ae0a227c7cf49170d3d7602e84651c7a1acc35b8a2f0a2a0ad40344f5584121bac36348c786de21ec4634d1b9a3615ea773c537089213a276ec0f106653b360f58cf49d8f005c07b4d2d832a34b275fc4930aaa3d7275cc169038d3a4e41d83129cb71c643dc4e5785d61ed272ac05d0f621ebc17b85590c220ec440f4e3581de01ea711c3cf063d382e0df86989bdb0b7c1954dbd833a067c1964c838436320a6cdc21904cd356e2d885869a9f089c36b4d458a7a025a69ac7651f3134b605481429a570ce41dd8aa69a0301740078ec699e7086c1954ce780ba0044009800f131932fe0cd8bbc997b010c1354cb585ba0252643c0f30b11025602e8094984b166c6124c2b87fe3b9a2ffc3390bfd2a962d18aa4984b0cdc76e4beb806a382a55cc6e71a592ad64288e929563214472a4aa990ae396a553c8571cad06ce04681b2945328a45534aa5868e30aa550c7551d7d2a563798dbc95231e0c7aa418981220622546c5a71d3d2a1616a8e34947b02a4766494b80ba00440078013129526e602e8011001e004c4dc49cb984a272a4fbc48914f922660548898939701740078013002227da493caeb043e2dea04bc05d190d02560088e22810f0d7c4e24079869a0f8c1954075879e0c5a02ec05d154a01d454a8465124e) (ReplayFast.packedGroup 6 0x437a87cc7850a85286e50d8948a1ef43d45b58b8710b22cba87ad0f5165a215c5b450f590a6215459250f383363402191c7f3064518064df8b0c8837180403443238836178c1914f9f85a20982191c32308be3e7a878c17102e60c2a874c08321d141ce1a7830886471fbc20d85651f3e1abc36f86f50e120c8c20a83f48647144484e85fb0c0a4264232855f0aca0ee4839858721ca3f3c302830906160c8419182a903ba17943dd80ab131941ce24b80830a6241ca877cff1061943b61a883089f3f1fcc7cf50eb833643760cb80ab00f543067f883069f3f3e7c2f1841aa0e70fe444088c385be230a7cfd0730e2a41cc7cf841b0a22157c3f7846900321c5c37e802d00a20fe41fa819b17cd420e8418b6b10a22cba841c84b10922c92839c41b0c0a422a7cfc41b0a223a94303855f0fde161c3028fcf0aca17ec042808105be0b6c16890c920e6005c00c84570dba422c7cf887b1d613e7e1fa81cb0e2e1ed402487d521ba3e7a839c41b0bf6021486485110fde1814234871520e61b7c83f909907721bfc38c90c1210541ce16882df07be41ca874c08507f9437e38a8468a18f2dac2ca8b509a7b0bdc863441b8fe6106a63fcf6f0615106e3fb841a8bcf347c5fa441b8836119c22f87ef0bce437c3578c7f21d20ff403e8ff11a7943a620d84670bce1abc84e424197022cfc5bd8aeb169e2b443b2847700820902850cb3d15d22de45a690a1159d439e391837ea1af2e0c5828b7d1bfe2bb27bbcb151eee2b627a5cd2d0bd12f1e57b8bc715bd1a067f8830a8bcf3d2c86f87ef07f2021463f82d105be106c22f807d017e15a42f380ab0b021a0432f50bf817602aa850c4771cd53d2e86f87ef07f202144f28c7f05a20b6c16f83f508360ee436f85e90fd242a42b4845f08ca164485f807d098e02a419783351e96435c36e90e50fa21eec4e38b8321422e2a872cb8917022cfc5a78b7b17ea11dc871cd1f19d5007e00f8a009e973d2c86750df8106279485750dd823e0c8c09350db96562fd4594441b8fee106a86cc765106542c64f2844700fd106e3f4841aa10f169c86c4c4fa1ba17a220dcc4f0fde42c484390db07fa0b7c168841b0d0221f484550dda15215a286dcc4f210e31a48455087989e1fbc858908707fa021416f82d121921ed443d908aa10f313c3f790b118fe436c86e856321be197c2a08533210e422c43d87b5082e0c1a870c76510663a8c4f550df87be19342d5800f19ce1eec72650dda116247e43d891ea1b742c484587150e2e1bf443d8e8b005a247c2f48563217d43662c485871a0203c4246803ea1af12dc8694c4fa1621fbc1fc841b05a20b7c04283f5077243543408c4f21151a0633f86810f69435630c90c90cbe433c3da88451102317c38a87170dfa02b464f858b019203ac86a8b83165e2e2c5be8aed16d62b4c5a08bf5068616846a58d7ca1ab1efc5898b2716ee2b945b18acb2187430c73b50b1810642c220dc08513ca106c2f450d3888a125285fcc5f0b8a1f6419780a901ed106e04090a90ad2130416882db05be021485f841b0b7a42cc43f850b0d2611a400b844502861b740b285f90e39106e86487b5210e106c18350bf810242a42b482d105b60b7c04287ef18fe0fd485f90cea1a32e0c3b28b7ca17f020485485690b7e169c2de84c1217e005c22280f70dba307438e50bf810242a403e8fa3027a019c85690bea19f43243da87d3110143363df8948a1970d9c18350c9897a142c2ae4a5594f22952863c8750f6942a605390a8a1831ef485c50bf828634b40538c1d03f60c2a85dc1610d2d42b60328067076d31fe3fb8c7e9f8307b415c4c7f9f8242c40088c7f0d5e42b285ac57f092942c60cf81970bd21fcc4f24c7f8fe631fc38a8ced8fd2422a63fcc7f1f8227943f782d105be020400c801508d2125c032850b028617a485890b5217618643f482d105be02041dc86df217e430441789eb1a3a425467650c1802a18f42d58c5f0b161c5c0ef87e90dbe1ed4062830110f603d486087bf16262dbc5938b7116c62b9456590c597ea430e6fa8ab4a1832d045c18b7d15da2cbc5b58ad317ea16841a181b1008201dc4f550bf8fd2424285ec7bf171542ee0f4871c98ff0b7c63f84b7044531fe7e089e50fde0b7c0408019002a11a4032850b028617a430c8223092a18f437e87e905a20b7c1dc86df0e021ed4422888108363e3c1ef8a1f18fe41ea142c28503b942868508b7ca1732b945b78b7115fa2fd485bcd1f1bfd42d642287b4a16721fc3da50b1a15a42be0cf81970bd142b6008809705ae07727e0c7f70fde3f042608461010602141fe83f90ad242ae84e80c703da01a2854c16302853f0604187f7010a1fbc1fe83f91f821abc233909ca14f14ec3da50a5971e2cfc5a7859316d1426683b8b8921322e2a850cc0917e93f0604187f7010a1fbc1fe83f9003200541dc846900ca141428581430bd21fcc3f486190c9a18fc2a08fc12142421c43d87b50fbe105c2b18306a1472e2c5c18d3b16f9428636f907f20ee20bc84189eb1a3a1ef4846509f9f722b8a84ecff121370d34182509990a62db284bc477067a0fda84acd1d21271efc84650919716423e3df8b7699db2d045a88b8319da2df2846cb7116922dbc6768b38a117420c844c7bb20f9421e210841d0f6941de8429077170d))))) (q (q (q (ReplayFast.packedGroup 6 0x457e3f4915ea1f743ec58950bba17620aa8b3d16517122cb44288b68a2cb4594427884d164945965b688591661458e58183c516594586593854f15f9457e08d845f21152e4e5c9915d86760cfc56d45338a6615043da515b9656153c580515985f61ed287ec78710d243f28abcb01078a2caa89ec28103b942e659483c515fd046e3fb811aa12b2bf459383c52171399e1ce8f8e9a6b2c9c39b8b2a99db0044110822c850b2d2c56f8b21169a34d457b422d850a004208dc7e9045a1bf408d464fa29e03da08dc11b045a33b43f783230e2a437c03387170dbe399c43d83650fbe158c2e285ab06123e0c76787f3212242545be8b4115da2c148868b5115a62dac23b864ea12b425442491338f7e2d8a84ad09513d61efc84091329ccf144403380651d1642b473385630fb20c1a733cee50ad202fc89e8f050ca2193424b858b01ea0d4c733513d8fe61b7c89e8c6b212244668419118a27b1fcc36f88450faa42441828f831d9e44668878601223229843b2906ca21f3f244f58d1d1eee1efc7a55109844e0caa08dc22d0b7a22342fd90df10f20194285869f0fbe046c1b281929e972bf41e790b88c9f0cf43274f059e961622676c709045b08b43028ced0dea4422749cb69214a2d3c7498f04a21308b43f791090bf64262884c7ef045a157c2888ced0d5e1b7c385870d0aca3f3c2fd910916322dec5c48aeb0d022cb41e0910b06160c24154910f160608246b78929176a1fcc6708b80a21f178c2c480f1064a07744c1510b96d22cfc5c490a5169e41a41898bff13e544262fd907f0f761a045be8aed16d62d0459791050b3e0d143e889c718122fd43f98b82a0eb35bc89e89289adf08246b7422d8fd208b2166c4671db509061368f72845b1fbc676844d0dbe1fcc116870b0dea1c34166824120ea426483f902f089a090483a909920fe433e3dd8fc9a1ae347c8844241a0fe090483b8fc9221d090683f90cf16322e0459f8aeb16f62c0c5a7910f08ee1d941e78845098e225c120833d0b223df456850cfa0fe1eec8a68b7d17061d94885502f96322e045758b7b16061d947b4cdff1a3e2e8a166c7ef19da1fcc1168f690d5e1bd438690752132119c36f909d20fe0b3458c8b8115d62e1c5bd8b69165a1d945cd89eb13e2347444d8ce1156a07f44b08ad0859b1b7c3f787f319da1c2c3868f690d5e08b483a8467213a41fc84c904f143e0b343e887bb165e0d1457642cd88ce1abc84e870d0dea273c4e389d3176a302444d915522060b3458a8b7d15ce2ca455a8acc859b119c357909d0dbe1d946758ce1105611ac0fe86190b0e163c81785630076449c0ee828d05b2021416690cea2072d9458891031649455658b8b8316ce2cac5748ab5159d3da63f78ced0dea1c2c3f986af0dbe119c7b4909d213245548728b88a2ab41fc7e4c7bb16d62df45a88b411706189455c424197022dec5a78b3f08ee33ac4d5852f0482129c2df81c51d353da636f86af0e161bd4233909d098e41fc872914d0f762cbc5be8b5116822e0c5698fc90eca3da2889d1131d861674599515196160f0458f514d8b7e3df285dc82f21764402864c0951a020cc285dc76522a9428629e8496a0eb18f42d38c4f13ca14dc2c34c238612109418540a9815200ea116c7f30fde33b435783230dbe020c04089e5229e1c2c37a870d092e308c23390a1045a41d485d9099214a41fc8a8910ea177190443f8ff1229941d60408ced0e1a1bd43f787f3010627948a7870b092e308c35790a10f2642ec2f48641219241d444087b5055e3cc285dc081045a050403d81dd1fc23cc2719ce331639428623386af213a020437a870d010627948a78323066608ac00a832d066a07f4385844d0dbe131c85090a520fe42ec872cb1922ae439285dc7d1139e271c5da8c0922b24462850c4c70dea1c3438586df0c82058485d87a921421a6285dc641098e1b7c85d90a18b2216fc83f82410fa2273c5108bb5214245666708ce8a2af0f045965155962a0f04594514f833a453a8a8c7bb22a22dac5a8910d138e189463a5153878a2c22834d069171145463dd87d115da0cfc582510f9632443c872514f832a17a28a6c5e918e605040c6806900f610dc15281dca2971a1c21b4ce98f762df2300cce917362c6c3008b10a293030c800514787822c443128b0ca28b0d3c1825143a0020dd28a0cb6505462cda89fcb4b1a0e2b327b4c4771ed2271a89ecbb51ea944ee1c0838507760f2c1e682771422294c5cf4bc7961a2bdc59083bb178d44e657a89f315fd44de6ec8a9e814b029401d513586ea2772899cb1317462bf2898c9e914b944be0f381dca25b050403d512b83e60c12894c53b13c9449e0f681dd05520c2a892c4611db5448e58483c515e144860df8f42a23f162c0528a7899d32cc45908ce9164944765a88b7d13e62d0288dc3bb160944665a68b6722020c4a88bcdf5156144563de9106a2272b142cc8ac2a2231e0c17890b29ccf1934328858b145634047338a78a21f0f3c581510d96360f3c5824f29824e279c7948122a2172c6c5a08b7d170e2c145a88ad3079e0a8c1a08bb7176512f626084bd0d29442658d8b7d17062c143b28ba2a20f2c4c1e08b26a20b2c6c1e08b2ea2071d945cd5101962e0f0459550ff86ea0c1a87ec2f10f6943ee1dd8b2686471fdc19150df8e12) (q (ReplayFast.packedGroup 6 0x27ac68e8ceb054611ac2c38b509e971e8c8d9887b108a1fbc38487150dbe423c84687bf16723d2c23b8b48a11b3fac23587bf1e972dc487191e28f4746cc38491d70f461fbc8d987150dbe3d2c58d8b8b17062d045b590d1211a41bc5a884770b2634ba846cb8b0b562f147f587df019211ac19a8ceb135a24b46f58c6b16093d2e36f91b30e2a1c2438b87ef0f461efc5bb8b7116262d8c4248f4b18d616ac833908d1a3e365a8f1cb71220e2fd28f0c4f30a991e8e8d985fb0b7a1a542b387a31f91477e3df8b50a3bb125c0cd91db802e03d28eccb530eca2d32840d08116ed475e5b791d58f7e2df28dccb1b16822bb459791b91609474e15682b3086d474658888591611473e06a833d063547361f283e71c99472e0fc86b8a3932d345d98acea38f07dc83951c583e64512155c2ab0519470e1b08ed0a38306440cd8124a1830d8486051bf87ca0f9c673443185e610c28dec6c7135623a44f951b7a36e2dea8ddc78707ca210a8dcc47720e92f6e7aa833f176a2f6a3d0c3a30f4146de6b78b02929300440098948a36b15b44ee830903da3f3a8d8cb2f16d62c145a891b115a546ce3f7811a87e7020c042878507e6210a8d8c1b1192d46be02081e4a35b070c34d516f80c645ba8d5c0e50075251e4a38bf48313221c0c451a985aa076c11751a785660abc1304e0d9c1a2584700864d0ca2025a8d2cfaf1f9d468e5b585a315a54166824919f20b23e3a8d0c16902d60c1a8cfc5c31ef9467623586c68f430a040f687a09c4b067c71243af8eb60ebc40f4989802626228cdc36103e609828cbc3b907820f3c5969197160546665998625166d465e1d8835517b146561b38ad0a3270be41b0887f1fe210ca8c8c36d038a10ea8c7c87f037e17e208dc7e90235443e1a18ab08ce325c43384cfb80b622844b98b9d0a9633ea338cb9d0a9606a43384fc185063f02872c08d011e1042727c00f1c9d435e2ab8516a1ab032408550cf840e1dc43624ff7806e00d4363439985ca0e6249ec2a7127933a6439881e9353156c2d786948237046c84549838bf63d5a08dc11b0fd241fa20dc0c9185d0486064810e82371fa43fb87f302361b7c4c19099098e1c344d48121231e0d347fb841b1b8a461c63c80691b06145c0f8910e93531c3408d86df108e435c1a6918f1fee106c6e2918718f201a46c1851703e2138c4c649838fee26a43f487f302361b7c386870b15d633a4867834d1fee37147e791870ada01a46c180c503e23dd44c18d2d09c6379c2f485850c9d433e5bd87f317021d943fb8b190fd22e1c59690e5173627ac4f88d1d11364354362846b03fa25845688ab516d218f4817c5a70b0d33a68178b86935326a43f487f70fe6046c36f870d0f76433c868834d19d23fdc7e785670ada1644062915ea31f21fc1a685590f5a15547f8902d08654636816832c9fef019c7fb4ce98fe61fdc3f490cf069a273c4e38bb5181220b41dc8ce9065607f43624fe79fce42b48a2518b868a0d1c55d49a982361b7c38689a90d721d5c8b78c7893531fa43fb87f303f21eec7e78b7d170644145978aed0ace2fd41a285911351462658a8765162d461e05f856ca30b26d44f651838b862e52768c1f71da21ae28c0c0e3007545be063916e89f70fb44b984fa82ff061c0bf42bf840e0afa0bfc17f021d13ee25684af09f6153286bcaed16fa435c582910d135a0cfc104892d062d048658c8aeb17022dec5818dff04120f3c4d6892d062e0c7c19a833d01922b440e28120a2ff1664069900aa2fb06ac5d6517b8bf645328bccc0b19e140be3dd902e82371aac08d517798f2031c63f5163a2c62e228bacb4108ee2d428b9c7850f6945c63c28842a2df3f3c2b6516d86c63fd2726c00f1c9917f60088013001e006c2cc8968883717f420d515f8fa21eec576834915a5446e2b3856d018a173a88cc1f918fd0b9e455891b05cd443e2718982a1bf2b8c5b38dff15f5435e42390d6a1ab2dec6758b809f93046c37e915e9ea329c47194f1185d243223cbcadf1696349457b468d8d1a10da08dc7ef22be046c2fd86050aca157c3cb85110dbe1c2438b90df1d4a00647f587f30fee014484889dd06a6446272bd11b1635346e39b8b268fb300fc01d858c8f570a8c23b8d1a8f2f178c08d4447a2662daa191cb0b15ba2cec57a8d6f163d05863c38e5682370c8c08d915f0fe61fa43cb86fd0e2e1c2422387ef00321fdc00b8161088a1b7c7f5845b0fb21eac8488f110102453c115833322313c4638481438bd2050c854851f00c63c2a3ecc5bd07411e5e3f48fc922be046c19187970fde438400c845b0f571c5c3848ff106ca3d4478847978646046c00b801922be1fcc7e487f70fb21bf438b87090dbe1e5c2e285ab14a21fbc8488c1b22311e5e8af83230236006422387f31f921fdc3ec86fd0e2e1c2430c86df0fde42448878c6b1d9e306c3cb87ab0456453c04290d5220e1efc882510fa122443c53047d98e2e1c2443d8bd50fb2158c4ee50e1a1062e2c5b6885716613f263f487f322be18f430c87f71f921fbc37e870910f21c5436f85bd17aa4244870884b22d71efc59350e197062d045be8b51220a43827e4c63d0c321fbc43c87090b7a2f5484886fd0e2e1c5438486df217627ac68e908d0f7e31ac7e4515b90561d948ad5169869e0c1a1d0c3a10d2d) (ReplayFast.packedGroup 6 0x31c1b585c51f96049a169d2d90d66021416984bb0f5d4b6635985350f7212ee25d8e02a5af198c2b88b611b9e17bc44e4ea9815a35cc0858ea914454b564398f569b533c7c6d4417b82fa05ec18c52d386722b42968c1f90d6906d637d8ed482f305e40a781b4a59f1cf439f88a292fb004c007801112f94b3656d834915814b2e0ef8a98a5931d5c3d94f0d83fa3c342084a0d84322832963c1fd14194b169008b64a587327c35952c183b608a295fc1d7045d0a9e153828aa08f087c823519581ce465287dd0fb15f93c265e181f500d1189e3138f0897230cec5c852bd8726228295dc6f723f14ae65b286e7166d4ade9528b3b256b1bb45b752b39576488c56b529fa53e2c4294ac7072529129658c84a5165922d611388b499832c4455f8cc116113f0e02e8fc2a5631b0c5be5289a5122c9a8fbc6f923ed4abe0f886b89b6f1eec5a88ad31b6e2c12956c48508954aae0fc8e1ea5532d1c8cd8b62a54f380c3d9519586a20cb2753c5bf1d4d129658191b719b64654575412188d6129409041ef83de1ad2952c6e10dce2ce2951c3671f794a8680e86d48d571aac7e4529f95f635b4592529d92921ef4726529b97022dcc39b8b86a5331bb43778adca52f08748235295843a1b6a949c1b115954a4622486d4a51f125436a528d90c2376a921c5c5248505a60e5816902da15a205cc0b90ad546962e28f7d018a0dac8d285c506d62e547e487e0993b170464e4ca1994234aa945cf0f1c9d4a265b18acb15fa2c4c64b8b48a50f2ca45608b21163e2b6c7878af2a3732d9442b8b289ea746e45be44798e1e11e2787c4771eaa0824787478d8f1a3d4a942c49523f14a0e10f835d197e3622940d1a1039549fe3c7927d891e1b5293dc87b17ad49e66428010a4ef2cbc1e28b04a4eb14f42a086d4a4e70b4c16786d68d0b19fc34287daa4e347e404b8bbd0dad49be394918510593e7601e803f0db109ee312827b1f3947e636c8cb50da914de29d85370da92f361b58bcca3d321e438b91f88a07140c3a487328207171c0814c3b98762ce48f48b6ea2af2c9c42590949a3736fc8ab83c51a3549b615787b8984b2d445be8b4115a62bb46128b04a4d707e4185524386e636e25d6c2f107be490a516ca2d14de2aac5d65269944a299c5518baca4cf00fc01d858e90bf0dbc42f50c987f24322932c20915b5498e5c5920324c3348c53052019622480459252039636480c597520d8e2e483292fc7b90f5e0b4c17d525d96ca2b8c37590de8bcf2df45978aed168243445c18b050dd634941e285e6a4b703cc6805259a2b642e4417525783fa32ba92acc790d651e763ce8268a41b0dcc906525386d648328a9c3191bd6454a928cbe7012e306a927c35d1b210486090858ea49b2ca469d8b2aa497179c67552498ce620ec6cb524783ea1ad2922c03b007a0cba921c439086605ac0e44caf995e20b2920c7bf169141c60fb90709f332e2c8688f98a47f21846b5523da1c220aa91dc3eb01da306a7cccb7d165e2dd45c58aed1f322c1291cc7551b1548de03181f9178548d61b58feea3f71c448fd4fef9ede3dc418381f91fdd48ce35c8fc90d693e763128f9ca4632cf43758ae8a45f1c24738522d835a19ba915c037006600d477045cd8b9a1c6c8f652298e2a17343f04ed98e2a3b62913c7111da93b6643c85c70ab61f8c7b38ed8992f06c419c8cdb1246325a912cacb15fa488e6838d1319b54886680809517cd46e68dc8b50a43f07f4767521d8f6e35c66b887b092d3003c009801112d148269048b52a4372b244288ad4a4332b2442b8ac09897155c6254a7187fe29c2300d0830c0140de1f79036a017169480550098de640227d6c3ab1f593a6637c8e98a3371b8c151504d86ce413260ac3a5182933ee6ec8cfa8c03208430044058b261012861c84921850b9e04782e6a2ff1bcc8bf50378f2240da805c6f3201540262d2900880171bac0054e998b863a62867c6e5219d395643f8e5498570ddc6154e0d86a23832179c2f3233534f63ad8d3ca42f19148204fcd8b263f32718c2271c613d461bb8f50875f21d41d751bb90d246ea641c3df190548561a68c28a2271f0c88950b58a7a42d202ec2b700b932f61b68cbca427023404784128e9b1d3435a420d841a1b12908c2110d89483e3128d969b5b07942074819903236b476d513fa27e2bfa906c5b90fc1482e3dc85350ab948265908851168d481e5db8dfea40b348c6f55203960a35bc576520195f635bc57151ff83ee45128fec1f11ed947e62e591f8a12f2ca45908af315822c7c84b8adaa3f707dc1b48f6ca3f30dcc3f151f78eae1aca8fac2ad0f7147ce09e80aa938b0dac4e24ca19942336e19c8cda8e971ee43db874b0f2547c64f1889b1a5547be1598068a3db0dcc3f04e2b95de37ac56b4a71836229c44a2899513d62ac42088e2b0cea3c046c28393072a0b042a48baca3d7145428687b8a3d31bac57247a38fd21e8a7c6c3b91f193ebe0fc8faf0d7135961b28d64a3cf17ec2de8566a3cb02944ee51e3855a0abc1854949801e2522666c1df19993c3e4d6833d01aa3c3a3d1c7f30f45438e6508d6e9e5303141b585c51e514236691831c9bbb172c6ee4f4b83ae00f2202c47708091e8e8d9870923ae46cc3d1887b0fa621143f787150dbe3d2c58d8b8b17062d048688b2f1736))) (q (ReplayFast.packedGroup 6 0x1114242848f0d6e1acc180875318f21d542de856d22de380c2f58c65204a1d8c3bf90e1197a373c41589eb13de09e46a085731e3f2b145a38d2716413bd65a8884b164123be7a8831681771bf48fd88ef0176359c3ed8c430b82401424a8c6504523bf2632d27318c9310e77a8de488c72b4c5768b2f221e2c6a0a0cb8b16622db45838b5325ae2b5205dc8ef0dfa3e748fd80bb010602040a090bf01da08a436b86d90f2a222424a414181760204041886110da23bc37e8f9d23f648dc63c80690d66118c28284951ab21b64114923b02821fe205dc8ef0dfa3e748fd923717f2271462180bb18f201a4359846321a63444649c08505f5310e36b8efd0f06003a4e2cde50f024aea05dc6fd1f3a02ec032886110da23bc8fd86d3138a0d4c1b5822901f6021478f80ab027604f427487f9147b1d1439949c58da602ec032886110da47ec37e923717f2310c1838f6f02ca3ec40558a3d138a272c07d82db221128f624a90b5010a14dc2f482fb0ff21d1468848ef8dfa3e7450a88ef192647e40079271196a122c9398f1f20421d4c63c87450176300c90e8861147a1f5c2c1830702ca02aa51ec6fd180602ec718925320a228f489490630ff145f61cb8808a2530e941c750518156162409e865ca0431ecc3d888791c05324e37e8a1523f648dc5fc808101de0bec8288c93217e3984701902091df1bf47ce86d70db21e0c80e80ef192642fc63c88eea17f04d485f4c938c8e324a477c6fd0b5623bc74a505181de1b4c1149051033e306a653cde50f021bf436c8cb51ab22d1c8be91c115f6359c11287950d6644a46538353248a03b460d91f38ac643aa0a0c0ed0282306c05590af0176144403451c19bca1dfc5b686fd23822b8c5fc8b250db207f43c18763061e0f1419b822903e247f470d836b0ea62b2487080d5211a20b28e0cd6b0f2a3b528bec7db10f2322457d87e106d62b245a38d3316da0d9459283c5066a21143b1882d13d634845d950a18fb621e4799844691df386c50a81f106023e7447791f9001e122c3c19273254d23be07788ef0b1141c636b87b324e608a20e5c6450d2906367628c9f01063e9a0b5c16b031a072a4efc9df130a0c3c53085ef0bb604a43dd87bf165a2c9c714907107223dbc40484670e6a1aca838c30f14c220bc1dc882b0ec641c41c787f524b2022478f92c0a0532bec30f8af89f97250460489451a42298470b91529b63162c2c3819d1b613eee7728fa69ed706747d34d859b0a448c4164effa25601a2762c5ab1d8a2f12772c083033a3b5e64f8fea9b633e9c07a8569002e184c2344d9b978a42842c54d8b81aa165c51140b98b8a02e265ec98117bb07e40344841a4462c1a3e9c0190e0f075c29f465f8d661f4c40f46598ea6345a23ac5c51dae314a238c47108ea2e7a24dc87b196d10a62f8922c801b189c06c8007115e0f0c10282e3001a3bfc451425d86be3b946ef80c50b8a23e43f0824f04ba0cac214812723824a02240c4b5092a158c3a844318a6e13aa179c40b081a0b8c8be42ed833a06ea133c069187a362a070c5c300860db4070822f818a048a0ddc6590fde197a071c2f300d1038638c80e103762102070c0e10b860db402180c51ed60bb468084870902099c00a80e3045e2f72176c5c31ed603841b6804305da32f413481e90436126c07284830b0a499a070c5c306da010c383821d01c2340424480c51ed50386383836d0086366c2e180e1033606ec03d8db1090a030426584c90a163fc42188068843b087417682689f1b0b741174f6b86da010c6d884cb099207042858ff1209601a224dc22f010a020424d4267807603f40f4821704cd126e24d801701f9115624284549b13362410f8cbe9eb70b8c1de8e8e930326042e08465145d26060638063168647cc56a847d16623dac7c68b0706723f2c185907103e22bbc02085690bd63e847e7816716da3d6c2d081b1145e117c35786b1130202ac064810f119a23444ca866f0cea18646e785450b0e03bc2358fbb16fe40a480e92dba4e61eca7e5cf6b018e018c6234f8d818e0d4c6448309060e1abc0b9856e9ed711f459891f315aa2d0c06380650b2216f42d58b6d03623d6c7e58b07238e0d4c57783071ed60d0c0208edb1ede2d846e78b8b163a17bc33789951336234444d810f1f1a2a9a7e5c47d0b7a3d6c7e592da9eb7031c0318065108a438476d8d791eb53f2e8f98ad518a6035423e8b31067216f45b681b10b222d0c2e88f6b06d22bbc020810f119a2ea466d8d729ed745bc35585bd16da314c23e8b3123e62b5406383090d623dac7e552db8b7a2db462985ab0b2211f459891f315aa031c0328dcf25ae22745c585eb1db63d6c3eb83069f9722245bf80631f953dae2b88b430b421c24063847d166206c47b586b31daa1ad422f8aef03e226041a1804125b62c1c06a810f119a2ea40028cdb144635ca96dc7091daa11f40318353060e059405580ed250a40a4042900317f53dae23e8b31036215c433180c70e6a1d4c5c590e11ed61ac48b78b611b9e17bc96b866f160e264c1a983e9060e0e444044f6b818e019463f8b1d1ed60d4c6508b06a3e7490c02484ba9f972d0c23b85930d663b5435a844d08ce117c577804903e201a44c086eb018e12ec56a81b106860104256895b12ca001446b8fcd021e2d8406491f28977) (q (ReplayFast.packedGroup 6 0x27947414601a12216ac2c88600807b1b5c36a8225089200f2300c60113d627a44f888d11362226c8aa893d177e2d8c5938acb15ca339655a8b12927b2b4c5768b6b165e33945a0464f8c9e42bc60d47498bee0d4c05d8f0513ce3ccc37e8c890b56275c7cd8cd3251a32f45fc8dcf1ea236ec6be8cbf07d6089401e89dd018e1fe46ac87770e921124399893d150a0aa41824d7d9ace2114644859106a63b3c60d8225019227740568d7d119a3024002882b0af61d8c23586d49afb414483885ef15a62bb46be8b2ea0e32c945718d7d159141465638b2315c235f61a18d7c9b7736ec5c54f51968e2d442f78b449e6717dc1a980bb1e0a279c37e8c890b563e6c07b9251065e1e04112927d00793c162fb8ea98dfa4a0a2fbc6fd046630342d582330dfa30342e2823306d2334c05d85f71c472bf43df8b048bef1bf45fc80bb197a08cc91f836919a635ac42284470bee3aa47828e23165e17bc3fb8b229e0b2b4c2f787f7158d3aa65a885ef0fee2d12711c4750bde36543cec7f716c111d65c5906f08e917de05d8cbd04660da466984470dfa30342c88d6b06d2334c91f80bb17f2327402385f70f3a2e2c5a98ad51bb3328458e479d8bea1e745868d959bb2224a3cec79d18a7477c5a4479d9126348c66d45f7908a2b045988b211612189406a89db13d6348413c8e231b8607f4235879d0db517d656587bf15a511d66ec854e846717ac65e80bb0dfa2fe479982330fde4a344308d331fc60cd41b589550b2209ec23a8b2515f62b2459b8b470bea25fc4968cdb0fe22c422facd7f08d6308223ac7ef0bde17da13dcad315da2dac5978b0516be2d045a881b11b16010406a8eaa846717ac7998cbd01761bf45fc90e104f63a5419a836b08ea314c5698aed165e2c145c581b1046631b462f8f61015a02fc0638a791e9a32145a08e8b142a339c2d080410bea04445af88cd18123e52119cb8b03620f148378b5118ea165c06a8313128223344f58411021e3484119831c98a717ac13d84751d2a0dac37e8bf9197a3ccc87085ef18a636546e78b6115f22d145638b2304de20bc6ecc9eb1a4217fa6cac5eb04f611d46298e9506d61bf45fc8cbd017615a405687f70f7e2b2c5a48597251129568588a5500f61fdc6274c538bd609ec23a85ef1d2a0dac37e80bb18da317c7b080bf018e29e47a68e8b142a49e42fa85f78f7e2d5a2fac7f70ca23c1223ac6fd0176428213dc6fd17f232f42f58f3321c202ec2c885c50b5617047a8827b1b26111c2e085c50b2217d45988b0715de314c56a8b4308ea29140d88041021e23345d48cdb1d520c2a2fac5ef0b5617142fa8ac115e62b6c5908b23067a035431287f714c2481458445f58bde16ac2e28a450bea2bdc56b8abd15f2189486187f715e117d62fa85f70b8216ac2e28591248202ce1e288930c4a27ac4f789f111a2348413c8d411136007c6ec85ff1576290c5618fd507323a1445188c1000e02cc06c80a11161364e8708ad315da2dac5978b05171641bc5a88b411b2606c419c804101aa31d46ca427b8b5617042c886fd17f232f42f58f3321c202ec82880191dee07ec2358445091e019c15a856d0aba02b48388763088e448c5978b05171609ec5a851238b8a16ac22387c30bde448c6e78a36a24716442e285ab2245414629f8f8303ae0ab415a8d111ded3d462e085ab01761bf47a887d720a20c0c15989dd1f0646c600c853ea0a31bf45fc8cbd0bd63ccc2c885c50b563d443eb80bb061202b482884470bde46c48918dcea36316ac2e285910f8628dc891c7f7221f1efc944510995aa325c58e4a3796c22be45638b2304de0ce451b505195a62cbc5828b8b067244227a8c5c1197a02ec37e8bf90fba0bfc8288f511e6a42fe00c84451ded3d467a8806723c6482a828c5eb0ad93d4692f850b241649cc17d4f3381761bf45fc8cd31e6621b42e08f0b07660bfc4098edb24be142c2b64f0b90da207c3ad8ba70eb2031c2b68f0b1c6700642344a378b22265c5b08b45158e2c8c5708a370082214463a81b11b2935366a68f9493bf09e44f589de9b7f2c9457d9223162132f637e88f790f223da653c495200a02148284c739c663d448914a69962625ae3df8b1a901336fc582479594d22e2a26dcb5716be1cdc5ad44638ab2497a137caf9078a2c8a05dc6fd017607c470d8cbd1bca1e543ed85bd197a37943bf86fd017647f41a9801903e2386c3ca89550fb616443a98745138a05dc3b1875508622f0c0a6873506d60cd487886b723f62fe48708ca7217e00dc2b18981061631fc3fc83911b0a174463989eb13d227bc4f8861911a20fa44d88d411136007c89b915508c620242fa87290e56110429184db12d6016c13783eca21343845828d9320de31ec8d850bf8dfa2fe465e8de50efe02ec0f88e1b0ea643843ca87db0e8a1d8c4e28755003210c435b91fd06d60d4c19a8bc3194e16440f890f10ac626041858c7f1b0a1fe41c889eb13e231cc13c889b0c3215cc5628b2115622c3265eccbd0dfa02ec0f886b723f6321400c8bf90fb612d44aa9005092a41463c09024997b02ec0f886fd23fa2f0c3eb90f11887031c2b4445988b212145e88c42817732f405d86fd246e2a8422f80690d6628bc06387d7204315b402e8306997b02ec37e8bf91ace33fc3ed87dd126231b4621859108d6) (ReplayFast.packedGroup 6 0x3c49d89690e2a009c01f85c1099211942fe89890fb226e47f19031003617349108f4f1f2a27ac13c8d8b1e5225322e6c0110026003c01f8027127625a42fe89890e2a1f644dc92211e9e127c2e08fe30e96132c818801b0a8a0f1442886250b9a25340d88c751aa524ee0098011001e285c4a48a03129a24ec921893e9277280c4a685c5001e0044009874b003600fc50b8949138a252c23b92211e9e1f644dc907512762e54233923494070044009800f007e285c4a489c512961d2c00d92211e9e280c9454a17a4423d3c007801100261d2c00d8a17129a280c7278f0f12961bf401f80950db1280e38b8a0320621f644dc92211e9e36544c48a7990f216f41b487e2942f1a842e28a170e2e47b250bc00f0022004c2e28a792442009c7944a03802600440078f3b0fde2a74007801100261d2c00d87d9137248847a7849f0f7e25243848d330b7a17144c48a03129a215c30d889c8fb3004c008800f0296339c5fc87092199126e2e0849a8e9716ac53c45fd8b8e17f224fc49f0e9625341b5874b129a16440098011001e009c680822e8e97003c00880130b22127c53c801b007e009c2cd8597131225a42fec7151775127e24f8e4d0b22004c008800f0bfa29e450b45fd8022004c00785fd129a16943ec89688bfb1d2c2fe47d98e163cda3a5c60b20c917f62c88f7c893f39342c880110026003c01f80271a02025478289690bfa167c2d287d90db226244a6864518261d2c7be867d093d1d2e2b3856b207e19f47d08679024a1d2c17a82f71a713c162c880110026003c01f80270992119494e4ef38fd624ea76ec7bb1c993aa60098011001e20bc189861924ce006a2fbc46b1ea9179e1b4802080ef30dc2f386fd1d2a01dc2fb856894e31c249178f5d1d89179e5be8b6b1d5243845388edd0b562e2c3848f5d0bcd3b768708b6b0fea498c3f980b294e32df48708b751f321fd45384d298ad6144462f4a7195da1b94582820924c6480c30c89291fd62ed48ce407796d63aa42d587e115a617ac8708b8b165e2c141b48a71008a31b42b580bb0a2211a46af8d290c32151403b8a7494e31bf41b485f7817e0cd42fb87ef1fc634cc2c885ab0b7a0d9413d45f7960a2e2c576833515a602b45598a77146a17dc65e8bf916d643845978ea903623d345a085a10082044446688d1181229c47ca8b1b0fee2d7a135d2bf04d53b361b592289d53198c0a7cb5121c2053a5e5c19d179603da745cba7018e2a323a4c941181220bc83d40e9a43a1d2481240e581d2039493c803a9ae3319493987831ae116162c2819d23f121c61dc921e824716ac1b584bb018a24f4091812710e23bca6a1c36b1a8638040c892809d071004248821f0df63bf48238edd1f3a25d4766925a9bf7214458683171a4227ac1894dd98d2a1a746ddc16d038d364e1ae8db89afb135c3b3872899a72a6c3f78ab698bb189430d8b070fde2be25dfcb9113bf167c3e849d79bf627ba3b0c761054524f62e284bb234a41247be888d8a22185a3cec5bd11191d262ae806705f5193e3ca87ef09b5180603186168a6f06c4584447584ea0dfa0a1c395257902ce5c5861f16bd00866698cbd0176111c0108f9b0dfa3a542d58cd3251a32f405d8bf90166373c83785d1248218945988b0715aa1e746ec40b380423a542d58f9b0dfa1f74422859119a64a3401e8cbd01762fe4059814f0286423a0a7c47515a5050e37e8bf9197a00f49468cd31d2a16443ee88451f3616ac01080b30176050c337814f13d609e43df85771596035457e414f94c20c4c0a787f704dd053e29b8f950c01050e05d86fd17f2264460487bf22c102ce5a98b2115ee3c7c03bc83b0a9d00867548cd3197a02ec22387c30dfa2fe405d8cbd007a3a549468cd30fba21147cd89d70b56050c0598dcf0b22053c5a48b2115be00845998f1f068601040d886f100ed053e37e8bf90176334c0a7916b165d053e3e186fd17f202ec65e803d1d2a4a3466987dd108a3e6c4eb85ab028602cc6e78591029e193c33781b10be9193e4ca899111a209e4604882f07723b3c60d8225019227746ae80ad20a1053e5778c5d15aa2d0c1a181b1028301043378077932a234403b8ccd022102ce2c88141088e373c2c88a3701662c8457b8f1f10763e52059cdcf0a6e291413d864f04f215cc235874913d227bc48b8d410bb2176c337866d09e6053c0d880b315791d2691e87630da9193e4ca89eb0cde224c300c1b1157914de5978ac115e6277c683451f964a2bec5648cdb1621050e74a8f9b0dfa1f744228cd3251a32f405d8bf90a6e050c3b187810f06147c00c8601002511d65978475160918064f385ab13ae16444ee80ad0ac21fdc3278c732512111c3a4882d13d623443df893c8a3f275c2d589e70b223e7429f82250fa60c243fb8d93015a443a0a1c9e70b56275c0a186d70daa3d2c85a8495060a020c18487f70a3e15842f441438b56006436a86d7088a123c30081bb13ce46d42b087f7028518064f385ab010208a43278561236914de74a85ab13ae1bf430092910a6e4a3a300c0bb1d2a3e6c37e8cd3251a32f45fc87770c011d265988b0722122d4a300c76313ae3a2c26791b5015a1fdc300403d997a02ec37e8bf90bd617dc6448353251a334c7cd89d70b563c144f38f3301061d243fb87f30c9e133c01e87630c02)))) (q (q (ReplayFast.packedGroup 6 0x3bfa03ec07f00fa003a5ddc361060e430402e85130ad909ae1cf83dd086d09a638b85c51476011c135826893731e0c4dc4ba39d3a163a503c62f16bd26e63c0800e92d32c545948aff19b62b32432c86517ad25361a88e00926743dc3f291668397072c46c86450c1a03cc50343d78ace15a423080ef818e01a2038c5bb1c79017e49987bb165e017c58f87bd0cb22c9a02fcaf30f762cbc3f58b090fca2cc43f38b2b00be2ca4373886f01dd017e57987bb165e1fac58487e51662017c4a680710ec62e8c4f58ca5177603be4dc8ada80e31eec59787e516621fac6398b0912d22c8402f894d15e60f5c5dd8adb15221c0450a86d70daa003c0fe821911de40ec69080ef13d6298461a861900e22c925ddc6f3195233c42cf8ac112962c921ebcaf30f762cbc3f58b090fca2cc463987e7165625a4590805f129a2a3c52989cf138e28846048ba91b0a0f5c5308f41192a30d44778deb0eda18642358b2503fa03242c485b30dae164456086df0e02285c56d4b97921a357c37f8ebf0b092e562d3886711b2191434c818f208529563bf8e389407219c322884292d325a4499cb230fd224ca4b4c05f129a1eec3de8b2f164e1fac3f289990cb231cc5988adb163e28cc2cc893b981632a202fc845129a2bcc3e189691582017c5018adb06ea24ec59891651e921fa43f58b2318e62954590859d153b03545d98d131ab929562ad85af153a29543238cfd031e162252ac00f0c86295254ec7e716561fac5848081153a1a7c308881105d61ed43dc87830dbe21bc5944a9da342071a52accfd1b761a52501c93b1405286e2c4869d031e003a501c9b91e91017e4b48845163e24ec59891651e92213402f89b98e9a26663a9800280bf1f9c59587eb18e62c245988ac115e61f0c56d83750de621bc594805f13320c144098e1b0e9926663f58b090ec6266451089b915e61f9c59586f310de2ca43c08783001e05dc02087e9164625340ef8a9504860af45018deb17660324590864700e1280e37985a5151e294c69089eb10661864319862f142e2c842d38bec93332bcc4a6892913da26624dccaf3129a24046048ba9133320cc6f58bb30c3203240388b20931b075c114405f95e62cc456d87e716561fac58486f310de2ca456080410f860dd44a6898d03be26640fe805f11dd2666044874c931b1fa41848305076605bc76d8815102615640c987b505f6021404082cf20361b7434d857f0cc126260fe808892d324ec4b4497d819223624b4d16512963d224a6caf322ba3f9447c81f70e99252e06285bf1d3d25265198bff1ab924fe7e7919e92771f94499c7bb165d00267be90490a22002244ec0c90b1121be6ff8bb713891d363de8b268d172cc43f78b228ceb1c4c9514401a08e3a0c10f8401177a066c19745c78caa194c501449f806600d418d8a4a859320ac164882e82371654337409590de2c1c57f80950fd22bf457c87e71ad62c0456b86e502361c542de860b1d3e1f7c0b4c2ff1e15046e3ed8c030b22171c57b803f08ee2bd204ac86f0e121d4c91b86b50fba184417e881e807f18bc83540398e1e273423284791ece13343458e74805f0fc4007402796922c9c9128b1280370d4c18340138b2e2272008c1b10b4219d2007c93f02d23934007884f12f9003e0b48e4d20ca25f400780950022004c680801b129605a4726874d1c9e0d1401789c7181200fc01387630db61bd450d402f8e9a393c0b48e4d093e1ef465489490cb225a2013c82d07720f1419989988037004c00780111406266404a801b07723404199401b8026003c00881691c9a1d34727814b13720d14374849f127640c442787d1138e302435e803f004e20bc754898914aa006c5198933023600bc23b8038805f1af449d8169001e00440098e4d0e9a393c0a589b9068a1ba424f9031109e1f444e38c09105e3aa452a801b146624cc08d8989007e009c0178039931a25a2017c93b206205a4726874d1c9e052c4dc83450dd2127c42787d1138e30244168771192a004c008800f005e00e44178ea914aa006c31c8a33126626244e78a21142e45ec4a64a5593121864009800f0022280c8438998942f010427d4a0382d239343a68e4f029626e41a286e9093e24ec818884f0fa2271c5d482091921271619f820900e926362dd8bba92fb052c4dc47798dce1de440e474d8e9a24fe818893b80260044007893b1e7504c631781310ae6110426e474d927e052c4dc80130022003c3a683c11de51d363a689c7181205a4726814b1372213c4c6894b17ea1f9c4be498d8e9a271c60481691c9a052c4dc884f0022004c007803f012a1c0436d876310591d360b48e4d029626e44278821093e004c008800f0f762634501833b0fa227143de86df129207dc3a68d150f25280e0088013001e05a4726814b0f7626344108999069e1fac86449c58022004c00781691c9a127c3dd898d007e02543e887bd0dbe252436d865912961b9c4b442a5854a099249fcce7127705a476e414b82d239340098011001e1eec0a5898c8fb30be438c8d8e8e9723a42bb45fd9aba18bc6fb45cd97ca2e5a0b4c0130022003c3a580110026003c01f8027127625a42fe89890e2a1f644dc92211e9e006c2e08fe3099240c42e6893302d224fc3f98a54927f004c008800f004e34042b28f131b2a25322e6c0130022) (q (ReplayFast.packedGroup 6 0x38dc5b642698e2e0dbc463887b05f217041348085243936c63f785e7001a33ae8688cc38f7e420264dc5ab186d31766cb8ceb0c3211ac7f54bd595f6317457b45538aa6132a52cce7b198527fe21d8433032210ba4f3c4910da921b63398c9b1a0d210624b85310106376212bc61f1b2d025626b8fd6801b210404a886d184e00320b4cabf0b422c42006c7eb02d2095c43680951bbe2afc00686fd162a2c343f486df18d616f43f287e71b9e2c748c48f6284af05a443680951bbe1fa400686fd0e2e1b7c12b835318d6279c2c885bd0fca1f9c7478dcf03fa27fc0eb8ce306120e440568a59146e2d4c9048fec94b32b9c5668b2916ca2dfc0208343156206c48478944946f11dc8de4169812a1fa400687150dfa1c5c36f825710da2cec58f8ddf06a631ac4f385bd0fca1f9c7478b371b9e2d0c59e81fd10a234ea04ac00d0e2a1c5c0248257012a3ca478580958fd2003438a86fd012a2cec57f8acd10821f945948b7f02d22d2c864859b133d05a604a800d0dfa21b43f38b790fca2dfc4208b2915fe1fac58a87e916b21c5c5738acd067a1c5459d825716de16ac3ef816916ca187c2d08f9510a206c44f589e913da27bc7e58d21122e0a846a08f5b1e2e39b46df40958fd61fa400687150dfa1c5c36f82570fca1f9c4208c7314b22bcc57a8095157a2c1c5808afb20521d944288f63249628dc23585ab18552966420800d0dfa1f943f387eb0e2a1c5c36f8a5906462b745a19207167929663f287eb108231cc00686fd0e2a1c5c36f8a59250e28dc522847707ee2aec83a8abe908321b4006871504ae0d941d68c2910822f5252cc00d0dfa095c43687e70fca1fac3f487150e2e1b7c2d582850fbe30ac639833502d211ac52c8edd24022ec46d84a51865a0cac5288015045535de6bb800e9fdb2d2c69d8b4c9e1721b46984dbf9c0e18a45144169801a1c5412b860b02d22a326d8cadb15d221449254a59925234845da89eb1eaa296486f8ae11f2a2b6a615c5870b1636c40ce8fa70ad528de5908af715be2d2c5868d6f12522ed469287e50fce4762420c5611e150a162d5805084672b7456f89f315cd00364368d6b0fd21f9443687db0b5616f46e785c50b8216443ee83350fce1fac12b87c306a60d940138a37001a2d4c9048b2115ee0a142a7823313de3504076400d801a36fc564400d908200348574841963a2b544208b30801b31cc0068af3157a2bd457881b110a230ac20289ef15fe3504119866e801b00345848fed157d00366898a01148629fc5618ac10de2486c7ca89eb13de27c44828d2104f2350444d83191faa3cb47428e07001928de6e78a3716a9448e1e78bb2a227020c0408792a21f2c8c1e08b0e815702ac03d510987ce10da076d2091e3d00ee076803aa1b31d6c6bc50cd879e4362864cb4b0c5e2d6275bceb716ad095e384886d0fb616f486487090ea61ad4359886d0fba095c16984250abe207a864c7530e1221b43ed85bd25b142d63179222859f0b7416787b085a74b6416986b49cf716d4381848b1cf615047274bad81022eb25e5c70b247110e61f1832b17963ccc4218ffd0f0a32d411581bf03ae10e484e879f0c121a6a5e5cbf723763eb432286830cfa2f2a850c75311b9416e3d9842d0f5d4146574873715c93eb6178905a9e7b071443a8363075a10ec7d682f7174e184446e49ff93fe3dd2747cecf1e7a2f9a6fac62f1ced227685d861920a222746e7423b8362237c677823b214133a63058ce891bf0f046778df51d1d23761d6827190ee207a099cdd7004d02861c0837f014204cc46e88df000e09c444549d793ae39da689c0d5067a341c6898dea97f711ac5fd50b18b623d02729c0c11ca54146838861f20a12fee3b18bfaa15f2b6456d8ae10c364aca850c9eb211f2344088506b81aa362c19e820914990b4e1699065855a0bea821c60f0c2207e4340903f8aca1ae281dc46b20e940c610382e3059540364f58d21236d3e7617d87b29f3317ac2ed4f4f81823d3a7a8c8730c22497c40f85591db53d3e1a883069e9b26dc3a1475f8ebe4b427a5cc8b24bd3cce3248f329e9315040dd4f4190c61f6a79dcbdd0609268e31280c9134537c63a28df09e6f186c9114f338c96003a789c2a31a3e3c6262ac495200a3152782c53d033a003a77fc8570b2e4b5a3bec10f02220274058477b8ef61df40074451910e11444504bb7976e3492779c0c302e615a2117c5c506d608ba66ec5c519b93bbe041808507f1195632a800e817b02f403d4edd96fe2cc45838aef1ade2c7275fc3531eea02040cd822b1d9d3aa68d081c89d3b21fc8d64e838fe63b9c39942a58832406a0f3c1e7054a44ba73ac4910b0e190c727c58b0b0a161a726d113169e2b442cd8b3e9bef164455086f5246e01a481c8d39143d36ee7d0900c9aa71ad435981f908ce01a269cc0c70c1a15a2680c1f117d133f615a81fa99cf49d48fc4c758df63ef25fecb370c3e2d0a5decb7716c6187c5ab4bbb8432077210ec3dd001d01f603f85130a2a461c1b0807d043207a43808bfc80fb01f403f85130a120d8403d92ad1776031418180470e023bba03ec361060e0c1405f81e900f61c0410e407b80f601f210ec361060a07a418380bf1dc601fc28985150a124ab42258567008e123c81d821d001e0d84010918f0b9d01fe1b08dc51fe2) (ReplayFast.packedGroup 6 0x342643f89b91a12453a1f3c3e71ff9482643f86430c8e453e4dc800f05e21ec2884c50d0ab90396248849301c93c967928b62a14f15c43128f2520cd15462a8908a9e4b1cdc5b34eeb8b923d0a70bcb4d0e6e2d222a8ce170aa23c9477580b89eef236c5fb87f8967b2cf439b8b389bb721ec6ed4eeb90f6377a70bc551066a3bac5768e17165d3bae2a8833520a21efc5938e17868a0cdc94d88091bf748a46c8c04914252f5e3b08b48942703142e28ddf097621e477545518aa2414466883431a6a3644404855119a241441a4929b066a1cd443d8bd7123e376c36f87150b22105c7678c1b03fa03246fd87370b562de45a68a13167937ee2a8905119a20d2494d8d91101221ec5eb871516720cd46ed8b6f0e6a105c60d80c91d9e07f448f85910dbe16ac5098b48882f0f7c1f0800f10f6105c48f45519b22202419a873515da2b4c1a18349165e4a6c43d8c6b1bf640b41f084179c2e3ddc6718415213a105c2a885610ac6429c28b4f7783f63e0c5f385ab01ed385e43d83a905ee337c6348ea89bf736444048aed15a60d2494d8c1b01923b3c0fe8343165e21ec6b38715168231ac2c886df066a00845be85ab14262d426c8cd9115da0cf45694d91a0a20cf4668cacf0e6e2b2a651c87f1fe210d421981c305ee01a2640cf331085258e3bf86f51c3621a4167c089059e263246dc39d182a0d341ec88db06562fcc1c782d503b60a9c4b14bf397e606548da4bf3815206540a24bf190d6328a5f0c1bf221114a617a8e5a89ff1d5c68b41af8cda19bc27f81ae86530ca43b78528973332fc1954b158b662e62578c635079220ba538c5bd17e529a61af8f9a92db21ec6464087810e003405d8a6892d70d4c01047a586a60cac5f3819b1d8d1c460cd80f68b97172c4b64169a0ba2fc2043c96b02d237f404345378e1e2222043c96b010e13262de84798e122f82043cb0902d225ac5888c81010e0d4c3848c891ace17144308537157d021e0b4871112d6021c2e0847908ca1c3c02284cd0f4a22220b4caf10e222b644b58b150e1205a44308fe31a66255458585c51b222c320b4d14f108a1c4456c8af1229e21ec584833710f22c446398b1d12d61c2458a820902d217044e684651ece48bc2648dfb162e11ac70b86ca82d31c4456c8af1229e21ec584833710f22c446398b1d162a08244b58b0b017205a43758abf1bf601040d885ab1c2e3ddc53880c919a20c728a7c96b0e122c543888ad915e2255423c8b0d161602e46c8cf0f157d1c461b4914f12d61c4458a89cd161636444228c57161a218443d8879163a31cc2028b109b2336444b5514f92d6364c1ae8fe9249e490c4228abf229e14de2de8b110b562c3458e8625162a2c2c23b859112d6481c58b87e716361fcc58791ef1bfa14da903cd9713d609e468e857b120e1b2a8f7c5ef1129453e4308a3aa01f043c08880c9015a3e1e762856a912b186c44a8fcc97e3166c23b895d12ee15e45f880d309f5320642b8c8092d72c4c006896a9c2f26b45da892d13da0c7470b8a609903003458d47d98b8a1f82296c52d058222aa35fc2f910d20f8c5fb87d90d7e063c80747d987c60d54219414b85f2156c38c87d90f721d1c3a9875b174e320474e81c30a82389421b82df029536061e48d80941718ac505866e9c9f18ac7c34ccf8e9e354a627c5a7199e18f42fd914f189d2eee0618c3d0d66119c22f8e4f00d11e3635a8d5303f2031c2b486151f9e1fe23c5c6fb0f1a47bc3c541eb83d62eea902c5a91eb9110e2358442a40301f476a4475800e221c457906108e93a7e74f860b0186305c61e8dbb1c9f07bc05b478b9c9e1e2c9504e4f8106393c71a51ef83d6086435a873103b947b601d91df826a02aa8e0c35b1b1146f623591978c32161a44ec82111390bce1a182f28477214411d4fcb861e3f2a13dd12f04f544e62b8913890db165c43648df90a2237a4ebc85113ad116600c84589dff365477f47798b321de25dfc859177d23be18788ee9db300348cb486f8dd221ba677c85119dd325e2cb8c96829332f476c40bf8c164b5203dc0bf00f504ee09d807a826b04d403d413f827e01ea078c0f100f502d605a807a816f02dc03d40a7814e01ea04dc09b00f5005e00b8148828b005c0a240f9802e03e200ac015029146d600a814481eb005407a40f7802a03da8d6caed20122d028d0cad315da402c5a0519d90ce1a6a8c7c1eb04c2098c3898046a313030c30684650add461e5af8b6b0c362d423a5c62f0e95459693b8b8aa2c32dac59781b115a544fe6128b2ea27344fc89c857713e60354561515da25e348413c8bc713e625a2897ca4515822b6c19e8af2a1bf2c4457d8b251592488c5a350c983e2077285ec62f15ee0f145904f7f95c6187c5704d5197162c6c5828b5115da344c569416982d22c2a515ca2b13f601ea09ec13d00f508be8fe80bd060d048e27e8f7e81fb01f40da40b9818a0dac02484bb017203f479484671dc647bc18440fd824634c205cc22f06d617146a8818f0172412407e50af818a43b2848c0eb1d891a3e4f4882e8b7317143ef412386d616e47be81230d1e3542727c4911c9d423e3b192569dfb49c477e9275064e40527f6c19f24e13f5e0628eea9e17170446a4db18d7a1fbc840800d1b6242f2747c00d212139ee6df8b649c6f16f438b8be09b7f))) (q (ReplayFast.packedGroup 6 0x1e1c3c2879914352f362de88630fe221f45e68c6b188a31a432288431ab60fcc2c48cbd23b931a662288630b7a1f7c1b48c6b10fa1fc44048c69197a00348ea4c698d7a0034624c7bf1ea531162de87151e812f5e19a87de96f306fc007480990c616f43ef836915ca31ac57e8bcd159621f45f18eed16de2ce4787880916912cf66a78c8094a300345a844178f2a105c634927b123e126c42f86df0dfa16ac3cd898f8f7e231e5b7908116722ddc5eb8b628f371bf443d8359175a0f8c624832b14a208ac42180f70f363a820b4c04102d120262de8d331fc632f443c87f111b219141f98feb092e476c188818f14061e6434e4169934a05a23f1c8790b7a1f8a20bc4170f2b1efc57e44db8eca1d8220bc5c506be247c3f092290e2e36420a0c7fb0f764a6c4638141167a1fec3dd929b082e3f8c3ca44178ff61eec94d84171a6a136c4048d1b0672263c43c8f250362201420b8d3510962de44a38f2289b7050459e87fb0f764a6c38a84db0b22322226dc141167a1fec3dd929b0e2a170464487fb0f764a6c0a08b3d1fc61e544c788791e4a105c69a81b1190e311430f84db0b821c543f08335109620243fb80871f9634aa622c141167a1fec3dd929b0b823c9420b8d351fc61e544258c45100619ba622c4171a6a212c0a08b3d0ff61eec94d8715188a26446048c8924b1321e3fd87bb2536050459e8fe3131e21e479284171a6a1e5470b8d951012313638a85c11911263e3fd87bb2536050459e85c1196d1cde31880d30aed193e1b38fd68aa30f246d2418d8c8e321a0a0c7fb0282422a0c5c3511dc505060c58e170b5630dc24e818b1c2e1fec12e84db0282193c2a88c450bd617bc62f8f611e4a06347628f6b1ab515467918c45093a30ec82887fb0282202412e84db0316385c20b8d3516f2263c39b8a671546455c3ca87f1010e43ec6b7839720ea34848de8df8828315440a04a1380ca156428881928aa3062c2d58e1682831fec12e84db0316385c24e84171a6a31141a98c6b186e2114430887920a215440248c3b0f2a3c946a1861f0bde33440d885a1028109760c58e17082e34d439a87fb0fde1e542d58a131e4a097464d856b20a215440568c4d1c1a33440d885a1008204444688945155236c63fb80869a7f16ac6444c4d988a062c70b849d193630ec20b87fb0fde1e54601c7bf22ad097639a818b1c2e311450987fb0fde1e5420b8d35109609746018d1b19d620b2601c5ab0e6a3f246444a1398063f248f3425d93d60974468818b1c2e31142d5849d082e34d43fd8f2512a641442a88a1321223b1466885a11c21284e3fd84170316385c2d589eb04ba254c2a890511e4a234469a856b015a383466881b10b42316a12ec18b1c2e326c20b87fb0fde1e5468d88091a3a34845bc818b1c2e16ac828855104123d5469f831c8317105c69a8b790ff611dc12e88090316136c3f787951a36284c4f58d1d1eaa414471b8f251b2a36c4668919b1f35284e20b8d350ff61fbc3ca884b0e6a224c4178f25189a479c2de8fc90fb5062e3fd825d10122de40c590511e1e231e668864f8f7e3e6a0c5c18b1e4a1fec12e880916f211dc8f48cd11afe09e44f588c7082e34d468d884b1465062e3fd825d10122de423b84171a6a164c42b864f031625ec13c8bb513d63d542a79051118f48fc3ca425d96f2127420b8d350ff6231c1a98c671e4a215c80884db23de06c46688a1304ba0122808c7fb18ce3c9432784171a6a215c1a988c716f211dc3f78795240e3c8e3df8b708c9f189430d864e989b1fec4308879214e1e52463c5930b363c9466888791bbd105e3fd87bb25360d9420b8b3d0b823c8a20bc7fb0f764a6c1428e17093a3374668859b0ff61eec94d8365118e1ff46228c4d12f609e45da89eb082e283c3ca8ceb1055105e3fd87bb2536127466e8b79050a385c23b83650e6a1b7c38b86c720a207f41048809082e3b3a66ec87b1bbe337438b80b8989b1fec3dd929b050a385c46389f316f1231e3fd87bb253631344638f24989b1fec3dd929b189a1e5431282851c2d31363fd87bb25361fbc26d90111e4a186c6268e16a0231fec3dd929b118f1efc46346558ca6195272dc87f05f2156c72d4b79988a2de277cc55522e52fc61b082f907c6320c5f88c81065606fc8084c458ff61eec94d922110123be43ca8c45108a21ec43c8d351a363c9491a8cd103620ce491c84db1f2a27c444d8805081948e63fd87bb2536311443c8f2510f634d477c87952442202491a8cd11b2a385c19c81b11a362114402840d0fee3f2a91ac7fb0f764a6c37e914f86d61f62622cef9246a453c3fd87bb25361714622514f8ff61e5479287bb25361bf4910880919a22fe44aa8d351b2a314a77cc7fb0f764a6c37e88610fe2021c4988cd10ff61eec94d86fd24422fe477c914ea46b1fec3dd8cbd25350f9e32583e688370ee420d8d5ca45b0c9c36e52258c86191c0074e11819203ac7088cd0a4431fec4b5908aa43f4a9495a517390d245ca90dc7b10a6a1e4a8a7c9551c2d2de65b7873716f13be60068809197a3c946508d3494e3448c513cd2313b5231e46386fd14e1231e7cd8cd116de1fec63485bd1012231c8288ef906ca385c5138f0f16793e6e3e187fb25360dac3fd929b1f361fec2dc87d924522114430887b0dbe1c5c3ca8d912129) (q (ReplayFast.packedGroup 6 0x28a46f88a2d188e32ec5434c4786a63db2611c90511a201ac036804d00de012c02780b71452023c045808d1c5e09140ef81fd04122a1c1a98be7061203240568107212128e622f815692b3115c2b340b7809a013c035806d00de012c05b9269219e0134027806b00da01bc02580b724d21efc42a40b7816e02ec55740b7816e2a844ac8845109e21344238a8f153e2acc3058753147102de05b8959956e1eec133c7e5156502de410895915261bcc13381df1dce1bd405b8e2f17ca1eec4e78ab30fa21d4c3f585910f1902de37a8267066a0cfc1a28349150e2a3c53f81f903e20ba48b689b919161d5436a905b0d660c1c22280b692b325646d28aae92b319648794855801a2aca429c04d009e01ac036806f009642f23afc857109625621f3c00d155d099e1338aaf001a3562133d0f304ce0f9c4228855151e0eb43de8aa3018e197c62443e78a1e099c3af804d00de013c036804b00d60f9c846481987220eb49098a8e8a1f0cd41a28305075a2a3a1f3c0ad011602341f389cf13a22884662811114fe030461e86b90d6a113436f86f91d790f9e65486591525099e3af881914fe0d241f387bb15663c1c1858a8f07220ecc1da9213128a32943de87d119522a8c36f826715250f9e42a8a8f07ce3c1c55943e790aa2a3c422804d00de013c036804b00d6211c4298ab7153e0f9c4dc8681184642c428748198ebe311c547834510aa1eec559830b0722484c4a28ca50f7a1f446548aa30dbe2a4c40c805890ab21548b98ab2988f0d8c184475f8f860134037804f00da012c0358c47237a2a4c3dd8ab3211a37dc37c80c10ebe099a8dec5a5212145ce42787e5156d311e2c887bb15660c2c1d987bd188e2a8a8abcff10c124526230856ea1e71eec5594ee78fce2acc77390db8f762aba773c7e71ab32acc037806d00d6013c025804d017642f2282c7451ce21ddc3f987330a0a3b9c6ac50cf8f7a2aba85ec7bf24d142c637a908ca14f1674848c0c514fd42363de9268a0a3297c78c8a5a9de72e2c86892b0995b01a47d08cac911b0dcc0628ee31efa46942b58ef3111940fe63c875722914046226856e9fdb1d149194fd78e6a1ad27bcc7871e661e1400786b51ef21ae25cfca7314622e7a7e4c3e71a113de643381bf0f321a6c2af869c9e231c347bc4e5d86562c0a6dcc35707c646ec42187851e21318693a8fec98030dbc6dc4959956e202454f48ff8fde297a47ac6f3095900b64b0802d1c011b061ae8fbc898b15942af898288f71bd48d941d18e0246ca0bfcd5f121a067407a41598b524124740856b145e011403d8069090613120abc65f18010166232865f00af15b40638c3d18c2207a011c6f30fa2274c44d89c71812273c5f28041198a055c297805900ae0564416882f02fe0bcc16389c71752273c5f280410de6016402b82e7173a22ac1f6807309f62a5412288f512de256447f81d10d8214740118215089e448c23d41598de61f444e78be500820f4c1e083d11cba0b9c47a8a95048a07443de802282af055c0ac81109f370acc0b780689ed70f145194a599056296441649a7a19e1dc41e389a694b342f413748d59c6a477a381c70314b116d62da88d4898b14342624e8f81ee47924c0ce8f13023d663848f4198f2354a792c00d21c13c8e0628982822b04547624ebb83620d0c0874eab945e1c2492a4ea1833a3e9c69448638b563fac2c5819d10c5385e2ac8e169cdf02dc2b4426b837e09aa70bc6090325384603d830a9c1b021404086609c13034c0678b9e9b8702148694da58b8240e266ac0ad19a936461af87d88027186c0094d818192356e09480aa9a6b36045ff8f8a9a37166c6894cd1932a27ac6684d059d563572668c61f0b4221441728a110852382265bc0d3005131a62cd8d5c89770dac2e284bb1fad259e4b384dc94232bc44558f1d1d75260e18481f9188e0c1a477c7bb0f7a2cbc0058b268d17186c312868a8faf18b431888ae829317040a48e4515e5052659487ef061e05244f58d21234a32748978adb041223bc6d84149801a1fbc59887d7108a420c68289830c7e0522483c4770b36370a3ebc7f324b1002e005865f9af20ecc634400b8016062661e80c7076a3d62005c00b015a031456081890ace1ae435981df03ee0c041818adb0cbe207c596884500be084c3858b1e8427402c48390088313002c0628ac1018e02b43f58b0914a62844547844d08ce119422f85631db601a458f807b0fd21f9440f81f90ebe0c140e78b231662211436f83350faa2cb402f85a519e20d3c4e789c715b6288460480411c3a402c2568213019211ac2c58b2108de28cc0678e6e80171fac5298a110ad215b42c8844d08ce119422f8edb163e1f9418387e7103e0c2c59883350fae21140ef81f703e21abc5968adb0136017c65486f30316273c4e38ac117ca288460480411c3a402454a84ad03fa0af423586d9165242ec86d800b04060622634cd7903f231a41854c8788be1ae2634cd7903f2185461e903e93131d8c4c44c49987a207a622d08d1f29079e10c81e683eb07d41324a1b8b62356c2c5864710c73e9c8ed84690ad520262de8479197a2022285c0691f421a5428585669013218c2de87df06d231ac43e8c451436202400687f118912ede5978b0516fa2bb45db8d6e979b0b7c8794a1b90c616f45e690b10c8a) (ReplayFast.packedGroup 6 0x22e02b80bb14d5015e02b80910116296c01a803312aa314436f83351fee26b4496831b06a6292a02bc0910116296c018803714e61eec3de8a7714ce197c02c904f14ae290c37385a51fee26ac29784ad089a015a287c35707c63802254c65322e102460488a73095221d41f3426786c2099c38681f707562f0a254c09114e612a453b87bd14ce143c36f86e70dd2295c4878a468a1f294c0488a730a1e292c19d8035006600dc29bcd0b0d8d143e2548a7710ba12a453b850f0fd6293a287c09114f629cc2878a470dd212a453b8a53108a00dc1e0924b0fce29ba287c50f14ce12a453b81f7101e4512287c0910f7a29ca254c09104d10516018803303ee02dc8e388f914ae02b452185a5021902460a28091001a29da048c09110c229ea048c09110f2298a048c08b14b6024452f91a50b56290c25487d51ac112a60458a5b0b5600d4019803718ae322419a83651496294c1e2831d125234845da89450d962aa4537849f8fea021a048c08b14b600d401985ab0e12315c644833506ca292c52983c51889022e29b8a7b0dc22184370853714f612a40458a670dc61c6a045c09114be00cc01b86e10a1e15f44bf892d0a6e29ec254808b093e291c375871b9fc6295a24fc7dd066a493c24f46e194e60f9c29b87e514f514de254809114be00d401980370c5e15f44bd8bb50d9629bc29b8a730dce1b8452b8a670e8a345a29bc00d14ee1efc0488a5f006600dc317857d12f62ed401a86cb14de12a453387450a6e295c91386eb148d12a60488a5f006a00cc01b84a914e6143c76f857c8a1f18bc30d89811012298a254d22b0b32295c046859101163d721f3c7bb14ed024604887e914ed0dbe474857281230244134c7bb14e5024604588f70fde29ec01a8037012225ec5da86cb0fe629ba048c7ef14f6298c3128033006e15f2045c08b14e602440a2ca67001a04263df8a768123022c3848a7281171b7c01a8033006e3b84045808d8f7a299a045c5990e16295a037ce87231231e2036c5db06f220ba035c13d0155013e10f901f069e32fa026c00d16b9012e5038b50805b00b4541850f155e05140258a930e3629e2025c86d1536143c5578c0f028a479c226879d015a16f450783e715661f8c54b806b00da0134037804b009e28a40168a830116023404884770b3612a44b288d7021203545438d93217905162878aaf181e21b41f38ab319a6283c3f18a9706de01ac036804d00de012c0278a29005a2a0c0468091153e05142cb913724922e544c88aab181226fc3b18269151e0f043fa8a8a90db283c1f38ab30fc62a5c1b7806b00da0134037804b009e303c514850f155e00b4541808d012229fc54f814510da17bc2cb8a87112a3fa45494a798a1e29e45574a7f8a1e2abc53f8a79805a29e45414a7f8a1e2abc01687171505283e53f850f155e00b4541885586e61c5c3ec47e3805a2a0c2878aaf06d2143c557802d15061d7e38b8c5686df143c55788550a1e2abc0168a830ebe2a3c1b787170fc62a7c4248a0f156d1f8e2878aaf005a2a0c3af8a8f0e2e0dbc3f14c0f805a2a0c28785e7155d0f9e28783e6972b023404881451b660c4a551c753076233a2516cb950ad124262aa800e90a7182475a48198b7e3a7a287c02d15061eec3de8ab313322a8a16ac65f0ada119c76d830a84cf07dc182414b9cb6052c3ac83b0828b186c3128cd2816f0d3c3898fbc811f031447c81f3200100b60a28aaf011e0cfc1a28349150e2a3c53f802d152e02dc2c885990b2a429c5498a9f22ae062a05bc02d152e0514557826700d601b4026806f0096013c05b8a29011a024416a8a9f109a18949248aab0f761f9c55942d5828a2abc047834914fe1eec4a58ab2805b0514557808f069229fc19f8a87066a02dc1188961005a075c28790f2811f051455790f304ce0514557806b00da0134037804b009e02dc51487eb0fce2a2c5168765011e2a3c4278b9b18160b52047c267009a01bc027806d009601ac0478a9f0fce28b40a28aaf016e28a43f58a8b10de2a1c3b287e915361ba4045808d242a0d3421c80ad03be38bc480890918122f3c6628ce103fa0cac19783b9019220cc08386190c5e29fc8208a9685ab023c54f806b00da0134037804b009e02dc5148145155e1ba43de87d115460b544a58a7e811f099c035806d009a01bc025804f016e28a40a28aaf0dd221340478be5139e1ef43e88aa30b22167c32f8e3e811f099c0a28aaf109a01ac036804d00de012c02780b714521ba4047808b048a38bc10481df150e10e4547885310320e9c4a08a8b18120f043de8cef17ea2a8c54d8fed1555214e035806d009a01bc025804f016e28a4047808b028a2abc374824504122a1c71781df04ce2134046830506160d440568a7f0b4633243e84439875a426a16ac5a50b3a2a4c6078a9684cf2adc133814521b508f61a684391b723ccc0e28fac828b21540a28a8f08fa214a0a2c23107fe051419a8343066e29fc6fd8a86828b1d7c05b8231047a484c8728391072e0ee45458145150e0f143f88ab6828b338c00d8ecf1836075c1158ebf014a0b541c787f702c6051211ec75f00d601b4026806f0096013c05b8a29011e022c4a28941120a302461186df0dd61b945498aa30b8234cc55b8c491912077c543820904793126035806d009a01bc025804f016e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25c16b90c8907f01a40fc849106120c2c63f82d50d020aa415b81b51aa648cc37b86d10d9a449c74187f9207a20fc1ba8a798b5a46ac2c441358156059409a830b0d5e49c253bcb271b2a2d8a539cb551dfe2c8a537c70918a525a64b48b4a94d722945994a67852e0b9a531c883113d297e455889e94b729345764a5796721efc5a04a5395ca1efc5764a4f9e1e2ce2526cb5116823c3c5694a4b95da2124571474181aa0cf418e402d805a2e7a018c02d0e81008e018802d00451f5e018802d0fad291e018802d1c1118ee018802d0c7506be018802d035d05a6018802d02d12846018802d1421290e016803119a111d6018802d08e902560168031012914b601680310a59050e0168142814300c401680a088e300c40168470826300b4018813085e700c401682f2942f00c40168a1682f300c40168178945300b496742e780620b9a338c031005a19c2509c03119f513ee016803109f5283e016913a940f00b4018906093f300c40168baa937f00c40168f1c873700b41cd49af806200b44d7499d805a00c46f041b3806206ca443c031110d259601680311bf1001e0188006910700c4441490f806200b45ce48af806200b445748ab805a00c445543ed806200b41f64073806200b4039488b805a222a453c02d114d016e016805a914700b445148a1805a228244fc02d113d242e0168bea91ff00c40168c98841f00b410747ab96fa2d445a090d115a603543d5414982921a2e592868b164123de22f813d1aa523d668f919a914b2c7c6ca8ac2912f1bac151486d8dd6082444b8caf08ee3bd242ec5911efa27f2412d2991c2a2b92228c7330a0e3a0a0a2c0850f0a15548ac4091828a024422847e38f0e280a2d8c7b511860bea048c845012207b430885b11d16207c1818a8c8f3b082457645b1908a16c43f4809103da3e840a281d703e200643f287eb12961b8472680ef0eb2207c17e879d0e230cbc388832a8f3b1e743ea8b5d169e2c0c58c8ad1216a2e223eac84f20f11e7602f8b2c81df3e840778fa28d3b1a742b346e19f4216ec1eb45b1828a11460f8908a828b024442281ed03ae07c40f48019101226040a2800d020630ec02486e10b623bd42288f29227e212c5918b291582425c58f862f104a3d8a2d8c8450b621f7c180871b9f421d42370d17b23ce16f434eca1308d111465f38ecf1bba1c420a2ccbd012103ae3178d128123075c4998f250122101c0a280eb2371101e0068932828b3c945be80eb8dfa27e2048c031005a24cc79287ef03e207a40ef81cf0d7a1fc43f687e5010e03ac1f38091165e2d7c5768a3516ea480c5c1814507761b941048337124a24a45db891517ca0a843b48767047e101c1c0837f025e04ac0968723173a1144354409183e20242075c9331e4a21140eb80ea81ef2f9c76783f101ed0f9e57d8af310ae09a60068b04828b24cc4ce8ba9108a075c0f48f250fca480c075cbe706a60cac6ef83f118a203da048d16b10ae44ca046c20916f9022e2e180c51f1e3fc4230856a80af071477540379c4a1a72018c08b14e600c41f34035817a04d40ba40318062294c02b8a6b0dc200d401b8e8710ea2a8437a83b100df482c40f82f71af100de3a986e0806b1b840188a5310ee182c5e986e100ae29ac0188a5315420ec2019c0c7174d00c60458a7307ce00dc0458a7300de292c19d805714d600d401880330f7a299c68a865903be295c3798060806f03ac53b8a47006e290c0458a7300de292c19d805714d600d401880330f7a0c6c533892b1bee07dc662810d015a0b5201bc08b14e60f9c0468a7b0fde297c0458a7300de292c19d8035006600dc4a5904d14c6296c5269054811b03140378a4b011629cc01a8033078a3e444958d2111d227ac0468a631f2a297c0758a77209a229452d8591012103ae0458268811b022c06283670b7e252c4c1908a80df01bc53d808b14e61eec3f28a7680df022c5398031006600dc4278145148e0d140378a5b0e36298c2d380eb1486023452b86f32016169467880ad139e288469b88f4811b169c02b8a6b011629cc81c808c81d7169c0c6805714d6304c37080eb1c620ccc37a8efc8e37022c539806f14b6015c535871b0b3e168c52b85b714851c6e0458a7300de296c0a28a47068a213c01880330e36290c75d87bd198a299c4e887e30fa2295c36f92048e37022c539806f14b605145238345109e015c5358031006e1b842db8a5719521f5438d406f811629cc0a28a47109e00c4019806f14c61654048862512fe09e446b89eb1d7639dc3dd8a43149e29dc200c3a7031501be0458a73028a291c037808d011629cc427879d14861f8c52b85bb08011f8e02b8a6b011629cc1a28035006200dc65490090fab273c0ef8a2111ea113478d479d811629cc1a28033006e1e7452b8f1519511e760458a7300ae29ac74c83e68e37022c539803500621bcc4858ca88803015c81c8a6a80df022c539808d011629cc2ce8a430b32295c2c8805700de29aa0a2c05714d61b8437d814514860d6c7de41458dc2022c53983470802022c53988cd028910060458a730dc210042b8805714d6411c3b1884f18122e6c82887f7149d100602b8a6b14b60d3c20046e181160234539465386aa10022bdc2f70c210426435823c812300cc01b857b1446189447f8a7a81170034045810914cd) (q (ReplayFast.packedGroup 6 0x62c77b8323195208ca02cc65f00b2446c2338edb17a511fe15a86d111de062632f83ad031211fa368c2b5099e1b443a1cedb08ce1d7439846d180d621644f5861b0cc60ad426787530fce0ffc2b887c30fd61f9468b87311332117c3688a612176062c37a85cf0f191b4668b8b4315de0d1465489c7000a15cc4f9846b16fe379470d86f50f0626e40f88d530db202f48f682288a97119c28b42b58f7a152c59382b50c162d8c3f28b77109a01ac2e88bbd1af20a442f58a250f761f9c3f58b711626134c3688e77072a27a444f805b122e26c44db85db11fe1d0c09689bf0e55152e3de82b50c162d8c3f28b77109a01ac2e88bbd1af20a443098edb144a0bdc43a87e70fd62dc403f8f8f1626135c2698ae5159629044ff8349069a2bf452e89eb13d227bc6908ca5122e350403a8ca91cda081450942b5913a0ad42a58759174e031c2b48681218215b42d48a7a87370a641cd454b90161ef415a904f159622743f28b770e8e3a2c5b88b6314821fac2a5480b8f7a0ad4827889d00d6174440587e50c3215c45de88fb0ea2159c0c685871d72111434b84b31e69202e03586190f7a0ad48278571113a17443f2880b177a23ec3a885890d32063c7d442b580d617443de87c3056a3adc54142b58fd61f0c15a8a838fca41ea15ac7bd169222744098a7f0b3a00cc15a499d84ea09dc52342b58f7a22744098a7f15961f9c5b88b130ada26741858513056a2a0c3708b630a9648548608afd1a262b92541cb391e6a2ae400c844516de33f43808d5694ff03148cf856d0616432c53dcf3512770ad400c81fa913b01ac2e887bd0fd61f945bb8a7b1d6e22745b1893b109a03148cf8b39133a0d9c1a88363104a298402f8c0b177d26763de87e516ee1f9c5b8830718520e4436840d7913e26741c3827504ee22ac06b8882913b01ac2e887bd0fca2ddc53d8eb70fce2dc43f588dd113929ee3f5904f127623742d3856714f618642c3844510e602fc34e4a7b8f7a1f945bb87e716e22276368839119d11b463de8b13164e213c73b89e9122e24548838a2500d62274368493b8f7a2b2c03587e716e21f945bb87eb0ba22d8c5de8a410a960eb423f48f7870222761bf85d511fd152e426806b09a6135c3de8b13144a2c9c8838347036233bc4f589e913de27c465289151a82226c3e8866f0ce6103420885d50726050c1c3891d12e209d40f286f30a951ea62e1856e8d1f06c41a38cab19e101ae03587e90d1d1b465898b27220e0e0470c8e768d1f1a3c03587bd099e2d5c32f873108ce1b4476d8845103d1cc632f856d018e354c35c81f9060601a440f87a90a2d1b46035868f0f7a2d5c32f846508ce2cd476d87e7103e3f1436880691aa607e436f82d5060a03142b18335158e33c42d289c713a2302466282d5018a02b43f58e1b10ea21cc4cc889c8da31ef45ab806b0cbe119c76d87e716b61a3c7e2881f08ca2cd422f87eb161e1f0c06387310ad20c1c0fb81f10d5e164419a8ae11952271c604887510e6002c8878b551cee2e6c5fa8dd10ec62d6482788d50daa1b5c71883748d1f1a3c03546ab8cbe0622347c7bd0d071fa4757406b8f7a1eec3e184cf16ea2d7c3f7806b0d561a0c2638c7922de34e43588bc88d071eec3e186ab0f7a2dd42678a7b00d61a0c3a28b830e6a1fbc83f868f105a27ac4f489f104f232944d8889b0e561eec3e1917b15a61ef45ba868300e22d042d286630e8a2e0c3f7907f18f21d54063916f1a721fdc358883f16360c247968f8b04ea09cc1858681066a22ac1c88b2f1952246c0f2840a8d1f1d145c184cf0d1d1aae2678a7b00d61a0c3dd87bd16ea1d145c187c30fde41fc84286ab0d1f1c9c63c8755018e45bc3588c7f06162c6c1c8816506fe17a448a86190d1d1aae3e187ef20fe42143dd8b6b0d061ef45ba882d13d627c4652889b18f21d54063916f0fee15a423286b1163616445a0830906161a0419a8391165e32a45588aed0d122b4a341c7bb0f7a2dd43038c7880d72a0c03587c30f761ef45ba85e9246607c436886ab11ed01ae53d87bb0f7a2dd43e1861915062a1c91981f715da01ac34180c714fd1a0e3e187ef20fe1eec3de8b750ad215b42c8846508ce2d040348dc5098e2cbc4178345127501ae0f8830105fa15a42b6846508ce117c034813d00d605d42c081190d06173a543c7c30f761ef45ba806314fd2a0e3dd87bd16ea3f3c0fc923294f71f0c3f7907f0f761ef45ba8a7b0fee4414886834d1b8a29fe23d8d5294f71fbc3dd87bd16ea1f0c83f8c7900ca031c8b786b118fe1a0488248fb977a169c5a4483f96a2169c5b5402589ea0092398c0c705a91aee3aa86ba8b3b2b2c2ce8b488da311ec35945e59c6a02aa20ad1ed1c610e3639f873d113d0e2e5b48b4f20d2186c3f78b5c86231c2c90242d793f2267441889e9122a0e1a155c8fb115d04d62498491026a01ec0638a7b03e20b5c35b86b901021b443a790c907160aaa09ac49309220c441c492710dee1bec09a80f12356160c4c1856b06ea119c3578680826b1244188838901560e3409a856d02ce17940a341358622124c2488467026a20fa1c4ce3521b90c4624981f11ffe0b5c18582d5082a02040cd819f06220e248568589107e16b439881eb219208941ba473180c60a343988e1a94f701ec2b182d70336067c2c442d7801e) (ReplayFast.packedGroup 6 0x2924422806b098e1fb45c184d909ae2a0c3b187870efe1e147998b7d092e00bc007919515a62a1c226902f10b52a0e7d08a83150f06ac2b64a839f4245345698aed0cc611342338069018e34e438d883f15062df437a8ca71bc92a0e5a08a3522ea39ac4ad8bcf000a1b1c2bc8737019e242a53dc8451682019c03181f90eae42bc84e8e1b15a6131c5be80410d72113491b8a7b15061ed48f185650ac6064a541cb410a8a1554258895b000a00bc50188430c324472017c3ef005d29ee56987630f32216c0e5c5a70395216e5a08b5122ea225c42d8e6a9493117c0d5856d1f423f0c8e547cf8f761ef402c8b750f9e284e1a790568f9f01643dd87bd16ea07dc3e3818300d62c1412a8fa1011e2b4c3e7846700d201fc0638b2f06161d4463f839116a22c6c5099223077625f649285d71c95095603181f7108a023c023870d18f20bd470d81ef04ca3e343d840238cc601643dd818316821ef45ba802303ee25f4233845f00fe2cbc0478ad3008e16941a387d11392271c48a8ba9000a29ec41f8d391b7609548e38c7f23c63d140fe870d04c9095614880590f7601fc59787bd16ea07dc51a806b00f6073c5248b0515060954864913d04da0a0c58d8b830776136426989f9070d095612a923695073dc48958f4503fa469a53dc0590f7601fc5978ad3068e060c02387bd16ea07dc50980ad018e01ec03481cf014629268a2834f042e469a051c57100b21eec0c18b4115a6169451a806b160a36dc06a85d7058a3b2c05180070fad284e0fb91c718fe2c1466d8b1a92fb01643dd87bd16ea1f3c01149718f7620fc2b347cf83ee1c3435b402380b21eec3de8b75099e008c0d587cf0eae22fe7d0856c8f9f1eec3de8b750ada472c7d041798eaa18240bc41ab818e31e435c81f91f4201a40bcc5590a2d008e3dd805915da060c5a087bd16ea113422f8179004602b406280c70ac601ec8d08ad322be31e40f880c9139e386c5108b7d1cd630648ba402382f21f0c02c87bb0f7a2dd4233844d030601245768663168228d403587cf15a6457c0208349139e271c4e889d317ca28840028cc51136387473584f30a3615344b7897112e622fc5098c7f0d022c6c5978a4905221d5c4508e1b004606ac5be907f021e25f48ba4a49946a1c6c0348b51029a1cdc02d88ab077a0a72509c7bb0f7a2dd422f846715da2d040ef81f903e246b454a871b00d2026c15e8b51029a02c48bf88aa8f9f1eec3de8b750b7e1f3c0fc90008f9f1eec57690af18fe0c2c3408b051fa62c6c1c88b2f19520eec4e389d31752226c66c8f2b081905e602c87bb0f7a2dd42338aed0cc6060c5a085910f9e16945698f7d1e46031481f835106c63e845828b2f03f2386c63f830b16fa2c6c1c8920320ea0eec4e089251a42148c1718915128a0e040bc840c936f1eec41f856a91f711ac73548e188ce117c034809b029a298a44ec0c70d01060e3dd87bd00b22dd40c187138b7619b20c1c7bb0f7a01645ba81830cdb1c2c7ae447595a6168c8af418380b21eec38987bd16ea11940c1889d0ad90c360fb8aec830701ac2e880590f7616a48c38b510b8616445b584750e261ef45ba84cf0bd614542b0805d0c2e05340b3866d061a3dec6e081828cdb1eec5b587bd16ea458408d899504f20c2c82a8a2303e21cc20c1c7bb00b22b4c5a887bd16ea01ac1868aed1ef62c146db80d512ee25fc13c88e9122e235c496899513a2176c18c82c5063619b43e881830472146c086890f013e3a2223ac7130f761ef402c8b7508ca1f0c03585d10f9222742b6856b0bd601742d485bb0b86426487b91870e8a0c345c18aed0fe2136426b8b1b1ef61eec5698b51146a2c146db80d512ee25fc48a8917125a176c18c8379863604b40978379040211d244ec0c718f11d1e06391cb00d11cc623580c91bce02aa389c7bb00b21ef468b8b74856b07dc3898e4080b3133c15a805908ca056e355873080b30ad426786ab0e62119c76d847f108a0ad426786ab0e62119c76d847f10ea0ad426786ab0e62119c76d87e500b2056c6748b6c82b70ad400584cf0d561cc42338edb0fce1fac0ad805900d633a44cc8b6716222cdc57183c1068a32a44e489c7122a30245cd8e770e4e175c1c3415b856a164432f8f7d0ace15a45248467018e3b6c61e8ce880b30ad43e1866300b2056c8528a490cbe413a0adc5910cbe38f202cc2b500d6133c02c815a8e87175c1c0415b82b61d0c23fc65f17a5056e33185d10d561cc4226846508be11fc43a865f209e203c3f287e70d561fac4228663001626648c58747139e271c4e889d3194a2f945108c09198a226c405815b17fa2d0c73b8b0a82b7007c33186f3113a2e1458e8ad5036201047358e1d1d7604442358121019202b404e858b0c320c2c0ad81df04e60b941c9829b11c1227630f82c9105e33bc85d9101157e386c52192ca90172bbc6778ad88e8f1f0c3e886df1aa61ad4063822f03e20dd446a86d10e8e32a471d474796761ba456e46d1942a26e46a7800e88ff1aac3f2873108ca1fac4228b531b9e2c345998875001639dc4cc89eb15be32941a28ca880b3198c15a806b0f86133c2b8861b08fe348413c8ca50ae611ac02c86ab0e62119443a87c300b2203c3f287e70d561fac422800b13321b4419a8ee323151b463e187d10dbe1e3435a85cf03e2))) (q (ReplayFast.packedGroup 6 0x30244e78a2117ca28d43de87c301be084c2148e07061a2bb4020818516fa104c0bd84af235a09146cf829714bd05ee5d4905f1ca205ec06885d5117112be0fe8b75036641fc41587630111104e291851b095d0c363dd87bd16ea07dc1b08b2f154a17ac2b6846718fe2c6c18583bb07221a3a0c2c0590f76060c5a0802316d6167c00e809d160a028c56983410fa2271c5d489cf14422f943e18231008208245d883751f4a46b418d8245030a0afc1ff8a668427037c02c87bb00d6008c5b580a315a6027458281831682167c00e83410fa2271c0028d8b16a2274c44d89d11a8233145d489cf176a1ef45ba87c30ba218642e980b304262df41868aed04123d546aa831a861b011c5698b6b168207dc1b08b2f22c2004438681210d8e07f413282e108260e4418542138fe2084c5768361258e3d12109cb0504620dd40d9831707723ff20d9c1fd0355037e02c87bb00d6008c5b580a315a6027458281831682167c00e83410fa227446a08cc5139e2f943de8b750ba20c240ef81f7235a2bb40fe8209152a2df406f80b303571dfc04440df861207dc5768ad316d628d42e884291c0e037c59781b305ca047e46088a281bf0c2406f856d08ce117c0d586af1fe208ba06fcaa11b8a185a051c7bb00b2027458287bd16ea03140518335067e0c3418440a3804601ac2e880590f76060c051918716a2031400e8b4116d6167c3de8b75099e1f444e489c7122e0014511905501be032423588ef1bce0d8c6e28fff035602ac2b681291f31037e02c87bb03062d040118b6b0b3e00743e889c7000a302403585d10146027458287bd16ea1f0c7ca857f20fd028e06287bb0f7a2dd479785ad209e119c22f89830c2e0d9c878816d009207c48d5811e813b01643dd806b0306008c00e80a3165e0c3c5a08b6b0b3e1ef45ba8a3514262bb41a287d1139e271c4e889d317ca28840028cc51a82226c109857f0ae2171c569916100823aec08880ad013a037c73584b10a46048427986190caa06cc21482bb117a230445188ab1ca20a7206fc44d087e00942b6894f0bd6231482f80de8b8f03141a885ad130515fe5a08b6b0b3e17445a89187223a4154286c77f08d63792109c0590f76060c5a0802316d6167c00e806b01462cbc3e187bd16ea284c57683450fa227446a08cc5138e001460485d120fe02cc57882c919de30d44158b1b0772149c45588bd03660d447008fef154244720d9cb6b15a6458402084290ef905f61a78fbc81471f0c3dd8b4116d6167c3de8b750ba20ffc1a68dc5083a119c10991c71ef60c241ce81df163615b42f58aa1014641fc059817d15a611d48d689c703fa302419583b9186905f65a08b7d199603fc8248b51223a3c4c44a840512ee1dc40be89171cda06ca20ecbdd2139084e3dd8b4100ce1eec0628ad30f7a2dd4056834d1b8a31e46c1800303be084c576401d80461eec3de805916ea1f0c422909921ee00741a680791b8a31e405180c5175a1afc6a986f5045607c420e90aa81470d346e28c7900f2471c7bd8fff03563fc42b68aa10a1a43f4115401d80461f0c02c90f70f921eec0c18b4116d6167c3de8b7500d6174426780a3003a07c43408065083b019c6c1401d960a43dc84c8845168200745a89187083a06ac2b6861715422df4133879d146d10765a88b0521ee42645a0806500c643bc576808d0d0245b43588ad312c63c3c5be408d80c601942b5916d0b9d00765828b41003a01948778aed083a15b42b58f2f02ce05b45698041011a379c24685830afe46fc8dd81a11b9502368778aed160a02ac34080c90b0238d42c181df00c246ec7fc808c883b019422f86811b8a1ac4357920b05e2107446a84a9001d007600e81ab88ce3fc49358068803b31e42b68f2f0c2e2b4c550850d16fa099c87e8aed0b8e010400e8de70b1e38d487c800e803b082400e40a38f76016458280230f8643dc84c87c903062d045b5859f0f7a2dd451a806b099e02b406280c715a631e4001896315da2df40208f0f04122d4479387ed019203440668b8309b2135c051807b1bce117c00ec46b0d723d540ef801c8147073c0f880070d722f2445785890576171a011c0590f76060c5a087bd16ea1f0c01187c70f921f3c576885b160a06ac233845f12e226dc05680c5018e158c03d8ad300d2073c02080a316a228b42638ff11491028e3dd805915a62c1406a80a3021929263e187bb0f7a2dd40f8907f05ee31e47e082b91c362e0c1408b7d10de2c6a4dbc97108be119c5828aed16821d445a889b70d023fc40ef86af1f1e2b4c0208f0f01aa2df403081fd0a7d26de4b8875108be21148a68375227e3ffc37a8ca71ded25c62338b0515da2d042b2855f1f423f0c0fc8c7f0d022c6c2638b2f1c362df47a990750c8a2fb20d5c7cf0f921f1c33187bb0f7a01645ba84cf12e229240d589b6949301643dd8b0515da060c5a08a83015a03145248ad28147233c05188cc95071f0c3dd87bd16ea3e840fc86090ad63ebc2df8a7b8d020dd24b8c7bb00b21f3c57687c90f8e016433189710f762c140c18b41229a15b456980ad1493010406a810d1e4e233c466820101472ea400280a290b71f0c02c87bb00461f3c57687c703061ef45ba84cf14f6216c1a68dc500d2119c0bc485b899e1f0c3dd80590f7a2dd40c180230f8e1f3c5768a7b1f42) (q (ReplayFast.packedGroup 6 0xc7a06cc3170632080410280d901b600b211acb3f15d61bac5bd8aa10dbe48dc034814d018a2c0c51886b71c3631fc184845f0e6a2c6419a8363165a3cc487883bb072e05948008b6921ea3df42c885ad02322d3c1c580ab04aa0c5c0fe82350482432212ac3970776249449583e9122a23a46a0917d0c4e3a1470285ef014106b600e818316061b7c568825515d606b459f86eb16f62a8491b8069018e08e453d830884732a8491b8069018e07c411c845f0d620b142b484d50b4e104a26ac5cf142a3bdc2ae88d5203a26e496d42c583e208e422f86b1154248dc03480c7098a18340b383750156104c50a8e351dee157480e89b905e21eca11ccaa1246e01a406381850ada18340b385cf18da3bdc2c180aa835b0cf400e8a310dbe133c2328f5d0b5216ec2c88b4f16d20e2c06a8d0712fe235c4968bb306360b14104820104722dec728810f021a47dc35b92ad035a02b40f8856d01363f3c0588b5d117a22ac26a888284ab1b7c0fb8be9030607dc00e8ad116061b7c267804704aa2f446fb920108ce2cb43388b4f0ee648dc5e18c7f06163ec40b28b1907220eec9118cdb0c3224942f489150e862d72338c6df17a2117c23381b503ee1dcc548923717861d1450a8c7f051a003c0f588d484ab00740c18b3f02f607dc58186df16f63ef419a8361165a1aec3b98c7f16320eec1fb8b4f0ce243d412a871a8ce300745818b3f16f63ef419a8361165a07dc35d877318fe2c641dd83f7169e19c45b4879d0bd61d421fbc47707ed1e7600e8fbd06c22cb40fb86bb0ee631fc58c8b0307760cd43e28dc705c209940fe83170f3a24923e2cb1906c22cb44a183e922fa1cd40014671803a2cb435d877318fe2c645818663036219c469589430f3b0fa47eb917c8ee7031c5e146bb88ce1aea338cb2d1b9a201c3f78fed20fe458c4a38b80830747ec0c144f3836229d433784f30a361684450867083071b7c5fc818288f324b46cc4183830616f42e0817b08f2174c42b8ae301760a5a23cc18302f6007423c89810d131fbc2e088610ba617142d585bd0b821b7c05d8d670ee62b8c55d8adf15c21a2456b477389620a5c35f86eb1586265c3448af48d7f2b345ac8aff0d1317bc00945d3963e1a2456d4479830617142d585bd0b8216440bd84790ba62c7c344c6eb01762ca22e9c5910b8216f42d585c508f21b7c05d84b1052e1894257913904f227ac53087f524b112be05d835323fa3afc7ba8ec700f612bc1834297852e2cda258cb330dd62d2a257c35301763dd406486250aee09e44f58e77010e0e961d28f5888f32b6c5718add15762b7c05d81b10c4a36545738ad708ee47bc1a98ae1240e1fcc91844138d661ad40d9c45f03e214fc77b8dc31319060e23c8183017606cc59b8ae3052f1bac5b241b3830606cc22f86df0fb6211443d8d3319121f841b580bb13020cd47ac80c70ad243c4303816703e202ac064832513d60a5c85c8c3316b10a5e36f87e1066a32241b5832513d61f6c42282971256331419184131efe153c56d44138dd6082459a81f5163d0a5e36f8c890fc20cd43ed8845052e0c543fa902924b10c964688d21061a0c54191cabd15ea2bcc7098ad6862b0c6c7db9264861b42e418c8afe852f021c19191531c561bac57f41f59f2a348c64841b38dbe06165178f4083071b7c7ae417b8dbe00745c3818316fa06140d9817b15da1bac7ae8b4082f71b7c5be81852486364c0bd40df8fb621e406f41b3803a2e1c0c18b7d030a17045a086eb23f62bb20c2cb750dc61b945a08c9d15d9060e00e8b8703062dd40c285c116821bc42f38aec830b1b7c64487e106d60d9465e80de8307007405d8b8682f7300423c80df9a6601da051c2b103e9027610c91b080d70c94055405980c64b241568bc2804717047ae401d8f761ef4035805916ea060c5a0801d0dbe1f143e687cb0de61b9c5768b7d03ee284c5508e1b0eae1d145e88b0518f201f45c1845f018e2cbc26c84d709a61a2463f830b15a6011c58d83910776008c205840d05c24584132871b03fa08645a88f450136488c49285d7122a283a011cb05165e2c6c1dd8a35128a250c69089151e8a0dfc1c0827303a627e200ec0590f761ef45ba80df018e05ec576801d18f206d200ec7bb00b205ec57680df015a008c5b580a315a6027458281831682167c00e83410fa2274466287bd16ea2df40d980d1030906ce569810b04ce45820c2c7bb00b2027458280a315a60d040c18b4100462dac2cf801d0fa2273c5da89c71752084c06f87bd16ea28d426780cd0366061429386c28427369c90841b38f76016404e8b0501462b4c06680df03062d040118b6b0b3e00741a087d1138e30244e78bb50f7a2dd451a806b099e01cc4dd81850d8e1b0c18a820f186a13643b9418588d606120bdc0df015a01643dd81831682008c5b5859f003a027458280a315a60d043e889d1198a271c5d489cf176a28845f287bd16ea28d403584cf0082402c209811101a203340d8817b16fa3d545d8846b057e06166f38471039e01ea0bdc0d10f762dac5a0859f06821f444e38c090f7a2dd43e1817b03660c5461a907e82f71eec5a080410462167c1a087d1138e2ea44e78be5235a09146cf8a6681bf01ac02c87bb00462dac0518ad3013a2c140c18b410b3e00741a087d1138e27446a08cc51752) (ReplayFast.packedGroup 6 0x1b7c3728b7b165a1594448830723c607b41c58b690bd61fac4068b190f72151425989d71da63bda11dc08d099e007400680a116e62bac3788b3f02aa3b6c3728b7b035a2cb44108153169e28c436f823b08261fa467487eb16ba2da48b3838b0fce2c64677919f10ba2e044f489ed13e22b4469a89170542226c7368f5b0129104e3ad8ba7018e0c2c7c183d7096a1b6211dc00d16e62bac3788b3f04762e9c063856c84771fa467487eb16ba2da458c919f0ada217456880ad068608ea0aac6130eb2118486b40a1803a023400681ad165a054c5b9841307220e9c76d83b3163213c421680a1003a2b440468613169e1b7c26787590fd21b842ac8b5d167e393428b862f0dc6116c4cf8b7b1606087c29f40a1803a2b4459683c110422d3c5188b6922ce0e2c4fe81b1062634d44f589e913de09e448a8d410ae60e0433784410baa0554050442d818a2cb41e0861310422d3c4a5885d0ada2da48b3838b08b60c4c4f589e911f209e448a81e90aee36041c04413803a023400681ad165a054c5b982c5003a2d3c04686df15a2104c59f8e4d0dc62dec0278b03133e18bc3f48b5c8827007426784130b762da46ca8b03069e44ac1838d79018e158c5d390d700d1104e2098ce916d23654581834f225635e41eb44138eb62e9c6bc8c42858b031486541ad811a003400e81530fd22d7400681ad075a2d3c31782c515d63e3c1cd860b075e1b821cdcad10fd62c6443a83ad169e27f46898b03242a0d34063831f974e207c6bc82f713fd0b1600681ad10ea0d8407083ad0bf22f640a581911d5105761d6815c835b0eb45b98b3f10ea1bc43718aeb16f6057603f807d0c26207a0a9c01d011a00345b986df0fca41ec0a98b3f0de21b8c5758b7b02ba1fa43f38b5d1702135c26981ad075a01f417c807f23d6207a0d6ca151522003c0bb87eb16321fa45ae904d15a21f9483d8a31165a013c58181ad16d2182c2d38e750d3906b619c83c10362214467789eb13e2348444d8411081a367c0a1890e82bb0234826801d15a22cfc3f28a310ff61b7c422887310ea2da461c8a1f165a06c40278b0322c60ce42a789eb13de27c46908d4111363c5c18b866f0c5213f4208840d057a057448781430735054e046800d003a1f9483d8b730d461b7c0a98aeb0dca06b45bd4153811a007436f81ad16f6054c2d4860b0ab63a2c439852907ad054e00e904d15a216a45b48c3902a61f9c5c08765058a3b241eb8edb0eb6207a162c7eb16321f9c5c087e916ba2da43f28a310bd6184c6bc8811135e01fc2948991165a459c2a28a7482a700742d482c5018e2e9c8268ad110ea2cb40d888451462054c7408ec90fd6115c76d806916321f9c3f4807b05220bd40f982b91db244ac5c08b5d039e09b419a89470eca136426b84d3072a0b5a0a9c01d209a2b4443a8b2d036221143f28a310bd618146bc881b16ba0a440f991451606458c19c8c310a9e07d448b89ef13e208442ed8d41113613cc0a9840c858b15a46bc881b03e60c2a0d6cd5f091624340ce8ce682f729dc57e408d8dbe05ec3df808d211606b457e825d06d2303462b87d90b7a314c565885f247e29dc5bb425d8f7e422c162836b15960d94593833515ca06b457e86df00262dbc61d820902063f8c5b18b771e4a0f146488caf1a4233ac4a287f519c9004e3df836b15960d945938f6715ca2bf401e8cbd16c6215c0098b4912aa16ac4308b7704ba357c4868619033a37248618db10cb909763df836506d62b2c01e8cbd164e2d8c42b8013169225544308b77066a16ac1e28c3107d206c459c85a104ba2d5c5de8d4c84bb00f459387f304ba1fdc8be8b1280272d8c5938a77002626043f78b56858b1b7c3f085c1004230ea0d6d08b0dbe0d4c6448c570b82314c0d6896b187506b63df86df1912170459c8d91159616f42c88d67108a060e3df8b630bce217c91f8b6f164e2ddc0d8840523de441c3fb8b56811b1b7c046817d0306023436f801d099e2bac0d68b3f0dd62dec550923700d2031c120871b1f4215b422f853f044a089c8f692851372155493a8de51d3a0bec68886b106120c2c0b2806a84832a8491b8069018e090422f82551c3607c48f686d1250a26e40428de5200a34443d782fb085a3dea12ac45f154248dc03480c70d621d1485790f118fe15a42e786d1010247b4146822503b90906550923700d2031c0c286b70d6615b40f8805d1e9e173c36891ed0922379a0d6c6df035a031c63c8888835b00740c1817b0dbe3d742e18ad10b7616a41c58b4f0b221194046856d035a07e40f88fcf0d6608de2f5801d16d2133c02e85151ef6185c59690f502ce06c4337899504f215cc3988576835b11942b68e4100ba0c2a046c6df035a05b404682358b863d720b6c0c506ce3eaa046c01d03062cfc0bd81ad018a1b7c57586eb16f62a8491b823503e2400404686b308be45b406d8881082620dc53c40dba4be482c649855c811b06b436f801d03062cfc575817b0dd62dec91b80c5046a4004550806900922c0c3588745030a45bc8248b810b222d745a7838b09b2135c0468b191cce3fbc3f890f5066a41fc8b180d91a4620ba046d04907162d3c062856d02da45bc6e68b5d16d22cfc58180db0776023459640db818a28c406d892b1a4223a46a089650ae6200425140db81b20cd411b811d0192)))) (q (q (ReplayFast.packedGroup 6 0x26043f887e510121fbc0308d650a32148c61b80930267111c6298a570b2609ec3df81328a33128c4c0886118d512be763807a8947128c4b584ae89eb3ae40c8818f065912be00684a306a613d40468061191216442de8d67108a14648fe8d911042133c93d8a131eb201940638f75060e3dbc064889902e6021c3e587cf0f562ccc59b84af163d1f3e5be8b65159a2b9c8618b288f9718642f48dce8f5732242de8d910f562b145a38b2116a2430c56f47ab9ace211464485910aee28dc13c81fd13d616e67c08ece8a33314c22391d710e2295a27ac4a306a60184046800d0a321c2438b8c53088e475c3128a571512164c13c8a3713d607f47678be7077220bc42285b90f9510fe21f84f512ce009228ccc670947003428c84a30a47171444680b88a33128c26ec08f0171128e28c806109462d1c00684c918a5128e00688510f56148c4108061094613742de887d10da27ac52c87cf0fea31cc43187bf1fa121b606a8d2104f217fc58f8c691645218e2de887d09923adc013859b16711376291851909b921463d585230a3201843f487f30fee128c42884dd89ba2daa428c0870b7a21f43e78d8513d634848918e37225d1f3e2de882109922f8c67547ab8a322b2400684c90be9148e28c8afb001a13247114519904214642918abd15ea165c0068b051c46212423e80bb15e62bfc0d888908a47003429185190cc613745a045238a321894331882100c202342c9800d09461374569814f1a0e0d9413c89eb13b6021c3fa80210f5514660308a5100c22ccc57b87fb0a32314c59091fb148a2b7c29180bb1695148e59083c5104221b43ce91d90fe62d1226ec0610a321efc29186250e1e47ec89780bb03a64a1c20984dd1f2e25fa387ca770be9148e5b18ac9166e2d1c59291fb0b3629141e2899f07ee02ec83645198f7e14620e9c1d32272164c561451986ca217c23e80210f9e294a251c82109461efc424884b0a323c9423e8b628a3321142de887d1c521f6a251c845094616f443e87db165e1bf438b8c24894721144108b6b1e4a35ac4288bf915da1bf4291449f9f763b12220c911115d018624f8061241a02e2030cc9b001a0a1424f85ab225e018418a846b064a3a5437e84a2864b294c711808d23ae082436389ad125a0c5c19287f10fea26046019164864b480c3df90fa862b16ac2c588631d42161a030c49f050a44bc2d584c90e12024c05d8f2513023d640c280c720c6113422f8ec50e1e317c3e380c901ea17ac87885190136077c0308ad715c62b6c7bf832513d6153a030d12f061a018457a8b37166a2c7c3ce8b3a861b2b045648abd159a1e745634061a25e0234020830d15f6427c030430d808244bc04683250b422654727890111a623345f28a211752090c735830d0882242c18a8a08920344bc1918ebb1bde018224fc5ab1ac600342d5894f019231ac4228c89011a1bf46338285193621848eb8a53009226046a189010f7e2b2c59c8b63164e01042d083431d76234c46688d1176a30244a28c5d1552127c5b8494f8b122f9c60d858b033e3512480c5ab15a62d045b58b2f22c201042d08343201e023446988cd176a302462e8b830fea1fcc0438cef16bd22fe4228d6a91732124438c625080a21c451b4891880a47bc63987f715f1222e5be8b4116a2461c51b488781e23dd242dc07b1d7e3b1a387cee51d89008e38780229037317c7b080ad21aa3b12209c4130e12132401191fb15762bb45738adb15be2b8c56e88571b2a06c42cb898123de1fbc5704413861e314c5298e37247e26040a787bf08251f3e24d828508fa475c5658a4f18a5148e5698b2f16fa126c5a08f0f050a2d4226ec30f04123ee45668d9516950b0e2e2836b1e45074e2cb913880ab02344f589e91a3a245436286c306fe0e0429184410586074c097812d121e2464443805509b91f3659a861b166d1f2e76787a503363a3a3e4d141168d1f1e32e8ed68f8b04b40958965077a0252106c4d309b2023409689f9025602543b4820c8f830e540958e6508191e7610481f48e8702143c28f9c8c03019c300473188ee3c3c7aa8ad1135603144748fcd16d216fc2b542138082082419e808d00c2090c06880cd120624045e78ba91eaa3494109872703aa11c2382c7651e250a7614e811f823e1df2351c1e920e519c60fc86af117d054e1e281528a530d9c825451b80f615a228ac07b015513564c08c53010e13543df8ad3168241bc2cd8d5089ab2b2c5728afd1672419c68d44a386d60d943828c890026037a216c08501024a12209ca7715950a8606290010c1a3f0c6a94153866e007459f8b4f16d20e2c74988930a3627ac690827902a508ee181856c835b03147c7856d02b7119c7f841539d0a0362050c0cb15a1023600e815314620284350808d0ff61b7c26786ab02b61f043f487eb08ca119c5ae87e716322cfc76d8ed51aa62e0423f8aeb029a134c42286eb11162dec139887519d22cb412082e507263dcc5814153801a0232050c08d003a003405087e517110286046800d003a054c5b98a31104206b459680a115d61bc459f823b0bd618146bc860b16ba0a445b4916707160a843f58b191cee27a44f789f1122e350444d8e6d0826460c56844139eb613ca150c153003a0234006823b0c1606b46bc80a10c2a2e9c2678b7315d61bc459f81551db6) (q (ReplayFast.packedGroup 6 0x34e79186091f8e0a8437a84a481430ffc4998dcd22f9002600e8061211605b457583770b5a171c0048b03236e0cd44fa8088800f0074030802917121fbc5ae87e5170e0e5c09989151286422c1ff8ad102262da443380070ec602845a785a70c8a280c69c858718f236ec09a8d1703f2321c42040a1803a01840148b89000e1f945c3908b0fde2d741cb8133122a250c0898b69126a3474690890519b62c0c5098aeb0686064c0508631034a04b406988b68143018400e8b6917121fbc5ae84d7011a0fb40c789bd05221dd437080a083270184046801d20ba0b1c5bd804120a62cfa0c7c01d00c22e243f78b5d09ae1f948458a31011a02541f6814d137a31e43ba8d17014305a459f400780c200743f28b8721161fbc5ae8397026624544a1811316d224e44788937136a24d468e82791a42134c26c84d71462041c0508b4f0ffa1ffc395827504e609dc47f89f9148e1f5c3188007012a02bc4584113954e34ac1a18b0314262baa050c0610fca422c00e8b870fde2d7408380a10e262cfa083c0610fca422c046801d0b4e191469c85871b7611ac91b86c31d8102861cb801d00c228c45a78ec319b61cdc5818a1315d60d0c1cc82f280530ddc1ff801d00c228c426788210052198c05087e9189e17ec5c3908b098e2d3c1cb914d150e11ec74b923708ce2b442268b3f1c9a01a469a814d020e2e6c4f589e904f20fa448a8f2d06fe09d43928273121e45f427b88a0820f0074030808d0ec6149c3b28727137e2dec1bf896f1bca24d4235895f23c2129a050c02910420ddc1ff801d00c21c7c5ae87f910e602840998935122a23444828d2112be09e44f481131cee20cc4a5801d00c21c7c41083770ff2064c575876516f61db43b1860b10e62d7426984d70cc60ffc0468ad10686041c5a7818f167e39340208f8b1b4626fc235896f1bca1b7428e8b7303fa1a9c121418f9eae1bfc2ad8e0d2049041e00e806115a22dec305887307fe023426785a7151a2e5c2b380ad167e11340208107019216242c5864708d63ae474d84aa820f0d0c6f581070812069415582148227182c30c862f169e169c54685890d32044c0c78eb88327018400e87630eca2dec380865b0dae2c0c0fe80750672252c5684133803a0184518838106fe04ac09680d784ea09cc04a40a18c16018400e839119d21d4c3ad8759174e3a2c53f86e101de031c5a78ad11c9a0064185862f133e07ec8b48b02805300740308a3116d2035c575813316ba090426c84d30c3e33bc4f589e913e2347448a8917113639b40e88393114607fc13a8277012a001c0d48029032602820ffc01d00c228c4269889f09b20e1c096820d13f202544df8b7b0596082c380804f160504ce00e806101ae2bac1ff893316d21fa40998b87072e07fa120c01d00c2035c1ff893316d220841bb871f14622d743fc84d709b2134c30f8cef0ff627a44f88915122e26c473681d10726050c02d891d11ce079416082bd04ea0b5c39586a51175074600e8061146223da099c061003a1fa40e88b8721164a8c7de8ad1066a2a9a06bc06107fe24cc00e8b691042035c5ae87e9170e422c440839708f648dc7e781ff156a04cc56882e1127e03147be92d90ada16b422f86b122163154876830916f61b5436c8b03066a423a0ffc94312822454604837f0e4e20b2099c0610fd2422c23d9237003a2e1c1cb823107fe24cc5b48821099e2ad44ea8ad1160624fc2e3824122162dea06bc06107fe24cc00e8b691462135c26c84d30c3e33bc4f489f1122a245c44d8e6d02662b4406b819303fe09cc1c9837e83ff227c45589bf04ea0b2c0ff82d6832701841ff8933003a2da40d48411081e0cd41c88ee281af187c67789e9122e39b448a89f109a6136426b801d00c228c417182e5012a06a409680290bb6035c2f5904f169d04ce030801d16d2187c67789e9122e39b44f8889b122a134c26c83ff126628c446f81b11eb60b9404a889f025a00a41c380cb04ee220a030c00d00c103de69c819280c3018438a8061004632742e087db19121f8419a836b1ece0d9407b8703064a11ac2c585870996372441b819d0d0a19747d385e318bd03de03080230b821f841b2836b1912037c6298e230f7e040c7f1870f130101862518981247e128c4c087e500c204cc07b8c530a33218446540f782660d4c28c85c50b22128c4c087e510121fbc030808d004221846b3879b0e12111c52b85f523ae1eac44581fd17ce03dc42d89dc8f571efc51f8b2716ae215c0d888948267128c4c087e502661eac23e8a568f57128c4c081330fca1eac23e8e228f571eac09983650a32171425189810fca11f452985f51e1e376c8eb47ab8946260409987e500c2148e23e8c52826714642e28591094626043f880870fca20243f7806104f644bc09988510a462b1457b8b4715be34ac1dd89451a4202ec79c452390a20184251898110121fc404385190b8a1f943f7859104f6148c09987ab15f22bec1f38abd036247bc05d8afe90a30184251898110121fc428c85c50fca1fbc09980bb250d1eae03084a3130220243f880870b8a1f943f7859104f6148c09987ed072e0eec3d58b550a3e25f486f47ab810e0eec1cb85c5225e16446508a01158e2b3c2f7861b12ca348413c915d062e15cc37b8dae8a472bd45618b33166e328458f45198946) (ReplayFast.packedGroup 6 0x18406c8c39000e2cb409983ad0fca2e243f58b1910ea02345bd8153103e1d645d3807f018e2bac90a81131605054e43a86131af2204403f82f70e3a482a099c0d9003a018400381891659044e85b90cc81b300740308b3f0052001c596871f1462133c845809f16f6099c57580d900ca019c3aa84671b06354c824817903be07c48d98ad104262c0c1a68f7711b6221c07987f91bce12340e488691f5a003a06cc061211600740038b2d02a600740308007165a3fc47c78ad12116027c1338aeb16f62cfc014871f14622c0c10981df0d02031c3b98c7900d246cc35c82f71792117c15c807b050209f43fc8fbf0b0e3bc47d4409f80c2422c55086f500fe3fc491b8f8f00d2031c3408f7b047100a600e8061000e2cb438f8b4f00522c6404f80d9022604cc5bd8aa10dea01fc7f892371f1e01a47ed80248267018400e8b4f04ce04cc7f88f8f004a054e1a68dc5083904ce00e80610d7a099c5758b3f169e023426780650eaa119c6a98179236642941c58b5d0ff228dc39881fd00f22c0a089c01d00c2001c59680291632027c06c8b3f169e02343f487e5009a2e240378b7b007e164472690a5038a2a8c3058eb480df1d4c43a8aa10dea0ec4551806e807f11dc01f4107875a11fa06cc061003a2d3c84587e90fca21d402683ad17123e3c3178e4d01b201fc3098759103d036600e806121160eb47c78ad10fca2e245a78aeb0736344c3058ce916060ebc3ac8f7b215607ec21c409f80c200745a78007165a133c04f908b0fd21f940268155075a2e2403f8f8f0c5e2bac1cd86e101a71d6c674409f803a01840148b19169e001c5968a310cb21c2c232888909fe2f2c5c38f5d18f245b4370807f0b2237148b78ad11b9a0e2c0898aeb066a2d7458184d709b20354683897712fe245448b892d0bb60de406c402980c200745a78007165a1c7c3f587f10fee422c5c48b5d1cce236c1ce8d8d15a22c0c06a80250e16119444487130d6e31e483b89fd03e2031c2fe89490ada1d941dc816716f636a41c74025803a01845758b0315a2422c59f8f0f16f62a8437a82390ee61a02003c01d00c202341ff800716321fac3f887f72116131c5c48b5d004a2d3c0148b3f013e1bd43828b7a813f007403083ff169e00a459f87f716ba1fc45c4862f0fd6422c2679237013e3e848a68a8715a23934233845f133e01a47b7822f1606031c8b4830b066a2bac0f88041027602ac0ba80c90346341204fc3ff00c200745a780290fee2d743f88b890fd6131c8458b8711023734852809f02da2bac0a98b0306a23c8c7f7875505a5027e03090a5003a2da491b8b3f169e0ffc56885cf036236540c288951606119c5bd8a1304aa036a014c0610fd6422c3fb870b08ca22245e587131eba1adc63c8f6f0226170c0fb80c721fd009603087eb21160c44030801d0fe22e243fb8b5d07fe00945b4861f0fd62e1c6e684d309b2131c84580d30b8e00a404f883b0591034e030801d0fe22e243fb8b5d16d2187c3f58b871b9a0ffc263908b14622c0c8b18f9513d627bc4f88d211a82226c04f816d018a16b48248f231efa2bac28883350c023f541cc8c7f03e2238204fcb6915a2287c6934029803a018459f8b690c3e284c2e38aeb15a2287c1a181b1008219bc4ca89931322234448b8c090222176c508809f02a222f4058402580c21fac84585a71a7231e46dd8d530006019c0fc83a318fe1ae4798818b0aca117c0c6807b038e33b43d085550d3d001e00e8061000e0ee41df83bb077a0f045818b890fca422c01488670e2600945a780a19406169c2548787031a003a012c57100c2007400383c117121f9484583bb16062cfc01285911c9a02661a88f22804b0074030800707822e243f78b5d09ae0efc1de88ab12de134c1dd80290cc6153443384d90fca2e1c3df890f12a200941dc808d0142186442187630efe2dec04c82a281430074030800707822e243f78b5d09ae0efc1de88ab12de134c1dd80290cc6153426c87e5170e1efc4878951004a0fb44de8b032116284c575837707fe02340508d2112be09e468e8e1d13e62b443ba80d281430074030800707822e243f283bb1606422c5098aeb077e0ef43f78b5d09ae243c5c3839709a628c449a89851366028408385f30baa22841398384820f00740308b890fde2d7426b83ed137a1364518808d11fe176c395812f0eea242c51b40a1926a0e5c00e806114621cfc39288030f8a0e12014c01d00c21fbc5ae84d7115e23243f2908b170e2c0c1ff8a3116d224cc6e680290ae2186c0898b3f214a041c4bb827907d22654050873f035d044e00e806116ba2da430d908b170e1c2c23288891eba1adc63c85910b8607c40638ad1046e15b2014c01d00c22c0c5098aeb169e171c1888061003a2da456881b11b9a0ffc499839716ba2cfc50f80410012233c46883e9122a2654050866f0e4a175c1c2400983620d0c75d90130221001e1bb83ff003a01840148b890fde1f945ae8b8721160e5c099893511e6348413c8d1d13c6001c0b68aeb0226034c5b480a10e6a345c59f8107169e171c004877f236d041e03087e5211600743f78b5d0c362a242c98b7b0a1a15ca069c0610fca422c00e81070b7e45340698b4e822700740308b5d170e0e5c09988f313c624d4690908b06ee0ffc3b1872100122d3c05085bf229a))) (q (ReplayFast.packedGroup 6 0x1fbc0264215846e26041208625042906060208f5b03020022120c709226508de3f7870904271efc6eb420f8ff6083c109868b21c2215c3f88b47046e1c24223423790ae186411b91b910ae1fec87087ef108a33fc4988d6715c648641f38f0f0f9a08e60118446846f1fec87088450efe1bf4946884318420cd43ed86d708d616440fe832107ce4a7c49588e90af224c406a92188427083c4228c3f041e084c4c08849168e18e431b8823104e1fec6e788450dbe1bf438a87170e122d9459b8a4b2552323423b89ab135a2b24297892d0b36285c10387410fe6105a109c20f1882084c10782158ff629ba109c20f0fde013430d87fb08fa111a107c7bb071508363de8b3884172cdc9548b6483ff2e245a18b7f15aa2bbc58382092011074624684e68377182c4229026835f2c7c4278b42835b02b480841a986b64604197409f8f8627f406285910ad6027c2ca8b8f08ca06163de8b62813f1f0c4fe8b8f0b2203142b58465013d010e02183671ca6193a0c0c8c9115d043e2448552813f1ef45a4408da1c634aa037d0b30aaa1564135800e80db3d8424f8c5e80c30dcc3ec404d809a2d5c00687bf16bd0136026806110f62c8a030c04d00c221844c040618586013443c80bb158e2d641ff806110421c245aa81b123f62b841a18b5f00da2be41378a73168a16ac8fd8ae104120d0c0378d211a3a35bc18e808701921fd42c58b5b08d61b2a037d1fb15c20d0c0308b5f009a21144a289eb15522fd40c0808680db2d6457088210f860d4c6448c5723fa3dd42c88997168a373c064804108ee043c47588cc809b1f0c026809f16b20234563806f00da11f45af87090fba0da45708d47168a29cc7878103166906063fa8b5a813f0234563806f00da260423e8b2313162fbc5a28d950b7a2d52046c709126101be4658af880db1c240368955168901b623e8b23001a2d7c037880916aa01b45638ca10a322be2037c8211ae501b638485c51a6501863e1804c80ab021404081ba8063196403740258e0e1ad200ec6f50a09001e00e808d00c228c40038b810fce1fb43fa87f3170e422c5c48b1916ba1efc0c08ad1004a2cb426383c1072e01b44af80551bee027c73b89e907d224541c0837f025617548be84f9052a00c204fcb810fe62d743f68b890c321494317861f087e2d3c5b481851abe169c3c58b3f0b0e23ec5754055803a01840038b810fea2c643f68b89004a2cb41e087e7098e1fcc5ae908b099e2dec04f8b0300aa33bc73b8a3316d218645a785a7031a061469c8dbb0b0e1d1468b850303f24aac1548283193e12347084055803a01840038b810fea2c643f38b87004a2cb41cb87ed17120f043f98b5d2116133c4f48055122a1d8c1bf826d1479027e04f801d00c2001c5c087f516321f9c5c38025165a0e5c3f68b890782131c0c08ad10fe62d74518833919b635b48a98f17169e084406480cd030a39dc4f489f100aa245444d852707020dfc205820f121e04ac14984d11141061630c861f0b12169c5b4406d803a01840038b810fea2c643f38b87004a2cb41cb87ed17120f0426387f316ba24d4036409f803a01840038b810fea2c643f38b87004a2cb41cb87ed17120f0426387f316ba2494690891500db27ac1c085d71ced009600e806103022b440038b810fe62d743fa8b190fda2e243f3908b170e023426781a915d606b404f8b7b030a2c0c1e78209031e24944948d21122a245c5da89eb1a4a1b1c3b1846b0e8a345c0128733169e09b42d3858706fe1864403880100d9027e0d6801d00c2001c5c087e72116414c04f41ad803a01840038b810fce422c0d48aeb03022b443f98b5d0fea2c643f68b8916d2426430f818516060f3c52e89eb1a4209e46c58b4f067a063c18c8b7b0192243404f41a9a386119c03f418f867a2ec20c2c061003a001c5c087e70fea422c267834d1b8a333c3a7841d00ce119c76886b903e200ac195832f07c20a24281402b950a1ccc367802a83030074030800717021fcc5ae87ed17121f9c845808d02da2bac3a28d17167e060437a8b7b030a3e3c0d6836307523e8479184c516d242642c885ad0c3e2d3c8858a370e620ee40fe8e5c830b0074030800717021f9c84581810dea2dec3a2816d15d603143fa8b190fda2e242678b2d098e0f040c285bf229a400433886091e463f1c185833516060aa410487330ec632ba0c2c01d00c2001c5c087f516321fb45c48b2d07821f9c263908b03021bd45bd87451a2e05b457587f316ba2da48858cef0b8e40320c0c061003a001c5c087e721161d1468b816d018a1fb4667923700ca40048b6888101b505e648b89768267060404a40d99cda39e42144029876209c2003c02901b20c4400e8061005203640ae8b7b0b52001c596808d099e422c3f587e510ea05541d6905902662c645c4807f02a6207c5758c391af2044c17b8b03069a27fa0aece391abe243437f87810b0904ce3ad881107ad0366014801d00c2001c59680d9075a04cc0a9ce8b19d104ce00e8061000e2cb409980d9075a3e3c43a8029099e054c0ae81790c2635e440882f7241627fc1a68185032630ac2b0868103da063a0c9cde30d9a34f20c7c44b031e474c1c4904513721b720c7c42f1aea17920c2c6130abe3a946154179875a21d41d7881f0eb22e9c06386810ada38cc0fd4153803a) (q (ReplayFast.packedGroup 6 0x24ca167c6f51c361dfc16743159ff649fc0074211a3164b32071c21107860c5a04bc5550ab221fc8c98ff10bf206440e1809701c50bce1a48e2085af2b1c587834122460f3c78b863a85a71524333814308190b2e00387288237186c08d423d97e208f2155c9d11a82271c6048a0a85430d342ac8555205a328a149cd3d0c210a2617c9190850716a471e427197fe368a10acf0f16dd06f60338462824b003c3218dd881cf06f40738124835b40dc32a410d8032125a06fcb2521c239da059c87b11f901de006803c80970c64491810c807b00f4059804b0b82126c38a80de807b02cc0258b41035a16ac14280df0e2e2d040d6828515da02cc582827116fa08240258ad3067a2d040d6806d0b5600f410a8b8b165e01dc64886091252286c5da85f6835b02cc582827116fa012c5698b51035a3c3c57641ad8166012c10a885f0e2e037c2de814e816702cc6338b6a8167012c56980b30b2216847228b408167198c1388b7d042a012c01e80b3108a438451d891f24f6126c1ac85ab0dbe45d483781ad12f62ed436381fd0e222f9c3d291e4835b15cc5a840b38cc609c45be804b15a600f45ba81ad16a216ac48f8b2f22c2254c57686e506860a245a080b3008207f414189ab135a33144568111048602b41a981df06110a0e0258ad30b56198c10a891f12a62bb41448b2f068609c45be803d16ea1b948b08b8b0d8e1b1423590d10b0e18641418e770fea2c6a144c5ab1c8902ce0d68b510b56085448f895315da2cbc0258ad316820104144861901663fac5e280c91d76234c5da846b04e22df401e8b7515da1b9410a87f31de50a260258ad3035a2d442d5891f165e198c10a895315da0d0c8b08271171616e4141c9eb13de23446a08d9d103506b61388b7d035a170410a8b8b0ae245d414481fd05050a265f38ecf0772268a141c27116fa00f45ba81ad0b822d0437182151716189451b41ad842a2e2c312857104e22df40d6899111d639148ba41ad80962b4c48f8b2f0cc608544a98aed068609c45be803d16ea1b948b08b8b0c4a15c433785eb1c8a2d048ba804111d623344ad8111035a39aa140c9bf113d09c6138896b160909ee1f6897284e31bf41878bf9197a1bf4025821501be16ac0a741d7944e37aa025c85504e22df410a817d1bbe21141af803d1716469406290af13ba075c4b08be71d9e2d4402580c907723f444f582790afa3c2c8ba427194d205f68a780bb8e2a02e201ec4c9050209c45a88023168208545c58b6b20de43842c980bb029e00f45be917502fa1fd45c190d1240e483c1ae89eb15da1bac751417d804609c401e8b7d22ea085414080bb029e2d445a08b6b0b2643843848b8b220a2a04064817d06a647f47ba403d84f60a0405d9161042a09c45a8802316822dac2c990e120de2cbc5c587f7010e39dc4f78d41007a19ba13dc281017645841388b5100462d045b58593042a43848378b8b009a0a0c44a866f04f62df2141c215009a0a0405d916104e2053c5698b5100462d045b585930e122cbc5c5817d06a647f401e8aed1eea0d0c02080c91a0902ee38480bb1b222c1205dc21505022cbc5c583c5042a0a048708b6b04e22d440118b41171602ec2028b7c850309c4011828116fa1c246fe885f10f62c1457687dd06e22932140c6f717f109ee4ca899104f230246d18bfb1e3109c638492530e12255c38482710e1234fa138c5ab01bd09ae63c8d16842b08542e08d330e2a0852120c1d7045508564048b6b0fde2d044308215230e2d442c9923f15da090436f86fd16fa447451b897f03fa082446b8b0518d601e45f38b2f019208dc2e28ad2848348fc576880916d62d0410a8b510b261fbc026918710c21f7419a82411baa21945699161008209ac5be911d22ea1bac4bb897b12fe245c51088d7000e39ac0888cd50bb109ae432886110121dfc6108d4f01d209462478ca6848321843ed85c5042a2d4458288610fba0cd491f880916d62d042c987ef009a2b4c13d8d8b01aa09044bf877f08f21b5a120c21510c22df43ee927b06e2296c582423780823aea10ac86112aa1c5c576828504262df43f88087165e21845a08c27160a40ec38488611a620c52109c86110121bf43bf928d142a1b5c6b8921d04a203a2030c06108fa08dc4c087ef0425083e261856e80c3018410a88611b9d01861208013041e1fec38b8061046209042098bd4841f1fdc043824117aa1fbc345898107821fec107826b066e004c83691a5041235bc6578d21128a1fcc3b29154848309c43f9824084e309c4135868b0fde26043fb80870782083c30c896b0f4641b46c8876517ea27ac68e87bf20ce0d4c4e691fd23323dd475f86eb112e3b1c9258e8d20ba28645a3809b0c5611c2138c7170fde26043df86c120cd004e37e85e70026008210ac21504821fb43f98dce846f1efc8334215842a1a2c10786191ad609ac1388bd50502373c3f8808707e61f743ed82830512004c11b4289810e0e5c4e082e11fc64872141cbd50d16373c13587c3041e1d8c3bf8237041235bc4948bb50f7e1b143448dd6850309c45ea8d6b04d60854345820f0fde26041e287dd0fb6004c8368bf513d634746ff85c10dd64662009c0bb002509c610a8d6684df22ac1c6423796ca08dc5a5426b95c608dc56f4255800e49ba120cb67169a08de312861b1302) (ReplayFast.packedGroup 6 0xf940b187f50282132492e82c3014a004412e828b8d7e2d2a12ecd1d07ca132405987f524ba0b0c13c8821014a02ec1458fcd23b2097219cca6b166d0a2e68e82790dd60f7492e416387fe02cc05d83c502c605ca12ec3ff07ca02cc05280bb058647ec01187970f92365445282a3159905ce41083e5016602943fa882d24b24204264806082c702cc05d83c510420f9405287f513d634840b180ff067217fc8e48b4b23b209520b1c0b301760f1441083e50fea058c12a90810eca0b0c566416396e20b0c56740f5818e3d62054c4b115bd02961f287f50166029464d800d0fe200f44c080a9050a029c12e90948153003401e87f11302212c0528285164e029e00687bf007902962d580a508be3aaa052c3e50166029401191fb0172029c07a8083033a125c7f540a78b56366a052c0a70b560f943fa80b30152029471a843f0ad615a40b180630c0e05cc30687f10f8e0214145838f07f61c244aa842118ad058e05480a50712446403440a98a2a029e2d583e502c6029c054843f1f0d058e0b187f717e646d40cc8bc4882f10b411444098c3e0e946f443e58fd600f4059801287bb2aec6c58ade817b02f446a43898b5634a2059c7f70165060e01e85f518a6060c52b4359888e17d462991d70f56295a059c7f100ee0e241ac80b307b9058e0b1816718bd0f761c4830f0fea105a1c4c38918ce26044b580110fea44cc30f801113021fec84183a513d2330c41543a5922e17bc1bb438994261c2469f8388846f168411b43898e1236444b5835323fa3dd442d83a5060d09c61388a3286bb021c58c42d793022e22169c4d909a6298a160c80b15b5041e17a82b880e30a644508f84809b13f444f401180222c3c3f583e4802301345ae8107164600441a2834715c22b1c47c804d16ba07dc1c4401186ba2d7c0268b5d00e22d54008859f0b462cd4563919f0cbe0e22155c3511db63d3c79d401188120d745af8107164601345ae807116aa216416b83c1104228743de83dd16ae1f4432f89c713a2274c1558c091a82226c5cd8e77192a373c141904f166a2b1c0d8801108220b4c160890e88130d745af8107164601345ae807116aa216416b83c1104217ac3de8b5708120f743e889c713a2274c6048cc5113615445cd8e771b9e1994827840d08222b1c1c98395058214b445e891b08821df21eec04d16ba1ef45ab86ab0dbe0f7476a8ae088830a0c8d78b34887f16a473e440980e22d540268b5d0b3e027c1418b3487cf1104229410787ca21d40268b5d0f7a041c5ab439b975a19521ccc34d06550c960648974811f281418b4071811e01c416bc40916c1023e1cc808f164501c61cd8b5705ae2be40388a1315c101c61cd8b5705ae2be41cc8b23009a2d744278071166a08c43798099158e33c44e38c0907ce0e64591804d16ba213c3f583250fce443c5ac8bf516b502662df8098885f169462d42d7809a2d741cc8b230676213c0388b350cc60d745af87eb12962b1c16b85a5138e1f443de86df085e2d5c34186b488730c2c18381f7228510be0268b5d0dda0f745ab81f715c101c60268b5d0f7601c2209c9590a3510260268b5d0fca0f9a202ccf3018a43b41a8818b05660cac7918f8280e301345ae87bd1d5a01c45ab43ed90fe36ac01443e98ab61c2c3d743db90fe0f6c1d8860f0ab21d6434d842b0f690f6e43f83db07d22e9c3d38da087d3156443f8e5500521eb434643db90fe0a4c40f8e9d174d08761ed821c87cf1eec5af43e586ba2d7a1ccc35d07310f8643f85550ab2003c7f891bb07ca0bc48a543dd809a2d7437986e90dde2cd45ac805d16ad0f5617c836108650f0e09d80fa87332d7c1cc8b57073701343de8b5c87331f9c5ad8fc5073207e430890a087331fac58783ad009a2d7421c830515f20d84570886f1a2a2d6216bcba9181201345ae83d505ad0e263de8b56870f316428d4373838a16fc4298ff11f1d023e0268b5d068a0d1c570808f158d0dc60248d18808703842e18043233d0d7602687bb16b903ee790838e80bb01742328bd080bb1be423286b703e20dc437c920520a63d742e085c308ca222463c80c70ada0174183837506ba059c8b787450ea647dc790845901561fe407d83dd22510dc637c888918f20dc41b9877f116a37944fb800f018e12148f643718df222243a28c790ea611948fb837106e6031c8b7856d0ff2059c790912906420fac4dc808886e71be468043718df22e6423291f70df2222410f82251eba170c0229021018e01ec22a806884d30b542b186b8817709a43ca837315fe0dc456b80bb157a00345828387160e008c57a86eb07122bdc23b859b09922bec5ea88eb12b639ac226922f09b62c021c4c70906e602ec01183011d8a0324036856518ae0cd42d587db108a0d941c48fc325a10e2657985eb01760dc41c3802315ea2c1c55e8fa11f9e2bec81481b10b420c8c72f866e8603315c2d5856b06021ada1c3c3871fc62bd21c3c00d160a202457d87ef15f217bc1b98aff0e1221844aa8af717aa3f344bb8379922e0dde00385d886e700340098b0486e3003438b83691f7a388a05dd14f10aa02ea1afcbbb0ad10d763bf8089208a08a402a8ffc86b7119c0ab42e784121bac0c7833d00822494494891517ca2ed41c0837f048a4174096827305cd0c963a98d150dea07e47a8431d9296))))) (q (q (q (ReplayFast.packedGroup 6 0x1b7c384909281bf165c56140238046004c06f800d23ad037e0b180df0021058e029801300da00e43f7800d13023c9464e803d1e16050419a8353017631cc1098fcb22aa1d9412a40df989a32742e88013001a084c06f816282934a4c59340538292004c02980b3193a05f40068213807a3f8c081420f8176024c01c80871a4209e44b483dd1b1635bc560410380da0184792810282fb014c64e80b30046003406f87f302c700e40368981007a058c0434149989a014e006806d00a61fb479240538fda05f40298d6b029105f6029801318a20da403b4053807a02cc009884510c20454029875f00ed014e01e884510c201b4059814923f6045402985910305052601e806d00c2004c4c08039010e02cc04987cf02061fcc00880ed19de0b045908ac1163e1bac2cb88b881db00f404980110026260401c808700da01843e7811501da16443f0870902c503b64f8889b13de35044f582790bde03b47e6823315862ad458f4103930200e4639912f020504564c08039002601b419a836906a601dc63980610207498408a40b390aa05f400680b281af1cac06b87288027004c010409380da083c0068093020608e403b41038206004e006803d06a6004a06fcfe3042601da049c06d001a00f4081809301fe00e45a38061029227ac06f8fe3166e0d4c2cd90de81bf01b401c808701be26020a4c06d168e00e4081809301fe34841a9851e820701b4081806d00422d940a4898105862d1c7928b250072021c0068709007a1f8403085911cee3c2c4f58b3704f227ca161c20f14ca16d403b4149829221846284149a51a01b45a3820f15c6024c5b28149139a2cdc787851901750a5e4ee885b1ee9083e8fd814980da040e00684468127024c0368855159102ce6c885c500da00e425d80c5215e012400d8fb3041d024e0368ac90b8a0dac25d87e10e2a012203bc04900da00e4043800d007a01dc38480b3165246e45b285ab18ae024c19a89811a7e02ec7e58d2b127a2b32059c0770e1216ac644806d020605245718039010e01dc2d5809313020f043848955108a315c19a80bb1f7202cc6df8cae820701dc2d5809313021c244aa884518ae0cd401c806d15b60d4c05d8c73016608240818b2a829301dc3848c5706d600e40438077001a00f42d5809313020f041cb870912aa211462b833500da0c0476280c902922aec0d88aa9128e251457488d1016632241914149801a01dc3848039010e16ac0498981078225544228c57066a01b41a980bb016608247e5915502071d946574077801a475c0068077020631444308981007200f40a487bf220d05264c0804900da24f401c8087007a05243f981638f7e058a0c7c12d0705058e5938b6315ca2b2c5de90c2829300e4043806d22661efc5938ae5159643145b841039876003401e857100da0d4c05d808d130202cc6014077801a00f42b8806d108a3c948dc8c51011a0d4c05d406d8072202403b8845058632f42648e37020616f45948adb163e1f7c19a836b06a602ec6398bb1250e24a40368bb50c123d542358a1a817311dc13840778072021c03b8809130216f465e84c910f238dc3ed87df066a319c1b580bb18e602e408a8d2113d629b430c87a30f7e3ada08ac039010e02ec79c8deb1c4e2f1a05cc87918a238dc2648fb5197a01dc3fd830f022a182405c8a1b08d6475c3fd8039010e1efc5298a5720ea2c9a059c30f016602e489740b39e4a260418780b9001a00e47e5830f00da17ac0598abb061a17d43038f58816700e404383cf01662c9458f8adb0b421bac104818f008232bc494892b0ee21dbc5f28d41048609147278a668167003401e830f0072021c6958ae3052e2cdc7dc92c5088e010449485cd1be102360468149016504562d585691ec2045403641498b5600340498d330e2e294a059c08d247e2b7a046c08d0c32202405985ab178a3fac064846b041208c4430809317ae30ec29b40b380c201da046c077101202345a385ab10121fec0498446811b02cc0468231061e052414280b91581052601c80870fde00446b783a51249023601c8087011a16ac049828522d502ce1188039010e0c3c05c8ac5011a02ca068c1a701a20f34096831b1a4222ca059cb210ff6148a052c0411d2100e60598149014a00e476684dc814b38dc0a4403982c60fec56081490b7a0f9459480a516420e24404898101661fd405d8adb04121fdc008862f1e1e493458f86e500722c9a1fdcfdd02910e260a48fdd029221140b183e5016602947768e370b964a1a0a4c16307ca02cc05280bb029221141c48b2116523c946b58fe301722b6c58f8f0f158105260a48389801a00f405283e50fea1fc423e8bf90dbe1c544c74149814a003401e806102c60f943fa80b301762c8459483890fde05244c091a5163e456c56089eb04f2241a1c4c163164a0f9459480a51642003401e806100220e240b98b1e8713003401e8163164a0f9459487f516563f8c4c083398eca1022153c1d9054d058e0b183ff05863c941f280b3014a02ec006803d10ae46e45a38fe3247e02e459b8ae31e1e2b22161c80900ee212c4c0425d874a25da0b1c00d007a1efc0b14173874a25dc7e641638f86058c3f882d682c701dc0b187f50282008c05987f502c605041ff80bb058647ec05284c906721fdc1ff80b301760f140b989eb1a3a) (q (ReplayFast.packedGroup 6 0x2cc55881b1068636b20c7c1150aee1a841b287350fd6075c27b818f103e17ac1bc846c899f1dac3b687210bba04b40958a5e88db0b5c091835d03ca058a0c7c2d702461fac1ae84f703ae0f940b18391102a3b6c0c781e593d233ba0c7c3c10e761ce409789150b26227c0c781e51061063e391818f137d07964f8889b13d61cec09787390782164c4538921136211b406f919f02aa02cc2678ab103621cbc1a1840f04ea07922c9c9171cd911b648a837f8e721cec450837f07021c9413a8277025a27e4487844f08da23922bbc6a10fca0d921f7c5a90ad10e6e2879007069a21a411e839a82831f940a08493097620d403b8493203e06b439a8e61140606ac37a82511ffa089c91b8e031f3905063f2873502820fbc12880768adf027c2a9c09906e909463c782511bc90fbe3f283ef00ed14f64338c8087df1cd40a0901f0efe06ac6f286f51a9e08943599237001e1114869803b09662fdc7ce42518a7a14c47fe855282831f943f6873507c600bc1f78839107a0fc40a0825106c9050601783f1107a20e41f783e30fca1fb439a814104a306d47ec8de50dea09420a0c14120f9124e017878f035a124c916858e8aa706d437a92370e85131e2638ad28aa314e4274454d86f2264a2a4c3bf025a0e0229bc7670cd11226244826a89ab1e1480343379722040c19b817c85b7258416d894c83271bfc0c94415844a10520e5d2170395114e10784528813212420441a5834a1352296c5d10cc1149e2e886168a4b17443fc45238ba2197200bc5d1002d00562e8801489df174427744ed8ba213b2274c5d109d1051e2e881468a3f174432b4011a25a004209ec13d0021147630180108a37181c00841398272004228cc6050021138e27180108a2b1944008450d8c820042282c63f0021140e31e801089ff17ec00844f98c9a0042270c4e1002113de3f4801089d71fdc00844a18fe6004223ec2e3148505a6375816882431284090419380ce064a20ac4910829009600c8024804f11f401344e7994e1262229c4531e3d13760428d7089b7084c838430186024a2222ac45519810006000899c89ab18c465b44d3866e1e72268c8590d1d11d623a80ec828b219c0a244c980ca385a263d1ad01d913161ab8d76898746840764481888a120225dc1ad204512c62dd8cac89571c3478442f38de60bca217c349085d129e0008a46894b4894843410f8dfe043a251c8691b7108f6433823c893f21ac5f0449b869a4632244c5c32311052e43b814a890b468c076447d8b3a029a23dc6131d9106be0d780de88f3127490f4463a18e03b222cd2b902c511568e8835c88a7406405a44479482029a02fc05f02450a960c882a4888303242bb44398bd20042210c7b30f5e0bc407a43fba3562eba030d1ab00c100360068e46863b003418e43e5801a24ca1eec00d08710e2e006838a8713003489a41ff801a07fa1c1c00d10b900b6006802c86eb0034726436b801a37da1b4c00d0e910d96006929a86b300348db4353801a4732191c00d22c50c36006911a860300345c642ed801a4262161c00d20f50a5e0068f308517003483b4285801a429211cc00d124d08ce00684c6842b00347214213801a287a107c00d13f9075e0068c38830700341ba417d801a2baa0b1c00d16d104be0068a30824700345964115801a2e02081c00d160503d6006888081db00345c340df801a2cfa05dc00d0b9d02d60068b4e8167003456840a9801a2dea053c00d16e5024e006871c808700344fe8043214902360068fe516064b4c5964087801a1fbc008838b170e37342ec4077801a422a030c0b5015501465b59161024500f6509908880731dfc32d4021801a28c458c8b81025e04ac169401b801a23bc5964013801a2d3c7618d06801b006c1b28021001a11f48eb801b050a003423e8c5300ee006c028859117f21b7c7ee800d007a0a1403083650042004c24e8cdd10f635ac23e803901760a5c38881fd146d00e6009801b050a3f74006849d19ba21ec6b5847d00720c3c26a407780360d940108013093a337443d8d6b17f211f41428fdd0f3602ec03b80a71596085457240778036004c24e8cdd050a3f745fc887b1ad61e6c05d8365004201da011c9ff103d004e00d849b00262ccc142801a8027006c00980231fba2cda011c49b0035004e00d849b001a295c00d8dfd003625b400d849b0176023456e80231586035419e80870022288c4bf892d063608240098b3a810f00e404387ef001a260401e884903ad023642f801a80ef02345a5406d86f2250a011c59301bd006e05980231936006a011c01b004601b403b800d186e16448fd818280ef22fc00d40538fde004200dc0230026024c006803d00ee006c3f78053015203b41458b2881db01b404980130046003401e807700a602ec00d87ef002217bc030808d041e26141bb40a990ae4a1a029c013004601dc006803d00361fbc430806d0a3231ac2c883588037003401e806d0026008c03b806100a6024c01c808713023c9408190bb022a1f3c4f589f11a3a226c8aa81631912164400d8c3b0ba602a4903847715862ad456e401b8026014c011800d007a01dc4c0806d1e4a040c01c8061217627ac68e89f1113645540b180870f9e1d9407686c50f7e07f44638be71d9e1e9407a8c4711323bbc00d82ed1f6642b427585e882c7) (ReplayFast.packedGroup 6 0x2408a808f00220b5c10a80a900a6029c0b1812f0e6a1f94076873f0e7a17bc00387fd100a099c0be8d1701be1bac04387f100c20d740598213008205e44c2890512be34747d2905d021a03640a8806c821b037c0be804101521bac1ff80530c321884086807302062484104833d1d2105e63f8835d01be05f400383ff0152014c09783770bbe186430e812b021a22840818a0705cd021e0298163016a021c0bc8fcc821b46ec26a800f1e0603cc115810d0b1d05461c681a7115504ce096826e80130854054801105ae014c04780a702c61cd43f280ed0bde002405a838b02c60ddc4c282791f9a345c06f400980220b5c029808f014e1f940768115042a02a4030800901c71fc41ae406d8bb239e43374061a092117c0304009800e15c40b185ef07ca048c097873501661174036855d061e284c0be815101be04cc02086210c3a038c1de88af115623241c680090256233c48b85de81c706c440287c1081a0e344a288c5053501b609180b3036217bc097810307760234695894500da1f0469086210c3a0e3407188aa80c316b48248f7d0a22149c878816703e20182128c307061607dc0c1403b80760cca10ac08f014e004416b8735028206ce0da86f51c3606ac3bf86b303e241141148de504a249cc3d984b31c05063e37a90bf0d6504de0fc8e1a80633bdc8fc80f309350046410808f014e058c08a8735042a00c4076828b026e0d7400880a9001a345c0d980df0dbe1c340c7817d016a3da4081834d0a4a37140ecc41d08ce1474957836d110d06ce0548d1701be099c0be86eb1aa6371419a81b3069a040a0d9c3cf1a91063e05487610dd604fe133817c80232a8403f8e1b03e21bd41558aa106ba0a2c4108163002202d46a9923700f63fc46e2916d1ef60cd40598a710205004637a82ab0d66063c368813f0a4a00420c7c05d0dea285470182ab1dee0f0c05e8d52827f1bd436880f1010202ac2b18525031e162209bc031042a023c05388210e6a0ce402e8aa10dea386c1cf82ab0366285410e8e03053e04dc210813f0da104de70d86f503de076493c8069026e0e3a210cef7078604fe040813f054e0e3a1e1c9b90842407214fc6f5053e12ac6b483c283673634012c05d15421bd415580250dea1acc70d805d036500961cf8e1b0dea0f642168025054e0e3c09f813b13724a140348de50a62016219cc031022a0ce427544f98412473a19cc0a9051603b419c81628557117c35940318fd6085404780a7055600c220bc0b50dbe00fa155c11505560d743fd808f014e058c0978735082e13dc14ac29513d2095a20bc8450b250a5630f80070eca245c4d883771cda1cbc280829500b50aae047865f014d00c601880a8853f1bec9234215811e029c08a816302460f9427c80ed053e02cc15580a9042a27ac4f48279122e075c27b84170bd60dda20bc4171cb2037a20bcfcd209e02d21bfc50100b50aae14f80b309f203b404780a702af01740b680c506b628e40ab865f05aa39fc15581f10d5e105c29f429f89f203b41f2808f014e20840b181150e6a03fc3f5865f06ba0dfc14f80a900ba06d468a8aa10dea07c476d86b31aa61e3422f822f0176060c05e86d0853f029c2ae8123078206c44a38bf5072a27bc14f8d41183d0a7e0978577053e016a2c9c47f18c63b6a2bbc1230782029c097855d00b62ac414a8e6289f3200c04780a70e6a13e42bb80b2842b2fd46cb83c5042915de68b80df10421fec07a812302c605b40ac817d015200343758761016a171c0818323066e352227cc115011e029c39a845d0aba201427c455d81fe048c04683430a2b284c0be44f990421fec07a81590152048c0b181b107ca13e44a3415980ba06d40ac44f98246058c0d883e507820d7427c866f1326245c1bb84ea89f3048c1e0835d02c6187c275445d81fe345c109429b91a200220acce1b15421bd422e41518b52119474092af145e197c0ac80670a4d04ce3758041068606c433789951326266c4688d1d122e226c088823720ba176c2ec829b02a204ca267c35b055511760fc80da80b7016c7a6444b990e01ea0e4c6df0dea07221bfc5911c7a084a11dc4670476360a1b6cbcb08ba138c60b830d1542112c2c18f74839337fc054419384ee00b20c7c51509f2003a047c6a1031e0d9443a8735022a15dc0e483ad103e35e417b85eb0fd60d7427b81d705ae1cec39c8163025e3e3c0118335069a040c1e7808f06f220ca047c3cf05ee21d439a876306fe1ec44928193011d07263508365031e15dc39a83ad05ae02a43f5835d03ae21d408a881f1af2184c17b81c9010602048898c2d24363ac436f855d0e3205f4089849b0205072643a881f1af20bdc30a80a9099e021429a86df06da3e3c0e48cde86db1fac1ae81d70206323c0898437086605f41b681c8899f21d440f8d7905ee18542f580a90fd60d7427b81d7099e040c1bc90cc899f40b47a3418f8d420d940c784f688db0454054800d11ea483a1bcc37913d1063e3508365031e07963f5835c831f058c2bb82d7024607942bb82d702c604bc08a87390e76063c1bfc9170c3e1dac3b68721099e17c4450890f025a17820c7c18f0d420d9440689b1122e24542bb82d702460f040b1861f07ca045439d8739025e20c44f589f11136001c39785d904ea17c42f088a706f624841bf80df233e))) (q (ReplayFast.packedGroup 6 0x9bc25281ef0f421492047c08f06c90a4e1a88fee851308cc16b8555010613fc389826f1c1e169c6ec426f81be02d478c862f13d609e42a989f282c3002409b8555010a00a4025873500a6219c3f28f330f0a0d9464087b50f5e0fa437a870d0b62019c15681cb190e12642778542826f00a402580090e6a04dc33d86770cf213fc30586091f420d94276871301be09bc149828902c23cca144c0b50c3214b4119828885271bd48fa8e1a85130b5c08a80a9001a444c6cb87af13d61b7c751426f8c32045432292250c8e0b5c11982eb047e1ed43dc80a9001a0b6416e86df1b2e27ac68e86c308d6379c2c590c901e1091612086b8826f00a402580090e6a13fc305860d0c123e841b28713026e169c817818d045608fe37a86d08457125c0fc8c86843b00bc3f141378e26039c04c80b501be02cc1ba821d05ae08cc317882b13d609e47c981370151087601790170efe12ac054817d08ee010444b86eb135614bc0fc8e2d0959039e3b1806f001a0b5c017901680df205c8698de480530024014860b06ca012c3068609083900a6037800900961cd410e802907be40b420c84230aaa33a485983650a76152c1154029801208740df81c310fe01bc7ab80df022a1cd407387e500520ebc40f83db05ae13dc2ac842b1372142c3dc80a90b22169c20b4215807e02d2073c009043a06fc43f806f1eae1cd41b2821501ce169c2c38695182e155424b40e781ce002410e81bf10fe012c11f800f05e20d34219423f81ce1cd40048365043a06fc10a806f10fe3a9c0258085069a426c1ea8f7b048207c42578330843b01bc004804b0e6a0fb41b280e710fe1a6c2aa902d0ab210dc178822a838b12f429d851681cf00241d68ff107560ea41b28609047501be004804b0e6a01bc1b2887f01ce48941ef82f1190609bc014881f0ab21ee4888821d01260cac2d784271e85039e3f284f710fe09142aa854105262372037c00900961cd4073823f038a3cf403741c58fca21fc91283df05e209bc014881f0ab2071410e85810656109c75a426f8cfa205421b423f90fe156c3858bcb0f7215ec014406f90fe13dc05a806f0fca18641ba823f04fe0916816852d037e31c2073c009009608f407682450dbe1bd405482d70c32045407381fd0ffa34ea073c04b048a1b7c38586f501521c3402480e707be0e62073c11501be002443f804b0e6a3ccc91282d7016a039c00785550a0a1504758803f1f4216446da837481cf143401f859106ea0d5c073424580961cd4004887f04fe0914137800f05e20a843dc427f8aaa15043d7426f822a02a443f80830102192c286864722260b5c05a8f1107d205f406f86eb007e13141ba42459a1231840ce8c2e847f1b7c37a870b015237cc06f422b845608fc816422b8456003c11fc5551d3a1072115c87f037e31ba0e2c55910fe0cb41998425084e08740e2869a843b0bc416e87b4842b1bd468441c58ab22f043da85330dea1e4a0dbc041067a09120adc70d039205f2086c4491ce501be3f282d70ec6003437a8e548097040c0048115025e1cd408680df042a01bc091813f01da056c55086f51c3606d41558d53246e07c40be833700f6053404d871b07ba400451480b506ea3dbc05988c101aa0d7402080b10776012a0adc1150e6a0024081821500de04fc0768123021a037c0ad835d072e000c08183bb015205f419b83590dd608244928bb9122a439a0adc0a90246037c081800302fa0cdc37582090fe202a408182d7064600345dc413f82461f943058ce90fd60b5c27b835d034e0b342b3406f842a002409f806f00ca019c6dd406f827e1cd410a806f0e8e15aa09fc735042a01bc40b810d01be040c00485a70b7e02d405980a91e1e04fa037c215021a002408a873508ce2a8c076873f0e7a01bc7f8856308ce037c34085bf0166169c05a855f0ac616442338103025e1abc0ad82f905ee05f4034833d008205340e18175114223b40db82d704563c3c05441b7829a1abc08180d507fe198c11f8d0902ee04e40db8d0482b703542c8887f0a6a1ec43dc89e50cfe1a4c21b843b06a6087416f833505ae0d740079123032e24ac3a5843880df0854233800910fe043439a815b00de0b5c1378ef9093e071400786af0f0e1ec2137c87f05ee0bc47d080691e66070c34c41c590fe3be424f8353001e3de421b88430d0e43f2037c46704de02a443f80df02060454410800d047e0a240be86eb041237fc4d68bb5125a27b435a829b067201a415c806f0aca1a02037c87f053e06fc0e280b3067a01d41ae827f00de003c3cc85330d290ce60e1860d053f10dc34c83b919650a6e43f82f70f5a3e846c181c30d3d0a2643f82890e1a0be4788804724360b74132423f9042119c43f86af047e0be478884ab24360b7c6d0423f8d5e077c41080a908ce117c43f8103022a05f437582091bfe26b4456823f0f62486c16f84370386354a11fc2e105ee08fc0348335045d09be22f86f51c3609bc3068d5284df34240df808110fe1a6434f8e2524121e7c17c9005131a1b6a0adc15b042908ae37a8fc8842b002439a836519d20eb40bcc7eb06ba13dc3f282d719d2040c0918179034f16442d385bf016a42d405941798c1621cc2b480c502a3132476d410d80121cd42dd808f06ca182c67491250acd023e389800880232f2c91b8ff48013) (q (ReplayFast.packedGroup 6 0x45210cc3271f3e0fe20e3c217038e27ea0f2c56308b60e1c5158217038f0cbc130819b05a20fe20e2c33506120c1c15983a71db60ed46bc8e7f0ad215b4059845b068605f43518a2b01e247cc0a380aa832f0b5c091857109ee0654142894b06e906564a483c103c9010e19a808d032e41344a581c700860c740ca8123020602d41ae821907761f9416b894909ed06560ca81c484330234064894b07ca0864111c7e505ad08861d98528838b071400d4219866a02340e3819712964134062819503720714081838b0a9e27a448a835d060e08561c88edb1b0e184c094856d08b60c240f480aa838f0e9c77141c5867606f63de8afc83731d340914197866e2e4c0914195811a002c0b6833682c3122c2d787830dfe156c4f392950446132c1fd8044828b141c277413386ba04540048729025e035c01083950701028e06381b50df62f44233845f00d201ec10c80a2818709841318719008d02fe7ef807a810721d420c90e907fa207c88488c280df1e4494b40599b76030c38d404b80f634e4864827d1b7500d62c885a7042900a636e922d19f239a45d140098096002439a802900b200d405f806f026604e2031c867010602142aa8785233a1ed43d781c70e1a018c17d4139a0821c4c2d38751031a305c2c38eb9092e155434b41338272039e2818643244a191c32287130b4e1d442b38c17193e447c110852503e208b2037c7350012012c0148059006a02fc09c80ed022a02a409780b500de186438980df08ee039c16b805310ce1fc43248f3306ba00bc15d8787028a05f437581610e421d9c0ca86c703fa0ccc064857d12ee245c2ec85e10be604ca0cac0b5135623a42b9914d06e9058606f86eb016a11dc6978591080a0dd20a2c70d05de1ec2073c0b501521c4c06f8619027203b408a8123001a212c6cb89eb1a3a225c28a406f806a00240258029017e02a409180e7108a219c16b800d142605f4037835d016a1c4c06f8197112d01be05a80a9173627ac68e889700dd039e39a80bf0006002402587350052016401a80bf027203b40ca81b906ba071416b817d00a602d405481230cc604540b080df031602cc1ba822701ce020c2aa8145037a1a6a113c34300821bac23b88971ec626ac4d68d1d0c6218b429788ad142e09d415f82e3040e238a0e2c0b50152048c006884b173627ac68e91ff02fa225c0b080de837b018c0e341b9816a04e405487f105ae08cc006871301be11dc2758f1913d634740de82a2832b02d409c80a9032a0d743f882d7046600340dc847701be156c1f4869b0d2a444c2e4901a83730d7405a81b9037b1b7c05a87130556037c375817d1ad213ac3178f1913de0dbc2c88e6f06e906e61ae86c3032f2ed44f68f1909d5065605a8139022a02a409186630e26284c8a680df02fa02cc1ba84770dd61574020819500a6065c4218763112e34bc4d589ad0c6218b429788ad09f609d415f9030832f00bc15285552339065609182d704660f0492541618006156c385923724bd04e63f28873103e0b5c00684f702721f9416b812310e61fac1ae83c101521c4c0ca85a702c2410460b8840832b037c05a862f106627ac13c8d1d1f260a8c1ba86df103104e63f282d702461fac1ae83c109ee02a430c883313d609e468e871301be04e405a82a31f261b7c2c8835f06e904e63218194817f1cd4004804b0052016401a8365017e045e2aa808510e6207c3f287eb1db60ecc7778117037a0bec0498533038a1ed208bc555010a0d3c195832d0272486c299824f022d04e61a7855504a6092413f8117a0e61a6c34a811709e902fe39a805906ca0024439881f00961f9401a8029017e003c3c98edb076615643da87af05f6097c1298c1d03360caa05fc081009600241b287e5014e00d4054805900521cd427b81950a5a04e405f86e301bd0656439881f0b4e2a342b3816f02c2327c258855b096e49b20b0c5a710e62c540a8413980120d943f282d709ee00d40068059015202d4296862f017e037c8a68f63016504de05a8f191a3e225a037c71301bd00d609b83650dea48dc11387350012012c014813706ca1bd41378081054e058402c806f0efe205c5508069027206e467b80348273020c4f286d302720fac0ca838e827314942868439027234b40cb8332806b0aac01a406f8dea09bc04080830cb60bec3d887b30ab61a440c6806e84df26e432d8d4f001e155483287b2844f04dc1b287351c3506560ca833282c31cd4004804b005204dc0b08364843f1bd44dc865b1bca353c4e590d3091e400a0b0c6f50e262a841558e1b05663e6c034871b0fa614fc21691ed043e0bec00789b90aaa1eca09bc04b00b200a400487350fca21cc40f808f0fd613dc09b81611db60ecc370855909922a840f781fb05fe15b422d90d303ba0d3c01d81bc83bb003c4dc8e6880771c040408fe105f61ed436781dd23e600ea0fdc30909ea1a6c6de852c83df0ecc17e81ef0e023e0c38881fa83df36247a841619296002209bc5a702ba063400789b9047e089c81982db0d39023e04285550f021ed43d782af0e020bea02cc0090c16058416b8009026e1554014804b0e6a0d941198059015200340f785050c86023c1374059810a1e0437a90470f66016417d41ef82c200a4119836505ae04dc04280830096002439a80a9001a0a2404784ff1f42) (ReplayFast.packedGroup 6 0x8485780c508020d440c584cf1cfe0acc76d80b50202037c14280a706ba058c02181230fca0b5c23684f7023a03247f980fe8043013424e87e505ae058c09180b3036204bc01987eb06ba13dc0eb83c1004202d4107831313d627bc4f880d904f2350444d84fd0c4619cc55880710821008609182d706ba0f0408a8009025e05742d480a9001a42ec2b4841307ae251c93789e913de02b40e78291072a24544d882d3004204cc06588a8809b1f9416b8163024602cc019804d07220e9c1ae8ab11282302467784f6809b084c06f80b3009a029c05c80b501761f9416b816308da048c0d8804300661fac27b835d023a33bc2b480c913d602b47f988d118b605f205cc04d014e1f94021821301be0b5c0b18123016606c401987eb06ba075c1e080b9015a02fc0be804118f6044205fc0ad05ae0454118834f04320cac19780bf1dde2f3406490330216352c85d40b981be0b5c00491690ada0c2c0be844d03be1bc460286a8809b084c06f87e505ae058c09180b30362010c01987eb14261d4c1ae817d03ae010405c8569009a02ea05cc0ad018e04446a988cd0dea024e60490ba809b1f9416b83c103ae13dc509817d0ea6037c0b180b30362002408a812f05aa15b47c486af08be354c05e809b029a08fc054800d128e1bac46f926f053234ec10182d280871f9c11181030246010c3f584f706ba069c69c8ba702f1010e081812302c6010c2f585191f2a187c1bc404382c604540218009014e040c091812f0066013405a838b1b2a224c05989eb13d2348413c891713621fac27b8383233e0d74313857301be324473680d708d63cfc236404d8126058c08a810302460f14004812f0066413c05981b10fd613dc0eb835d14c227ac4f489ef13e234844d88d4111360c6478b840d01920e4c1ca858901ae16444df804c8127058c08a810302460f144108009025e00cc30c882f13d627a44f88d21122e26c444d87eb09ee0d7428f904f016606c478b8ab108220e4c1ca8d9f012a1cb41bd85e080871f9c08a8103024600cc3f2875305ae04fc0b184f713323e540fa817d13d6082468e80a902b6055c0ac818f1aa6060c407822e80671f9405c81050422024c3098043066a1fac019847b008e06541c3816b0eba07dc134419583d2071a0a3c32d19e603cc00789fb070e01ec2b1858318f9045e36f8d8908f1019603286a30ada116c0788a2b015643ac0a34033866a010c05c8105042200cc0498117016e05ae0aa8347003505563de8aca823b0f044a441178c2602ec1298386820b024c309803300860cd485780c5031604140f4856d08b64604055816b023a09340d44105812602e41ad801b068a1ef4572410188c21ea2049c0b900860cd476d818b060e0c14063806903e60842019c60b066a21cc0498edb060e00cc40f40938c1645343f287e709ee21cc021833500ca019c2ac8759099212c440f85a70476024c0fd808f022d024e439881f0fca07bc08b80930f260b746f640938f5e1ed412c80928173010c19a812301720f9406e80b3068605f411681010fca010c19a8123032a02e41f280dd01660d0c0be822d00ca12c40dd80910612182c42284f70ab21d6426484f50b4e158c34d81fb0a72145a048c3e50c1602441c385a7016a037c06e80b30fce029c181856d0a261f9416b84f703de003431780a90dc63d8a06ec60b215e062c2df8091070e3b6a05cc0430246065419a8155019202e4857818b0566037407fcf83065d037605c80c50086062c85782b31af20ed476d840101fe048c0ca815501920c3c11881e9069615b4497845b118a026c05580dd02ee051c27b40b98246010c19a80b3068605f411680b902033b6c061c069018e0c1a05cc3350086048c059834302fa08b46bc80c3060e097c1d380b881870cd4021812301660d0c0be819502aa03247f980c3060a1f9c08081050fd61f94196832f1dde086c12782490aae2212082c065174d040605987eb01731f9405c835c8187010c09180b3068605f41168d79032a0554064833512f2030c2b18ba5070d030e1d3835d06060e4403283350086048c059834302fa06540aa80c91fe608b46bc8101020a1f9416b80b9078211ec05a84b102c60e2c18989ef13e2350444d8673081e151417085170e32030c3d9821b042e14ec03d84e50f2502e60918043032a029c16b83c1038a0b5c06f8043024606540aa80c9068605f47f980a9020a02e427b4195899e02cc1a1817d238e07dc8ff80c71af63b6a0aac1230086065c0aa817d068602cc85780c50316170c1598edb1af245220aac3350086048c0cb87e505ae08b46bc919f04be031c258806908f602d4129820f00f60654271815484bf0c1c892856c832f1f940cb4253842e1c420cbc0a7032e071605a81c509ed0796271807a838b010c06f8123038a03140598047068605f41168d790fd60792116c3b32389079609182d706ba0f0402181c5018a02cc1a1817d018e0cd40f283050fce471405f81e9022a002403483870b4e058c30f822d04320cac7778bcd206608e60068254843307f410c8238845b3fcc19780a903fa08663718d3a83cb048c02181c5018a02cc1a1817d05ae0cd476d830303ca159c2d381630c3e071c03d82191fe60cbc05481fd0dc634ec3f38114843305f416b80f304320cac67981fd0472003c3718d3b03a2)))) (q (q (ReplayFast.packedGroup 6 0x1b428c8085238a057405689c718121fac04982c2810b01b428c800b00b61964063801508f601a4010803321b205743f5880d010a02b44e38c091752040476e408582ba07cc38c82f5020e486c3d88cf50109034e4f489170f7a0ddc30f8b62810b16a403d828f090602140408fa70a461632036c00b00b61964063801508f601a401080330fd613dc03691c502ba02b44e38c09012641e2056cf5f0fa21ef422340938126440c5b3406d818e002c00a8e8108f601a42d4841303da05fc14b8ba70e320bd408381db04fa099425f84b90f663acc2c3405b82a600560058659002a1fac107802100661fec27b80070f7a006c1618a2515962d8c5b8906716922c4c8838d3500e206c406c8313072601b44f485ed1362227c02d89bf0e51028e85d8119228e1a2a027c7bd05862b2c0bd8b48802b182c00585bb01a60f5a005c7e70fca002c32f8d790a32182c0108015018a062c11088250fd6061402781b9177e0832027cc73138e302461a82c2802b002c6bc865f0a32182c2f580210066084c00a830f238a20943e889d11a820614027811b0145013e027818481471fac4e9889b13a233144e38c09104a084c0c282c101462d0c5988ad5163a2a94310861d0301028e4e489170c3e0dda027c7bd02910056005865f1af2005400bc30b03da028a00ac0330042002c30585190cbe00546bc85610fd604140238c2b092201ec0f682970e02079a00ac00b0c1618540e6865f0c2635e428c85eb004200cc28f804f002a1594234801901f2111405683f5002e06844dc80b101361b5436f8155154a006a051c0a3061502c65b6810b164902b663f80a383e60e2200ac0210016182c32f80bb0ad602b43f58014809f084c07f89cf138e27445da80051a82013c04d81d308a5026e30d861f16a5013e73d820a802b1ef4180400b8fce1f9401080330146062c3f584f7002a035c109800b16da2b545a18b31036241e48ff875315de1bcc65489cf13a228846628237085e032405682d51f1215b40ef86af089a117c8048d531c3a39ac46a81fd02420ccc77785228017028c0c580d70426005427b87eb004200cc027875300161f4436f80070d661e346a986b50556158c0f888d501e208fc05584590252187c2f08f652175002e05187eb09ee035c0198021002a013c3a989c71812002c36f86b30f1a354c35a82ab0ac607c446a823f08b2024e30f90ba801713dc010803301461fac00a80d7009e002c4e38c0915e2273c5da875323fe062c04980ad05aa3e242b686af08be354c46a809b029a08fc05890bb117a187c31988ab16ce2b8c82e8b64809f062c109804f0fa2013c0c5821313a2331400f81110035013e36f8825254a0d3c0278117167504464e38c09139e2f94652818b012602b48b4830b03be061467782c1162e2afc585847d1531024e4e88cc5138e302404990bb105e0ee48a8901f0221024e4e38c0915e2274466289cf1442084c30c861f17fa18cc5b38ac916222e6c3b18e7b0eda196c57184db1aaa285a00ac4f70fd6028c0c5802100660dd406b80bb0ad202b40638ba7002a2db456a8b43166206c43de8b7723fe2bbc6548cc7085d00560c58375017615a4063830d0266305c233878d00f613bc36f86f5002a1f443e58093138d04ce1ba813313d6329409fc7d101fe1b7c02788248267445408c411187822c4456c8abf036210ba06bc04d014502fe28484ee81470084019801b022202fc3f5914d008e0dd406b8b0715aa2d0c5a98b1d01aa336c3bc892d16fe274c65482c315de028c12840d7817e035c439847e81af044405f914d06ea1fac63984f7004200cc6748ba70eb21d6c06380ef060e15b418584450306092c12d86d901fe271c6048ba91b0a28cc8ec8968817f044400d802100660a1405f87eb09ee31cc06b82c5104a1f4408ec9c7181241e408ccc3514662d1a06bc0bb021615a45838b6d15aa2d4c58e80ad192d032e3de9094817f04441428021017e3df4062815702da28e41838f8909ee0464055812901962c1c5a18b7f16a62bbc373847717b5032e06b8dd3019504460a98021209e006c01980bf0fd613dc161810b842606146398c350c3e27ac4f489ef06d2234469089171a82007c3de837715962ce457e8149162617b43148d6d1e2e10342088143057a243a082c21301fe271c60482c3020331cc61a8e7b1b0903fe95b87d081af187c065d25913d2245c00385e0817f084c01080330fd631cc3a984f71332094414b80c703be354c36f86f50fa207fc4e38c09175230d496240718782445c1894043818a0402010c7e70042182c0b18123008635e41d9818b016606c408a85190bd61f9416b861f00e2127405f80b5041e34d4337806d132a264426c84d704f230246d1825705920f9a05fc033008600842f5860b0a3235e41d9865f014e062c8e2817d02c6048c05981b10fca0b5c30f807105221fac1ae815d05ae0f0430f81b1022a002409780a9001a095c4d3894724de27bc1ca8d4109e501c60b182130a9a19ba010c021129601c205ccedb0eba318a038c0b30042002408a8043024600cc3f288730fd613dc16b835d078201341c88edb0766204c2ac84c90dc216442d380df016a28cc08e827113d227c4239846f1362226c000840b0e560b84687404d90e633a423f875b174e1d6406380ef061645a449d40218086) (q (ReplayFast.packedGroup 6 0x8ca049c00b1e8902460058a34811f002c5c14089801603d2042c00b1609020e00580ec80ff002c597407780162b4a03ac00b16f901c60058b6a80db002c5c5406580162d0202fc00b16a1016e00583b680af002c576404f80162c6a026c02f0aaa072a01bc5a7002900b60058076804716ec37f855b004600b47d082b705621edc4dc81bf006d00b643f86ff0046156c7248fa080471bfc2dd8057224201144dc810f1b1e006e178800e8017002c00d80230ea6410c46e40238036002c1d680230c1633a41d78ba70eb2031c077893b0615006e3f3800b03121f9427b805b022a029c00482d702c6187c011817d009e040c00583ad0fd60d747c7801b041e084c036815d022602a200dc00b075a013c081802302fa1fac1ae8f8f009a0cd400380b3079e058c30f812f1dd202d403681130152057406f805f003600b4898405f80160eb443a829103c609cc6bc872d103e26cc5d389a1018e32e4354402d8082001c1e780650c3e04bc00d88cf124a27a402f80751bd63c5c419837703fa081410080cd0ec6261c01686dd089e110a00dc0070c3e245c4d883771cda178416585ed003501b637286f10152057406f40658ed6135c60391850e51016e00583ad009e008c3f287eb009a3e3c19a805b0585017e2f885ed0cd6047a02dc185109a187c0de87bd15ca2dc45898447159621bc52e8d1316de27ac5a4815d194a20943e8404f80160d34026c00b075a21d47c78dc5063d010e375803e8047008c026800b02963cf4023804e8047010c3f28022809f002c43a83ad0bf20f5420f8097037e2e9c4618c8e8047002c43a83ad06c217e41ea841f0fd606445d3808300160be443a8719189603841d88022809b010c00583ad0099010e005835500160be443a83ad1f1e01fc3ac802280770d8c0e080c1024d00d622f813c80670b6c1208960804f0d3c63a40218eee022200fc5050f25006e0968280802f30245d48d8513120c5a00ac5030b0d002e3f2800b080e008400b80dd003e21143f381af09ee013476d84c90036045416b80a7002a02a43718034802b008400b801f0016101c0268edb0036024406e88450992156440983b3002a13dc3f5860b0fce023c0fd82ff069e15b47a8845b21a600ec0ee401b8016007c3ea801a8043002c20385bb0c16211418e855b01ed005e3f2801f00160c743f584f7002a017c1ba87d5002d007e00584070c16211405c847e802f040c16b80b306ba42d405a401580160c7420388450b4e05440a9400b8fca006c019802100163b6c30980b9002a010c8278017050a007c01389c7000a30241a883a709ee04741dc804f0136016c5a98e771619016e51180c90659013e5b683c11621009e07f87d10dbe4704412401f80160e9c6398edb0c2600540218021209e005c14280c5017200cc27b82c3023227ac4f48279194a24543e888250f7a0d9c5b18b4915fa2c4c51180c90429005e4a580158fca009c0058edb002a11ec30980b9074e0e44010803300361ef41618acb16c62d240388b12802b006c0058015009e13dc3f38033004e084c0108edb0c2602e409f89d1198a007c4e9889b1a82271c60489c9122a32942b8830f074e0e4400b83b900b62b5458e8b4316da06c42a4806b0302202c1a7814700c901ae2a3861d0ce5016e1dc809322a244041e0901f16222afc22a847d0581005e4e389d31812226c2068017206a2b52027c027042600540058edb0c2602e427883a70722008401980bb070e073c27b806d138e302400280a30e3e013c58f8b3115822c945848b210d1604641e88cb118ee3a14253404f938e001460489c9122e084c035805b016202141e0804f0a56368c58640a3938e001460480ad16622c945908119014632c41dc8324815b271c0028c09039e084c035805b015a02c658e8b4316a62db41de861b20aa32c47428473094d02b61dc808501460f04414897508822c32036c0ff0fa2089436f91b080d7271c4e98c091136016c08c90350819009e00583b30dc200540058edb0c2602e41d38391004200cc3f3887309ee1d642ac84c90b22169c05689c713a6302444d806b00da009a056cedb0ab21d6427b887301fe1f440f7808f104a0d3c0fd406d8816103417081a30f721ed434d85410a5a444c0cf819d19ad01ae3de91070585016e5628abf1bea2b52027c3c9078e0f044878b0d123235740678130804f2cc45198b20802b1f9400a4017986a061200ac00b1db6184c05c8021002a005c23d804e802f005400583a718e63b6c30980b90722008401984f70162009c00b810b0035009e10987d102aa271c6048c3516861344598401796861bb45bb401580160e9c76d86130172008443984f70992169c3de82c3169218bc013400b8fce1f940058021002a03140c585c300da0b145568659002e17ac28c8d7903da15ac22b805b00d646ac48682c31ebe032a035d07901a6046202dc7eb18e5005e00a919f00150056005805b00da196403585191af200542d4856b08ae0c2c00b81ed01e21e242c480ab090e0664291406b80b6002c1f7800b00b601b432c8021006613dc3f583070ad215b425a84c108ae013c8b4907900d6024c60580ac80d733dc53e86d90ec601ac094808513d2245c00387bd20ce1782042cf191056187c5a3406d8c1616ec2b4405b8016008401980c7002a11ec034805b0cb2) (ReplayFast.packedGroup 6 0x1fb40478053009a017c07a82270ec61da43b3802f12b613ec0d2897f0e6d00be029805f00ea03d403b80650b4a1ba43f68bcf000a1b1c056881d03fa080c30c80c9094e0ccc21e802f093215542a18145017e018a048c7bb00a20054023801f005a122404c80ed01ad014602387bb003e01fc03a8015020e01dc016870d14260214082871300ca01441fb805e80a3219c32283f301fd011e3dd801f00fe00543f6808f009e01d4048805307ca01c402380570dd2047c03b80ef020203dc4e789c713a2274c5f28bb5175200146628d41113641746b7802d00a2019402085371f9a08dc0c08187077e381c214829c80a30404077807700e20f9424e870b240a017c30d87370c4609ec028411f8f76011c02b8071003e0f9403a801500a600b408d80650b3e32a44e380051f9a03cc02f411b805a02de3858234808f1eec038801f07ca01fc03a8015020e01dc0778101005a07dc38680b700ca011c3738cf1138e274c5d4889b142604147868092816f1c3403b807f009e014c05b8085240a3cdc02f410782da00b200fc7bb00ea005400f823d010a0dcc03b80a100ae00b438980651e1e0336025805e8143099c016401f87fe1eec03a80150fda023c027805300e2007c03286e70b3e00b4350826700ae041c03b80410142021410480d1023e24a418b80cd0796240c4ae811a823f01042cf86e717ca28845da824305e6044e7d2905d14cd034631080d0819b167c787805f04120104373831706360f2c1e680c9019a044c36389ab135a14bc456811b9f4a090c53382f2822726c448b8007012211ac238858f04ee18640ea872d06ee39b40f0837e814301c42cf80750dce014c03c80dd03fa0282083c0650b3e1b9c0298045010a082408680a180be186c51b404580f22fdc28781fd0192017c07a8ee0803f01c403a8053011601dc016826700ae011400f8085020e41ac02f404d90ce013405040ff8b4e161c69c8c79258503ce030805281db039c2df88670c8a41242c383f3193d039e06290af03160acc80040a390ce19142d388d90b0e028c420819b091a476c10e811281bb21a41f1807917ee0e6c07984a91969028e32285a71406340c2c340158f7601b406e80a300fe013c03a8097005a0054076806501ce021408d805701a6035c26990751a4215c407f846b13d6465c530411b805a03743dd8075002a025c027806d014603b403280e70dce14840b680b900ee45e46c240e79426039c02b40ed80ea0244350870b0e2611940388e710172023c14a825481cf1ba4036809701ce33c4098809900ed039e37480a300fe013c4e789c717ca28845da8c090652047c0738e7719de28cc2e3861901fe161c03b846b0b4a046a00ac7bb00ea0374016801502861b7c37386e900ca015c38992050cea03b20a1c7bb002a021403680dd0146013c03a8097005a128405c808f1b0a21bc12a89eb00ae1cd4652816d056a050a00ac7bb00da0374051807f009e01d404b802d1426015c37484a10172023c5cd924b13d632943e885910cda019407a80150261050e0328cf100ed04fe038861f105627ac65281430fa103763dd802d04ce015c03a80dd00961c4c1b9801b00be019403b8f0f010903763dd802d04ce015c09f806d009e01d405880710c3e037404289c51a46297206ec7bb00da04fc038861f016201d4016826700ae1ba401580dd003e1f4468680ac828703740868100827f1eec027802d00ea099c02b806d006a021443784a1011d04c605889df00e100d609f81310265006e43f834d0542371463c841d08ce1824957856d0a2e01ec26f86b9205a0c0c21a8433037e006a00fc34d1b8a09aa007c87f09fe128401a8c79025a4abc0f884671b062f247f882f7057209f400f8555001e1434705401f90fe3ac400f8694825b00d47a08c790286119c22f86af0259050e27f86b90ada1d1c03d855909c61ab201ac4ff03860eac06381750ada3e2401a413f85420d346e284ff18f2107423392af0a2e07942b64011869a1c2c0084133869a371463c841d08ce147468b830c8097169c69c8dbb00ce10741d481f910fe31e417b8c87057246a4340804b0e8e48945e1856518222de41d0402b84ce0d346e2841d18f2019c23392af110e0aac08584e503a200ac81683988263099c1a68dc518f20762096c07b0d0104361b185ad1e4500562d384ff0ad2159c281818d002a42a421c84a113ca13840864033806642ba073c3d301cd04a632985b706e1049e10b918e824b139c93f802e820f1c2c2d4843f08ca0a0c0b884cd0aae041a090c6551ff90476423811c823f028c519805e823b01b4053884700be01dc54e80848237285c0208207058e1b2208cc5a70ace119c60b87510272190c0058c9f09d21d143bd8733050e447a074c76301d1045e28d851d00d1044e484812481cf18d4417400b8016039a043c00b010d044600583c280c3002c030410f8016131a085c00b0a49041e0058526820b002c72b410180161212028c00b00a100f6005803c81ff002c41f40f9801615fa07bc00b08e903d6005917481e3002c26140ef80164582076c00b029d0386005916481bb002c23140d98016428a06bc00b1ea5034e0059202819f002c8df40cb80163f9a060c00b20dd02e600590d08163002c17640ad80164472053c00b2219028e00591048137002c14540978016))) (q (ReplayFast.packedGroup 6 0x248437580a48053004409740158106004601687bb00520054008805d000601943798056805300b400a80110f7601d4374800300ad00960638f40802b00bc016803f00520144016803f002236341ce805d002a1bd455087f5246e01a402c80c7004a0c2c358856b0ada183405d40298052025c3dd803f0066023c00a802d004e00dc1b587d1138e302400884eb00da01fc0238a11117a274466289cf17ca0174032807700ae010437a8aa1246e3dbc034814d018e1df418580ef03be00f4123805f080628ca014c7bb002a00fc0168027006e0044275805d00da00a41a683d901362a84651403f809e00543dd807700b601fc1a3809700ea01b40168033011e02e4035871300ca33c42d2803f139e271c02f8bb518121b0c415846b0c3240ba035c7bb00da005408080710fa2302c12b405b8f7601d4036801500ee00b40088d8d00ae016c04d801b0e26012c04280651e1e017a02dc7bb002a00b40088d8d006e015c03a806d009e016c0428209006602e406c813f0c5e033202dc04f0f76005401680111b1a00dc036801b027e1fd405c4059873a1bd491b8aa100d2031c7c48c1501fa007c6368f21026a04ec8944051802a004437a8003154248dc0c18f6f018500f62d38d390079000e0fb870d00061aec8bb4047878e02fa019c7f5002100be3f88010802b00443f88015002200b4017803300a200bc3dd806d005a005404b807502360194023805f01ea1664138809901c1011e0178011008e00b2028c045005f1eec0368011005a05b400a802f00ae025c038804f0c3e014403a86f5246e046c03280a30de604c43aa89c705263024070882e80a301c437480b700c2019402f81311a1a3f32027c4eb002100ce01986f5246e03145508f6f07b900ce37a835105263db43aa803304dd011e2d980c5209201642339118808b13fc8a6403387d6465200ace670023005419a801100660844046802d03ee471c8ff80cb02de016c1578127089500ce00a8011020e00ca011c0791b8a107463c8aa108ce0912008c015014200443dd8036802302840118015005a1eec02b804f021203cc04f801100ca1bcc07982e917ee128c02280551e9201d47828de4807b169c6dd4023808e008c01e80148047011c00a80230f76013e02b833f0109008e01180fd0059011e0118015008e0cd401987011b11011e0118015066a37140168aa1083900de02b834900ed008e00a8023006e00f63dd807f0676021201bc023002a00f4019c7bb005f01fc1a28056804700543dd802300ee0d241a08057007a0212011c7bb002a008c042833f0142015a011c3730f76022c01e806500e2167c019818b01823fc40168007015a04cc2338977061a245c5ef40198a0621fc2d384ff006e26a46088c9f0acd005e062830903f2045c028830707563d0200ac0230f7600bc02f8015002e21143bf804700ca166402783e5005a06ac37a8de503fa11ac01c8085012624ac47485731afe186403b83f310864a8c24a8019208900e63bf8039167a139c1f883210629013e01681ab00760894035404780ba00b2017c017004600543bf802f07ca280c01681351bc900be00a802314aa0374035802c8047005c3dd8015012e01b4058802f00be008c0328599005a011c01083730239011e00b80970162006c0164023802e025c058884500460052017c0170162025c00a802d003a042c0238020802f1eec027805f01a601942cc8017002a00b43bf81ab0dea37940fe846b005e02140358093125624b447489d31afe32a403b92a300ad01ae07e803b12c607c463c8755113900be3bf8de50dea017c032859900a6009c0178d4f00ae32a44e3800501f2219c092853c809f00543dd804f002e00b406d806b00ca06ac37a81fd142a029c03780571952271c5d480930076033c642812080df1dfc37a89e71bca06d4506806f18f202f480e40a78efe379437a836b0b3e039446c807080d701940298027035a124c02b894d014e1bcc1b584bb0fa227444e98cc51a82226c03540db802a295400b406b90ce01fc80f8057129a01dc0208571061e01c40778ebb00d603240c0833302ee4052014c06d0052017c2b7862f0fa2271c6048005083620ba014c02700ae019403680a7205600a44f58ca5195204c4094836a80530ee44168c350ec600a403840a7869a30bc1cc894d019207f40788ccd021d005e00a802d003a042c3dd802d01a601b406d80150f76007404280a70042019437a9237154201a4063851b0ada020422f807d002e32144e3828d195207ac02b40db802a00b406980d7803a1bd491b8aa100d2031c28d856d08be01f41128f89190a3f8486440d3805a017400a40bf8eda20b2055c735028206d40d98867059d028e0448f4b01b5024604480da810316447be836a80fb04f40558431087249d42c2819d2509018e1b185bf1e4501462b685690d5e2f2201dc0fd0dea21a40d5802f0452020426e83e118c900c62c8803b06d500865508ff10dea48dc03480c71f1203f4096851b0ada0c1c2b4845f06c604f405d80ab142a160c018401d8dea48dc00e8a850041011e5d081612449008e011807d1cb500be3bf834d17ee401c7fd819d1e0a339a00fca150061005600a87bb00ea013c00f804700a2015c3748091005a1c4c01780d301ae24a45da80a2805f01dc03280410b4a01d4374866300fe) (q (ReplayFast.packedGroup 6 0x18641f94007802200b400086f5246e000c01e80b5000e0014091805d01be009416b80970c5e00240818f6b13d609e4009900101650026003802d00021bd491b80031f4200f40028aa100d2009402e856d08be14fc11291ed043e1d143588c7f0215001e01680010dea48dc0018fa1007a00145508069004a01740228007001a15b422f807d23fa02740c14003802a00440028123000200b455086f5246e01a4012805d02c60f9400480530efe02ac0d585ef1bca11ac0018103001e01843f8800a801f004400a8163016a0e2c142825d0ae5002e059801706b9000e008801508d6058c2f7805d004e105402480b507160a141d28977132615d4001866f01920d4477d400980220054002816302460b5c005810300123e5430f83a513d10026008800500160c8c04482d707ca00040168aa10dea48dc034802500ba146c2b6845f001a045400484eb00fa3e240b284dd08620a3421c81eb24ea03a412a400d800200b43fa801c8017005400882d7000a0f940b18123005a000437a92371542017401380910e8a001c2f7861f02160e94149899301660dac6934007800200b402e84eb01ad00160088001005a2a8437a923700d2009402e80fd00423fc40be80491f123dec018803b02060b5c0028063007a3e840e180b3016a15b40ba80eb08be04ec1ae400580220004016805d0dea00945508ff11f1200ec16b8f7b020648dc03480fd009200c40be8021016245b40598005016a02ec06a80eb0ad225241ae816707721fd407d4005800200b402e86f5004a2a847f88f8900763dec01080fd246e01a450a8c6d003e380c05e81110e8a01640854003802200540b185ef00310006008802d003602d4007800d024602a438980df0002040c00280b3011a3c3c1fb817d0776000a002c0110002040c054801b016a003c016871301be11dc006812300161fc40b6835d20ea05f2001c00306b9000600880150152006c05a800f005a1c4c06f84770016014c331800d02461fb408a800901ce1fc450980b306ea0d740be8227072e1bac0b487630ece1da448a89b1000e1cb41368023142e256c5e780050d8e27cc2bc81fd0c32032400090c9202e10f41dc807b1ab60e02011c015072e152200dc02d0016003c43387f10c8a0034389803d0b4e01343ab858707e608aa007c011002a0034091800b00a602a40b183e50bde00b400780b507160e944bb89931f9a037c05b801980220e2c0b180b3041e349a007c011002a002c016805302c617bc00683e502461fb400480610166003c08180e3002f00548f8917c801f004400a800d0246058c0d8802d0aba002c02985ef07ca02a43f6811500121fc4509835d02fa45f41cb89e113b2278c4da888f1226226c6be8aa71eb6270c2a482e50052004400784d9012a04ac0af8385015e064a007c5df06fa1cb2006c011015200b4133817d001a002c11e8103001e02d400880630e2602cc78780de801f0034025802c801b0044005800d001e00b4133817d0152005c081801500220e2c05a805302c617bc0038377010e261406f8d21016e13e40594017869a008a007c0552375003600a8011015200b4133817d0016037408182090fe20d7402981630bde0ffc3f681150012043418880b301be084c19e80d1001a245c4d88d7d000e177c396837b06fa0b9a006c0410dd60cf4104890312ba26940db81130485002e00a8011002e003c01682d70152000c0be801b012e0064006840902c61c4c06f8137002a004401682d7001e0064006840902c6006c00b8003007a019c1d1875703f231fc14b87470aca002c09c401b802a004400b802d000605f400782d70152399c00c8115001a10240b187130096037c01b80b480331fd400bc01106ba00b416b80a90056005c0918097173627ac6908d1d003600cc00c80b48037004416b83c1006900660088123001e00b416b852102fa0d6400d85a7005e06343bd4017802a0044015800f005a0b5c0548267002e00640be80b5022a10240b1871300c6037c01bc375008500ae008835d001e00b416b80a9001a1d142908d1702fa037c00c8123012e0f0401580b508ee28cc13889eb050a0dd4690809906b100ae00882d7001a0064091802d0a4205f43a2876306ba003c00d85a7007a019c0fc8c87005e0a5c15487331d0600aa017c02d0e8a00f40fc8c871c3e019c2d38d17001e063408c856506160aa42288733005715442c3401b802a00440b180610c3e430c0594019802200b43a28d17001e0b5c0548017016a006400887451a2e037c290817d00c6006c0598f0f020500660088015016a18bc06f817302c5005e008835d001e00b4015804b021a040c0b180b1005e02ca007c4eb00220b5c1ae800f02460f0404b8019016a00b40548017173627ac68e8033006b04540048254806700443a285211a2e05f444b80de802f004416b84a10019003e00882d709420034016826702fa0d74054803502060f3c1048017195e003c04d401780220cd419e80170165006627580110032025c09182d706ba0f042508115001208e200cc011005a099c0be82d7015200d400c810d0206058c05880b30412001c017835d0fea0454004800d0e5226cc68e86c503921bac90280de805f0044016826702fa0cf4054820907fe0b5c1e78317195e24a4690800d0ede1dc45f289eb0e8a3c0468b807301be) (ReplayFast.packedGroup 1 0x88001005a1bd402e8aa1246e009403480050246000c01e8fa1016a001c3bf81ab0fe2219c6f2835d0072040c8008d39010215b405992230902)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2453519 : (runProg 6 (evenMask 217) (s2453519,get4 s2453519 0) p2453519).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1110 := (m.sepC 22 (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1469 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1470 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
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
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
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
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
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
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h58 h90 h106 h120 h123 h125
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u26 := (R u90 Z1269 90)
  have u42 := (R u106 Z2117 106)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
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
  have good : Claims4 f s2453519 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u58 Z3171 58),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z900,Z3903,Z900,Z900⟩,Z1593,Z2359⟩,⟨⟨(R u71 Z311 71),Z3313,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1035,Z3980,Z1035,Z1035⟩,Z1773,Z2467⟩,⟨⟨Z533,Z3508,Z533,Z533⟩,⟨(R u90 Z1309 90),Z4072,(R u90 Z1309 90),(R u90 Z1309 90)⟩,(R u6 Z1925 6),(R u120 Z2680 120)⟩,⟨⟨(R u7 Z697 7),Z3733,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R (R Z1451 u25 25) u61 61),Z4159,(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩,Z2203,(R u120 Z2838 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3211,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z935,Z3923,Z935,Z935⟩,Z1620,Z2386⟩,⟨⟨(R u1 Z379 1),Z3373,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1079,Z4000,Z1079,Z1079⟩,Z1804,Z2541⟩,⟨⟨Z576,Z3550,Z576,Z576⟩,⟨Z1353,Z4092,Z1353,Z1353⟩,(R u7 Z1968 7),Z2703⟩,⟨⟨Z735,Z3778,Z735,Z735⟩,Z1510,Z2241,(R u120 Z2896 120)⟩⟩,⟨⟨⟨Z161,Z3257,Z161,Z161⟩,⟨Z974,Z3942,Z974,Z974⟩,(R u1 Z1653 1),Z2412⟩,⟨⟨(R u90 Z459 90),Z3415,(R u90 Z459 90),(R u90 Z459 90)⟩,⟨(R u7 Z1120 7),Z4019,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1839,Z2613⟩,⟨⟨Z619,Z3614,Z619,Z619⟩,⟨Z1385,Z4111,Z1385,Z1385⟩,(R u71 Z2004 71),(R Z2776 u56 56)⟩,⟨⟨Z777,Z3847,Z777,Z777⟩,Z1538,(R u106 Z2263 106),(R u58 (R (R Z2972 u26 26) u42 42) 58)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u120 Z3295 120),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z998,Z3962,Z998,Z998⟩,(R u106 Z1730 106),Z2434⟩,⟨⟨Z501,Z3458,Z501,Z501⟩,⟨Z1163,Z4039,Z1163,Z1163⟩,Z1880,Z2649⟩,⟨⟨(R u70 Z661 70),Z3656,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R u90 Z1412 90),Z4139,(R u90 Z1412 90),(R u90 Z1412 90)⟩,(R u106 Z2156 106),Z2804⟩,⟨⟨Z846,Z3877,Z846,Z846⟩,Z1566,(R (R Z2302 u41 41) u61 61),(R (R Z3102 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3182 u61 61),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z907,Z3909,Z907,Z907⟩,Z1607,(R u106 Z2366 106)⟩,⟨⟨Z315,Z3320,Z315,Z315⟩,⟨(R Z1051 u69 69),Z3986,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1778,Z2473⟩,⟨⟨Z549,Z3514,Z549,Z549⟩,⟨(R (R u90 (R Z1319 u89 89) 90) u122 122),Z4077,(R (R u90 (R Z1319 u89 89) 90) u122 122),(R (R u90 (R Z1319 u89 89) 90) u122 122)⟩,(R u70 Z1941 70),(R u120 Z2684 120)⟩,⟨⟨(R u7 Z706 7),Z3739,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R u125 Z1458 125),Z4166,(R u125 Z1458 125),(R u125 Z1458 125)⟩,(R (R Z2219 u105 105) u123 123),Z2843⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3231,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z945,Z3927,Z945,Z945⟩,Z1626,Z2390⟩,⟨⟨(R u65 Z405 65),Z3380,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1091 70),Z4004,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1821,(R Z2564 u49 49)⟩,⟨⟨Z580,Z3577,Z580,Z580⟩,⟨(R Z1369 u89 89),Z4096,(R Z1369 u89 89),(R Z1369 u89 89)⟩,(R u7 Z1976 7),(R (R Z2721 u49 49) u61 61)⟩,⟨⟨Z749,Z3789,Z749,Z749⟩,(R u90 Z1518 90),(R u106 Z2251 106),(R u120 Z2902 120)⟩⟩,⟨⟨⟨Z190,Z3267,Z190,Z190⟩,⟨Z978,Z3946,Z978,Z978⟩,(R u65 Z1679 65),Z2416⟩,⟨⟨Z474,Z3425,Z474,Z474⟩,⟨(R u7 Z1130 7),Z4024,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1849,(R Z2619 u59 59)⟩,⟨⟨(R Z631 u69 69),Z3620,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1395,Z4125,Z1395,Z1395⟩,Z2022,(R u120 Z2782 120)⟩,⟨⟨Z787,Z3859,Z787,Z787⟩,Z1544,Z2267,(R u58 Z3065 58)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u120 Z3299 120),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1002,Z3966,Z1002,Z1002⟩,Z1742,Z2445⟩,⟨⟨Z507,Z3467,Z507,Z507⟩,⟨(R Z1187 u56 56),Z4043,(R Z1187 u56 56),(R Z1187 u56 56)⟩,(R Z1900 u69 69),Z2656⟩,⟨⟨(R u70 Z670 70),Z3663,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R u90 Z1416 90),Z4144,(R u90 Z1416 90),(R u90 Z1416 90)⟩,(R (R u106 (R Z2166 u105 105) 106) u122 122),Z2819⟩,⟨⟨(R u90 Z873 90),Z3882,(R u90 Z873 90),(R u90 Z873 90)⟩,Z1571,(R Z2324 u105 105),(R u125 (R u121 Z3137 121) 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u125 Z3192 125),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z916,Z3913,Z916,Z916⟩,Z1612,Z2371⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3328,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1057,Z3990,Z1057,Z1057⟩,Z1786,Z2478⟩,⟨⟨Z553,Z3522,Z553,Z553⟩,⟨Z1328,Z4082,Z1328,Z1328⟩,(R u70 Z1949 70),Z2688⟩,⟨⟨(R u71 Z720 71),Z3758,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1481,Z2223,Z2850⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3236 u59 59),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z951,Z3933,Z951,Z951⟩,Z1634,Z2395⟩,⟨⟨(R (R Z446 u26 26) u42 42),Z3386,(R (R Z446 u26 26) u42 42),(R (R Z446 u26 26) u42 42)⟩,⟨(R u70 Z1099 70),Z4010,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1825,Z2586⟩,⟨⟨(R Z601 u5 5),Z3589,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1373 u123 123),Z4101,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u71 Z1991 71),(R u125 Z2735 125)⟩,⟨⟨Z758,Z3803,Z758,Z758⟩,Z1523,Z2255,(R u120 Z2907 120)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3274,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z982,Z3952,Z982,Z982⟩,Z1699,Z2421⟩,⟨⟨Z480,Z3434,Z480,Z480⟩,⟨(R u71 Z1144 71),Z4029,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1857,Z2630⟩,⟨⟨(R u6 Z638 6),Z3633,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R u90 Z1404 90),Z4130,(R u90 Z1404 90),(R u90 Z1404 90)⟩,(R u120 Z2040 120),Z2786⟩,⟨⟨(R u1 Z795 1),Z3863,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1549,Z2276,(R Z3077 u59 59)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3303,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1009,Z3970,Z1009,Z1009⟩,Z1749,Z2459⟩,⟨⟨Z516,Z3479,Z516,Z516⟩,⟨(R u120 Z1198 120),Z4063,(R u120 Z1198 120),(R u120 Z1198 120)⟩,Z1905,Z2663⟩,⟨⟨(R u70 Z677 70),Z3690,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1420,Z4148,Z1420,Z1420⟩,Z2170,Z2824⟩,⟨⟨(R u90 Z880 90),Z3886,(R u90 Z880 90),(R u90 Z880 90)⟩,Z1579,Z2333,(R u125 (R u121 Z3144 121) 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3199,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z928,Z3919,Z928,Z928⟩,Z1616,Z2382⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3337,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1071 6),Z3996,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1796,Z2484⟩,⟨⟨Z563,Z3543,Z563,Z563⟩,⟨(R (R Z1345 u25 25) u59 59),Z4087,(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,Z1958,(R u120 Z2692 120)⟩,⟨⟨(R u71 Z727 71),Z3763,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1496,Z2231,(R u120 Z2891 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u125 Z3241 125),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z961,Z3937,Z961,Z961⟩,Z1638,Z2401⟩,⟨⟨(R u106 Z451 106),Z3405,(R u106 Z451 106),(R u106 Z451 106)⟩,⟨Z1105,Z4014,Z1105,Z1105⟩,Z1829,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z610,Z3595,Z610,Z610⟩,⟨Z1381,Z4106,Z1381,Z1381⟩,(R u71 Z1999 71),Z2759⟩,⟨⟨Z769,Z3823,Z769,Z769⟩,Z1534,Z2259,(R u120 Z2911 120)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3283,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z990,Z3956,Z990,Z990⟩,Z1722,Z2430⟩,⟨⟨Z490,Z3441,Z490,Z490⟩,⟨(R u71 Z1152 71),Z4034,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1869,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u6 Z650 6),Z3651,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1408,Z4134,Z1408,Z1408⟩,(R u120 Z2051 120),(R u120 Z2793 120)⟩,⟨⟨(R u65 Z824 65),Z3873,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1561,(R (R Z2297 u41 41) u61 61),Z3098⟩⟩,⟨⟨⟨(R u71 Z303 71),(R u120 Z3307 120),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1025 u5 5),Z3976,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1763,Z2463⟩,⟨⟨Z524,Z3500,Z524,Z524⟩,⟨(R u120 Z1207 120),Z4068,(R u120 Z1207 120),(R u120 Z1207 120)⟩,(R u6 Z1915 6),Z2676⟩,⟨⟨(R u7 Z688 7),Z3719,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1431,Z4153,Z1431,Z1431⟩,(R (R Z2194 u41 41) u59 59),(R u120 Z2834 120)⟩,⟨⟨(R u90 Z889 90),Z3899,(R u90 Z889 90),(R u90 Z889 90)⟩,Z1584,(R Z2355 u42 42),(R u125 Z3155 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u58 Z3175 58),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z902,Z3904,Z902,Z902⟩,Z1595,(R u106 Z2360 106)⟩,⟨⟨(R u71 Z312 71),Z3317,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1037,Z3981,Z1037,Z1037⟩,Z1774,Z2468⟩,⟨⟨Z534,Z3509,Z534,Z534⟩,⟨(R u90 Z1312 90),Z4074,(R u90 Z1312 90),(R u90 Z1312 90)⟩,(R u70 Z1935 70),Z2681⟩,⟨⟨(R u7 Z700 7),Z3735,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R Z1452 u61 61),Z4160,(R Z1452 u61 61),(R Z1452 u61 61)⟩,Z2205,(R u120 Z2839 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3219,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z937,Z3924,Z937,Z937⟩,Z1621,Z2387⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3375,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨Z1084,Z4001,Z1084,Z1084⟩,Z1805,(R u58 Z2552 58)⟩,⟨⟨Z577,Z3572,Z577,Z577⟩,⟨Z1354,Z4093,Z1354,Z1354⟩,(R u7 Z1971 7),Z2704⟩,⟨⟨Z739,Z3784,Z739,Z739⟩,(R u90 Z1512 90),Z2242,(R u120 Z2897 120)⟩⟩,⟨⟨⟨Z187,(R Z3262 u123 123),Z187,Z187⟩,⟨Z975,Z3943,Z975,Z975⟩,(R (R Z1661 u41 41) u49 49),Z2413⟩,⟨⟨(R u106 Z460 106),Z3417,(R u106 Z460 106),(R u106 Z460 106)⟩,⟨(R u7 Z1122 7),Z4020,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1841,(R (R Z2615 u49 49) u59 59)⟩,⟨⟨(R Z627 u69 69),Z3615,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1392,Z4112,Z1392,Z1392⟩,Z2005,(R Z2779 u56 56)⟩,⟨⟨Z781,Z3849,Z781,Z781⟩,Z1539,(R u106 Z2264 106),Z3052⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3296,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z999,Z3963,Z999,Z999⟩,Z1731,Z2435⟩,⟨⟨Z503,Z3460,Z503,Z503⟩,⟨Z1168,Z4040,Z1168,Z1168⟩,Z1883,Z2650⟩,⟨⟨(R u70 Z664 70),Z3658,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u90 Z1413 90),Z4140,(R u90 Z1413 90),(R u90 Z1413 90)⟩,(R u106 Z2158 106),Z2806⟩,⟨⟨Z858,Z3879,Z858,Z858⟩,Z1567,(R u125 Z2305 125),(R Z3104 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u125 Z3186 125),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z909,Z3910,Z909,Z909⟩,Z1609,(R u106 Z2367 106)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3321,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1053 u69 69),Z3987,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1780,Z2475⟩,⟨⟨Z550,Z3515,Z550,Z550⟩,⟨(R (R u90 (R Z1320 u89 89) 90) u122 122),Z4078,(R (R u90 (R Z1320 u89 89) 90) u122 122),(R (R u90 (R Z1320 u89 89) 90) u122 122)⟩,(R u70 Z1944 70),(R u120 Z2685 120)⟩,⟨⟨Z709,Z3742,Z709,Z709⟩,⟨(R u125 Z1469 125),Z4167,(R u125 Z1469 125),(R u125 Z1469 125)⟩,(R (R Z2220 u105 105) u123 123),Z2844⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z3232 u59 59) u61 61),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z947,Z3928,Z947,Z947⟩,Z1627,Z2392⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3382,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u70 Z1093 70),Z4005,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1822,Z2579⟩,⟨⟨Z590,Z3578,Z590,Z590⟩,⟨(R (R Z1370 u89 89) u123 123),Z4097,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u7 Z1977 7),(R (R Z2722 u49 49) u61 61)⟩,⟨⟨Z751,Z3791,Z751,Z751⟩,(R u90 Z1519 90),(R u106 Z2252 106),(R u120 Z2903 120)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3268,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z979,Z3949,Z979,Z979⟩,(R (R Z1687 u105 105) u113 113),Z2418⟩,⟨⟨Z475,Z3427,Z475,Z475⟩,⟨Z1132,Z4025,Z1132,Z1132⟩,Z1850,(R (R Z2620 u49 49) u59 59)⟩,⟨⟨(R Z632 u69 69),Z3625,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨(R Z1399 u26 26),Z4126,(R Z1399 u26 26),(R Z1399 u26 26)⟩,(R Z2034 u56 56),(R u120 Z2783 120)⟩,⟨⟨Z789,Z3860,Z789,Z789⟩,Z1545,Z2268,(R u58 Z3066 58)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3300,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1003,Z3967,Z1003,Z1003⟩,Z1746,Z2451⟩,⟨⟨Z510,Z3469,Z510,Z510⟩,⟨(R u120 Z1193 120),Z4045,(R u120 Z1193 120),(R u120 Z1193 120)⟩,(R Z1901 u69 69),Z2657⟩,⟨⟨(R u70 Z673 70),Z3670,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R u90 Z1417 90),Z4145,(R u90 Z1417 90),(R u90 Z1417 90)⟩,(R (R u106 (R Z2167 u105 105) 106) u122 122),Z2820⟩,⟨⟨Z875,Z3883,Z875,Z875⟩,Z1572,Z2329,(R u125 (R u121 Z3138 121) 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u125 Z3193 125),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z921,Z3914,Z921,Z921⟩,Z1613,(R u106 Z2372 106)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3331,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1060 6),Z3991,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1789,Z2479⟩,⟨⟨Z554,Z3530,Z554,Z554⟩,⟨Z1330,Z4083,Z1330,Z1330⟩,(R u70 Z1950 70),Z2689⟩,⟨⟨(R u71 Z721 71),Z3759,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1483,Z2228,Z2858⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3237 u59 59) u61 61),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z957,Z3934,Z957,Z957⟩,Z1635,Z2396⟩,⟨⟨(R (R Z447 u26 26) u42 42),Z3388,(R (R Z447 u26 26) u42 42),(R (R Z447 u26 26) u42 42)⟩,⟨(R u70 Z1100 70),Z4011,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1826,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R Z602 u5 5),Z3591,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R (R Z1374 u89 89) u123 123),Z4103,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u71 Z1993 71),(R Z2749 u113 113)⟩,⟨⟨Z760,Z3805,Z760,Z760⟩,(R u90 Z1525 90),Z2256,(R u120 Z2908 120)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3276,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z984,Z3953,Z984,Z984⟩,(R Z1718 u42 42),Z2425⟩,⟨⟨Z481,Z3436,Z481,Z481⟩,⟨(R u71 Z1146 71),Z4030,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1860,Z2639⟩,⟨⟨(R u6 Z641 6),Z3642,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R u90 Z1405 90),Z4131,(R u90 Z1405 90),(R u90 Z1405 90)⟩,(R u120 Z2043 120),(R u120 Z2790 120)⟩,⟨⟨(R u1 Z804 1),Z3864,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1550,Z2278,Z3095⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R u120 Z3304 120),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1013,Z3973,Z1013,Z1013⟩,Z1751,Z2460⟩,⟨⟨Z519,Z3486,Z519,Z519⟩,⟨Z1200,Z4064,Z1200,Z1200⟩,(R u6 Z1909 6),Z2667⟩,⟨⟨(R u70 Z679 70),Z3696,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1421,Z4150,Z1421,Z1421⟩,(R (R Z2191 u41 41) u59 59),(R Z2830 u56 56)⟩,⟨⟨(R u90 Z882 90),Z3895,(R u90 Z882 90),(R u90 Z882 90)⟩,Z1581,Z2339,(R u125 (R u121 Z3148 121) 125)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3200,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z929,Z3920,Z929,Z929⟩,Z1617,Z2383⟩,⟨⟨Z368,Z3339,Z368,Z368⟩,⟨(R u6 Z1073 6),Z3997,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1798,Z2485⟩,⟨⟨Z565,Z3545,Z565,Z565⟩,⟨(R (R Z1346 u25 25) u59 59),Z4088,(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,(R u7 Z1962 7),Z2693⟩,⟨⟨(R u71 Z729 71),Z3764,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1506 u26 26),Z2232,(R u120 Z2892 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3247,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z970,Z3938,Z970,Z970⟩,Z1639,Z2404⟩,⟨⟨(R u90 Z453 90),Z3408,(R u90 Z453 90),(R u90 Z453 90)⟩,⟨Z1110,Z4015,Z1110,Z1110⟩,Z1836,(R Z2593 u122 122)⟩,⟨⟨Z612,Z3596,Z612,Z612⟩,⟨Z1382,Z4107,Z1382,Z1382⟩,(R u71 Z2000 71),Z2760⟩,⟨⟨Z771,Z3824,Z771,Z771⟩,Z1535,(R u106 Z2260 106),(R u58 (R u57 Z2947 57) 58)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3291,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z992,Z3959,Z992,Z992⟩,(R u106 Z1724 106),Z2431⟩,⟨⟨Z493,Z3443,Z493,Z493⟩,⟨(R u71 Z1153 71),Z4035,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1874 u5 5),(R Z2645 u123 123)⟩,⟨⟨(R u6 Z651 6),Z3652,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1409,Z4135,Z1409,Z1409⟩,(R u120 Z2054 120),(R u120 Z2794 120)⟩,⟨⟨(R u65 Z830 65),Z3874,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1562,(R (R Z2299 u41 41) u61 61),(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 Z308 71),(R u120 Z3308 120),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1027 u5 5),Z3977,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1769,Z2464⟩,⟨⟨Z525,Z3501,Z525,Z525⟩,⟨Z1210,Z4069,Z1210,Z1210⟩,(R u6 Z1918 6),Z2677⟩,⟨⟨(R u7 Z691 7),Z3721,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1436,Z4155,Z1436,Z1436⟩,(R Z2195 u59 59),(R u120 Z2835 120)⟩,⟨⟨Z894,Z3900,Z894,Z894⟩,Z1585,(R u106 Z2356 106),Z3158⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u58 Z3176 58),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z903,Z3905,Z903,Z903⟩,Z1601,(R u106 Z2361 106)⟩,⟨⟨(R u71 Z313 71),Z3318,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1041,Z3982,Z1041,Z1041⟩,Z1775,Z2469⟩,⟨⟨Z537,Z3510,Z537,Z537⟩,⟨(R (R u90 (R Z1317 u89 89) 90) u122 122),Z4075,(R (R u90 (R Z1317 u89 89) 90) u122 122),(R (R u90 (R Z1317 u89 89) 90) u122 122)⟩,(R u70 Z1938 70),Z2682⟩,⟨⟨(R u7 Z703 7),Z3737,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R (R Z1453 u25 25) u61 61),Z4161,(R (R Z1453 u25 25) u61 61),(R (R Z1453 u25 25) u61 61)⟩,Z2214,(R u120 Z2840 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3220,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z939,Z3925,Z939,Z939⟩,Z1624,Z2388⟩,⟨⟨(R u65 Z396 65),Z3376,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1086 70),Z4002,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1806,(R u58 Z2559 58)⟩,⟨⟨Z578,Z3574,Z578,Z578⟩,⟨Z1356,Z4094,Z1356,Z1356⟩,(R u7 Z1973 7),Z2710⟩,⟨⟨Z745,Z3786,Z745,Z745⟩,(R u90 Z1513 90),Z2243,(R u120 Z2899 120)⟩⟩,⟨⟨⟨Z188,Z3264,Z188,Z188⟩,⟨Z976,Z3944,Z976,Z976⟩,(R u65 Z1670 65),Z2414⟩,⟨⟨(R u106 (R u90 Z463 90) 106),Z3422,(R u106 (R u90 Z463 90) 106),(R u106 (R u90 Z463 90) 106)⟩,⟨(R u7 Z1127 7),Z4022,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1847,(R (R Z2616 u49 49) u59 59)⟩,⟨⟨(R Z628 u69 69),Z3616,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1393,Z4123,Z1393,Z1393⟩,Z2011,(R u120 Z2780 120)⟩,⟨⟨Z784,Z3854,Z784,Z784⟩,Z1541,(R u106 Z2265 106),(R u58 Z3063 58)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3297,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1000,Z3964,Z1000,Z1000⟩,(R u106 Z1733 106),Z2439⟩,⟨⟨Z504,Z3462,Z504,Z504⟩,⟨Z1174,Z4041,Z1174,Z1174⟩,Z1884,Z2651⟩,⟨⟨(R u70 Z667 70),Z3660,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u90 Z1414 90),Z4141,(R u90 Z1414 90),(R u90 Z1414 90)⟩,(R u106 Z2161 106),Z2817⟩,⟨⟨(R Z870 u26 26),Z3880,(R Z870 u26 26),(R Z870 u26 26)⟩,Z1569,(R u125 Z2312 125),(R u125 (R u121 Z3132 121) 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u125 Z3187 125),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z911,Z3911,Z911,Z911⟩,Z1610,(R u106 Z2368 106)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3322,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1054 u69 69),Z3988,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1783,Z2476⟩,⟨⟨Z551,Z3517,Z551,Z551⟩,⟨(R (R u90 Z1321 90) u122 122),Z4080,(R (R u90 Z1321 90) u122 122),(R (R u90 Z1321 90) u122 122)⟩,(R u70 Z1946 70),(R u120 Z2686 120)⟩,⟨⟨(R u71 Z714 71),Z3756,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u125 Z1470 125),(R Z2221 u123 123),Z2845⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z3233 u59 59) u61 61),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z949,Z3929,Z949,Z949⟩,Z1628,Z2393⟩,⟨⟨Z421,Z3384,Z421,Z421⟩,⟨(R u70 Z1095 70),Z4006,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1823,Z2580⟩,⟨⟨Z596,Z3579,Z596,Z596⟩,⟨(R (R Z1371 u89 89) u123 123),Z4099,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u7 Z1978 7),(R (R Z2725 u49 49) u61 61)⟩,⟨⟨Z752,Z3792,Z752,Z752⟩,(R u90 Z1520 90),(R u106 Z2253 106),(R u120 Z2904 120)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3270,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z980,Z3950,Z980,Z980⟩,Z1693,Z2419⟩,⟨⟨Z477,Z3432,Z477,Z477⟩,⟨(R u71 Z1139 71),Z4026,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1851,Z2626⟩,⟨⟨Z633,Z3627,Z633,Z633⟩,⟨(R u90 Z1402 90),Z4127,(R u90 Z1402 90),(R u90 Z1402 90)⟩,(R Z2035 u56 56),Z2784⟩,⟨⟨Z791,Z3861,Z791,Z791⟩,Z1546,Z2269,(R u58 Z3067 58)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u120 Z3301 120),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1004,Z3968,Z1004,Z1004⟩,Z1747,Z2456⟩,⟨⟨Z512,Z3470,Z512,Z512⟩,⟨Z1194,Z4046,Z1194,Z1194⟩,(R Z1902 u69 69),Z2661⟩,⟨⟨(R u70 Z674 70),Z3680,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1418,Z4146,Z1418,Z1418⟩,(R (R u106 (R Z2168 u105 105) 106) u122 122),Z2821⟩,⟨⟨(R u90 Z876 90),Z3884,(R u90 Z876 90),(R u90 Z876 90)⟩,Z1573,Z2331,(R u125 (R u121 Z3142 121) 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u125 Z3194 125),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z924,Z3915,Z924,Z924⟩,Z1614,(R u106 Z2374 106)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3333,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1067 6),Z3992,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1794,Z2482⟩,⟨⟨Z556,Z3531,Z556,Z556⟩,⟨Z1339,Z4084,Z1339,Z1339⟩,(R u70 Z1951 70),(R u120 Z2690 120)⟩,⟨⟨(R u71 Z723 71),Z3760,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1484,Z2229,(R u120 Z2887 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u125 Z3239 125),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z958,Z3935,Z958,Z958⟩,Z1636,Z2398⟩,⟨⟨Z448,Z3390,Z448,Z448⟩,⟨(R u70 Z1102 70),Z4012,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1827,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z607,Z3593,Z607,Z607⟩,⟨Z1375,Z4104,Z1375,Z1375⟩,(R u71 Z1994 71),Z2753⟩,⟨⟨Z761,Z3806,Z761,Z761⟩,(R u90 Z1526 90),Z2257,(R u120 Z2909 120)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3277,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z986,Z3954,Z986,Z986⟩,Z1720,Z2427⟩,⟨⟨Z484,Z3437,Z484,Z484⟩,⟨(R u71 Z1148 71),Z4031,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1863,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u6 Z642 6),Z3645,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1406,Z4132,Z1406,Z1406⟩,(R u120 Z2045 120),(R u120 Z2791 120)⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3866,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1552,Z2285,Z3096⟩⟩,⟨⟨⟨(R u71 Z301 71),(R u120 Z3305 120),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1019,Z3974,Z1019,Z1019⟩,Z1752,Z2461⟩,⟨⟨Z521,Z3489,Z521,Z521⟩,⟨(R u120 Z1202 120),Z4065,(R u120 Z1202 120),(R u120 Z1202 120)⟩,(R u6 Z1912 6),(R u120 Z2674 120)⟩,⟨⟨Z682,Z3716,Z682,Z682⟩,⟨Z1426,Z4151,Z1426,Z1426⟩,(R Z2192 u41 41),(R Z2831 u56 56)⟩,⟨⟨Z884,Z3896,Z884,Z884⟩,Z1582,Z2343,(R u125 (R u121 Z3149 121) 125)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3204,Z35,Z35⟩,⟨Z931,Z3921,Z931,Z931⟩,Z1618,Z2384⟩,⟨⟨(R u1 Z370 1),Z3341,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1074 6),Z3998,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1799,Z2486⟩,⟨⟨Z574,Z3546,Z574,Z574⟩,⟨(R Z1347 u59 59),Z4089,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u7 Z1965 7),Z2697⟩,⟨⟨(R u71 Z730 71),Z3775,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u90 Z1508 90),Z2233,(R u120 Z2894 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u125 Z3252 125),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z972,Z3940,Z972,Z972⟩,Z1640,Z2409⟩,⟨⟨(R u106 Z454 106),Z3412,(R u106 Z454 106),(R u106 Z454 106)⟩,⟨(R u7 Z1116 7),Z4017,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1837,Z2594⟩,⟨⟨Z613,Z3602,Z613,Z613⟩,⟨Z1383,Z4108,Z1383,Z1383⟩,(R u71 Z2002 71),Z2761⟩,⟨⟨Z772,Z3825,Z772,Z772⟩,Z1536,(R u106 Z2261 106),(R u58 (R u57 Z2948 57) 58)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u120 Z3292 120),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z993,Z3960,Z993,Z993⟩,Z1725,Z2432⟩,⟨⟨Z495,Z3445,Z495,Z495⟩,⟨(R u71 Z1155 71),Z4036,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1875 u5 5),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u6 Z653 6),Z3653,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1410,Z4137,Z1410,Z1410⟩,Z2059,Z2796⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3875,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1563,(R Z2300 u61 61),(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3309,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1031,Z3978,Z1031,Z1031⟩,Z1770,Z2465⟩,⟨⟨Z526,Z3503,Z526,Z526⟩,⟨(R u90 Z1306 90),Z4070,(R u90 Z1306 90),(R u90 Z1306 90)⟩,(R u6 Z1920 6),(R u120 Z2678 120)⟩,⟨⟨(R u7 Z694 7),Z3722,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1442,Z4156,Z1442,Z1442⟩,(R (R Z2196 u41 41) u59 59),(R u120 Z2836 120)⟩,⟨⟨Z898,Z3901,Z898,Z898⟩,Z1586,Z2357,(R u58 Z3169 58)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u58 Z3177 58),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z905,Z3906,Z905,Z905⟩,Z1602,(R u106 Z2362 106)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3319,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1043,Z3985,Z1043,Z1043⟩,Z1777,Z2470⟩,⟨⟨Z548,Z3512,Z548,Z548⟩,⟨(R (R u90 (R Z1318 u89 89) 90) u122 122),Z4076,(R (R u90 (R Z1318 u89 89) 90) u122 122),(R (R u90 (R Z1318 u89 89) 90) u122 122)⟩,(R u70 Z1940 70),Z2683⟩,⟨⟨(R u7 Z704 7),Z3738,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R (R Z1454 u25 25) u61 61),Z4165,(R (R Z1454 u25 25) u61 61),(R (R Z1454 u25 25) u61 61)⟩,(R (R Z2217 u105 105) u123 123),(R u120 Z2841 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3221,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z942,Z3926,Z942,Z942⟩,Z1625,Z2389⟩,⟨⟨(R u65 Z399 65),Z3378,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1089 70),Z4003,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1820,(R u58 Z2561 58)⟩,⟨⟨Z579,Z3575,Z579,Z579⟩,⟨Z1365,Z4095,Z1365,Z1365⟩,(R u7 Z1974 7),Z2716⟩,⟨⟨Z746,Z3787,Z746,Z746⟩,(R u90 Z1514 90),(R u106 Z2250 106),(R u120 Z2901 120)⟩⟩,⟨⟨⟨Z189,Z3265,Z189,Z189⟩,⟨Z977,Z3945,Z977,Z977⟩,(R u65 Z1673 65),Z2415⟩,⟨⟨(R u106 (R u90 Z466 90) 106),Z3424,(R u106 (R u90 Z466 90) 106),(R u106 (R u90 Z466 90) 106)⟩,⟨(R u7 Z1129 7),Z4023,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1848,(R (R Z2618 u49 49) u59 59)⟩,⟨⟨(R Z630 u69 69),Z3619,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1394,Z4124,Z1394,Z1394⟩,Z2016,(R u120 Z2781 120)⟩,⟨⟨Z786,Z3858,Z786,Z786⟩,Z1543,Z2266,(R u58 Z3064 58)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u120 Z3298 120),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1001,Z3965,Z1001,Z1001⟩,(R u106 Z1736 106),Z2444⟩,⟨⟨Z506,Z3463,Z506,Z506⟩,⟨(R Z1186 u56 56),Z4042,(R Z1186 u56 56),(R Z1186 u56 56)⟩,Z1890,Z2655⟩,⟨⟨(R u70 Z668 70),Z3661,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R u90 Z1415 90),Z4142,(R u90 Z1415 90),(R u90 Z1415 90)⟩,(R (R u106 (R Z2164 u105 105) 106) u122 122),Z2818⟩,⟨⟨Z872,Z3881,Z872,Z872⟩,Z1570,(R u125 Z2318 125),(R u125 (R u121 Z3136 121) 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u125 Z3188 125),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z913,Z3912,Z913,Z913⟩,Z1611,Z2369⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3324,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1056 u69 69),Z3989,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1784,Z2477⟩,⟨⟨Z552,Z3519,Z552,Z552⟩,⟨Z1322,Z4081,Z1322,Z1322⟩,(R u70 Z1947 70),Z2687⟩,⟨⟨(R u71 Z717 71),Z3757,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1475 u89 89),(R (R Z2222 u105 105) u123 123),Z2849⟩⟩,⟨⟨⟨Z88,(R (R Z3234 u59 59) u61 61),Z88,Z88⟩,⟨Z950,Z3930,Z950,Z950⟩,Z1630,Z2394⟩,⟨⟨Z422,Z3385,Z422,Z422⟩,⟨(R u70 Z1097 70),Z4009,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1824,Z2583⟩,⟨⟨Z599,Z3581,Z599,Z599⟩,⟨(R (R Z1372 u89 89) u123 123),Z4100,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,Z1979,(R (R Z2726 u49 49) u61 61)⟩,⟨⟨Z755,Z3801,Z755,Z755⟩,Z1522,Z2254,(R u120 Z2906 120)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3271,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z981,Z3951,Z981,Z981⟩,Z1696,Z2420⟩,⟨⟨Z478,Z3433,Z478,Z478⟩,⟨(R u71 Z1142 71),Z4027,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1852,Z2627⟩,⟨⟨(R u6 Z635 6),Z3632,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R u90 Z1403 90),Z4129,(R u90 Z1403 90),(R u90 Z1403 90)⟩,Z2039,Z2785⟩,⟨⟨Z792,Z3862,Z792,Z792⟩,Z1547,Z2274,(R u58 Z3068 58)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3302,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1008,Z3969,Z1008,Z1008⟩,Z1748,Z2458⟩,⟨⟨Z513,Z3472,Z513,Z513⟩,⟨(R u120 Z1196 120),Z4047,(R u120 Z1196 120),(R u120 Z1196 120)⟩,(R Z1903 u69 69),Z2662⟩,⟨⟨(R u70 Z676 70),Z3689,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1419,Z4147,Z1419,Z1419⟩,(R (R u106 Z2169 106) u122 122),Z2823⟩,⟨⟨Z878,Z3885,Z878,Z878⟩,Z1578,Z2332,(R u125 (R u121 Z3143 121) 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3198,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z926,Z3916,Z926,Z926⟩,Z1615,Z2379⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3335,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1069 6),Z3995,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1795,Z2483⟩,⟨⟨Z560,Z3539,Z560,Z560⟩,⟨(R (R Z1344 u25 25) u59 59),Z4085,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,Z1952,(R u120 Z2691 120)⟩,⟨⟨(R u71 Z726 71),Z3762,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1485,Z2230,(R u120 Z2890 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u125 Z3240 125),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z960,Z3936,Z960,Z960⟩,Z1637,Z2399⟩,⟨⟨(R u90 Z450 90),Z3403,(R u90 Z450 90),(R u90 Z450 90)⟩,⟨(R u70 Z1103 70),Z4013,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1828,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z609,Z3594,Z609,Z609⟩,⟨Z1380,Z4105,Z1380,Z1380⟩,(R u71 Z1997 71),Z2758⟩,⟨⟨Z763,Z3817,Z763,Z763⟩,Z1531,Z2258,(R u120 Z2910 120)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3280,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z988,Z3955,Z988,Z988⟩,(R u106 Z1721 106),Z2429⟩,⟨⟨Z487,Z3439,Z487,Z487⟩,⟨(R u71 Z1150 71),Z4033,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1866,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u6 Z647 6),Z3647,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1407,Z4133,Z1407,Z1407⟩,(R u120 Z2049 120),(R u120 Z2792 120)⟩,⟨⟨(R u65 Z821 65),Z3868,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1553,Z2291,Z3097⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3306,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1022,Z3975,Z1022,Z1022⟩,Z1754,Z2462⟩,⟨⟨Z522,Z3498,Z522,Z522⟩,⟨(R u120 Z1204 120),Z4067,(R u120 Z1204 120),(R u120 Z1204 120)⟩,(R u6 Z1914 6),Z2675⟩,⟨⟨Z686,Z3718,Z686,Z686⟩,⟨Z1428,Z4152,Z1428,Z1428⟩,(R (R Z2193 u41 41) u59 59),(R u120 Z2833 120)⟩,⟨⟨(R u90 Z886 90),Z3897,(R u90 Z886 90),(R u90 Z886 90)⟩,Z1583,Z2345,(R u125 (R u121 Z3150 121) 125)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z3210 u122 122),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z933,Z3922,Z933,Z933⟩,Z1619,Z2385⟩,⟨⟨(R u1 Z373 1),Z3372,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1077 6),Z3999,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1800,Z2487⟩,⟨⟨Z575,Z3548,Z575,Z575⟩,⟨(R (R Z1348 u25 25) u59 59),Z4090,(R (R Z1348 u25 25) u59 59),(R (R Z1348 u25 25) u59 59)⟩,(R u7 Z1967 7),Z2700⟩,⟨⟨(R u71 Z732 71),Z3776,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1509,Z2240,(R u120 Z2895 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u125 Z3253 125),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z973,Z3941,Z973,Z973⟩,(R u1 Z1647 1),Z2410⟩,⟨⟨(R u106 (R u90 Z457 90) 106),Z3413,(R u106 (R u90 Z457 90) 106),(R u106 (R u90 Z457 90) 106)⟩,⟨(R u7 Z1118 7),Z4018,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1838,Z2601⟩,⟨⟨Z618,Z3613,Z618,Z618⟩,⟨Z1384,Z4110,Z1384,Z1384⟩,(R u71 Z2003 71),Z2762⟩,⟨⟨Z775,Z3830,Z775,Z775⟩,Z1537,(R u106 Z2262 106),(R u58 (R u57 Z2951 57) 58)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3294,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z995,Z3961,Z995,Z995⟩,(R u106 Z1727 106),Z2433⟩,⟨⟨Z500,Z3446,Z500,Z500⟩,⟨(R u71 Z1156 71),Z4038,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1879,Z2647⟩,⟨⟨Z656,Z3654,Z656,Z656⟩,⟨Z1411,Z4138,Z1411,Z1411⟩,(R u106 Z2154 106),Z2797⟩,⟨⟨Z845,Z3876,Z845,Z845⟩,Z1565,(R (R Z2301 u41 41) u61 61),(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 Z310 71),(R u120 Z3310 120),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1032,Z3979,Z1032,Z1032⟩,Z1772,Z2466⟩,⟨⟨Z527,Z3505,Z527,Z527⟩,⟨(R u90 Z1307 90),Z4071,(R u90 Z1307 90),(R u90 Z1307 90)⟩,(R u6 Z1921 6),(R u120 Z2679 120)⟩,⟨⟨(R u7 Z695 7),Z3724,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R (R Z1450 u25 25) u61 61),Z4157,(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩,Z2201,(R u120 Z2837 120)⟩,⟨⟨Z899,Z3902,Z899,Z899⟩,Z1587,Z2358,(R u58 Z3170 58)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2453519 ok2453519)
