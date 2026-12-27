import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s2223158 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 110016824868412175078228012) (lf 155653) (lf 155653)) (node (lf 30239724216359) (lf 3359031) (lf 30239724216359) (lf 30239724216359)) (node (lf 1564735) (lf 16107044916) (lf 1564735) (lf 1564735)) (lf 53332287348809)) (node (node (lf 139273) (lf 111225898279995991999184976) (lf 139273) (lf 139273)) (node (lf 129205167038635) (lf 3285391) (lf 129205167038635) (lf 129205167038635)) (node (lf 9445602264933595545776) (lf 14631485526) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 139103053766813)) (node (node (lf 84628054252200188107194376) (lf 2089087) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 106114751783081) (lf 15704342533) (lf 106114751783081) (lf 106114751783081)) (lf 99135754527527676485877768) (lf 8302034753247350751392)) (node (node (lf 86441664369572614550798358) (lf 3195139) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 66524816023593) (lf 14362001425) (lf 66524816023593) (lf 66524816023593)) (lf 100949364644900102929465414) (lf 62129454227497))) (node (node (node (lf 303109) (lf 139104127590605) (lf 303109) (lf 303109)) (node (lf 127005875298467) (lf 3547567) (lf 127005875298467) (lf 127005875298467)) (node (lf 106115691405487) (lf 138550679928886) (lf 106115691405487) (lf 106115691405487)) (lf 123709622509781)) (node (node (lf 12013756563) (lf 141303419314385) (lf 12013756563) (lf 12013756563)) (node (lf 7315234853) (lf 3539321) (lf 7315234853) (lf 7315234853)) (node (lf 1613893) (lf 17047437438) (lf 1613893) (lf 1613893)) (lf 69825498701855)) (node (node (lf 7969714099905612644488) (lf 140203706269886) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12550824083) (lf 11275395112) (lf 12550824083) (lf 12550824083)) (lf 8560226109437932765320) (lf 59930162274341)) (node (node (lf 53330676293663) (lf 3244301) (lf 53330676293663) (lf 53330676293663)) (node (lf 1116994424628641944) (lf 16912449553) (lf 1116994424628641944) (lf 1116994424628641944)) (lf 62127843418185) (lf 136905372803301))) (node (node (node (lf 79790579942186610048679940) (lf 69826438324327) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 92919941079177) (lf 3391829) (lf 92919941079177) (lf 92919941079177)) (node (lf 9371810785588751548590) (lf 116561118134336) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 136904298930377)) (node (node (lf 30238247673875) (lf 1024053) (lf 30238247673875) (lf 30238247673875)) (node (lf 4228259887) (lf 57349) (lf 4228259887) (lf 4228259887)) (node (lf 8412670172896167501956) (lf 136354877866086) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 122610245099679)) (node (node (lf 102815008776339) (lf 70926889525313) (lf 102815008776339) (lf 102815008776339)) (node (lf 101717107957927) (lf 1785991) (lf 101717107957927) (lf 101717107957927)) (lf 1053955576194228418) (lf 1892455)) (node (node (lf 8265006124671624773776) (lf 3490073) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 102816351084699) (lf 128653061865496) (lf 102816351084699) (lf 102816351084699)) (lf 12544200349672429617172) (lf 1925227))) (node (node (node (lf 918828892453732484) (lf 140203773485287) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560118005452542083208) (lf 3473761) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 106115691421857) (lf 126457259802696) (lf 106115691421857) (lf 106115691421857)) (lf 122060489179290)) (node (node (lf 118209782145171) (lf 1153058409375531192) (lf 118209782145171) (lf 118209782145171)) (node (lf 8781505959783715651750) (lf 12885426181) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 127008023060679) (lf 106390194929471084095537184)) (node (node (lf 10537361557) (lf 141304224751857) (lf 10537361557) (lf 10537361557)) (node (lf 31339772813353) (lf 17046757502) (lf 31339772813353) (lf 31339772813353)) (lf 15906513101) (lf 1071984270166999206)) (node (node (lf 15235113123) (lf 3375401) (lf 15235113123) (lf 15235113123)) (node (lf 68723839311925) (lf 128654135607336) (lf 68723839311925) (lf 68723839311925)) (lf 12617996333166656798742) (lf 1071986469458690250)))) (node (node (node (node (lf 1335429) (lf 132507057873101) (lf 1335429) (lf 1335429)) (node (lf 56628540203047) (lf 3506487) (lf 56628540203047) (lf 56628540203047)) (node (lf 69823350956091) (lf 102266795671606) (lf 69823350956091) (lf 69823350956091)) (lf 48934106505241)) (node (node (lf 1187977) (lf 111225898279994892218925104) (lf 1187977) (lf 1187977)) (node (lf 129205167022243) (lf 3441009) (lf 129205167022243) (lf 129205167022243)) (node (lf 9445602263833815416992) (lf 128657222615126) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 139103322218701)) (node (node (lf 101715631349911) (lf 1720445434923302974) (lf 101715631349911) (lf 101715631349911)) (node (lf 132503030833321) (lf 16643981317) (lf 132503030833321) (lf 132503030833321)) (lf 110514274869385) (lf 9445746396616225063072)) (node (node (lf 14966595743) (lf 3326211) (lf 14966595743) (lf 14966595743)) (node (lf 106115288719513) (lf 15033171985) (lf 106115288719513) (lf 106115288719513)) (lf 16040730831) (lf 62129453998121))) (node (node (node (lf 1351813) (lf 8855504637150434525356) (lf 1351813) (lf 1351813)) (node (lf 8486322021408760414342) (lf 3375433) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 106115691372703) (lf 116560715481146) (lf 106115691372703) (lf 106115691372703)) (lf 123709622509769)) (node (node (lf 29139004497941) (lf 8892402629997261095088) (lf 29139004497941) (lf 29139004497941)) (node (lf 12684992683) (lf 3416479) (lf 12684992683) (lf 12684992683)) (node (lf 125907571876035) (lf 131956428636256) (lf 125907571876035) (lf 125907571876035)) (lf 12913288357382309134366)) (node (node (lf 7969822190145161560200) (lf 70927023841377) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 4094074917) (lf 12214919222) (lf 4094074917) (lf 4094074917)) (lf 1663051) (lf 130307497681093)) (node (node (lf 53330676293657) (lf 3162383) (lf 53330676293657) (lf 53330676293657)) (node (lf 1414164371881812010) (lf 92369177608216) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 101553901283135817486237712) (lf 136904835899561))) (node (node (node (lf 7379382255801213173892) (lf 69826438291535) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 101716168335497) (lf 3473751) (lf 101716168335497) (lf 101716168335497)) (node (lf 9371806279240076607646) (lf 125357211287616) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 8265118743802991411352)) (node (node (lf 47832447000599) (lf 2039929) (lf 47832447000599) (lf 47832447000599)) (node (lf 7449468967) (lf 1089553) (lf 7449468967) (lf 7449468967)) (node (lf 47834058006599) (lf 136355146301546) (lf 47834058006599) (lf 47834058006599)) (lf 140202699579551)) (node (node (lf 837756402579759250) (lf 70926620958785) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 101717107859607) (lf 15301927012) (lf 101717107859607) (lf 101717107859607)) (lf 6241755211) (lf 1612345848116068390)) (node (node (lf 2617548835) (lf 3522845) (lf 2617548835) (lf 2617548835)) (node (lf 846779546229620890) (lf 139648178307096) (lf 846779546229620890) (lf 846779546229620890)) (lf 121510330671253) (lf 1630363545496281162))) (node (node (node (lf 9961593105864873607174) (lf 140203773485231) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 32438747504683) (lf 3359079) (lf 32438747504683) (lf 32438747504683)) (node (lf 141300197744825) (lf 138551887888456) (lf 141300197744825) (lf 141300197744825)) (lf 53332555767837)) (node (node (lf 7896026202252887867526) (lf 8389369917) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 62125695688745) (lf 14227767301) (lf 62125695688745) (lf 62125695688745)) (lf 127008023109831) (lf 123710025212121)) (node (node (lf 12684894365) (lf 141304224686273) (lf 12684894365) (lf 12684894365)) (node (lf 35737953558553) (lf 11275477032) (lf 35737953558553) (lf 35737953558553)) (lf 8707854109071898132676) (lf 1908841)) (node (node (lf 88255274378863047984037892) (lf 3506473) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115557187757) (lf 139649252048936) (lf 106115557187757) (lf 106115557187757)) (lf 119311441649815) (lf 1071985919098699946)))) (node (node (node (node (lf 1597575) (lf 130307900350637) (lf 1597575) (lf 1597575)) (node (lf 96218610196643) (lf 3277117) (lf 96218610196643) (lf 96218610196643)) (node (lf 69823350956079) (lf 117659958689846) (lf 69823350956079) (lf 69823350956079)) (lf 53332287332377)) (node (node (lf 1204243) (lf 132507192107185) (lf 1204243) (lf 1204243)) (node (lf 1053944578930204834) (lf 3539313) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 5033746499) (lf 139652339056726) (lf 5033746499) (lf 5033746499)) (lf 8265136760400524181660)) (node (node (lf 88520954912905) (lf 141304358887647) (lf 88520954912905) (lf 88520954912905)) (node (lf 8855234388183685070992) (lf 17046683653) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 119311039013061) (lf 15369789603)) (node (node (lf 12819095703) (lf 3482023) (lf 12819095703) (lf 12819095703)) (node (lf 136901614297241) (lf 15435874321) (lf 136901614297241) (lf 136901614297241)) (lf 14966972615) (lf 128108608659657))) (node (node (node (lf 319495) (lf 62129856929895) (lf 319495) (lf 319495)) (node (lf 26940786663433) (lf 3490121) (lf 26940786663433) (lf 26940786663433)) (node (lf 105015911309487) (lf 125356808634426) (lf 105015911309487) (lf 105015911309487)) (lf 119311441666201)) (node (node (lf 117108525670547) (lf 1859763) (lf 117108525670547) (lf 117108525670547)) (node (lf 15906250925) (lf 3539325) (lf 15906250925) (lf 15906250925)) (node (lf 117111747322053) (lf 126459138850916) (lf 117111747322053) (lf 117111747322053)) (lf 123710025195679)) (node (node (lf 32437673615379) (lf 70927023808577) (lf 32437673615379) (lf 32437673615379)) (node (lf 34638307581975) (lf 12886007872) (lf 34638307581975) (lf 34638307581975)) (lf 120410416455883) (lf 130307766132901)) (node (node (lf 123705863954585) (lf 3293455) (lf 123705863954585) (lf 123705863954585)) (node (lf 105016045559979) (lf 105563317338136) (lf 105016045559979) (lf 105016045559979)) (lf 132506252353741) (lf 132506789159081))) (node (node (node (lf 630801) (lf 140203907735787) (lf 630801) (lf 630801)) (node (lf 128105521160357) (lf 3277149) (lf 128105521160357) (lf 128105521160357)) (node (lf 35738356162593) (lf 136352327729216) (lf 35738356162593) (lf 35738356162593)) (lf 122610379350171)) (node (node (lf 84023517546408279781031942) (lf 141303956185305) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12819243183) (lf 11274616837) (lf 12819243183) (lf 12819243183)) (node (lf 56630687883331) (lf 138554572243056) (lf 56630687883331) (lf 56630687883331)) (lf 9371954918371161129118)) (node (node (lf 4093878299) (lf 141304359002337) (lf 4093878299) (lf 4093878299)) (node (lf 105015642742935) (lf 15704580202) (lf 105015642742935) (lf 105015642742935)) (lf 7315497029) (lf 128108608643271)) (node (node (lf 11208532131) (lf 3391779) (lf 11208532131) (lf 11208532131)) (node (lf 35738222026797) (lf 105564391079976) (lf 35738222026797) (lf 35738222026797)) (lf 118761551593620) (lf 1630363545428901930))) (node (node (node (lf 1302663) (lf 9372026984762366017710) (lf 1302663) (lf 1302663)) (node (lf 58827831861283) (lf 3506535) (lf 58827831861283) (lf 58827831861283)) (node (lf 106115557171377) (lf 123159530176596) (lf 106115557171377) (lf 106115557171377)) (lf 123709890978005)) (node (node (lf 18143619768329) (lf 141304224653501) (lf 18143619768329) (lf 18143619768329)) (node (lf 62126769446957) (lf 1785861) (lf 62126769446957) (lf 62126769446957)) (lf 8486466157489772093574) (lf 141302345490649)) (node (node (lf 14832607389) (lf 141303956119745) (lf 14832607389) (lf 14832607389)) (node (lf 66524279136281) (lf 12215001142) (lf 66524279136281) (lf 66524279136281)) (lf 6376005711) (lf 57731273498665)) (node (node (lf 125905692565667) (lf 3326251) (lf 125905692565667) (lf 125905692565667)) (node (lf 139100906021021) (lf 13422362676) (lf 139100906021021) (lf 139100906021021)) (lf 118761685827734) (lf 62129722712141)))) (node (node (node (node (lf 873787397950718084) (lf 132507057823949) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127005338443943) (lf 3440961) (lf 127005338443943) (lf 127005338443943)) (node (lf 69823216705567) (lf 126456051843126) (lf 69823216705567) (lf 69823216705567)) (lf 66526963769417)) (node (node (lf 10403094675) (lf 141303419363505) (lf 10403094675) (lf 10403094675)) (node (lf 7315234859) (lf 3424633) (lf 7315234859) (lf 7315234859)) (node (lf 13624729795) (lf 15705260138) (lf 13624729795) (lf 13624729795)) (lf 53332690001999)) (node (node (lf 119307280490633) (lf 140754603065566) (lf 119307280490633) (lf 119307280490633)) (node (lf 12550856883) (lf 1187975) (lf 12550856883) (lf 12550856883)) (lf 128106595131529) (lf 15772442819)) (node (node (lf 1318945) (lf 3178761) (lf 1318945) (lf 1318945)) (node (lf 136901614182553) (lf 16107044881) (lf 136901614182553) (lf 136901614182553)) (lf 1712209) (lf 132506789404841))) (node (node (node (lf 1368199) (lf 69826572574823) (lf 1368199) (lf 1368199)) (node (lf 89464347826474012186542088) (lf 3342667) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 140200551866527) (lf 136351925076026) (lf 140200551866527) (lf 140200551866527)) (lf 123709622493337)) (node (node (lf 954846693886673028) (lf 991317) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 8707709976289488486564) (lf 3441023) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7822338331541218279556) (lf 138553766936676) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 140202833862863)) (node (node (lf 120407194837147) (lf 70926889590897) (lf 120407194837147) (lf 120407194837147)) (node (lf 1396146674501730326) (lf 14228185172) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 129206509461699) (lf 1062977070778040484)) (node (node (lf 123708011454621) (lf 3375385) (lf 123708011454621) (lf 123708011454621)) (node (lf 103916399583387) (lf 14630977560) (lf 103916399583387) (lf 103916399583387)) (lf 8855446076609906966672) (lf 8855486620552901755048))) (node (node (node (lf 1679505) (lf 132507192058063) (lf 1679505) (lf 1679505)) (node (lf 128104984289417) (lf 3342687) (lf 128104984289417) (lf 128104984289417)) (node (lf 96718788228421268288176160) (lf 117661166649416) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 999920078253801626)) (node (node (lf 118208171548823) (lf 140754200363224) (lf 118208171548823) (lf 118208171548823)) (node (lf 16040452267) (lf 12214255621) (lf 16040452267) (lf 16040452267)) (node (lf 118210990497987) (lf 139654889193596) (lf 118210990497987) (lf 118210990497987)) (lf 53332690051105)) (node (node (lf 4093878293) (lf 141304358969537) (lf 4093878293) (lf 4093878293)) (node (lf 855785096552431766) (lf 16644104312) (lf 855785096552431766) (lf 855785096552431766)) (lf 14832738507) (lf 128108608413863)) (node (node (lf 11476983971) (lf 3162407) (lf 11476983971) (lf 11476983971)) (node (lf 33539064504349) (lf 14631108648) (lf 33539064504349) (lf 33539064504349)) (lf 48934106488855) (lf 130307900137643))) (node (node (node (lf 1695903) (lf 9372022478413690945710) (lf 1695903) (lf 1695903)) (node (lf 102816082665643) (lf 3441003) (lf 102816082665643) (lf 102816082665643)) (node (lf 141300197728417) (lf 131955623329876) (lf 141300197728417) (lf 141300197728417)) (lf 121510733455565)) (node (node (lf 48932092846103) (lf 140754468831420) (lf 48932092846103) (lf 48932092846103)) (node (lf 91882494649641645356941328) (lf 15301640197) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 57729259986953) (lf 123709890961569)) (node (node (lf 6375612447) (lf 9482770504547611443392) (lf 6375612447) (lf 6375612447)) (node (lf 31339638497305) (lf 13422362641) (lf 31339638497305) (lf 31339638497305)) (lf 7449731147) (lf 66527500755017)) (node (node (lf 1026915284114751620) (lf 3375413) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1135012671898730668) (lf 15033172020) (lf 1135012671898730668) (lf 1135012671898730668)) (lf 53332287348821) (lf 68727060930661))))) (node (node (node (node (node (lf 286725) (lf 110016824881924623227781164) (lf 286725) (lf 286725)) (node (lf 56628003282983) (lf 3408183) (lf 56628003282983) (lf 56628003282983)) (node (lf 35738356244535) (lf 16643981364) (lf 35738356244535) (lf 35738356244535)) (lf 66526963769431)) (node (node (lf 270353) (lf 111225898279995991999184944) (lf 270353) (lf 270353)) (node (lf 102816082649251) (lf 3309935) (lf 102816082649251) (lf 102816082649251)) (node (lf 9445602264933595545760) (lf 123159664394326) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 123709890928845)) (node (node (lf 88520954929301) (lf 69826438225983) (lf 88520954929301) (lf 88520954929301)) (node (lf 132503030849705) (lf 15704563818) (lf 132503030849705) (lf 132503030849705)) (lf 99135754527527676485861384) (lf 9445746397716005191840)) (node (node (lf 10805829787) (lf 3219847) (lf 10805829787) (lf 10805829787)) (node (lf 66524816023577) (lf 14362484822) (lf 66524816023577) (lf 66524816023577)) (lf 14027448523) (lf 57731139051561))) (node (node (node (lf 565253) (lf 139104127590573) (lf 565253) (lf 565253)) (node (lf 127005875364007) (lf 3178821) (lf 127005875364007) (lf 127005875364007)) (node (lf 106115691405471) (lf 139650191573046) (lf 106115691405471) (lf 106115691405471)) (lf 119311441764553)) (node (node (lf 801725406134829203) (lf 141303419314353) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 7315365933) (lf 3187075) (lf 7315365933) (lf 7315365933)) (node (lf 55531042054213) (lf 125359358771296) (lf 55531042054213) (lf 55531042054213)) (lf 69825364418639)) (node (node (lf 7969822190145161576596) (lf 2105473) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 837769598262853778) (lf 425991) (lf 837769598262853778) (lf 837769598262853778)) (lf 8560262138234951729288) (lf 130307766132963)) (node (node (lf 35736342732825) (lf 3260685) (lf 35736342732825) (lf 35736342732825)) (node (lf 1116998273120665752) (lf 16912621692) (lf 1116998273120665752) (lf 1116998273120665752)) (lf 62128917192781) (lf 132506789388489))) (node (node (node (lf 79791760533807327459983364) (lf 61030076833871) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 128104447402149) (lf 3424597) (lf 128104447402149) (lf 128104447402149)) (node (lf 9371810785588751548574) (lf 117660629778496) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 123709622395033)) (node (node (lf 47830433718291) (lf 827477) (lf 47830433718291) (lf 47830433718291)) (node (lf 7449485359) (lf 1105925) (lf 7449485359) (lf 7449485359)) (node (lf 1630279) (lf 138553901154406) (lf 1630279) (lf 1630279)) (lf 140202699612367)) (node (node (lf 120407194820755) (lf 70926889394241) (lf 120407194820755) (lf 120407194820755)) (node (lf 101717107957911) (lf 15033171975) (lf 101717107957911) (lf 101717107957911)) (lf 1053962173263995074) (lf 61029808136231)) (node (node (lf 8265006124671624741008) (lf 3522841) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 855787295844221098) (lf 131951596797976) (lf 855787295844221098) (lf 855787295844221098)) (lf 121510599237829) (lf 61030211084331))) (node (node (node (lf 253969) (lf 131407411994831) (lf 253969) (lf 253969)) (node (lf 8560118009301034123400) (lf 3490145) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 141300197744829) (lf 128656283091016) (lf 141300197744829) (lf 141300197744829)) (lf 1810525)) (node (node (lf 118209782210711) (lf 1153058409375531192) (lf 118209782210711) (lf 118209782210711)) (node (lf 1450033) (lf 12885991488) (lf 1450033) (lf 1450033)) (lf 118211393151171) (lf 106390194929471084095471648)) (node (node (lf 12684861595) (lf 141304224751841) (lf 12684861595) (lf 12684861595)) (node (lf 31339772813337) (lf 10200743953) (lf 31339772813337) (lf 31339772813337)) (lf 14832738501) (lf 1044962122311188646)) (node (node (lf 8338730055520019054755) (lf 3408169) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 68723839311917) (lf 131952670539816) (lf 68723839311917) (lf 68723839311917)) (lf 1540282755446259734) (lf 1071986469458690218)))) (node (node (node (node (lf 1597573) (lf 132507057873069) (lf 1597573) (lf 1597573)) (node (lf 88858040197222780681601030) (lf 3522871) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 35738356211759) (lf 105565330604086) (lf 35738356211759) (lf 35738356211759)) (lf 66526426882073)) (node (node (lf 1319057) (lf 132507192107241) (lf 1319057) (lf 1319057)) (node (lf 837765199746654370) (lf 3457393) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 1597507) (lf 131955757547606) (lf 1597507) (lf 1597507)) (lf 139103322218653)) (node (node (lf 101715094462601) (lf 14093889002892771967038) (lf 101715094462601) (lf 101715094462601)) (node (lf 132504104607917) (lf 16644087928) (lf 132504104607917) (lf 132504104607917)) (lf 128107668906183) (lf 15504023779)) (node (node (lf 10671579287) (lf 3350935) (lf 10671579287) (lf 10671579287)) (node (lf 136902151184567) (lf 15033573472) (lf 136902151184567) (lf 136902151184567)) (lf 13893198023) (lf 66527500509225))) (node (node (node (lf 1613957) (lf 9298240007368015970476) (lf 1613957) (lf 1613957)) (node (lf 8486322024707362447494) (lf 3408201) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 140200686117047) (lf 117660227125306) (lf 140200686117047) (lf 140200686117047)) (lf 136904298930391)) (node (node (lf 46732801155093) (lf 9445818464107209818288) (lf 46732801155093) (lf 46732801155093)) (node (lf 15906218155) (lf 3441021) (lf 15906218155) (lf 15906218155)) (node (lf 117111747289283) (lf 136354475212896) (lf 117111747289283) (lf 117111747289283)) (lf 123710025195735)) (node (node (lf 1269787) (lf 70927023841345) (lf 1269787) (lf 1269787)) (node (lf 3557072917) (lf 12482723847) (lf 3557072917) (lf 3557072917)) (lf 1486230763086635074) (lf 130307497681061)) (node (node (lf 87045020344130017658339344) (lf 3211535) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1414164371881811994) (lf 10200973336) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 123709085573321) (lf 128108474212521))) (node (node (node (lf 7379454313395251101828) (lf 69826438291503) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128104447402121) (lf 3490135) (lf 128104447402121) (lf 128104447402121)) (node (lf 1581121) (lf 126456722931776) (lf 1581121) (lf 1581121)) (lf 9150593986187843141784)) (node (node (lf 47830836371475) (lf 8121032793) (lf 47830836371475) (lf 47830836371475)) (node (lf 7449600047) (lf 1187973) (lf 7449600047) (lf 7449600047)) (node (lf 56630151028807) (lf 138554169589866) (lf 56630151028807) (lf 56630151028807)) (lf 9371954918371161194702)) (node (node (lf 981871590655615122) (lf 70926084087873) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 105015642841255) (lf 15435874311) (lf 105015642841255) (lf 105015642841255)) (lf 7315497035) (lf 13208364209916567142438)) (node (node (lf 2885984291) (lf 3522847) (lf 2885984291) (lf 2885984291)) (node (lf 855786745484361882) (lf 11274715176) (lf 855786745484361882) (lf 855786745484361882)) (lf 120960776315076) (lf 1630363545496281130))) (node (node (node (lf 1302673) (lf 140203773452495) (lf 1302673) (lf 1302673)) (node (lf 32438613270563) (lf 3408231) (lf 32438613270563) (lf 32438613270563)) (node (lf 106115691323553) (lf 139651399532616) (lf 106115691323553) (lf 106115691323553)) (lf 68725987057741)) (node (node (lf 7896026205551489900678) (lf 68726792364093) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 62126769446959) (lf 14228168788) (lf 62126769446959) (lf 62126769446959)) (lf 7896134315035445444742) (lf 141302345490653)) (node (node (lf 14832378013) (lf 141304224555201) (lf 14832378013) (lf 14832378013)) (node (lf 66524816023607) (lf 426001) (lf 66524816023607) (lf 66524816023607)) (lf 1695823) (lf 62129454243941)) (node (node (lf 88255274414894044026257412) (lf 3522857) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 106115557187741) (lf 12214255668) (lf 106115557187741) (lf 106115557187741)) (lf 122609976533143) (lf 1941613)))) (node (node (node (node (lf 1335443) (lf 139104127639757) (lf 1335443) (lf 1335443)) (node (lf 100616656707747) (lf 3350935) (lf 100616656707747) (lf 100616656707747)) (node (lf 69823350956063) (lf 14631223350) (lf 69823350956063) (lf 69823350956063)) (lf 66526426865737)) (node (node (lf 1543675923) (lf 141303419363561) (lf 1543675923) (lf 1543675923)) (node (lf 1053944579064422562) (lf 3252619) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 13356277955) (lf 15034171488) (lf 13356277955) (lf 13356277955)) (lf 9298167940976811278492)) (node (node (lf 101715631349909) (lf 141304358887615) (lf 101715631349909) (lf 101715631349909)) (node (lf 8855301943827497320592) (lf 17046741118) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 128107132035269) (lf 15772475619)) (node (node (lf 14966579351) (lf 3514795) (lf 14966579351) (lf 14966579351)) (node (lf 106115288604825) (lf 15436226662) (lf 106115288604825) (lf 106115288604825)) (lf 16040714439) (lf 128108608659625))) (node (node (node (lf 581639) (lf 69826572574827) (lf 581639) (lf 581639)) (node (lf 89462576903014139050622984) (lf 3539273) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 105015911309471) (lf 126456320278586) (lf 105015911309471) (lf 105015911309471)) (lf 136903762043033)) (node (node (lf 117108525703317) (lf 1851570) (lf 117108525703317) (lf 117108525703317)) (node (lf 12684992677) (lf 3359103) (lf 12684992677) (lf 12684992677)) (node (lf 125907840344261) (lf 128658162139236) (lf 125907840344261) (lf 125907840344261)) (lf 123710025162959)) (node (node (lf 1270031589472165906) (lf 70927023743073) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 11437260579666835849238) (lf 13422362631) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 120410282221763) (lf 128108474179749)) (node (node (lf 123708011454623) (lf 3326223) (lf 123708011454623) (lf 123708011454623)) (node (lf 105016045559963) (lf 109961363914776) (lf 105016045559963) (lf 105016045559963)) (lf 132506252353737) (lf 136904835670185))) (node (node (node (lf 9887797121271134814212) (lf 132507192090831) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128104447385737) (lf 3342685) (lf 128104447385737) (lf 128104447385737)) (node (lf 35737953509409) (lf 138551351017536) (lf 35737953509409) (lf 35737953509409)) (lf 121510733373595)) (node (node (lf 100615582834835) (lf 141303956185273) (lf 100615582834835) (lf 100615582834835)) (node (lf 16040468655) (lf 11275378728) (lf 16040468655) (lf 16040468655)) (node (lf 56630687948871) (lf 139654083887216) (lf 56630687948871) (lf 56630687948871)) (lf 9371954918370892693662)) (node (node (lf 6241361947) (lf 141304359002305) (lf 6241361947) (lf 6241361947)) (node (lf 855785096552530086) (lf 16107044871) (lf 855785096552530086) (lf 855785096552530086)) (lf 7315628109) (lf 128108608643239)) (node (node (lf 11476967587) (lf 3457315) (lf 11476967587) (lf 11476967587)) (node (lf 35738222026781) (lf 109962437656616) (lf 35738222026781) (lf 35738222026781)) (lf 120960574849172) (lf 131407546245323))) (node (node (node (lf 1433735) (lf 8855513644349823500462) (lf 1433735) (lf 1433735)) (node (lf 10994520702001000833058) (lf 3539303) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 106115557171361) (lf 125358553464916) (lf 106115557171361) (lf 106115557171361)) (lf 123709890977997)) (node (node (lf 31338296188951) (lf 141304224522429) (lf 31338296188951) (lf 31338296188951)) (node (lf 62126769446953) (lf 1785989) (lf 62126769446953) (lf 62126769446953)) (lf 8486466157489704943750) (lf 141302345490641)) (node (node (lf 8117414157133615939732) (lf 141303419248833) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 35737953542185) (lf 12482723857) (lf 35737953542185) (lf 35737953542185)) (lf 7449747535) (lf 66528037642343)) (node (node (lf 125905692598437) (lf 3178801) (lf 125905692598437) (lf 125905692598437)) (node (lf 139101174472877) (lf 14227767348) (lf 139101174472877) (lf 139101174472877)) (lf 999917878962077846) (lf 62129722712109)))) (node (node (node (node (lf 1089541) (lf 132507057823917) (lf 1089541) (lf 1089541)) (node (lf 127005875314855) (lf 3473729) (lf 127005875314855) (lf 127005875314855)) (node (lf 69823216672815) (lf 128655075131446) (lf 69823216672815) (lf 69823216672815)) (lf 53332287234073)) (node (node (lf 12013707411) (lf 141303419347177) (lf 12013707411) (lf 12013707411)) (node (lf 3288703013) (lf 3449251) (lf 3288703013) (lf 3288703013)) (node (lf 15235342531) (lf 16107913328) (lf 15235342531) (lf 15235342531)) (lf 69825498701911)) (node (node (lf 119309428007061) (lf 140754603065534) (lf 119309428007061) (lf 119309428007061)) (node (lf 12282388643) (lf 10200743943) (lf 12282388643) (lf 12282388643)) (lf 128107668971721) (lf 15772442787)) (node (node (lf 53328528793629) (lf 3227913) (lf 53328528793629) (lf 53328528793629)) (node (lf 864792845495894168) (lf 16107315312) (lf 864792845495894168) (lf 864792845495894168)) (lf 53331750412361) (lf 136904835915977))) (node (node (node (lf 1630343) (lf 62129856897071) (lf 1630343) (lf 1630343)) (node (lf 89464347826477860678582280) (lf 3490127) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 140200551833775) (lf 138550948364346) (lf 140200551833775) (lf 140200551833775)) (lf 136903762026697)) (node (node (lf 954848892909928580) (lf 991285) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1433647) (lf 3473791) (lf 1433647) (lf 1433647)) (node (lf 8412634141899923931268) (lf 139653278580836) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 140202833862815)) (node (node (lf 102814874558611) (lf 70926889590881) (lf 102814874558611) (lf 102814874558611)) (node (lf 11437260579666835849238) (lf 14362001415) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 129207314800843) (lf 1044961022799544484)) (node (node (lf 123708011454617) (lf 3408153) (lf 123708011454617) (lf 123708011454617)) (node (lf 105015911276715) (lf 123155503644696) (lf 105015911276715) (lf 105015911276715)) (lf 8855446076609906933904) (lf 9150634525732254580904))) (node (node (node (lf 1417373) (lf 132507192058031) (lf 1417373) (lf 1417373)) (node (lf 6789194545579406164104) (lf 3375457) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 96718788228421268019740704) (lf 14631370824) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 122060556427418)) (node (node (lf 118209782161559) (lf 140754200363192) (lf 118209782161559) (lf 118209782161559)) (node (lf 12819226791) (lf 12214902838) (lf 12819226791) (lf 12819226791)) (lf 127007083520195) (lf 53332555800609)) (node (node (lf 6241361941) (lf 141304358904033) (lf 6241361941) (lf 6241361941)) (node (lf 855784546461073558) (lf 16912449543) (lf 855784546461073558) (lf 855784546461073558)) (lf 15906480331) (lf 127008828350631)) (node (node (lf 12013854883) (lf 3211559) (lf 12013854883) (lf 12013854883)) (node (lf 68723570860085) (lf 123156577386536) (lf 68723570860085) (lf 68723570860085)) (lf 1540282755513507910) (lf 131407411962059))) (node (node (node (lf 1695919) (lf 1974385) (lf 1695919) (lf 1695919)) (node (lf 129204361732267) (lf 3457387) (lf 129204361732267) (lf 129204361732267)) (node (lf 141300197695649) (lf 136353669906516) (lf 141300197695649) (lf 141300197695649)) (lf 139103053766869)) (node (node (lf 84628054252200188107210772) (lf 140754468700348) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 97318524526761) (lf 15301910628) (lf 97318524526761) (lf 97318524526761)) (lf 99135754527527676485877828) (lf 141302345474257)) (node (node (lf 2080595991) (lf 9482761497348356702400) (lf 2080595991) (lf 2080595991)) (node (lf 66524279119913) (lf 13422960712) (lf 66524279119913) (lf 66524279119913)) (lf 6375989319) (lf 57731273269289)) (node (node (lf 1368103) (lf 3391797) (lf 1368103) (lf 1368103)) (node (lf 1135012671898730652) (lf 15301640244) (lf 1135012671898730652) (lf 1135012671898730652)) (lf 48934106603593) (lf 62129722662989))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 132507057873125) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 56628540153895) (lf 3424567) (lf 56628540153895) (lf 56628540153895)) (node (lf 35738356244527) (lf 16912449588) (lf 35738356244527) (lf 35738356244527)) (lf 53332287348761)) (node (node (lf 401425) (lf 111225898279995991998988336) (lf 401425) (lf 401425)) (node (lf 129204361715875) (lf 3375473) (lf 129204361715875) (lf 129204361715875)) (node (lf 9445602264933595480224) (lf 125358687682646) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 139103322218709)) (node (node (lf 84122774184073) (lf 1720445434923434078) (lf 84122774184073) (lf 84122774184073)) (node (lf 132504104607919) (lf 16107044869) (lf 132504104607919) (lf 132504104607919)) (lf 119310502125765) (lf 9445746397716005126304)) (node (node (lf 10805829783) (lf 3252619) (lf 10805829783) (lf 10805829783)) (node (lf 66524279021593) (lf 1785873) (lf 66524279021593) (lf 66524279021593)) (lf 14027448519) (lf 66528037642313))) (node (node (node (lf 1122437) (lf 9298240007368016167116) (lf 1122437) (lf 1122437)) (node (lf 6715398561535624495238) (lf 3342661) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 140200686117051) (lf 105565599039546) (lf 140200686117051) (lf 140200686117051)) (lf 136903762043093)) (node (node (lf 1220629) (lf 9445818464107210014928) (lf 1220629) (lf 1220629)) (node (lf 11879686315) (lf 3219847) (lf 11879686315) (lf 11879686315)) (node (lf 97926681115943859833552900) (lf 126458870415456) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 69825364418591)) (node (node (lf 7969822186296669536392) (lf 70927023841401) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 33538930286613) (lf 1105972) (lf 33538930286613) (lf 33538930286613)) (lf 8560262142083443769480) (lf 128108474425541)) (node (node (lf 53328528777241) (lf 3293453) (lf 53328528777241) (lf 53328528777241)) (node (lf 1531963) (lf 17046683665) (lf 1531963) (lf 1531963)) (lf 62128917192777) (lf 132506789388457))) (node (node (node (lf 110512261243017) (lf 69826438324303) (lf 110512261243017) (lf 110512261243017)) (node (lf 101716705222823) (lf 3359063) (lf 101716705222823) (lf 101716705222823)) (node (lf 9371810785588751483038) (lf 14631305280) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 136904298930329)) (node (node (lf 30238650343447) (lf 827445) (lf 30238650343447) (lf 30238650343447)) (node (lf 3154468903) (lf 139269) (lf 3154468903) (lf 3154468903)) (node (lf 47833655337027) (lf 139653412798566) (lf 47833655337027) (lf 47833655337027)) (lf 140202699612319)) (node (node (lf 120409073901723) (lf 70926621089889) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015777091751) (lf 15033491552) (lf 105015777091751) (lf 105015777091751)) (lf 1679437) (lf 1612349146718330950)) (node (node (lf 8265006124671490523280) (lf 3162395) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 855787295844221082) (lf 136349643374616) (lf 855787295844221082) (lf 855787295844221082)) (lf 121510599237781) (lf 59930564976683))) (node (node (node (lf 385041) (lf 131407411994799) (lf 385041) (lf 385041)) (node (lf 8560118009301034107016) (lf 3514795) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 106115691389105) (lf 131954818023496) (lf 106115691389105) (lf 106115691389105)) (lf 53332555767885)) (node (node (lf 6715326495144419672198) (lf 2072701) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 62125695688749) (lf 13422362629) (lf 62125695688749) (lf 62125695688749)) (lf 127007486173379) (lf 106390194929471083827036192)) (node (node (lf 14832345243) (lf 141304224751809) (lf 14832345243) (lf 14832345243)) (node (lf 66524279136309) (lf 10201735192) (lf 66524279136309) (lf 66524279136309)) (lf 15906480325) (lf 1071984270166769830)) (node (node (lf 1351717) (lf 3424553) (lf 1351717) (lf 1351717)) (node (lf 68723839311901) (lf 136350717116456) (lf 68723839311901) (lf 68723839311901)) (lf 122610110881991) (lf 1071986469458493610)))) (node (node (node (node (lf 1204359) (lf 139104127639781) (lf 1204359) (lf 1204359)) (node (lf 88859811084653856798556166) (lf 3391803) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 35738356211743) (lf 109963377180726) (lf 35738356211743) (lf 35738356211743)) (lf 53332287332425)) (node (node (lf 1450129) (lf 141303419363565) (lf 1450129) (lf 1450129)) (node (lf 1053937981860438178) (lf 3482023) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 4765294659) (lf 136353804124246) (lf 4765294659) (lf 4765294659)) (lf 139103053717709)) (node (node (lf 119307280507017) (lf 14093889002892771967038) (lf 119307280507017) (lf 119307280507017)) (node (lf 132504104607913) (lf 16912449541) (lf 132504104607913) (lf 132504104607913)) (lf 119310502125705) (lf 15772459235)) (node (node (lf 12819095707) (lf 3416479) (lf 12819095707) (lf 12819095707)) (node (lf 101717107875993) (lf 15301640209) (lf 101717107875993) (lf 101717107875993)) (lf 14966972619) (lf 132506789404901))) (node (node (node (lf 73735) (lf 9298240007367613317292) (lf 73735) (lf 73735)) (node (lf 8486322024707295297670) (lf 3424585) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 140200686117039) (lf 14631256122) (lf 140200686117039) (lf 140200686117039)) (lf 123709622509721)) (node (node (lf 86321931657363) (lf 9445818464106941382832) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879686309) (lf 3473789) (lf 11879686309) (lf 11879686309)) (node (lf 125907840311491) (lf 138553498501216) (lf 125907840311491) (lf 125907840311491)) (lf 123710025195727)) (node (node (lf 17044376608787) (lf 70927023808625) (lf 17044376608787) (lf 17044376608787)) (node (lf 11363464596172608667668) (lf 12483354682) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 12175328513094859710530) (lf 125909316706469)) (node (node (lf 106113677910173) (lf 3244303) (lf 106113677910173) (lf 106113677910173)) (node (lf 1414164371814563866) (lf 100065759117336) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 132506252353743) (lf 136905372803273))) (node (node (node (lf 237585) (lf 110620845065368920025317422) (lf 237585) (lf 237585)) (node (lf 101716705222821) (lf 3539287) (lf 101716705222821) (lf 101716705222821)) (node (lf 35738356260913) (lf 128655746220096) (lf 35738356260913) (lf 35738356260913)) (lf 9150593986187708924056)) (node (node (lf 47832446984211) (lf 8121032761) (lf 47832446984211) (lf 47832446984211)) (node (lf 11879702699) (lf 10200743941) (lf 11879702699) (lf 11879702699)) (node (lf 56630687899719) (lf 139653681234026) (lf 56630687899719) (lf 56630687899719)) (lf 8265145767599913156766)) (node (node (lf 1286173) (lf 141304359002361) (lf 1286173) (lf 1286173)) (node (lf 105015642841239) (lf 15436144742) (lf 105015642841239) (lf 105015642841239)) (lf 5436448837) (lf 1612349146650951718)) (node (node (lf 2886000675) (lf 3211553) (lf 2886000675) (lf 2886000675)) (node (lf 1548349) (lf 100066832859176) (lf 1548349) (lf 1548349)) (lf 990910679573102740) (lf 13355938164705535279146))) (node (node (node (lf 1433745) (lf 140203773452463) (lf 1433745) (lf 1433745)) (node (lf 58827831877675) (lf 3424615) (lf 58827831877675) (lf 58827831877675)) (node (lf 141300197744817) (lf 117661971955796) (lf 141300197744817) (lf 141300197744817)) (lf 68725987057693)) (node (node (lf 7896026205551422750854) (lf 14020102025498287898684) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 35737416605737) (lf 14362001413) (lf 35737416605737) (lf 35737416605737)) (lf 8486430125394151096454) (lf 123710025212065)) (node (node (lf 12684861589) (lf 141303956250849) (lf 12684861589) (lf 12684861589)) (node (lf 31339772715033) (lf 1187892) (lf 31339772715033) (lf 31339772715033)) (lf 5436465227) (lf 66527500755045)) (node (node (lf 95119098552483) (lf 3162411) (lf 95119098552483) (lf 95119098552483)) (node (lf 139101174472891) (lf 12482723892) (lf 139101174472891) (lf 139101174472891)) (lf 122060287959238) (lf 62129722712165)))) (node (node (node (node (lf 1597587) (lf 139104127639725) (lf 1597587) (lf 1597587)) (node (lf 127004935774371) (lf 3375425) (lf 127004935774371) (lf 127004935774371)) (node (lf 69823216705591) (lf 123157516910646) (lf 69823216705591) (lf 69823216705591)) (lf 48933972287513)) (node (node (lf 1812127763) (lf 132507192074449) (lf 1812127763) (lf 1812127763)) (node (lf 1417261) (lf 3375481) (lf 1417261) (lf 1417261)) (node (lf 13624713411) (lf 15302606948) (lf 13624713411) (lf 13624713411)) (lf 9298167940976408625308)) (node (node (lf 119307817394325) (lf 141304358756543) (lf 119307817394325) (lf 119307817394325)) (node (lf 8855301943827497287824) (lf 1187847) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 128107668906181) (lf 15504007363)) (node (node (lf 14966841503) (lf 3547567) (lf 14966841503) (lf 14966841503)) (node (lf 136902151184553) (lf 15704342545) (lf 136902151184553) (lf 136902151184553)) (lf 16040845519) (lf 136905372803303))) (node (node (node (lf 1122439) (lf 62129856929871) (lf 1122439) (lf 1122439)) (node (lf 89464347826477860678582308) (lf 3162443) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 140200551866551) (lf 128655343566906) (lf 140200551866551) (lf 140200551866551)) (lf 123709622493385)) (node (node (lf 702645114753925252) (lf 1024121) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 15906218149) (lf 3383707) (lf 15906218149) (lf 15906218149)) (node (lf 125908377215173) (lf 131956697071716) (lf 125908377215173) (lf 125908377215173)) (lf 140202833862871)) (node (node (lf 87421711769747) (lf 70927023743041) (lf 87421711769747) (lf 87421711769747)) (node (lf 1396149973103861798) (lf 13422878792) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 129207314784459) (lf 130307497435301)) (node (node (lf 106113677893785) (lf 3227927) (lf 106113677893785) (lf 106113677893785)) (node (lf 103916399648939) (lf 116558433779736) (lf 103916399648939) (lf 103916399648939)) (lf 8265082710607389065360) (lf 9150666052579048063176))) (node (node (node (lf 1286289) (lf 132507192090799) (lf 1286289) (lf 1286289)) (node (lf 101716705222793) (lf 3277151) (lf 101716705222793) (lf 101716705222793)) (node (lf 96718788228421268288241712) (lf 139650862661696) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 122610245001371)) (node (node (lf 118207768879251) (lf 141303956054201) (lf 118207768879251) (lf 118207768879251)) (node (lf 11745452199) (lf 425989) (lf 11745452199) (lf 11745452199)) (node (lf 98531217821735768159698950) (lf 138555109113976) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 9371950412022486253726)) (node (node (lf 4093911069) (lf 141304358969585) (lf 4093911069) (lf 4093911069)) (node (lf 855785096552530070) (lf 16107233392) (lf 855785096552530070) (lf 855785096552530070)) (lf 14027432139) (lf 131407277777095)) (node (node (lf 12013838499) (lf 3178789) (lf 12013838499) (lf 12013838499)) (node (lf 68723839311931) (lf 116559507521576) (lf 68723839311931) (lf 68723839311931)) (lf 990910679573102740) (lf 131407546245291))) (node (node (node (lf 1695879) (lf 9372026984762365821102) (lf 1695879) (lf 1695879)) (node (lf 10994736874783114616866) (lf 3359083) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 141300197728441) (lf 126458065109076) (lf 141300197728441) (lf 141300197728441)) (lf 139103322218715)) (node (node (lf 48930482233367) (lf 139104127525053) (lf 48930482233367) (lf 48930482233367)) (node (lf 91880723694654925561987088) (lf 15033171973) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 1646665) (lf 141302345490593)) (node (node (lf 1302559) (lf 9482770506747171700960) (lf 1302559) (lf 1302559)) (node (lf 35737953542169) (lf 12885426193) (lf 35737953542169) (lf 35737953542169)) (lf 5302214727) (lf 62129454243913)) (node (node (lf 774711505958748292) (lf 3211569) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 139101174472861) (lf 14362001460) (lf 139101174472861) (lf 139101174472861)) (lf 122060220711062) (lf 68726792478821)))) (node (node (node (node (lf 73733) (lf 139104396091597) (lf 73733) (lf 73733)) (node (lf 100617059360931) (lf 3506497) (lf 100617059360931) (lf 100617059360931)) (node (lf 69823216672799) (lf 131953610063926) (lf 69823216672799) (lf 69823216672799)) (lf 66526963769369)) (node (node (lf 10403111059) (lf 141303419347153) (lf 10403111059) (lf 10403111059)) (node (lf 7315267629) (lf 3473785) (lf 7315267629) (lf 7315267629)) (node (lf 15235375299) (lf 16644784248) (lf 15235375299) (lf 15235375299)) (lf 53332690001951)) (node (node (lf 119309428007049) (lf 140754602934462) (lf 119309428007049) (lf 119309428007049)) (node (lf 12282388627) (lf 10201653272) (lf 12282388627) (lf 12282388627)) (lf 8560262142083443769540) (lf 8634112179769926238370)) (node (node (lf 35736342749209) (lf 3178765) (lf 35736342749209) (lf 35736342749209)) (node (lf 1116998273120780456) (lf 16643981329) (lf 1116998273120780456) (lf 1116998273120780456)) (lf 62128917192783) (lf 136904835915945))) (node (node (node (lf 1122313) (lf 69826572574799) (lf 1122313) (lf 1122313)) (node (lf 89464347826477860678565896) (lf 3178833) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 140200551833759) (lf 139650460008506) (lf 140200551833759) (lf 140200551833759)) (lf 119311307448473)) (node (node (lf 954848893111279748) (lf 1024101) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 3288719403) (lf 3506559) (lf 3288719403) (lf 3288719403)) (node (lf 8412670170696942895236) (lf 128658296356966) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 122610245099727)) (node (node (lf 120407060603027) (lf 70926889590849) (lf 120407060603027) (lf 120407060603027)) (node (lf 1396149973036613654) (lf 14362402902) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 129207314768067) (lf 1062975421309026468)) (node (node (lf 7084274890716363292816) (lf 3424537) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 105015911276699) (lf 125354526933016) (lf 105015911276699) (lf 105015911276699)) (lf 8855446076609772716176) (lf 9150666052579047833768))) (node (node (node (lf 1679517) (lf 140203907735759) (lf 1679517) (lf 1679517)) (node (lf 8560118009301034123428) (lf 3408225) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 96718788228420168508112928) (lf 123158724870216) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (lf 999920078253801626)) (node (node (lf 100615985488019) (lf 140754200232120) (lf 100615985488019) (lf 100615985488019)) (node (lf 16040452263) (lf 12482723845) (lf 16040452263) (lf 16040452263)) (lf 118211393167559) (lf 53332287299617)) (node (node (lf 85837127663781805736280084) (lf 141304358904001) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1515577) (lf 16912539772) (lf 1515577) (lf 1515577)) (lf 14027432133) (lf 131407143297191)) (node (node (lf 15235080355) (lf 3227943) (lf 15235080355) (lf 15235080355)) (node (lf 35738221977645) (lf 125355600674856) (lf 35738221977645) (lf 35738221977645)) (lf 1540282755513507862) (lf 131407411962027))) (node (node (node (lf 927837191354318982) (lf 62129722499121) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 102815948431523) (lf 3309933) (lf 102815948431523) (lf 102815948431523)) (node (lf 141300197630113) (lf 138552693194836) (lf 141300197630113) (lf 141300197630113)) (lf 121510733455517)) (node (node (lf 84628054252196339615170568) (lf 139104060407996) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 106114751783085) (lf 15435874309) (lf 106114751783085) (lf 106114751783085)) (lf 99135164195684672269221896) (lf 123709622460577)) (node (node (lf 4228112407) (lf 3162371) (lf 4228112407) (lf 4228112407)) (node (lf 66524279119897) (lf 14227767313) (lf 66524279119897) (lf 66524279119897)) (lf 7449731143) (lf 66528037642341)) (node (node (lf 30239321546787) (lf 3424565) (lf 30239321546787) (lf 30239321546787)) (node (lf 1135011022429847708) (lf 15435874356) (lf 1135011022429847708) (lf 1135011022429847708)) (lf 66526426882133) (lf 62129722662957))))) (node (node (node (node (node (lf 1204357) (lf 139104396091627) (lf 1204357) (lf 1204357)) (node (lf 56628540137507) (lf 3473719) (lf 56628540137507) (lf 56628540137507)) (node (lf 35738356244511) (lf 17046683700) (lf 35738356244511) (lf 35738356244511)) (lf 66526426882121)) (node (node (lf 663569) (lf 111225898279995991730552880) (lf 663569) (lf 663569)) (node (lf 129205167055019) (lf 3408241) (lf 129205167055019) (lf 129205167055019)) (node (lf 9445602264933327044768) (lf 126458199326806) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 123709890928797)) (node (node (lf 101715094462613) (lf 1720445434923434046) (lf 101715094462613) (lf 101715094462613)) (node (lf 106114751766697) (lf 16107217008) (lf 106114751766697) (lf 106114751766697)) (lf 128106595147973) (lf 9445746397715736690848)) (node (node (lf 12819112095) (lf 3285391) (lf 12819112095) (lf 12819112095)) (node (lf 106115288719529) (lf 1786001) (lf 106115288719529) (lf 106115288719529)) (lf 14966989007) (lf 66528037642281))) (node (node (node (lf 1220741) (lf 9298240007368016167084) (lf 1220741) (lf 1220741)) (node (lf 8486285992611741450374) (lf 3342663) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 106115691372719) (lf 109963645616186) (lf 106115691372719) (lf 106115691372719)) (lf 119311441764505)) (node (node (lf 29138736029715) (lf 9445818464107210014896) (lf 29138736029715) (lf 29138736029715)) (node (lf 11611234469) (lf 3391869) (lf 11611234469) (lf 11611234469)) (node (lf 117111478853827) (lf 128657893703776) (lf 117111478853827) (lf 117111478853827)) (lf 12913153249393488019486)) (node (node (lf 7969822190145161576584) (lf 70927023841393) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 33538661720085) (lf 12214255623) (lf 33538661720085) (lf 33538661720085)) (lf 8560262142083443753096) (lf 128108474425509)) (node (node (lf 53330676293661) (lf 3326221) (lf 53330676293661) (lf 53330676293661)) (node (lf 34638710399019) (lf 17046839422) (lf 34638710399019) (lf 34638710399019)) (lf 101553310987325458780586000) (lf 136904835899593))) (node (node (node (lf 6198790635083801870468) (lf 69826438324271) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128104984289447) (lf 3424599) (lf 128104984289447) (lf 128104984289447)) (node (lf 9371810785588483047582) (lf 123158187999296) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 136903761928345)) (node (node (lf 47830836387863) (lf 696373) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228243495) (lf 1187845) (lf 4228243495) (lf 4228243495)) (node (lf 56629748359235) (lf 131957099724906) (lf 56629748359235) (lf 56629748359235)) (lf 140202699579599)) (node (node (lf 120409073868947) (lf 70926621089857) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015777091735) (lf 15301640199) (lf 105015777091735) (lf 105015777091735)) (lf 5436448843) (lf 1612349146718330918)) (node (node (lf 1335331) (lf 3277083) (lf 1335331) (lf 1335331)) (node (lf 855787295844155546) (lf 138548666662936) (lf 855787295844155546) (lf 855787295844155546)) (lf 119311307415701) (lf 61030076604459))) (node (node (node (lf 647185) (lf 140203773485263) (lf 647185) (lf 647185)) (node (lf 1400875) (lf 3539297) (lf 1400875) (lf 1400875)) (node (lf 106115691389089) (lf 136352864600136) (lf 106115691389089) (lf 106115691389089)) (lf 68725987057749)) (node (node (lf 7895918115861830975622) (lf 8389500989) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 35737416622121) (lf 13422862408) (lf 35737416622121) (lf 35737416622121)) (lf 127008023044291) (lf 106390194929469984315408416)) (node (node (lf 10805813397) (lf 141304224686305) (lf 10805813397) (lf 10805813397)) (node (lf 35737953558569) (lf 11274616849) (lf 35737953558569) (lf 35737953558569)) (lf 15906611405) (lf 1071983720075411622)) (node (node (lf 55528894308389) (lf 3457321) (lf 55528894308389) (lf 55528894308389)) (node (lf 95509714816837451367415836) (lf 138549740404776) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 122610110881943) (lf 1062978719843958954)))) (node (node (node (node (lf 1335431) (lf 130307900350669) (lf 1335431) (lf 1335431)) (node (lf 88859811120685952352403462) (lf 3522875) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 69823350956087) (lf 116560447045686) (lf 69823350956087) (lf 69823350956087)) (lf 66526963769429)) (node (node (lf 1712273) (lf 132507192107217) (lf 1712273) (lf 1712273)) (node (lf 1053944579064430763) (lf 3506545) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 5033730115) (lf 138552827412566) (lf 5033730115) (lf 5033730115)) (lf 139103053717661)) (node (node (lf 119309428007063) (lf 1720444884026638398) (lf 119309428007063) (lf 119309428007063)) (node (lf 7084346957107568115856) (lf 16912523388) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 128106595147913) (lf 15369789635)) (node (node (lf 14966579355) (lf 3449251) (lf 14966579355) (lf 14966579355)) (node (lf 136901614297257) (lf 15302008932) (lf 136901614297257) (lf 136901614297257)) (lf 16040714443) (lf 136904835916005))) (node (node (node (lf 188423) (lf 1957999) (lf 188423) (lf 188423)) (node (lf 1384489) (lf 3457353) (lf 1384489) (lf 1384489)) (node (lf 140200686117023) (lf 123157785346106) (lf 140200686117023) (lf 140200686117023)) (lf 136903762043081)) (node (node (lf 117108257235091) (lf 9445818463007429755056) (lf 117108257235091) (lf 117108257235091)) (node (lf 12685025453) (lf 3506557) (lf 12685025453) (lf 12685025453)) (node (lf 125908377182403) (lf 139653010145376) (lf 125908377182403) (lf 125908377182403)) (lf 140202833862875)) (node (node (lf 32437673631771) (lf 70927023808609) (lf 32437673631771) (lf 32437673631771)) (node (lf 1499191) (lf 12885426183) (lf 1499191) (lf 1499191)) (lf 113813212455107) (lf 130307766132933)) (node (node (lf 106113677910169) (lf 3260687) (lf 106113677910169) (lf 106113677910169)) (node (lf 105016045559987) (lf 102264782405656) (lf 105016045559987) (lf 105016045559987)) (lf 123709085556937) (lf 136905372803241))) (node (node (node (lf 368657) (lf 132507192090855) (lf 368657) (lf 368657)) (node (lf 101716168319113) (lf 3178845) (lf 101716168319113) (lf 101716168319113)) (node (lf 35738356260897) (lf 131954281152576) (lf 35738356260897) (lf 35738356260897)) (lf 122610379350219)) (node (node (lf 47832447049751) (lf 13872528070709319761976) (lf 47832447049751) (lf 47832447049751)) (node (lf 11879702695) (lf 10201636888) (lf 11879702695) (lf 11879702695)) (node (lf 47834057990211) (lf 136355548954736) (lf 47834057990211) (lf 47834057990211)) (lf 9371954918371161194654)) (node (node (lf 2214830107) (lf 141304359002353) (lf 2214830107) (lf 2214830107)) (node (lf 100617327796375) (lf 15704342535) (lf 100617327796375) (lf 100617327796375)) (lf 7315529805) (lf 131407277777123)) (node (node (lf 1306066984232058915) (lf 3277089) (lf 1306066984232058915) (lf 1306066984232058915)) (node (lf 35738222026805) (lf 102265856147496) (lf 35738222026805) (lf 35738222026805)) (lf 120960776315028) (lf 13355938164705535279146))) (node (node (node (lf 1695889) (lf 9372026984762366017742) (lf 1695889) (lf 1695889)) (node (lf 58827831894059) (lf 3457383) (lf 58827831894059) (lf 58827831894059)) (node (lf 141300197744801) (lf 14631469140) (lf 141300197744801) (lf 141300197744801)) (lf 12839492372788570325020)) (node (node (lf 1253401) (lf 141304224653533) (lf 1253401) (lf 1253401)) (node (lf 62125695672361) (lf 14362386518) (lf 62125695672361) (lf 62125695672361)) (lf 8486466154191170060422) (lf 123710025179345)) (node (node (lf 14832345237) (lf 141303956250817) (lf 14832345237) (lf 14832345237)) (node (lf 66524279136297) (lf 12214255633) (lf 66524279136297) (lf 66524279136297)) (lf 5436465223) (lf 57731273498697)) (node (node (lf 125905424130211) (lf 3195179) (lf 125905424130211) (lf 125905424130211)) (node (lf 139100906021037) (lf 12885426228) (lf 139100906021037) (lf 139100906021037)) (lf 122060287959190) (lf 68727060930667)))) (node (node (node (node (lf 1597603) (lf 139104396091621) (lf 1597603) (lf 1597603)) (node (lf 100617059377319) (lf 3408193) (lf 100617059377319) (lf 100617059377319)) (node (lf 69823216705583) (lf 125356540198966) (lf 69823216705583) (lf 69823216705583)) (lf 66526426865689)) (node (node (lf 10134659219) (lf 141303419363537) (lf 10134659219) (lf 10134659219)) (node (lf 3020251173) (lf 3408249) (lf 3020251173) (lf 3020251173)) (node (lf 15235326147) (lf 15436824678) (lf 15235326147) (lf 15235326147)) (lf 1826911)) (node (node (lf 101715094446217) (lf 140203773386943) (lf 101715094446217) (lf 101715094446217)) (node (lf 8855301943827363070096) (lf 1105937) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 119310502109321) (lf 15504007331)) (node (node (lf 8191210140627843104918) (lf 3383707) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 136902151184537) (lf 15704662122) (lf 136902151184537) (lf 136902151184537)) (lf 8781650092566125297862) (lf 132506789404873))) (node (node (node (lf 1237127) (lf 62129856929839) (lf 1237127) (lf 1237127)) (node (lf 89464347790445215167578120) (lf 3195211) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 140200551866543) (lf 131953878499386) (lf 140200551866543) (lf 140200551866543)) (lf 136904298930389)) (node (node (lf 7822122132367603810436) (lf 991333) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 15906349229) (lf 3408255) (lf 15906349229) (lf 15906349229)) (node (lf 125908377247941) (lf 136354743648356) (lf 125908377247941) (lf 125908377247941)) (lf 123710025162911)) (node (node (lf 102815008792731) (lf 70927023611969) (lf 102815008792731) (lf 102815008792731)) (node (lf 1396149973103861782) (lf 14227767303) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 120410416439491) (lf 1062977070778040516)) (node (node (lf 123705863938201) (lf 3326231) (lf 123705863938201) (lf 123705863938201)) (node (lf 103916399648923) (lf 117657945423896) (lf 103916399648923) (lf 103916399648923)) (lf 8855378520966094717072) (lf 9150666052579048063144))) (node (node (node (lf 1417361) (lf 140203907735783) (lf 1417361) (lf 1417361)) (node (lf 128105521225897) (lf 3318163) (lf 128105521225897) (lf 128105521225897)) (node (lf 96718788228421268288241696) (lf 116561655005256) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 122060556427466)) (node (node (lf 100615985504407) (lf 136904835801273) (lf 100615985504407) (lf 100615985504407)) (node (lf 12819226795) (lf 1089588) (lf 12819226795) (lf 12819226795)) (node (lf 113812943986883) (lf 139654620758136) (lf 113812943986883) (lf 113812943986883)) (lf 1843297)) (node (node (lf 6241394717) (lf 141304358969569) (lf 6241394717) (lf 6241394717)) (node (lf 828762948696850582) (lf 16643981319) (lf 828762948696850582) (lf 828762948696850582)) (lf 13758980293) (lf 131407277777063)) (node (node (lf 15235063971) (lf 3227941) (lf 15235063971) (lf 15235063971)) (node (lf 33539064504365) (lf 117659019165736) (lf 33539064504365) (lf 33539064504365)) (lf 1761367) (lf 130307900334283))) (node (node (node (lf 1433759) (lf 9372026984762097385646) (lf 1433759) (lf 1433759)) (node (lf 96218878664867) (lf 3391851) (lf 96218878664867) (lf 96218878664867)) (node (lf 141300197728433) (lf 128657088397396) (lf 141300197728433) (lf 141300197728433)) (lf 123709890977949)) (node (node (lf 48929945346057) (lf 140754468831452) (lf 48929945346057) (lf 48929945346057)) (node (lf 91882494582086001678942224) (lf 15033475168) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 57729796874311) (lf 123709890961617)) (node (node (lf 4228128799) (lf 9482770506746634698944) (lf 4228128799) (lf 4228128799)) (node (lf 66524816023605) (lf 12886089792) (lf 66524816023605) (lf 66524816023605)) (lf 6375989323) (lf 62129454243881)) (node (node (lf 1026913085091496068) (lf 3309873) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 864795044787617948) (lf 1785908) (lf 864795044787617948) (lf 864795044787617948)) (lf 1777753) (lf 68726792478797)))) (node (node (node (node (lf 172037) (lf 139104396091565) (lf 172037) (lf 172037)) (node (lf 127005338427555) (lf 3522881) (lf 127005338427555) (lf 127005338427555)) (node (lf 106115691405495) (lf 136351656640566) (lf 106115691405495) (lf 106115691405495)) (lf 66526426767385)) (node (node (lf 12013723795) (lf 141303419347121) (lf 12013723795) (lf 12013723795)) (node (lf 4094009381) (lf 3506553) (lf 4094009381) (lf 4094009381)) (node (lf 1017924579749298371) (lf 16913219708) (lf 1017924579749298371) (lf 1017924579749298371)) (lf 69825498701903)) (node (node (lf 6789122479188201341064) (lf 1153061708313116862) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12550824099) (lf 11274616839) (lf 12550824099) (lf 12550824099)) (lf 7969930299079227113608) (lf 1876069)) (node (node (lf 53328528793625) (lf 3195149) (lf 53328528793625) (lf 53328528793625)) (node (lf 1116998273120780440) (lf 16644186232) (lf 1116998273120780440) (lf 1116998273120780440)) (lf 53331750395977) (lf 128108608430249))) (node (node (node (lf 40134926082057) (lf 69826572574767) (lf 40134926082057) (lf 40134926082057)) (node (lf 101716168335525) (lf 3211601) (lf 101716168335525) (lf 101716168335525)) (node (lf 7084410014100092207262) (lf 109964048269376) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 136903762026649)) (node (node (lf 1237015) (lf 1024085) (lf 1237015) (lf 1237015)) (node (lf 3288719399) (lf 3539327) (lf 3288719399) (lf 3288719399)) (node (lf 8412670172895966150788) (lf 131956831289446) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 140202699612375)) (node (node (lf 120409073885339) (lf 70926889525345) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015777091763) (lf 1785863) (lf 105015777091763) (lf 105015777091763)) (lf 981897982156300482) (lf 1062977070777794724)) (node (node (lf 8264866511433774596240) (lf 3473689) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 105015911211163) (lf 126454038577176) (lf 105015911211163) (lf 105015911211163)) (lf 1744981) (lf 9150666052578913616040))) (node (node (node (lf 1679533) (lf 140203907735727) (lf 1679533) (lf 1679533)) (node (lf 8560081976655523119240) (lf 3440993) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 106115691421881) (lf 125357748158536) (lf 106115691421881) (lf 106115691421881)) (lf 120960977551514)) (node (node (lf 118208171532435) (lf 136904768684216) (lf 118208171532435) (lf 118208171532435)) (node (lf 16040583343) (lf 12483338298) (lf 16040583343) (lf 16040583343)) (lf 127007486189767) (lf 106390194929471084095537232)) (node (node (lf 10805813403) (lf 141304358772929) (lf 10805813403) (lf 10805813403)) (node (lf 35737953558581) (lf 17046683655) (lf 35737953558581) (lf 35737953558581)) (lf 14832771277) (lf 1071984270166999238)) (node (node (lf 12013887651) (lf 3309863) (lf 12013887651) (lf 12013887651)) (node (lf 35738221977629) (lf 126455112319016) (lf 35738221977629) (lf 35738221977629)) (lf 1540279456911376406) (lf 129207851638955))) (node (node (node (lf 1187857) (lf 62129454063665) (lf 1187857) (lf 1187857)) (node (lf 129204227498147) (lf 3342701) (lf 129204227498147) (lf 129204227498147)) (node (lf 7121298999747529801888) (lf 139652204838996) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 139103053766861)) (node (node (lf 84628054252200188107210760) (lf 1153060608667254972) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 132503030849709) (lf 15436128358) (lf 132503030849709) (lf 132503030849709)) (lf 99135754527523827993837576) (lf 9445746397716005191888)) (node (node (lf 6375596055) (lf 3187075) (lf 6375596055) (lf 6375596055)) (node (lf 35737953443865) (lf 14228267092) (lf 35737953443865) (lf 35737953443865)) (lf 7449862223) (lf 62129454227529)) (node (node (lf 56627600613411) (lf 3473717) (lf 56627600613411) (lf 56627600613411)) (node (lf 1135012671898615964) (lf 15704342580) (lf 1135012671898615964) (lf 1135012671898615964)) (lf 48934106603545) (lf 68727060930605))))))
set_option maxRecDepth 524288 in
private def p2223158 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x21ac48c4e8389c21d7a740c9051cff36d452d4e7d8042007c00e8101065a39c44dd4e7b85b601f273cca430dce39de4c78a5e9ceb1e5446c4e1b8bee008400e8e7515ca186c57a8df911ba1da41ca8e1a9ceb2364739c021003a1da43d98e1a9b9323643d38dc89ce32aa44fd4e6f8a0616945824e6d8d5617ba725c62f1c9539ae7358dab9b562c22735c5f71caf237446c839515aa2b441028afd0f1e35aa724c5f71cae17dc6ee85f115ea13847244e69903e01826ecc021003a237446c83950ed237645684e679a1e278271fcd6909c22bf41028ad11c7e0e5446f49c194ca27026c0c90915ca360455e4e638c2e18447314e658c36187c731caf512e22c22730cd5d14b5395e57486110c2a2bd457286b51cad38ee46c87ad0f3639445828afd1072241a70cce3b161217dc010801d1bba236457a87690c362b943d687b3160a2b444a5823905e6279c70c845a9cbf1eb446c4e5d9586356c46c86970be2164472889091cb724ac49a8937161a2c1457a87ad0f2a1a1427684930b95396625a873a9b1f186c3088d8e9caf13842f94e5590821d32729c95715ea18445748e2b1ab5394655c898f140a0cd2727c4b10b9539365008ab5142937366ad88d90d2e38846e64e398bee38e2725ce3f11b1392630d8ae49c73236471f8ae50c36185471c4e3f9abe38fa54cc98f1531391e22382d70791391654c8e4395362862720ca150d2e388271ec7950f5e38f457e4dcd93c2373271fcafd0f6638f61028ad09c4b265c5598ddf121136ae2fb86170c3a187c5748af515ca389434285cb096a36aa71dc6170c3a38e65748ddd15e938de4a8894d15ea18745844e35921215fc4834e33881e0cd2718c6b5123938be4de898f1432115c1f08ad49b9b38b46e68ad09c5b1da4010801d040a08f457e82f30f2a2c12715c6bf15e1365e6cb8b089c530c641f683c49c4f14f432f4e25916a2c32711c83d120938864cb8ab31211387e1c7823315a1387618c83549c3708e45684e199322286a70bcd310e91385654e8e139a621d1a708c82111ed383e4c889e69c1b1af4705c53b0cc13826355865a9c0f2b1c00d895311f623e4346868f1c0b208c0304e038f3a0e5446d4e01924625bc482883d160937fe42b891a9bfb1a3447b4aa795522a9a6fdc70b0f1e1d7a6fcc62b1bef25c446c4df5917e2ba26f9c9631b7d37c66da89f89bdf189446f4ded8c4a23726f5c92312da241c41c8b049bd31adc2f74de78c4a37963c788de9bc71da43bb877b160a2b944aa8de18c5e23626efc6970bdd37763108ddb8d6a17ba6ecc23913c2265c50083349baf1b042fa4dd58a7a19826e9c6710cb537463158d609b9f0fcc0304dcd8f5237226e5c96511b9372657c88c515a9371e6da8a289b8b06a457a862b11b2370e4b18dc195aa36fe4608b0c9b7b12bc2e54dbb896a1a142e54db9925a20e446789071b6f2a546dacab5156536ce54c8a9b151136c635f85f49b5f2a744674dad89961d126d5c8b715f1083e18e831b0031000e5628003158201a410789ad13bb2a4c4ee4da992ca369e1c588da9b4b23646d1c6251b432b546cfc8c715d1367656a8ac70042007c19683cd079e0f6c4628ae1161a2be41c58d9b12ca236c03d84890f4223e441183109b330c646cc835a9b372b1c561838b06b210a4213807c9b332b1c5618433086201f26cbc8bb15a936564a988f69b2725946c8c38b11b9363e5748d8d95ca362e2708d689b1312d42934d8789fe36166bf89e89b071e3c46c4d8189fe35fe4c98a30938b25fc4e281329afb203447c4d7b8c7623626bcc81711ed35de26985db0afe1d126bac90f1ae7291c54d8ab89ae313843b14d6f865a2b526b6c5db09861d8c3858d6b918a2be26b4c6230be1359e3c887628adf008c00e856e9acb18ac6b1c7951ac325b446c456f89fe15bc2814d5f89c218bc2f84d5d956a29a269ec5591a79356e31285ee9ab31cec39c8565103601826abc73b0e72159425c4d498b2635226aac86d0b2601f26a9c2890fd135463f687ca9a9f08543ce87629a9b213c3f44d4b924a241a53acab514e9352616f807c9a8f255448c4d458ab60aac0304d43906232926a0c2351a7f29a455a89e09a7b156c47b4d3b876e196a69cc279078d34de38888b29a6b21744a789189a67281c698ca8d14dd34be103820919f733ec0024d2d88721b244904d2b878a065432d4d29828e196a693c0c9066d349610283349a471c4c4594d218e7a1cdc3d481f49a3f19fc0304d1d87e2342268dc31f0642006268cc7e30fd20adc2ad80609a2f253448e49ab9356267e02989839306267a68ac8310e8d25f64be80049a271c6429e87e69a232a54687cab5140134364a6891a9a1729a43a24d09902a204c0304d078a76341636186569a0722c46784d01882a241a67fc4e10bd9135e26b8cfd8a6e127a67dc06913022a944d54cf9935601a267bc497092a1f8267ac2150ec533ce06d85f099e3086c3b14cef97fa1dcc6004ced86ee302a675c381179933a62fb8cdf0b9612d4673cce71906186462c4ce78c06181c62e4ce599c6302c1bb8bea99c70d941b58bee99c3338465b8cc10ed6333a670cce119621dcc65a4ce18eda1df465f4cdf99be3384636860318e1338630785fd1905337e63d8c8d0bf232aa66ec8b7117231ca66dc027013205840a4806b00c1) (ReplayFast.packedGroup 6 0x1004208844d0b3a20e41aa80031c3d03ce0a3866080032bb407a80bf000203cc11b8da306ba237211bc2370c5618943178af515d22b9474e89230046007c4b2896f161a2c1433385a51cf2170211bc9230046007c74c8ae112e225944b78af5161a2c1411b8ae90cce1704520898d14ba377c370423786ba008c00e8d5b0be21a5c46f84c30ed208dc57285a509fe1b9473b8a2c846f1ecc568837915a900065768da300022bb407a80bf046e2b846c88ad9089e0cc40118021003a37242f888dd11b22b9426183950ed22b446c38238889f364456c8e571bb108de05f80f515da00046d08021003e00746ad85f10d2e16444c28991137e27fc08081a915ea37745888237089e35ba4c2c8d90ed217c42618023003a28bc27f8de2846f130c46c8ac31cb608da27ec49309d908de46c8769004600746e48d8080032bb407a80bf0046007c00e8923046e000431586250c5e235457a8ae915ca13f4570896512de2c346cc8b0489fb1004011801f003a06a408089bb131a29042e08667161a25345888409081e2b7470e8ad8800308dc57680f5017e00045708965161a37d44b78b0512b22c444b88af512462b1c5618023003a356c2f88697098616444c28ae50b4a13f45148a2d132e263c5598a5f0dbe198c2e58af109261b04276807d136a2b641118d9a936b248c561801b082a241456e88331a36348c58049859ab617c42c884c30d2e13846f48afc80032bb407a80bf0046007c00e80011622255c4a68af5161a06a408089bb131a29047158d5b15d2199c2e04001846e05f4200892315da02fc562800115821024207841115ba2b64068831906aa26d41ad8ad5071e26140fd8ad1135a37cc03489971bbe2acc6d28afd0be21d6e3ad88b29b4b2124482423792462bb407a80bf0046007c00e8da515c225c44b2895912de2bd45868b11160a08dc312862f15d22b946ccc6670b4a1704520898d1456297427e8deb0dbd08de011801f003a08dc57285a51b322ba433385c1148226345158a5d09fa1b7c26186970be536662d28023003a356c2f88697098613f47108a28846f37d46ad8d690d2e16444848ab31572265c4c789e1140a366411b8ad89b4b248c57680f5017e008c00f801d1b4a18ac312862f15ea2ba457281a9020226ec4de89bf131a263c4c88a4114be28bc2e08667161a258458285a50dca13f46f5c697098617d26d2c92301ea007c00e8da51622255c4a68af5161a06a471781009b8b16942814da595da03d405f8da515d2248c6e28af512c622fc5864dc5803e00740d481011c4a26e26d5c697121136964918aed01ea02fc00f801d1ab617c434b84c31b4a2b946d58101004600744848ab3132e28a427f87691b8936ae71089b89b4b1a5c491801f003a24245598997137204040d48af512c61bac58685cb096a3a4a07ace8901e9363e0a383ca93d7206403040f581ea36aa07cc99513d503d657680f90bee02fc010801f01ea2b846c78ad51b222b646f583311c3627844f18997131a29a44fd8da5065a0f3446088c7118a2c345748af90f1e1e8470385f115fa2c1458884c30e9b20e43a64deb8bee02fc07c8d8f1cd637626c7c5f7124625c44ac896f1cca398c57a8b11160a2b945748d8f1ad213746ad8afd09861a5c6f4c839120a2acc55c8997131e27845368d9915b238fc3a58e730eee237c1ca8ad09b330e2c6cd88df03f639ca11bce3f066903d657680f901ea17dc05f8ac500022b0411b8ad91b3237ac57a8e39162238dc200817d082210240688add136a0c644c2835b135a01a42b58e19158e2b0c1118de89c73392470c4e378bee38dc49a8b0511b21e5470c4e378bee23741c78ad11c3217dc46c8021003a1da43ca8b0505e6116c721823c93cb2a6c4f24e199bd62bd42fb80ef1586006c6e48ae50c2a2ba46ad85f10d6613b400a84930ba2172c34380b49bd717dc30d8de39b922b926ccc23715b22bb407c80f5017e00045608deb02fa03444da8985135a378c2008ad5124617dc5628ac1082210240348add0ad60c646cc835503f60e3c5688df3132e2acc6ef8e19120937a66f4807c9c33212441e8afd160a363c4b68af49be7008400f801d13c227e4119844d065937ae71b8ad51c322b446f58afd1b1e37ca6f5cad51bd63aa457a4e198bee0e3c46f8dcd8f5235aa11bcaed0bee02fc5638ac31d5637342008331081e2c44724891d12362bf435a86c90d8e2bd403e861b0c22217c5728ae9160a35a426188d9046e1ecc5684dcd81f203d42fb80bf1b9a2c4471c8e491c322bf457486110c2a2bd457288d90d6a1eb43d985f3160a2b4426182369b9b03e42fb80bf11b2373449a8b051c7a1eb472e4dcd81f217dc05f8e3b1c9637347294e3b8bee38ec72ece5d1ca72b9430a8ae89bc7394c5884237804200746f182f3046e34fc3a44e37962238dc6e04e439c862792755cad51d5237ce6f98af49d5317dc30d861115ca2ba446088c5161a2be425a85cb1d4f19ec5784deb924637ac4b68ab3160a265c1798a1508b53a9634f890c9d4712d439b4ea1903222ba74fc81d1cd136fe4b28dbe9d3b3a645704e9b90721d1274cc37515a93a5e41c876b0e8d3a5626685da9d2722f457c4e91883e3872747c21b0ec13a3618c843507893a2e34d89089d1317dc30586050c122c2457a8ae51b863722743c6c71d0b)) (q (ReplayFast.packedGroup 6 0x1e3c43b4ed389c21e6c31785249da318bc46f4ecf83521b82766c2050e8d3b2e3068ec98b4a1b7a763c935081e39444ff4ec59572281654d8a049d872ae4760ca9b14d93afe06d81269d7b015c56581d503e93aee5258a6514113ae600980150e393ade45f8ba29d6b0bcc11d4eb396da3ac64638b7e9d5f231c5b64ead936a2a52755c0c90bb93aa617988829d4f1abc3824ea1871e37a274ec833120928c649b8a309d3319ec32b4e93876e0522744c38f06ad39f61e688fc9cf319d447d4e77835208da739c5410cc139be4a788f89cd7253c47b4a1f957e115c4cac995143d39a62668e6590821d12731c69b120939762d288809cb7252c2d2888894a321043a3498780a6268c4c38a510cdd395e34b86569ca70324725c403066d392633184a10ba5390e10287489a23344419b4e3f8f2a258446d4a0194022ad44dc4e3d929a23da71dc1a3015203ea4c0caa5130138e60d4845c9c6f069c4d5c9ab00d138be3a38e2d800613ea715c8811c4b2a14685cab51a15387e4208a549c3b0684206845a9c3723145b64e198cf62e1a708c3cf08ad381e0fd87469c0319d45c34dfd8d7e2e1a4cec99d00a525fe34b897e95071094242497f8cae2e1a4bec97f12f92136034884d1362295c541490b926a10244854a35954628d21fdc4950aae12fa1fcc3fb00b60fe240ec9691bea373c40e8dfc9beb23ec47c868f1d3d37ce2d88ea09bd7027c0724de98436098a6e7c3f51b9d378e2b0855d0e6d377642d8dd9843e1d826e4cdc91b9b1a247084dc99c0a23dc47c868b1b9d371669e853e9b87246448e842f1a912bd62748af49b83158c25c4dbf8ac612fa6c0cd811b7e2f4c3c08c5e9b7f1e243bf8bdc9b4731ac3c18cba9b03360465a4d9b9b2e20844118d9a9b432e6c4998ba69b3f1c2c39d4d9d9b2e207c40e8d9b9a3e01846ccc3f511f5365e47b88f907e6347a6c6c379007e04026c3cc910c4a31fa6c0cc650f062f8a6b7cd6f18c21e0c5ef4d6f8ede1dc45e94d1f8d02347a6b6c58f0b0622b26b5c42b1239346e26f875e9623189c2f84b0582d6159c7344b0184260d5a517ca8d145d2bd642c875e95cb1fac39b4ad98dea049a568c4b50ba92b160fd8334958310547454a5d8566018252ac40f120d113e389875e84672c241198a5506ba0004566844f11b929160fd8356932f265c52285da94ab08cc5848a5515aa23144608af9161a1ea44b28ad106e62b8252ac35d00022b3446f844f8c7e3682119cb0900022b3456a8233118e23145748af90c7e23740008acd0c7e02fc1c8839707322b645708ad114ba2bb446c87690f4e1e3c2278ae515fa27842668a5494bb23642f887690f1e113c2618afd13c2295610289b3932e29a43a446dd90a2351a227c021003a1da44d9423396122b540008acd1246231c46288c115d22be4586863f12c225344b18965160a2c4457a8ae1089e2bb434d82330dba237a520c73711de172a36ec7a70f521e3c5728ad115fa180426689930bb626d44f042338d36248c010801d07220e644698ad915a228c420782f315662ae44cb898f13c228545428a47047a264c119845b0f122bf40fd8ae50e1635b43b084b50dba20bc39b87eb1109113e5708001159a18fc05f8ac71586006c6ad844f11be1e9c3d4804b024e04940b381890381113e05f8d5b0d2e00045668021003a0e441cc8ad915a227fc1798ab3132e278411e89930f12113a518c69b13ff103c48449fb8d363a2c4f3cd730bb526fe54d8a46936b2ad452249b39c5a08e24c9c021003a1ddc4c6c2f30479262e0cc8126930b1dcc353c4cd0e8915be38688b2800300046cb444f9b1a2bf2011c023003a1e146e2444d80d2262c4d940f5935e261c52a86a6800300041ae80f515aa0de45688dcd11b5105e1ed83aa846f169437240f595aa0dd46df8ae0800729a455a8a288003007400f80f5017e00040648ad9018e08dc001841715c20e2c226810115aa113c57a86371b3d113e1c588db0ed206647488add0046007446388c515d22be431d87a10f521e3c5728b0515fa16942668503145228ac4cb898d14d227ec3a481fb1b391136011801d137e26445178ad511b6231c462876915d22be431d86370f422b947378af4882f105c0d48af50c6e368220bc023003e007408089bb131a290456a8e7d082e0f3458688fb0cc617047538ae880072b64001844d03522bd40cc8ad50046008400f801d11ba23646e4838f0ed22b94568844f047a278c4f4898d132627ec5208a31065a140c1f08599161a1c2433186850b822ba2227c2f3160a1e846b5400395b2000c226cd9115c1000e00e801f020226fc4c88a2f13ce2b64011802111ba23646e4838f0ed22b94568856f09fe08e411e82e7099a000a11bc2371b862bd220bc3e11cf908de56c823711aa113420b801d003e04044de898f143226e44cb8ab3089e0d5456a83191cfa0f3c56e444f9246100422b8e8b1622253421a8b0d07aa2b7211bc237089b06a420bcae112ca370211bc01d003e04044df899113ce26f44c78a5f1372265c559892315b208dc570895912de0e2c5888b0511be3a4434d8add12121b944828e01082e169441c80031ce62b9211bc01d003e04044df899113ce26f44c78a5f1372265c559892315b2008456a8e7d07c20f3c5868add12c2253418c8b0516221a6c48486e5120a) (ReplayFast.packedGroup 6 0xe411240ed806e03b225cc02b097102f601380bc8627023418941c181160702114c039045108b601c822c844f00e411344bf805612fa25dc02b0975130601584c083f300a40fc41f7805207da0fac02903e93fae0458feaa02b009c80a4f878aae3e1a1fdc02b07f5412e3d488dea0930a94189502386323f5a810c1a906ea115a80cc1710d2a3ffe02f83fe9fbb14ec32b4fd98a761f9a37ccfdd0df2408c701480b9dda241a37cd0210df20c348118b7f15d6403463e83ed1016122255ac53b0fc12ace4538589115d1be68118fd9084a31fc5bf8aeb18f22acc4968927126631ec63e8c71072a1be2559cc7518f23f7481183951566406462b4ab3a0460e547f38c731fb22dfc5758ab318e2403463e86f987da407446e88fb04a21be4158848895673ffc3b5842518fe20e42d28881150a2ad455990489fff1fac80e8ffea093109463f90478802241a822c53b0e26218c3f050438e261d9a820c53b0b2d40fe1b18d26a07b124c3b1503b9cfe1b9253dca8d14f5408e8118fdca0730114094503783f6130c3b1503583e6099254dc3951fcd27f654d89fca06707cc39c4a77955229da818c15f090540be34d9024a05b22c43b0502b901e1f842ab8736960b063c1e2480b91f22c1447d48099012202c03049a985020f0a252c9a900d10b2e2808503091a1292164c2cb05920cd2814c6a112113f667ec8fdc81eb03d403449a580a6295c4d246fd8dfa22ba813c6e515172a2c5468a60a04b03241b183391d7617827ecc39520463f9c6398aeb16fe3f641f688f911f6120424182b10ace05ac030502392ca403463e5021872a3f724c0c9810009260e17a8053130627d280fc2c1057e0cd280ec3ed11f1406e3d9864711c540663d988daa02f1fb463b50158132058405d501383a607e2808c1db03b20f0a807c28d078540364608bf2a0173bb44415009808a191c09350078cc61b82802c0c91769400e4608c7ca003191c46f4fff8ff231f27fec1fb06713fee10387469ff3156c4154ff7908224127fac28907853fce26c85f09fe30b8c7f7c1fb04c53d3e1908f4e9fdb1afc4904feb8306057c0df4fdd9fba31ea7f4c7af11b53f9e3d488da9fcb3e645f94a479536291c2ee4eeb910229a67758a689fc71ecc76848e18f6623827f0c7b311bd3f7e29c849e9fbb22ec5f94fdb954e2a1a68cc4b30e6d27ae1e583c302c634624ccc06913522662413c81b13d52096412805f104d3f6645e8c7c9faf086c1a94fd58f023aa27e9c41507553f4668089071f9f10246054fcd84420d6a7e5c05d00b620a27e4c67b11f63f1e32d8657056e058c69e80609e37032478d8fc2888706440ca8d5a8883110c03b84409f8b3bbc6804fc3819218242ef4fc19ebe241a536ca6d15363efe55c89069f7b13ac2c2859311511a26347868d00c10946344868b00c1093e128824f0a4d3eee23a846306a53ee602e805f07ed3ede0ca84449f6b169441887750fde22027d9cc3507aa31326abcd5700561cea7d8c5610b693ebe1b38fad88060cd27d5c39b11b53ea60f787389f4f230c63a4fa59186303a4c8c77b040a26443a24e7b807239ea7d1c85f1f4310dc48d4f9f8c5e397a7cecb4100f93e6e3d0873e9f33231c7cbc8c518e53e5631285ce9f273c9c7c8ce1b171d3e3e21e86c912393e365ac807c9f1706442fa4f8982c6197a4d4caa313513e1e24a85409f0b327431d8c5a9f07009c0b68e9e9f0332e44628c049eff009c01585d29efb2fec4638c729ef7248448c842512f53de65cf8f77916e2e3a7bac43506b53dce4a689189ee3255446c4f6f85e622226c4c63b1b11290e54d8a429edb0c644594f6b957226f654d89bc9ebf3d7c55d4f69970e3ba433d8eb29ecf256446e4f6592de39d27b1c39b11bd28b654d8a2c9ec3188c67f4a0b9442282a7afcd310e893d7600a809d1ce53d6e3ef83ca9eb302840a44f57901a3bf2107cacb1632083a7aac86112313d4e01f8b689ea30e4c23f4f039e062e1a7a7c09d07893d364a7885712313d2e2ed87451e9334c45244f4789363d1619188b29e873cc450d4f418ed63a6c76189089d9318047644f3f9532233a79ec78f0ec13cee30f88ce9b131e9c6c44f398e4e22ca756cead119d362604780891b113c36047808d1e193cde26185da9e6b2aec799c8871e632a345454f2f899a3cb62d284fa9e5701b4037870d0e1621ca794cef30bb53c9e40b808f011a2584792c7a1115d3c8e20489069e4320e42668f1f93ce241278ec0c906d23aac2078f1b9d760cda78cc7930e6d26b64d680689e2f1e3439b4f1586fa2db2789c8d7090d3c463c588ce9e1f39fc3704f0d902e22aa785cec5066d3c2652f86e69e0f254c6b54a6394ca298a782c015028e39ca781c67b1e0322e45bf4eff91762db277ec53d1a260f043304efb895e3be639b8755093d3bde0d48eab1de61b8277ac959011a022c215838b090d3bce4da8a5a9bfb3ba46fe8eb300de01ac33d86850d993bc60358b19020e025c0724eef91023bb65598eeb956a2a12770c8770fc137f66fe8ee11dd32e8c773c8c116d93b9646f838b12ed3b8e1c881269dc33acc037806b0cf61a143684edf90621d1276ec9450b4a186436f4edb81b62c42537ceb9116526465378991140e0cd276cc63316c91f763ee83ca9daf20bc482498f94da263c55c89049dab))) (q (q (ReplayFast.packedGroup 6 0x238a867c415066d43362c984ea95cf318c5738b7b2159432e257849ea1931c2c39b50c78b0a16d2862c8b106a9430e3ca88daa18318fc85fc39111b942f631f90b0a177169428050b98f36236285bc08701061b92856d0ad0d1e1a346848dcf11f13e765c38f9ca16b0bcc57150b394160cd2858c39711b942be1c888daa15b23dc47d83f51a1142ae18d8226a15306ac4c489cea14f00145134e13840a384a852d0a507020ddc5e550a597a20dec5f750a3a1460dbc1bd8beaa1472f2c1b28bcca1433284649869b1901427e13d87e4a13b174424985f0a1371b1c3648010a133161c2c88524a12f41d424d85f0a12b100c1ea8454a1272f443c08c4e93d70a244f550918b4616744d5508f81921782846d08d179a0e145d6508d86e20dbc5d4508b98361fd460b5089831e052a843c189037d42164138061096e1cf2841c2d905ba078a840c21f0ecd41fe14488090fc541f640487e0a0f701ec2c690798fd22bdc145507780e201d43665075807600dc2f85073832603aa838c5870b7541be0d486e2a0db164427950619f9e4182835c409082a302a7e7c90920be3f3a834d05f183a3a7460d506790621f22832c18f0291418e037806b0da5418661289ff181138a67148cc70fea32d266dc00b0e1a2c8466d505f882a242282ec5a5007e1402721cbe9198a390c61146cb8d9616543688077032621dc3aa85f0a0b7165443b86cf80ee1b4a365c6cf00f21b2a82cc07500e21b4a82bc89311361f8282ac7191165414e0c980e6a0a33aec19c5049a092414430c861f1775414662e861d176541266558bc50c36319a5a8c4b10a3d2d165a88b44a0271c543af4d439a86329a025c08900953a6e7318bcd06d22ea2731c37f06ce2eb2714c7ef0ff232ca6e4c0b30b9d336e38684af0a7a174c3f08af70cbe203c66d4db9977203246094b5196a2320c3058bba96c31c6438d801896bb2d6434985ca96b317440b785ca964337f433c8b2096ab03841aa4b518c0618745db4b4d9526180c5644b49892a12ac5984b45995632343028bc496832fe45fa860318052cf6191803700720d6259cc05d02912cd601d80390ecd2cc63f08af710592cb639e8aeb83a62baa594cbab07222faa592cc1707222ef2590c64f0cfa2bdc0304b198a7a14d432784bb0b952c5e31d8b138f36237a587c40306ce1152585cc0d06360c7452b4b078a7a127a57fc63b15f71e9c46f4af78fc20aac3f44aef83520dfc22e4aeb854e07d2571c40306ce081419a8adf9c9a1152021c367040a08ec02186051d552b6e4b58dc895a71dcc6dc4acf9252398a565c76b1d350066583801895932bbc58c4ac395d62c5a554cae315852a9656d8aa895472c3c5524a9395ee2a8a546cb0b15252a065898a8c94cb2c0c5404a5795ce2992525cad714ad28ee5678a4a946f2bfc51d4a2195f628da509cad31441283e56f8a12941b2bcc50749f1883e38a24f7cacb141900d656489f0804b009401a401b803627ba58ec029202501f61669048809700940254047804a011a024c0250091010e0408042808302040204043805a010a020c02d00810046008807c801f003c03e400d801a01f200ccb5500312c6659e8018962f2ce400c4ac396620062554cb2900312a965ae801895472d1400c4a9396b20062546cb6100312a065a8801894cb2cd400c4a57964a0062525cb1d003128ee5a68018946f2d2400c4a2196420062509cb2d0031283e5a08018941b2c6400c49f1962e0062039c073003101c60388018807700ec00c40398072006201ac035003127be561801880eb01d400c4037806e0062029ca1300a50016509800493db284c4f849b7942626da034ca5700d1268e54089a293132a044c449d79526275a4cdca93133527665528a3693a72a944f749d1954627b24e5caa313b1269e55489a693932aa45064181944206020aeca2102b9270e5108a0e936328844e1458194ca16024d7ca651495073e54681ce8b0328ec2c041cf93a6073a4d3c9d1039d06064e5818082bb27240ae4069936201a24d1c9af00d1014e4d380529343268402949899346014a002c9890009354e38d8d529df71c5477d4ef98e2a3be2697c0311a5d3ef601d8fbca09f02845374dc38076370a6cec9691b3933a64648ce89f6b24fc7da502b8e1a40aa71dc3751c75387e4988e1e930b20c44c2501b8732406a7e6c31b1f9940261cc90089bbb1c5c6ee40238c32008a6aac03b1aa935363898d4c85ef021417b42f9810a0be20d5c08303550bd604282f483d700840f541e9804207a2068c02f01a10836018820c841700c410544d5806613522d3c0870b4d353e38b8d4e808700740214041803a01022d4c0870b5141363d38ed0a0270a9c809501d92ca4072824c08d20913ec60478fb089fb00ec27e4dc1805637026dfc02b1b7d37ae01b8dea8b77023c2dd44f3807613ca275c03b09d513be01d84ee89e300ec27844ed807613b225ec02b0979012e01a804a8b7b023c2de45b5811e16d22dcc08f0b7116de04785b6816b009c05a40b9804e02e205bc027016d02ee01380ba86230234188430f811a0c3a18ac08d06290c5e0468316837b022c0de41c38116070a023c035008d071604581c4809300d402441bf811606fa6a4c03b1a91039601b80e481cf00dc07340eb806e03aa074c03701d108ae01c822a844b) (ReplayFast.packedGroup 6 0x468c32d8b190cbd490634288f711f60adc92080610ac21bfc384847324d706240de524182d205b49205269886a0f0a933cb8b001e003454951238e26448a932ca691105498e0c580e4a4c31c5438b8a64a4bf086c1c78260a30b25bc8c2525d8f560114291525b8e621ccc2b45079916241e292cc4b123f5495e0078011006d49562f8859109f9494e30f8609191949462c984fc9e2f18dc6c84b87896e3c5a579c675170e2bca786c0870102140c5bc487980de01b443c8f0c95e72bcc128524f812e02d2926c30b1155492e4b388faa4931a143388c9e9e3f20f42648f1ea48f25c485e524593622932921c9711b2149064b186850baa1c2438185870aba236428985b6a47f0adc1fb523d9f2a1744341923b8a0e48e624984baa46f19c42e752358932162c27552338d1623ea90dc373243548c676086a6a45f241474e8839197945063209140a45b1adc3599134a45716643835229805a00c45a381e70471489e0438085110d4896045808f1ed21c1290fc83f120d38164108e04960700a464c8b031b3500a690f870d101a00a4015873ca4434884045808f1bfa1c22911c6850b9d4886045808f0e0d487e6be83f515b5467e385919ea437102490d90dd121148761bd837318a1486e1e790faa43318a46dd52178c6a19c48b952158f2a237a8ccc37f2331135630d84d4a34b0c6c8d251d98b4a186c88991010dca19b48ec521386fe06a422d5211882a2b4a907c1ff0e8d470e389880d0f22470c3f1520d892a482e2ab84baa413468c2e95191881246428c6c7912319481e31d91eea40b133427d499b93362682901c99514cd47ae8f584faa40304ac33051ff8b461544440514b83ca452a262c4c50bb547f625a91fb8c46172a8fcc6270b9d47de33d85cea3eb19ec8b951f38c8e2bea8f8c5570cbd3d7e39c873d0f4e12e26d2c84909963d7c6d251ef896a17423ffc2ef0ffe220a848c087212147b62f091eb936a28a28f4c125024e059c0e051e78f363a0a8f2c0dd06a92c4e3238b129dc7036c3198ee2a3c70c7418d8aa899ff18bc67f498b817e262a8f0c40921ab0f3c86a51df905e20cc3b087131899477679b8762a3b7102448451d9833e26aa8ebc5850b7147562d2912ea3a7419432f51d18c7645ca8e7cf95239b468c32d51cb8b1615028d4d1a90cad47264028736a38f1cf48e2caeb0fcd470e5758738a3830c74459441988320eaa8dfc4c31db546f63c6870b102e1ce28ddc40923730f3c81051b78c0246d62d28ec902ae1b928d9c80d199116862d087f1110146c618d91af8e3622ca8d6c03f09fd46ae8d1865ea353063c32f49cf8356268c4e751a784461d9a8d2c21d06a5468e0b08099016946864e48a1689ab00fc28084d50a0542ee019802d21762cca8cfc7911d05467640688fca237446c67c519b8b36132428051998812464a8cbc63d22e546562aa85b4a3270f548c8c1a908ad2db65b6800d0022003c525518f8cce31ba8c6c70b1d45462e0078a12a313003c546517b983e45ec5e2518793920eaa880c66b220145f6313917ca30b1e846d35183908233028c0c9cd19f206ac8bfc59b0dc945f606d835516220d6418d831d0b96124c01c517b8d2e1a6c8848c8ca2f3007c00e800101f945de6078bb522e231b28bac4b50e7d45ce25a85caa2e318cc883516f8d46279c6d24fc98cf623dc47d8fc91f8d45b6600883917f945ae5ff8833180145a647d88f91046347a8b3c1a9175545961028beaa2c71e5c74151618d3617728afcca91066329a8aec70d0e71456e3858dfb09ce355a8acce51120d455e0ec828a9bbf280c55b8337121202fc6ef513fa27e34246cb51558c8e45028a9cc550806308a8a8c633217d04ce09983aaa29f18c427085f0a29b08842749134a297128439e51498c5e42e28a3c8391895451665a88331965450e6268833189d45063d388d8a27f1a046cc511f872e447a89ec647217144ee3178526a2731c6c13f87e2a26f0f3c0d08456a26b00440068038a2671f2c2a587d0a2631c34408873ca25f00fc281512d8e161e3439c51278ff6168c4404fc987ea373c69e85650cbe449c2e94fc791f63f1c47b4f899a1223e27bfc67b11f623dc15b8f7f1f923e24406882100c2058c0b6865f0ba644ae2c68f86a253270c1d54f898cf623ec47b82b71efe3f247c4816d00c234f432f9127813241927c4c2b70cf63dfc2e785d30c76159425d8061092a3e22892c2b303e9448e427875ea24320cc68049c393862afa88fc63311b9447665288391951446e3348665133d446641c8d00a22f1994880511598921e3c62551138b4a186c36f51118d2e02fc6ad44d5891a1352887c5a510662202886c62511b1442e5c88b4b13554426313910781b617ba882c20303fe33ea881c6270b9544062cf86dea1ff1cec39b82b503e943f66f185b4a1f70bcc22a50f983121b4287bc0db06a943d61798aee9b8b20346e2868911ed43ce1028a50a1e3331c2d28c629b8b208c38688f905660aa439e87e30fce12bc2c78dc4a1df298c36f50ed894207946cf50eb8e1a203447b88f90e6e158c874c1710d21439e11290e5802e07446ab50e38bb63bcc76450e1a1c231c42fd8c5ca1c317e43008c56a1bf3a2c81090dd932a2afa86dc4cd1e9543663d08738a1af105469250d585e60dcc22a50d38f1e1e9c63050d1872e)) (q (ReplayFast.packedGroup 6 0x1d829cfc9531d0e4e649ca939d8d924e6e217891ca733254c9cbc86d085a246a9cacb71001e00340088aa4a7271c3c3888aa4a7233d846c5819301c94a7694e865aa71f2d940078011001a28ea9c6c35f06694e2e2d1866526a94e260d386690dc14e1e5f88c0117ea1dd42668f4b270b20c45ff5383923a414c1ad538197962ff45f58c0117de2fb45fc8ae385e6252c571537f9a4a321a9bec5151b814dee32f8f9ca6f3097c46b825a9d4f2544753528185e226aa003c00725014a0e0039282a45b001c9165257800e495a702c0071c094a36003928c9f13001c7c450ad800e42b252ec00714b9490600392409f8f001c7e35169800e45a28bec00722f944fe003913e9b2f001c6cb514d800e453289ac00722693f260038fc8a10b001c8424dc5800e371283fc00720fd27ae00389ea80e7001c0395059800e416283ec00720f92c860038b2080e3001c0384037800e00da59ec007167901d600380748073001c01c5075800e41d201dc00700752cd60038b34a12f001c84b4689800e1a22413c007104d094600382509013001c4044df5800e37d274fc0071d3d2076003881c9b37001c6cd4adb800e2b6a6e7c0071b9d36760038d9c9a3f001c68f4d45800e35126acc0071ab134860038d2080c3001c0304d09800e342268ec0071a393a9e047808b1d4d37f632f8dfd0cc14dd60b88165078d359e4588d66a667174c968c16d01694a9e2b284ba96232c4483bd33314412c4600392a7162201d440688210a824dd483b92d0a6ef20c486d5375800e4a9c9628a8d23a2295c95f8ac9162220345328817003227bc7028823116200e401d8073004a17dc31b8a930b4a4dd42e984a10e5e1d8c51b8775099a38b476f53759162171c0b688fb12ca2354468831304c643fa83bc00700ea2c4440688210a8227bc70292a700e241d42e7816102da197c47d907712a21b529b9c55b0a814dc62e585d30c7a02d295fc007257d2c469538b1114194b2e2ab853e9c830aa49654b1191ee2c444b192e09623001c03888fd26e223dc7208b1126e625349705373800e01c403a89790da64afe31290749c83001c231847507da2cf2588c00700e200dc01d807513de20749b58aa915264a9c47b88fd1cd6248c4b083cd15022a3495f8a0d26e21b4c5888a3b070606a47208456a6e3196c69d936f82c6052295fc40f257d4db614982b8a6d71a149b4c96711ed4d9e0b786910b92171428f5365854e0a2a9aec00726b94d8e45c8ac2a6af4d5c54652c1a5822b0a9b0c16709094d7e0b581bea6bb20bc41c8b35146d4d6e2d28fc4a6b31a6c2fc8f1ca6af22dc51053558d361b7a9a9c95111ed408e1c3841f20454d461c38358a69f032407d534d8f5a4bb29a5c64121714d263d788e29e2f25c478b52bd8e26219495e534790c2246a9a2c94f12354d0e0c580e6a683038c99fc6c10bdd4cf627685f4948b02fc522533b835203ea99cc0bf08020d5299bc63712ae237299ac94f12394cce4628a4aa663259446d525f8f3a497a997c6570b2a1f82996c8670d862482995c2d106254ca6490889312394c9e16d8226a64b36344e089e8a6474ab45255321954e285a56bc95d0856246a163c2c7057e1152003c00715ad4c7e6878d24a63b3aec2ef487d90fa117298dc4011bfd4c664aa8e74a62f17fc755531592c239d2989ca05157228c2988c2f3261f1694443429b85361152986c6270ba14c2e3cc8760a61325341ff5307850e0f2a4cdc99b0081275e4eb81e8a60b0b7c2235303850e10dc1e5530187c224ac22a52ff851a0f2297ec35f081a033c19b52fb9c8a115a97cc6a30992176a708c35f08063842013c833120d002e3ce88de80131a648bf4007800e0024005802725594bde4e08a1ca5eb237446c87a90735009e0058009000e231c01352f381fa280419c52f1840a4bbe2669024a5db190446c52eb9a1e296a974c96f0f5a238a973c2250ecd4b9642284a4a5c70b54146402b883a031419b4027958628340158027142319ec2e9498993122842970d2c5151941460fd9050a5bf282c19c52dd88ce1c0a96dc8c114954b6606785dca5af343c19c52d5899a3f0a969c8bd15454b4632b8a0ca59f0b4c1885137880e44da752c83d1d49055622d815508a94b364a889189cfb1fac73e52cb876a0a2a961d2c315193c7e3518f1ea59310944af92c78d5e2472962c8bb14954b0e45a8aa2a58322e454652bf954a102418c8a0ea57b0a1c3f152bb832a063c1e352b98d7234d295bcd7f14394ad63af876310b60892959c63325630e6446e52af85e62c3a956c8c115454aae2668edea5533a547798ecaa54f19ec50652a5884a256448e52a3831a1982950c7f900314a7e0e08183252a196a94ec58d0cbd4a6e4638a4aa533063421f5297a406115a94ac18903814a4e49b869b20c14a464a58ec8a51f18842e7528d9022203c030528b8bbe3d243a45289899a1dec01f8749250f000c280433b840a0324266877b007e3f0c5248a4d1c1e26c4505823b01fe114419d528589a2134c67d4a5d91f223dc39c817114b94a0e1f783f10d1201842b288f6a5033dfc33d88fb11ee0fbc1f8856500c149fe46288c7197612d463f527d827e197a93dc5b30a4949e624984f2a4ef230466c5275878a0aa41e5527387aa42d2938c2c5039a09ca937c3e503461172936d2370ce2) (ReplayFast.packedGroup 6 0x13ac3b14b15973638045c58ba71b4220cc777942a958f07443b145518e8201fc70d8b8f1c022e2c0ce806d00ae01bc02c87370fd6508ca148b9b172e20ac43985a50eea20c49558ec1151222044918945129636845cf8b771ed2236c48d845f11f501fe77f8b9f0ed250845c18e1b171e1e845cd87a916d21e3c5c9807f174e13347008b8b0c020674036805700de01642a8873d28522e5c415887310623dcc34b8f4a8aa3386c5c787a91d7a05de0ce88b280ff13347008b8b0b4a180458a807f158e24cc34d88391a16296c5428a29236a1b9444388810a0213ec17482f305de154401f8231133e1d2c8c08d3102ee2aec486542d95d61f8aa15c69b1d3950a670d8b8f101a3ba2a13c319086a0d4aa12c0130169508e70d8b8f102e3ba2a10cf691dfe2e7c759d3ad1d65507e7b48d95174e01b4035805500de01645cb8e9d0d2e3e7432d865711fa15041f6801502912a0e4a983ed1505443e3c4910ea83b0f54957541b895e174a67ac4eb19e9506670d8b8f00de3da4a0c85d3095e27bc2758d4ea8330154a0c863f0169506670d8b8f00aa37941cc80b4a82f3e5404b8d5a9de33da47008b8b0d2e1a6c5c18f950c4a237c7788d5aa82b103c9c6541383b60892a08c225281f076c459540d895e43faa05d2df14e550264b790d09313256485e43e793120f9a020c99900814f5e31e85ce81170234045805700aa4f5c244540784260d4aa02c83d110d399e19c8e670471500e85e80b4a803364488f80e4a7ff3b0c48647218f0600fc1bf81a905e616943728a5f14c227945168f31047a44bc3908e5aa7fb0a74151845ca7f7154c2a786e6a2ff1a7c8bf51618bf245829fcc7fd13394fde1b38771040a1d1c9faca73141638ca523ca471571202e419880b1fa94fce24c84eca7db201c47b53eb94b61b929f1d231157138067008ee8969312bc5a4528190ee1f8a910c39111bd42ae17592809ef30d5485583589e2b1e3c46d4997899a265c51446a5818e1a942ee4f018f12263601f837f13192b962508ae48aff0c7c4f745718ae215fc4404e019c02258c76c4ea78a7a195a700d22127da2e7c7008f1516ca18e47804e019ef24fb45cf8ea7174e4fac047808b1c021c1434b92210bee205c4068b9b172e24b474e8ab915324f8a7bcd3ed1ef14fc614587e899e31e4c67853ef85e611729f6d2210c6e3aca753ce0100da01ac0378ea6a7d7380447b53e9881e349a9f3c01501694f8e45c88cf16fe1e1431a8b7a88a7114c72d487d90fa1b929e3c49b09d9418e04e865a89e7126c2794f93853a1152795c95111f506760ce8ed99dfe2e7a75bc14707913abe2e980990cb53696458838706a925fe057864a90f3181c86d419d811e02240378f691d5e386c5c7870b0e1e06745bd91d10c5e19043d38b7f09e61484394887920c638f475b48799c362e3c386870f00de3da402c854100da01ac9e3419d80b201bc70d8b8f0e1a1c3c2a08f6900da01ac0ce87238d2e4f1a0cec19d174e3e4c5cd93e31716169470d8b8f0e162e4c3868b9710621dd47958eaf0bee3da443c897f1746253447b891b11f61fac391888111b62a24547845f1d82298c5bb92ab0dca2e0c0d48ed892ff16943ba85f71f6a2a245478ec114c64aac36f8b830cce18945bf419d9f262e6c9f18b8b0b4a386c5c7870b17261c345cb88310eea0164037870f0a823abc2fb8f6910f22c5403f8ac712fe24146d28ab915762af47608f3114c64aac5288fb50b42220444386df0dca2e0c5d187eb0fe60afc0ab863311ee25944cf8b6516ee067467c53e39c362e3c3858b930e1a2e5c7c98b9b10621dd402c806f0e1e15047578f6900da01ac9f186f1278d4f966988abb159d4f8e2fb8f69011e022c315870517061a5c86d53e191aa098a7c8c3cd06593abe7c88f691d5e2dfc2e584970b9e01b4035806f00b21c34388854113de02649bd4f0f83523c3a9efc497097d4f763ba8e5ca44b051c32f4f77892e12ea541c08d01162a0a43cc8790e1a3e4243cc9231dce2e8c43c8b9f1ed223dc047808b00ae01645cb8f77173620a438587231726236441892251b422e2c31586410c8a1c145c18b7b16ca1a5c9ed5225972e3ddc5cd805700b2248c7738ba310f22e7c7b488f710521c2c5c988310e46236446d8f2b11f6246448d869708be2ddc4a58b8b0c8219149128b7b16ca4f6e3ba93b2a7b3125c9534f939dce3e4c5d14f779dce2e8c43c8f93173d3c0e4628b6c90f33b9c5d189231e062e9c4968b9b1eee1c2c38688789e073b9c5d1806d00d601bc7818b9b128a2e2c7b48ea69e073b9c5d189231eee205c78188f69d4f3a9c7ce522597061ad491253d7890e10941fe53d5a02208929e9c09f11654f464608b6ca79f22ec5b6441b883620fc48652f9936a4be29e6c1fb0ec54f2e0948127012e03b29e4c9b51d294f1e32b8f9ca78b149493c8526a78701a44ef820aa783203c25687e10b26127a9dfc7af277b0e3c46d53bb8fda1f22905ccf724154ee66048c3d21e630d2993c357264e0d5205bc16f1b82005405b5095928242528d0c403161e46841d453b785121f9a90fc31f06422a92160c2c1243d4ed609f8172a767182486d53b18e221cf29d7c8bd182d4eb631285caa757159c0b88060a7534e9434582511d3e4e9e1f788f8a74b23ec47b83f11d3d4e8e3cc93a18432)))) (q (q (q (ReplayFast.packedGroup 6 0x1e443b05443831a196aa20c4dd0bd950fe4208bfea87b2fec45e8c04a8770dc45f554399cfe3a2aa1bc9cb13a950d621e843b16d950ce42e8918a86310bc2168b6ca85f1acc35b8b6c84a3015445388a5061616c41288dcf11fd50ae06f8070a8530644051425580aa09540235423873240e28cac5832329508620a833ca83f16dc37f541d9e62220aa0cc1a121214fce13387caa7d318bc5c553db8c5617b29ecc2230ec14f061c58352a76f14f427553a38ab21502725c35f1c954e164628c30a6f70d7c1b98bcca6cb2fbc5f683d527014d0e0c8843ea677198432b816502914aae02d8694a52702740a4528980aa247477a8918a50b2fbc5f58bab17da49a61b484031c813cb63bf84a30c1a3cb2931c76f0ed6319292bc055001a495a930c2d70fd146ee63a91b5918e2ff28cdcc01270a2ff28c7d18f192546662c185550b71464e1fd86610cae05942b18694a32306648045181842e0d4a8adc0ab06ea4cea8abc1c10386059c0228124a26b402402281c102ce049288bc16d07fd442e1c783cb03b2089a882c43b2085432e217843918a60f3c61d50818d8e41ee4338918a08721a448d4f698bf21dac26684a30b4a47ac74a4f5385be21ca07dc35f0bf2032405581a91a4e280407d4f2780aa003c008800d15453c9629185250aba12fa77fc2d104c53bd60c88d489de301141324eef85ba01ba774c0e30bdd01be02a806e8677182419d4ee788964a4a297c7190a5d3b661b493e89c7b1e3c71e4ebd926650aa5aac31d16a921c602a816100c121be437807b10e121f64a5887c86770d9c19d4eb380664a12758c03122090236303808c90f31de443c4ea590624f6a297c52f27813a4e49b91989cf724dc8c84e419286464a4e7c083139d38f68cf915a9693125c5a44afd95fa442a71bc941283900263008008970f24cc752481990322e1a70dc9372375386630691169c0318048cd4dfd8b2a41ea6d0c7752555362642089069a37216c9d14ba78e2e42025d1c71b276d2e7e4309042973718849114b97863249a25c9c70f21952e3e16a91569717162c9f94b838e524f625bfc1df1c812dee0e9936496ef02749314b718e2649825b4c5230b0a149a5b2c055001e00340088a36962b0154007800d00222aa24f7cd1b0339261604e93428aff195c64e419d80aa0034008800f1669023e5f2821b1981022e02a8e7a80df003c89a406d83ea1cf2035c39123e50156037806d00d62db470d8b8f00aa2dec77f8b9f1b123ac2044c3ed11f501fe25a85d280b3105419a405580aa3ba202bc40f040a4e3202ace1b171e01547938ed880ab386c5c7807f00b212bc0478089011638040ce805700aa3ba470c88fd11ee25e42bf878f0e7222cc0ea83f7064227ba2bfcb9b011e2e9c5c988390eea01bc27a807f09fa38040458e1b171e022477480591c3223dc4bc88fd095e2e2c2d284a1130a2c545c186250afe3e5258ac4cd150713ec6858a288aff067402b80550be222cc04b857f07ed261670d8b8f00fe12bc0458e011716067402b80550bee186c2e78b65015e27bc1fb820f863e22ca02cc07f00b213d425c8495002a02240ce806d00d601bc7ce8ee71746083c459806b00aa3a4c6fe420f9ed223f2047c0891dce2e8c0478ed882ef068471b408d8f0a0232047cf691c7902260448ed8811b26142668e2c811350a45cb805700b220ac3f58e0117162e6c2d2807f09ea386c5c7806d00de3da40bb894d10ea023c02b8059285220ac0bb894d174e2e6c70d8b8f00fe12bca148b970e5e1cd43f58e011716022c5bb894b033a0234044806d00d601bc459820f16da2dc4778835f13fe3b1c55d81fb1e62097c8878b6882ef3da402b8059285220ac47d807f00de50a47c3808b033a01b4035805700aa0fdc45983b726f5023e25c849302ed022e03f84f51c362e3c7008b8b00da015c03780591db2022c04784b915061faca1194290e5e2e6c4158b9710ea16944b2910d170613ac58a8dfb0eea2e4a541ced91ed23b9c5d1872392ca23da047ced90e46023c4b28ee88e4701fc249808b1db23da470d8b8f1c022e2c036806f0fd6508ca148b9b172e21d42d281779bf62e4c3ba8722811f005c0458e1b171e3b6403f819d00da015c037808f02ee33dc43b878f0e72380c0fa41779c022e2c76c808f1736169470d8b8f00fe12bc5bf860d0926022c250806d00de21d46fd8b9302ee1dd427d8503099a2e0c88f8a9b1ea62d920bbc08b172e38045c58da1173628a45168db51512507c7da8ba2811f386c5c7808f011a3c92045ced9033a022c00a801711663bd402b805902ee508ca14882b15060c8a0bbcf691b2a3ba2045ced91c362e3c4ac8a9b16d23bd45b88f6900fe13d4036805500b212e44c48b6502ee504c75e8eb30e5e365404588d70b9e026ca014eb39c022e2c30d807f00b213d425c8e1b171e0674037910d0e722e0c27594230ec62e6c5c985a5040a4a226d9cdb3119d01fe03f8ed88e472e6c4188e01171601b4035806f174e36844408a87150a29dc6da87c91d3a14a4391407f80fe2e0c7b48eb28aa300fc1bf823c80ff13d403f85d70aa22e4c0ce8e1b171e1cec76c8eef00ae016439b9423285220ac036806b00de2db487f918109d60054a0c8eb0a303386c5c7819d00da01bc3b18dfb047e21d44a68fe69ddf0674037801703a2) (ReplayFast.packedGroup 6 0x55f645588a5059a0a943d2830eaaf718d4ab0557990c22482a9bc70b042a54daabbc70b0ebe1d9c3c98224aaeb29d44dc55738e161e4c0f78d569b671e141c082f31b652b967988a2f11022b9427d55718bda17bc27480d924ad266e0d381a913355066a0c845a9b67251c30c8db31cb555be3b387650e161efaab6c70b0f261d82ab5c947070243eaa85c4e12a1555a616d8224aacf035405154cd8e165332ab2c0d30745558e18e831b16215586385879128c9557e0c7831907962c14154828caabb2f1c668905d1959556e4628a20aab300e41ad5557863601c2aaac78b1e75554e6ca88fb2aa30fd4702554f81b60e241ac534590be4d12a20c623288106fe0df8486aa9b085c1ad554b887610f400855498ba22d6405a554781b644241c6909b042e0d62aa1c6f12a8555163cf84db1a05550e37585caaa831ae496640d7887a035c1ac530b90ae4c2aa9fc4e7007554f60719504aa770f8422b552b871a012c090429b853654aaa9cceef0ec533c63858cf0aa6f1e4c3b15535916e32eaa99ca630dc954c62738766aa5f107c1e249399272334aa96c8c318fd54ae0ca859505be0bb6006801115010a6e2ca819505be003a11ec29b05da08f2a94c0e10be9549e62a894719a5549645688a505620c3aa91c53d28ed54869f983c2aa3f139c274800d00755476008800d001e2b22a8dd4b9033a1d442fa541d8fde5072a8cc223229a17d2a80c61d0f0e5404a6c551784c609841568312aa2b0184a89c4b70b95544602e81670b6e1c02a87c7170e2a00daa86d2a70ba5542e3cf8764aa1316142755507844610ec1a9550590d621b492b550392f62462a80ce45119d53fe21a8920a8ab1ac4a2a429790aa0c0c45441e983920b1414b81e89d033a0437154fd83b6075412f54fb8ace2594a7d8485090205ac1cb806105560f1c1e18feb03060c8433a814aa9f7159c158806102ca4dd41e282cd063e0c44403828ca9f30e542408483060e05ac03052e5908e4b92a7bc84110f153d610d8356a9e7228c44d82b8a9e33e549d6816d0aca0182a1bc65b0cae04fc29a806083d30834a1b81e89f3f25bc7cf54ef87220e3c02354ed8c4a17b24d4c3ef13513cae3428f2aa9d71ecc31d838f11bd49ae384926b0dfd53a6702872f02da1752a73c63b0f5a3dc2a72c2a9051d538e21d944ca9b3252ca6c54e183de1cea4c7c841131e2942a6fc965215953761d494db84ce1f8aa6cc2f3242543363b090cd0ec5535e4b888dc850b0a1400754d58d0a4d4aa69c7670ec21e4427554d190da246aa67c22104261ef21f5c3eb07d20182a66c79113dd532e47e94c987e2531e1f78060a98b23ec47b94c387e238129d4c94f27493e4e4b393a8909b107c1a942a3920e38d4426429f85463e4a14dc29f053507f61b381fd1c65530613e83c2a97f22dc5fd54bd917a23045fd54bb9236247416c859500194eae05793d680ab01549d553a980aa4ea29d2c0552749001e02a8006a5070154941522d80aa48b2702c0551c092c0e02a8b02a51b01549464f8980aa3e22856c055215900a602a802894bb015452e524180aa49027e3c0551f8d45a602a91689eff01547bf513f80aa44fa6cbc0551b2d453602a914c9f9301547e4508580aa42126e2c0551b8941fe02a907e93d701544f5507d80aa41f2007c055001d003602a800c80230154008509b80aa426a344c0550d11209e02a8826901301544044f8380aa3e0a6fac0551be93a7e02a8e9e903b015440e4d9b80aa366a56dc05515b5370e02a8dc29b9f01546e74d9d80aa367268fc0551a3d355602a8d549a8b01546a24d5980aa3562023c055008d012602a80489a9301546a4406180aa0182684c0551a11347602a8d1ca9730154037800d0022003c01d87649d7f0e3475f54b780aa19f433c8060a96b268409789aca9670acc0fc54b1871a43daa57c70f0e222a328c4c055002246227c6c0550d861b147c654ad92363bbc1ad54ab80aa1a2441554a999a6103c62754a7982a081465254a5881e0cda7e0c8390eea3f02a51c7030e0e157c2db54a19dbe34cc19b549f80aa1ad47188919087235242f6549d916234dc3878a12a93701543cd85210a3a191c023549980aa34243f1549780aa018468f85330cad462e02a801123153bd602a83570ec63bd43b054958b1e524e3308db10cae52460b29292a91f523c49c893b1951523e655893f199d523649c893d189d522e04b80e4960b0654582548991621d8c809948785ba08926edc62b1bb5521602a86830d0e0182a41c8c318f952063008e94a7ff243476187469d2f20e49ff8e96a8ff19e432f547d926a51ee207890ca8f31a6c78e54778fce1f8416c828aa8eb03a40cb547380aa003c0068011141d51be3f0946f0fc951c602a885120fa1f9448d946f8e3651b616b828aa8d730944988c38a8d301544b2913ea8cf22fc5f9546580aa12d48b987370e762d642b382b500c1518e1ca88dd20962594a1e546194e226bc300869b1d29517e34d8f20a8bb08143bd8748a6930e544b79348a8b713343048da11e933d242f054598e6e1cfc2938711008a07d2a2bc58b093214faa2ac0550a6a018433b81390cb5514e3ce87609ae31e7c6b8545181c20d6a841c1ef2105513e190831f149551364368920a527062c949544b82ce06f2a24c7ef17fd511e0ca9442a88b)) (q (ReplayFast.packedGroup 6 0x5140ca865d1f0e14d414484b90fc61e443d18876acbb0c7c16d965b8506078ab2cc4370872003ab2bd5dd23a5595649395d8ac8f332c3f68cd0ac872f746588cb3182e362476190f2ac3b31dc6078c4118e631e463a8bd510664fda8e9c0170026587439284bf07f601748e98656ac3b0a3cb21961d0f4e591c7c39649001e0654b249443001d594e85188ceaca3242448395f5107257dab27d381117659364638c7aac97231c614564985be0b5c3f15647ac82197c0b188fd2b6159164609364ac3b005c25f83fb2c6a0174b0e5643802e12e402e85572c835874b1ac195031a1972b0ec0130292197a1a2c43d0876003a147d61d051e0d1428a807900264a742e7963182c205221a2d61d068a58d4b18563f8f4258f6af6963b918258e65fe8bf517f2301c6008bf128c2587ab1bcce718ce32343008caaac6b01e403d84492c4b1c44b1955cdab9a56be46095aeac13582466b962519b158ce18d88b2ac6301e4b0e8017002612ec02e8149253958be5fc8929180d58ae66c8ccb131e330a1a2c28f2c3a01ec03c80130d86341c32b929d0a62162c2c7814902c2058c47e83452ba314542e74cdf918a32d21a2c017094212ec38885cf068a5744b038cdf11a2246266fc8b30636246421f895f19be58ac66a8c69191e332c6568cc3011b1694046562b916a33046338cc9191a32ac6d0962794d23ed2b0fcbfd17ea2ffc6d08bf0ac0f503c3b355d18e2222cc18d891912ba10fa1a2cdb11166189c18d8dea851f587403d8079002e1da4b0f87110e660a3c298858b0a7616347af84b90a2a14643c887ab0f460d14ae88444868b17b41a293532b6153965ef8c33189643545fe4cdf999e22d466843458026100466f95b111fa23dc6ca8923087e0c6ca7281e303f60d441a296292c4e31e463d96072c2158a6092812702ce02eab13d4a72c0e5844b07c8c71805581e54e8aa11a622654ae98d15189a2ffc5f090d51869574e6528c3318962ff48dc8bbeaa0722ec5fa54a7918e300232cd4a717b50c462159502851f587c39987112c3a01ec03c8017002634142248445063658ac1888f5f0716017402f81490cba1a5c35e86ad0b2a1f8414781e303f60d44391805d0f4e1ea402587a100261da4af695db2bce02ecae981250bee1962ae9d5b90cb3196445f92a998ee263c63a4659a5523242188d61d2c3e01e403d8d050892111439987110802589c18885950fc2196425995d1ab6225d66e788fc8cb30c6c00b84b9299e58a2188d62b00f601e400b80130cb219740a4805d00b6058c0af84b90a2a144c3d58701062223f466f89752c1e1224b03835d2ba233545698cd0aba3337cae88ad32ba5196600b80130cb2052402e84b92c5b145428385ecac570c6c399871100f6005c8228791044212e4b14c1e300be0a3ab13c0792c3a01ec682844906361114b0f87330e22005c00984010ed21e8c3c68d9d0972017402f81490cba1a5c35e86ad0b2a337c83e960f051e582448481e3157207ec4df9607131e318c74a8c88ac4b24ec6575623916a335ab0fd61d00f601e400b8013097e0fec25e805d0a2a0524b0f8449088a588c6c889652905588eb0e807b00f20fec0098017097e01740a4961f088a56c4b10c8fd08c623dab0fc6c30cb9587618f8d37253a586e1d988fd1f0158666598c85196239a462f5617a97a3362ad4c8b52b515826b0b960919a9585e492892f19593e06a5e8f80a307460c664561599662104658561392b61bfab08d0a5119d583e66b960d917231fab05ccd7116a3362a9ad53519ad58264948caaac0f3304b02c8b918e9580e66b96019176301aaffc205131d57b663495ed19a157f66428cb11b42317aafdc8bd196957e666c8c8f0d3632b2adfd5bf190957de652869b190d57d66698c8b0d3632a2af9c4cd191157c66628c4b194a321c5ef8cbd177e3af4af7d0dd29b157b666c8c8f199632b466195eba8c23682af4cc8b19a632fc66395e510823d2a954ccaf18d631fc66286672551579e6698cbf131e331aaf2ccbf099a3192115c22b03c557761fd95dcabc732cc4c78cb0abc332ecaefc8c5180d577632f83b311fa520aaedd5db19a624a465455db924e24fc65755d999a624ac62755d7918257564638c7caba722fc63d55d198f222e466755cf8e22083aae6ccd52b9722ec60255c9991a1a6c65555c7999e571645d8c00ab871c5c45955c191fa23dc1f68978ab7f1a6c65155bb991a22dc6425483ab76520c65c55bd928224fc62355bb917a22fc63955b9ab7256ec5da860518e156ee2fc85ff177556e66418c6d0c222edaadbccb5118631e2adac3b311f956ce45c8bf2ab6356c44608cd5117231f2ad8cc052b5f22d4601548fa91e334466a8945195952fe7cc94beab5b40fc64654bfa97e300aad3d5a72b5722eca5f55a9916e32e2ad3ccb7117a3352ad2c3f100c1568e288855d09714d769ae883910662dc451b55a1916a4622acfcd2f0669567645a8f26ab37231c56155998022565e7939595917a288283ec0610a6a41f2ac9c18b013a03b2ac8c67d1f29563e4608c06ab1b04a4825804aa4671e8c7514adb92d648cc56d558b8e1617c42f78591278d56260cf86e102fe03faac3c6b70d660bb600782ecab0b15742b18708ab074a747c3865eab0319ec8b488f7101a38140b1816d2aff4a7432f8f870ba5) (ReplayFast.packedGroup 6 0x2adc6a58a8d15071e8476a4913905e3f7452b8037007200ec32b853b1b62244c5cf885115922d942db8019099a1c1493385a515053916acc84610e4a59241478e45032a37f40088b390f4e482aa37c8f712ea51ba905c1952d2d3916acc84610e4a592414784010ed23a9c59c85150a0e1eac25987a70f46510c7ee8ac3006e284c54680190be62b24b5d85fd233a23dc4ba83cd12462aa4b088e452ad53f767ee800c96735b2cb7084b888c356641478b39288e118490588fd11ee4eac231946f922a1112905c461051e566459c9447275651bc00a800d253a1654b1895d1241551be230828f2b322ce4a23946f08921114aee8515094e5a6c03a90591e2e5aa2aeed20d0cbe052402e805b1eee51daa37c461051e5664a238d072d0d482e905946f09754eae32b865b241a58c4ae84461851e566459c944700f60b7c16b82d12bba33dc905853500e6145428385132756173cb1880970162196c6b480612dc61b4cb7487b303ee0ae4230926b12c65952230c97108c15ba6ad596e7996e5b964628c02adc70b4416b842d122a23dcb2a81f70f66573259cc3fb2c6a577459c86571bfa16549ef946f80be51ba59cc3fb1672197ab70c05f28ed577616f909f28dd5666acc95dd0e4a560cb6fc3bd11655b765528aa31502299400c8a13146e249cb6dd61b2d8f3b0c6c456b5a7a22a8a932c2f3128220c43f79264ad2f004400692c0acaf34a4b538656ac4300342c69224a9ef2a045648a6514ae53dc51b55ddabba5884aee96b52b320a3cb6396b1095e12d425b95cd0f421e3cb4b844900f601cc7c385b709da5b6cb6e86d30c6e25c4b2b88dcadbb3e5431280970be15b6e3c796a129da5b6631b963ead2f1e3c2138f172c7e1894b4d9696adaf332c6108cc321e62f9ab6ac5f50bda18cc5bb56d3ab1e33629dccc3327722f3ab68c8c11e4d519ea338f26ad9f21d40ce56cda5362b0ab5fd6bf18fd24964928cd919aa24b4668516ba2d6301a96ec46925b95b2e2ab849509715a562f796950bd95b266198839186d5b1eac195dd08565664392828f11660284191537f98224dfc5eb56c3995232946538c152c362f6aaeed6b52b321c94aee8441088a01ec7c396c311fa197c0b191c102915b161d58c38ad875ad4aee8445051e1104acc87252d6212bc8e08072acab02c41fc82b900c15766aec965512823152b60c8c117e95afe63585fb19215af62668fc0a6ef33346358cd319224ddc66256b999ae33246338c8d198236242668ec31cc95a968bc8accabbb5ad4acc8725051e1004b5284af2b0604acb1895dd122a1b0c3579581116602840a4807315522a8c0128037141e2a4c0af843f07aa250c19f83ab286a047c4e4938f142e4082b52d5990e661c9414796a50d863e1cb5c88b30cbe0284832805d1ebe552c19156bb954622fc56156b9ad4a566439296b50d863e1c48a88f7051e22cc32f80a1064610ec79388b51f195ade6218c3f1896368462756b580f23e1cb1a56b3879e0eaab58d4672d5f31f44638c04a8cf2304a3356ad917e30a2b55c07b087d5a96acc8725051e5776459865b0cae0284b535599851e511cb529583028e0ecc1de88fd2d4e195caee8421084a5664b5696b120b1566635e9598abbb5774b52828f2b06051cb538657076623f41de94472d565abc22380732d63125c45956af886e3414acc56ab886210d4b5596ad8d5a5662b55d5a71166125c95f9058ad5356a48c456a79f0e125403a56a5abba511c7c088fd2b0623dcb18816308c647dc0a48515002a3ee425d56a38c425a5ab50d68f0cb959a6b348cd4a87f50fc5fe569f98460d9460355a1801a5684793569d92de3642b4dc6bd0022003483a5699a41a195ab4bc5ef0bda495cb4ac0e109c600eab49c5072d155a464608c00ad1f58c42e75663acc6476ab46cf870cad5a2e24984eaad13332c4208cc2ad0f00440069596ab7b56f4627894319515a16afd88bd2d07317c60b8cb319623214b358bbcad0330044a08beeacff30c445b8c38acfb07dc15c567b8cbe051cb3cd07520b159de3ce92e6aceb003400c56738c1a320ab0dc2051a295776aee961a99db33b460f835f18a133b66718cecacbf31041b58c0eac370fecb1a961b2906597c2228723297d59c64978ca8acdf334c657894519ad597e1fd96351a0a2ce4b2f865c967300440068b39097d11862308708ac370fec32f948300ee586ca5f879b209e4dbc47e566d82c64a4ab2fc91511ed24964928cd7124e333ab2bc4692cad58c604c9630acbb3344629894b1959595e2338708ac8f576c66c8cd1126632b2b0dc4bd0982005459c51d38a0e124c25e428f851e511c00791d32c8e597cb0d56478e221cccb2e561ba3a6586cac1564199b2334449a8c52a3a70a3c8e99447001e0b4416b82df0116005cb2b87110e6612d43f181e32c8e3e1c18d95830cae59040b1815f0d2e23f4b338ba72b9a1e843d4863f11a2235c312863709125914978cc691996330c6478cd1178e59ac6104939997e2f8c6328c1d17864bc46454925924a24e2b35c0c928b559a64608c02accf1794275566585e63122b23c0132c8d598e86e8e92ac8f173cb1895829c5338a4b238cb8acc322f466c5657acae597e38d9648acaf01dc8e980170026560c0a4963100ba574425d51d3851e005c8e996570e221cccb2c965d001e))) (q (q (ReplayFast.packedGroup 6 0x3f66b2482810fc61f9c29d887695c7064492b444999ae33245f28cc1199e5b6c60f44179a3e0fbc8b443af87760ebc15c43b1851e158c20084170e4a1ccc1d8964915c656849a187a10f1e1e9c7af86710b9219eca5b96471fb21124221936d11825c229b6cc0718022ff45f896bd17e94bbe6178c09179e30f45f68c27186630ac5d782050d3618049774fd9ac925b844598fd91fba4db2ad0c01708da37f40ca8010a6fb193c3f0859510ed4d8e2e1937ca6870a3c8ead7052df1432e49196091b365c4a571c3b1082e1c94b248733051e158c9b1846d23aa1e843c787a91ebe19c433e867b296e22ccad08ae3085e3f649a14ae3887e5a5c46090cb15c55a5e9b28c04ab4310f47ee831b26db0c74b5a53638c9e245c3f051d5851e47543389716a3ab0a3c1d8846d2e0a47529a1c3231eb2382c00651d58762105c392828f1b824df428c87ab0f46475276ac00f1da94756b24856323aa4d0c21796f30d2a0594330853b2b414d0e200839d087e4d0c0c381272de25baa8eac43d11663f7418d831d1dab4d8c8c4446d802a14f414d43b1882e1ccc392828f0ac6128476a936d092612a425783b12d2e11b48ea97178cea5ac28eac78f032a1b4c03d84452c7e2a0e4b28d9a88db1ea43d081950d2e198c20086bd0d560044b588d1f150611b42fb8633084e4754b89d7132e2a32a449a8c46ae2b24cc49b8c4eae2732bc669894b18a947563b4971112122ae455e8a2d14c6475462b8c7118f2529e8898bb4a3ab529c4638bcb17e22fe48ea8baaae2331fcb87c8c7180d5c36667893319555c2e498892d189d5bee63d8cd718ce333c65589091cfe3b2ab4bc41726da12bcb7c56418cee0182a21c1950d7a022c00882df0ecd0ec620b936d002e005476a872507614db676a828f082e1c94b7d8671096a17242e1867b26da510c3c7963f032a1af445984ed0be20d346f58441072e447c237958ca8870a3cb8296faa6db0a3cb7d94b70cf6170c2e4867d082e12d43388ed5032a1ccc39286bf122a1b0cae687a911ba012ca21842d08be1194007936ca88722cc19f8195252a510a236c4410892366c6e7846d05ae0ae28f8c0732d2d3b561478ed5002a47c2aecd5d92c815c266348c8f19863344b5e8cd8ae0f31dc63f8d8918e93b5620b828f2df619c42e1867b1daa5c1cb82878f2c8e12d4200963f0bda130cb848c69198633447e08cd8ae13563c4608c0117fa3f045f8559580f25652b83c28f2df619ec20b87a12b993b5614796fb0cfa105c3928d4b1daa5c1c4598f590cc23e1c2c7807b1232256421f5707851e5c1633d95ccae0730ac0648baeae03587c60056ff999631a46478cc31b423342b7ec2df12313b5621d8ed4adf7105c3998725051e158c7af96f9ac1e56ce45d95b2adef078c03956f5a7a23c9ab79c9531b355bc6b7688b92ddf32ac667894b18a15bb663c8c7112963102b75d6eb2c1f583c63d56eb917231e46388bd5176a3104a80c3832a015236b75948d199e250462856eb98a633544a38cd09dab3b547ee88b2adc7165400856e1a3625aea7ecc27f001e1c6c7ec56bb83220634038831d01455916b228c3b18a63014b54c3cf15c55a1e1ed83d517dd58d600a95dd802e0c8a20bc28f082e574633d8f80ab335664656893718a556664958929188d565e33d95a6ab2b01ec224546f80220034793946d801e5652571cc3b195a30846298cc319a22b8c5f35443916651b404f9442a8db03b4a21c121073547c624a829aa3a70fe415c4fdd86360c7403a4ed59a963e1c006829b853619826a5c079031a3e1c3304417851e158c1fd91d31b7e4f7c26080150a2a0a6ca4186750cc2065420b94bf15061b4c03d84451b261122541c5f111660d346f5844108c3259488f4417802e00541d8c6c32a963d1214dc165031a0522147c28f2b32105c14d87252c920ec423084af288e352c541962100ea244c3d0878f10ee3b526a5ca83122e1f8c1dd88b29507196c1de856e876346741f783f1076201842ab87e688c3566414d87252c92105c1478fdd032a588423087a709524b02230cfdd032a105cacc829b0e4a5924230828f2d96352c2ca80111506244a7eed59905361c94b248733082e0a3c7538d290cae510c56180750a6a3d7c45c918888c30a6c39284172b32118448b8ed58fc60eec2b74461882e56641478ea71a525aea14dc417053623f41f783f1076647c4030429ba8da3b54a2384171fba1184b109599051e1da414d84a725a74b4c510429ba88e588434b8401241a352c32f882f0b2a0a6c1df80110fce295c489871316ca243c55c8ec10d4e4afca8e546da88e105c7ee84612c4256641478915122e1b0c67b88f72b2d118676a84172b320a3c16f82d72c9211846a588b1028e14d490683c90a2a173c058806124170fbc7c04fdda88e105cacc828f1d4e34a432d8073144201d41d988fd117a3c9a76ac4172b320a3c1fd9635244a195c2308d4b122e165400884bd00ea4b04722c7ad0f3621da6a5c7e5077e197a230c2df19ee01ca20bd599051e128423087252c9239142579447096a12dc20b946f08c23914257828f096a511cacc87252c92128425b84171bfa0034b5a4913801a4b0a20bd64908021da432d86571fba04acb1881490a76283c2e7805b02c6057c2fb946d11fa1f8c551882f12262a045b684171392) (ReplayFast.packedGroup 6 0x5804bf788bb17de10249b657ef91762fb2bf6cd310d4d5d5e8ed91471209421647b88fd2fce0f3449187330e4a1da43de8d9d1126415c3f196cb04ce0aa4842816302da196c8fb86972fda30e466b8c5108125d5c8ed57ed8bee1a5cb088a951b6a22ecbf5cc072fd32fb48ed8beeafcf12d4b7c57e59e462fbab96d6d71d865cb2bf1c36118055cee1a9810706b5494eb9d92530c163162bf0cc27081230fabeec9092fba5b8abefc06f24ae0d62beec8412f9d5f6e2c884ecafb323045fe57c38fde220a834d0692f8630d2bebccd11986323c63497312d793cfe79f8ab8ae6730e4b998448afab027401b5449a8923002be9cd7f151d454e8a98c3cafa330e4b5c840918a15f3e619840918955f1e0c997c6af9b103c61257cbab92335abe4c18b0be95f1e0c5865caf8b5dd448257c39d3a30daabed57d0fc55f064608d0117d54cbe29d932eaf7f0bf415c5693850a5a4abdec03700724d42ba7d0452d962ce4bc887e706363f34ba781930cb95eee617869b18555ee6603837718a9451e8a38c4eae8f5d1cb1843fd855e0ff2bdbc9c31a0159b635586212cd95df6b6584b916721f843f3977b00ba004cbbe807910ed5ed60b18f58acdb196cb3685f2af4301e4ba386c10cb55daeb7b86b12e8e196ab92c31b063a4b6ab7bc53b0d5a195ab49c7e31dde5bdc43b564f9dde0d62515d6e90e4a573447e8a2b2f4236c4af9c1631eb222caa81ca9d1a6222ecb804ead997a318c87895f309f536c632d865f0d863e1a515d6e92b9a23f41e688f712464d4c73596f30e4a0a3c25087691a0e28ac34b86c50d7e2444b4988b32ea61f8cbb28b7f00e60c74b2796371b6232fc6328ccf19163a546718eac9b6358dc6d88c671956330464685a5099a47ae8f594809b6358dc67195029457341cb7495cd11fa0f3447b892326a639acb798725051e12843b4865b2af2195c09581630aae4a4c030976b05524d0ca4c882f1166555cb2784ed1b625c94b1b8c3918ce32ac6608c8d199e314460f85a5099a100c27d8a2b13925b12b92d63719c6233c54e8d312e4a540e4679503153a28bc45d97b0af6732943538c5caf632fc45fc8f2f17f95ebe024839f04b5593e25a87ab2c9d5eb66438eab177d5eae45d8bf8af533ee425c57a798ca2f0c60e95e51f850a76443829d11015e965da8bd521ea3102bd1cc4b27de2f7abd0c6c500f25a32bcfc3e1184948166068c1518221694902579d863a0e1c59e503182c640c2bcdcd3128b95e661ce811eaf2f30ac6088c4308064dfabcacc0d1d2a3062902cc0d240a3062bc9cc7518da31c4a408c56a6c305b49b050b7a16e2e22bc8d6cb16725dec00751f18d8647c2bc7c12107415e367c3975b0d86247abc5d64b17d95e26627840318395e06bc08c0eaccb59945ee5787833a2e9c59a5785841203347595783812e00dabc0c40318815dfeb9f86f111ed5df60a482850b2a1972ba6d77b0a6a5d4c3f1827b2e995dee3f082d90fcd5de61b2837d17595dde6188d01182d5dd6bb98839183a417c61b57739866417c60c57718422078abb7c1ed03c55d1e03b88772e8d5d2632b853b0b9e4eacba4976d80ee21dabb5c86904f61f8abb4c14300e1555e18e9556aecb5d94abc5767a2720182bb2c713208a4d1c3628911173e1f8c16a819caec71974380818302915d8643682190ecd5d7e35585ec89030c04240575d91822fe21d8c3b12b065cf42e7575b8b1e3e1abaccc25081e3022babc9c307515d562f8809720e95d4e38d82850fc55d4638d827f0fcd5d1e09c81432e8e0182ba7c18b02860d6c0ec8070a7ef4fdc9ca556586b60d4cab28036ae9b018414580b100e55d2e32b973d0cbd5d2632d93ab10e20264ba3d13900e15d166478cc31d2a31a2ba1cfb911f95d0620a8c0eae7f560c8fb973d831e58c2b9dcbb70c0e2ecab9cc22306b55cde35e86c10be22d5492b91a520e95cd66558bc50c2231ea671cce319da2faab99c415183d5cc661d841518415cbe28a85130dfd5cb661d8cc3199630844208d00ae57197438081832d415ca63108e6cae4f30c42048c48ae43483425d85630cad5c5e61d840918a55b8e61a840918995b7633d8dbeac130c144555343801a05221d8c657275601e47c3428f851e0ec49a196dd092a125cb718d4b2c121ccc2578f6d2dd65c5cb908447203a5ac2b91d723107220cc65e5725997e31943538c8aae4732fc4208cc6ae435c741f796b0ae2f347cb585609851e57441d896dd2dc6352c24b849526860a3c2b184c10f665bacb8b94831eda40741f784472e3a582445957179a3e520ab75d7192e2d5b769a183b1051e158cb8f96dd2e421c94399878f0f523d7ca5b96eb1fb15b76147856326865c7c1d884010ed25c8439287330f1e1ea47af867b296e5bac7b688b306420c7cb6e56dba9da5b6c2f856eb886e109418a96eaae430a3c2b195d1097d5c7e3d087ad09755c7616b82d105714bfe218831925fd5c6e33081650d295b8e24b84950fce592467b83bf0cc20654b715719886e1b0c0085717adbe1982b84c2810fcd5bc62cb8010add70ebc45956e199121a6c65356db8d7a495a6a5c1951a955ad64598321063e41d2b04c31f03ed24ee49d8cad19aa25246295041991e3014610903f178d24f63618867208124ee49d8c51128632aa49dc93b127a311aad0c6bf0bd9)) (q (ReplayFast.packedGroup 6 0x3b149c656bda0d63f4455c8abf140a2654b5e94211c964d8c88a56bda40a30729b1c2051c962f42902cbcd21aa302a756c1b914561e9c39987251ebe370402e805f0e460fdc47e447d945a3b04b618ead1cca294423e95e5191511f67608a2d240a5e6c10284cd17ad11e661e8cc519a62fa462a90b5184506e651587a70f52012c3c787a10e661c9481887692d6206e49b185c9296e19c4b2396d92fee5b4c49c8e512d7a0e5c88f8129024a11e423e81af01aa0ae483a827704fe5b6cb9184c31c49394661d8cc319a22f9c6028c212e62081441c8d0106c23942b5ed6bd2ed723046008bfd17962eac5f5820510720db420a8e511a0124e6b2396d32fae5b04460893917e218045fc4e2591822fc46008bfd17f22ffc7128fb4adb31e8433887a90f1e5fdcb22545f918230ea0dcd6b1096e28ac3d387a90f1e1e8439290310ed25fc40dc96d92ffe173a0dcc1b90bee189431b96472da624e46568cc318d23344a2f8c8e92735b044608bf118022ff4a2f8bf883735fdc99785b70b9e0294ba3865b0d2e06e449196470e121aac0dd976b1272249c6618c6917ce323c6028c212ff22f1a49ccc65191630045e1860912715daec008c9083734cbcba3865b0d2e13b40dc97a10be25d5405f9753105e5dac6618be719b23084b988205120a3b1419e576bab1e241455c8ec111822ff4ba6cbcb1d9a2faa0dcd32f2e8e196c34b80a5009606e4369818903265d341cb8126ae9b5ea4bb58cad198631a4647974d19b15daebd496c1118260045f88bfd17f25d363008f2083734cbcba3865b0d2e02942db89712ed61c240dc81bb016a0034ba6882f3006330c6348be7191e33646028c212e622f1c26683611e35600eb609801120a2ae44608bf124622ff2c00ccc517d231ac6038c2317925fe6102803f06c2032430492f2afe35ac425b8a2b0f4e1ea43c787a10e661c9481887692bb25fc4bfc98012e5a3362c00d6bd11825a1c6008bfd17962fbc85a8beaafff5d2cac18f872ffb01e4b1856d98f4e1e3c31296d8aff31c94bfb57f1a65e13b4bfb97f10c4a3e54bd0975f0be222cc4bb8deb020e2372bf8d7f72fe218fc31b92ef2ff25a5abf8d5d92fee4cbc1fc87690b9e5d1c32d86971166026c19181df0fc620bc43b82d30572018405997f1198633445f38cd918a630841028e631d8d5fc6b6097f120c22ae450297fd184e48c461957fd91822ff4bfdcbcb17de3ebc5f557f99182597abfbc8b306360c74b928aa2afeb16dc03c85872d415fce6268c1b197a42d45f04ee1aef64cbc77057f1987a33146698be918aa49cc611579f8e4a22ca818ca2b051e5fc4818878f0f36483425d84bd00ba158c963974b1166173c3a7979eafe328ac4a68f7f11ee23e42b18dbf1a3e0acc3928f5eafcf4e145f657b78fb622cabcfc8d1123540c68188f80af2332c4bbec8c517f959ae0ea88b2aad722f4618503194565ac414787250f421e9c459956b12b2262448e891b0d2e1b1435f86c320623644bc894b70c9e5e7cb3592f0ad53309c619977d186d40c64ac936311ae5aa496390310cbd59ae4ac828f1236247436186bf0d8a1a5c4c4872511661e9c3d487a123aa3644bc894b70c9e5e7cbec966b2f5331946548c8b1802180449c579faef65d440068322acd72304b35579b98c6586c5e9566b97e22fd45d58beb2cd62ffabc8c5cf2e96026cbc6832310d2003aab5ca2b0e4a22cc3d487a1051e4754ba79791180a55acb2f5791ae4a5dfe4609696aefb30ac5d78c092cd630d2bb1cc4b08063062ba7cc3b2d7b23045f656a991a2235c48e891b2f1a1b1436188692fbe59ce006800f06455976ade965cacdb438462c967318d9597eb548c52a58f197c8d48f58a3ab255c9634a2ba3aa28aab29c67b2c1e583633d95b2a873265486a5355995658dc646943926a957ce7d7979b140d3ebe1028faeaad70c6c18e8aa2a10b56847f6859309d93cbe6618c8f19a232b47978c6896735a1cbcf8bec94575ba451595cd11ee42143c68b3912f225d425b96f896735ba484287930f1a28ac59c95cd11ee23f4bf383cd12461c943b4896b2f52560cbbf95630256195cb018f8700f258c48fb85f72ad630e46648ccf183e41ac1d588332f6d55aeb2988bb22d655aa8d0d0dd1e4542165158b392dd2573447b88fd2fce0f3449191a1187233246608cd7108257cc25b95831b9e04ac8428c50abe71c94b65865f235257ca8d0ca2b16725ba4ae688f711fa0f3449195b3096e560c6e7812b2c0222ec5f68bef287e421620491291e452ce6b748a2b2b9a5f9c392828f210a1e343c98b3917ca333c8d08975096e583a8d0ccd7187223f41e688f71246314417991a12ac6583460f51a198725b2cba787e7183e099c8d04b39a10a5ba43c9878d1456573447b97e70e4a0a3c3b48b3912f225d425b95b2967323f41e688f7124625ac59c96032ac622ec6008bed17de2f2c5f582f32c1b4abc8d08a1504ce36d43f1882f1fa1558eab188b296734114b6584b916725d3cbc887e100ba157400986b1105e5d8c2fb960d2ad622e4b2f88ceaad72a545508db5132a3f445e78c37184a3024207956aa10b5ba451595cd11ee23f4bf389230e4a42143d2977d096e4cbc6e784ed12f259b4bf88c3918ce330466b8ccf18a2323420496bcafe323dc47e8dcf12f24cbc276966d1246) (q (ReplayFast.packedGroup 6 0x3142a93d70b2a4d24be4978cd718a224dc655492fb06224c44978c46b06332bc4a48c54b05731ec64684cd0bf63d2aa63c8fd0956531ac13cbff18ee3134653915b17816046bb087beb00f24249708e9d29515efe13c97bead7f1e34ad353e3983e103c62846138c2631729bbc27930220ae2970cc4d13fe306a25ed3e3191908ae8d4932f2ef600420e3c28f1456071c25e892311ee4ddc69486573062155cb8f891d2c8e4b84b9796571f0e483418f95c304fa01ec399822aa5c328ac14085572e3e0a3caec92e107d23fd2b49cbf92cf7231465153c39802231c63c5377945612f449188f72cf547c6b5f9376897b071c51591f1278612f432b865b2cae60c469d8f870772570c1f782b300f63e04115c7250f5208aa25ed3c3079a47c40e38a2b051e1da434b912b244a197c8d4813f076e0ee4b49901d07de23dc4a688d111a625844b188b32f3e4a54b3c95c303ba21bc1a984bd0d7a003c17082e3062e1eccc0395e0b02f231465d5807b00e5c8c4828abb157e3cc44ca98172016221c3f68c5f0b4a328ac0bcc01183a52a4627835f08a9601e6668ca721e2331cb918f359e6a241225ec3ef00c21da4c0384bd0f66605ac03c4a123ee12c49689639279600f4c0388c52c33321462f8cbb2c3251846515807997e33146528c8718c2602c2d286011c4228a42815765a8c21a9ab49ca2b2cf74f0c8f8912b0cbe0edcbcf8f809f4725547d154c1980e2ff44c78bfe84573db411553c3a3e228ac14788fd2786595cc18831f29814f0e9e1831f0786596e0f088b2a78744ac9129322a3e3071c515828f2eca47c469486570cb650dcc138d3b028a0ee415993c32f6e24829e1c5572e3e14ec51592e10e36596cb4952e18aae5c7c29d80731c8a1f8c39292d2a3e35d940e38a2b051e4f0c8f883f107de23dc030894d11a2258c2ab967aa3e30a3c51593c325c25d94c0391f12645601e1478a2b2786601cc1a9807051e28ac9e181c70b1a3d6c906879b076a22cac03c28f14564f0c0e387250f1e4cbc1da856ea5c35d940e38a2b0f421eb490684bd0cbe0ee43f28893000e4b82bb2ca2b051e3fd447e97651a524c8a722c8771c8a1e3c9065765b00e0a3c5158ff5038e60ac8ea97650d7e47c45498a3715920064525955b09421da439287a90f4e15bc7b68a1314ae487c2d28601099a081427d89b3936628a2c15c28f14563fd4c159833306b489496958338caa0f1419092d2b057601c1478a2b1fea071c392878f265e3b8432a83c5078e0c8414380712de9601e47e92e1838e4a063d08f808f632494357948e838f4a041478a2b038e1ec497093c39746195490552e1a7864b847adc8b10caa3d6a7fac31f1fe94a0647e95cc876b0c841da807325014f0ea9a8557278554d632f83b90fcd4f0ea6495cca4170c7cc0351f18d8a0c840a393032c411ec60e398272b99071e0e3892311ee60e20e3d83523e260ecc1581c7306628ac147876924161a5c895865f235260e4c1b822f0f6212f447e881d25060ee444988a30422003c2b586bd2a6a56ac5ab8b9d1992314466096b90822104c20793c3131d084610882e0b06f60e4515920b2256197c09f91f130661eecc1b88fcb07360cc7c0520b945660ac18f9833051e482ac1ad8331f0223f4515828f23e260ccc1598352256197c09f98390f6960f6b918904b07760ecc198e6b1f01582642f895d2c1160ee5158db1027e0514c15831f306647c414787b5306a1b0c0078283078660e67c0983787de018425894beb06b0c7c905d20b306160ce5158725041e60aac18c6570cb6155c09f8060b05f306c2078c4cb05728acb2b912b25c3489497051f194560a3c8f89045257a60ac18f8289001e60b60a283cab05747c43898a2b25c260a619088b2b04f28acc0d9436aecb4114147976510c2141c7f684eab04b22ec5ff5357929e569a8f8d1f11456560c0a3982126ad402e74e88332015608e2c885950ecd608638b820ea41709f490583c2b03f0c7cb2dc7172cb6607610f800ea3e328ac8f89583096e04fc03095cd30370fbc47e51f18f2228ac392878d2d9648948d4865723e222ccc0cc31f301d47c6459831f23e1605eaf0961d1186590aaf8d5f1198938be1028e2eabe332fcc0595f0b02b33145f48c6b1922308c62a833b17913cbe797981380065bfac08c24305c1603e039807500e25b3ac06ccd110663362a54d4a91839602e625840f18316026bca8c10a7df331c62693ef17c1601e14483caac87305c624840f2c855a0eb418cb4b00b0514358865cacb7596c00754f7a9ee2a32ba4cc1f18a2103cb5c56138d5e584aba3cba300ea5cde3f0977b10ed28ae1478a2b206206e4ba396dd11ee23f449188d111a625844b18965079a3ee491d84bf097647dc1d887b30f365d2c0b697490b1a018434b973708f24e049c2906b2eae231455f8cb517ba50e46245737ae6e416c36991392aae064c993552daa5a32ea367c07b0d9d600e45e8c84b0035d2c2e757f9917a328abf8ccdf18015f5e1118352af434834ba5574783723e02756d783264d06e68188a2b0e3e1c943d0878f0f521e9c02581b91d5a19ecac088fd096e22cc391892311a2234c4b183cd0b9e5ffc0b6809b265e018494f8b11016a5d1c093831b2272196c05f938108f220bc34b96bd179e30cc61b8c2518120814a3e840f2db3) (ReplayFast.packedGroup 6 0x5cdc14991d312e2528c46b8483055e121a8e9c31523a5427683591529c3f30d461e8c33184a387c6044f0980965e6276acbd7190e3b34608447d945612fc0e38563051e11f428987a723aa2474b65894d2e35144e51596f88a0f31c42d28c5688fb4b043998725145612fc0e385630cc612843b485070f521e9c7af804b2d96124c7b6866102ca051403097092d6219d46cb83ef280207048b488d111a65b549e5966d2c7257c42898ed5302a11f44638c7088fb11f434d8ab9300d3b56af88c91190631646218bb708fa16940d48f088a2757d4bd44507a5821ccc3928a2b097e071c2b1828f2de2347c340867507de45a44bc97bf3072141c28984a9076a21bc84e84a91e0a3b52c1cd6cb097216f4b84849310de19842cb8145002142762cb865321393b5676a8145307601c2960c7a10e6628ac25f81c70ac61e8cb6584b9092619840b2814500c25bc41f791691142224c96094f2ade328acad8415982b22672adbcbd5040a303a818c8c117fd28ae0e38a2b2ba138beaad8b6c945712fcadb828f206224844179329038e19c42e184a10ed21ea43d384af2f3e4214515831f06320c8490f80191592295c51b8a93142618042d284cd1c5d56de0e395d12062071c33895b70cf652dc2e184bf051e1c943d384af14560ed484e81472c7a4ab418f979eab6f40c43d095d1038d0ed6b8482810ca614ecc1d9275076a0f1aa53cc531986332c70f8c20a58309e4b7852ad807600dc2f9509d8cc260ec93a83212d4d40c6b8281c6897f071c2b192c1213a130425f86bf206113063c7879b098140c60e38563258242749549031051e12fc8ea94a709821ecc9568d972dda5864adb894b2a57231c5f754a7897e1b0c362828f038e40c449192c112363bbc41791d50ac6427495486510d2e1da439287330f521e9c7af966d002a005c0088869255a347c3408d971a724a54b7680bb1e8a529caf3952b017e60e44a58c43187e3d246255839990631747a48ca4aa570d6446b952b2c32252c6218c3f17623a946255619918e2fe2af3cca712963132a53d86119154ab634a965d00b605ac0b89848897f071c2b192c1213a4aa4818828f2802529c9ef84c1097e1ecc95654a7a58240c40e38563213a4aa4a00828f0e4a1ccc3d492ad1ebd5006b238d972e254ab600b89230c9e19d437486770d5a1bb4c1f95d900c25cdc4379858a5531e843d684c0a13b40c449192c1038e158c14785c30b9219ec33892ad25521afc36095992c8e5c7c00a940121394ab6491878f0f361e5425d984f2c8d4aa60e386710cf652dc33e85c3258240c449186510ac60a3c95488dd294e59749568989072a421c3dc84a71456610c1f582a50909529ec1c971ea553071c338867b2c31416615487e6a0634b0482c90310f4e617a818d05920621b0435e86bf0d564b04c2b81c70ca2193c34b85630cc60a3c3b484c109721c943c787a900225cdc02596b11a3e1a046cb8d39252a4aa47719711307a2af453193c3294e231c5fc8bf122262eaaa53cc71294e315a954d5e72552619e6628be9199a31546118c3d2c3634cc7d752a9abce601c55c8abd140a3b0453198532d863b2c5ea8c75181e081495455e797c632fc60e82052bcd416681886bf0d56071c328828f0b8652dc82c84a7145649d4c1d83212cf141660e3867b206241647c05865abf63342c22d69119a1610e1f583c6a0b3071ca5b86bd25821944147878f2f3e12bc27e8a2b308660ec1908072a063615c96081c70d2e198c14784a120b24754c228d1f0cf6365c4a688f912360fbc154882f2062344cc278f3330bd5ec664288c517e95e4e4618cb49e671da43d487a72cda3cccbd89793118e618e9c38bfcaf6359b4c308a49137e28bc6988a5f2f625adcbd988c72522315a799cc8b18da320c62c8bd718863b2c2d282f31e6629827a4c6a7099a3d22c30ccbf2bca3d2ac22d6b11f024ab60e394b7051e1944bcf84af145660ec19092ad289d41660e398450cf64164c2fcf9917e661764618bfa9b2f25946cb5059838e611433a8d1f20b2125c367867b30ae4b0434b87690f1e1e9c9be91f12e46241455c89bf2c72231cbc95845b08a3e02c2dc48511a611fab0cd4b720b2129cc2298570ed2416cc2d95ed117a58646585059838e19441479058b0b7071c3278cf70fca0a045155845b0ae4b040e3864f0ac61c943c787a730b6416c3f0985d308a12e2c2ec1c70ca20a3c25794b720b328acc1d927506424162c2dc1c70ce25ac2c2cc2fd1b22121411482a905c1615e0e392c10f42158c3d695d109816156bfc8cacb0a7309c5e98c61181a3ebc61f585185b20b543b3584f8d861b14a688010ace324b4b3856efadde5eac4a4984d928a313a960d2c12df134e61f78d38a5834b040e384af2b2d3b265318ec8a583071c328828f14565734b6e8d1f0cf65e7cc1d8321258160ee18f827d0795071e0e38015092a125cc1d984b91fa197c8d488b3076e4dbac24c959090a4b3c48d5845b08a520ac23c6bd0d820042c22c78f095258fac21c6c12db71894b6d58418b2a21d2c1fc6ad0d620042c1dc1c72d6212bc7c056b7ad6e3132bdfc3eb2f7e0182c1cc6c30d8a246c42f8010ab33566466c8caf12863152c1bc8bd1891500e9b09402b06b241442092e0b067315c30c8c70afbb5f744825831aa4e335cb85cccf126a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10cc97f929d001d38268b4972330de333c6338cc91c122b6c65585a511022a1c5428a771b6a1f2c4838267306538264bc8e092e9161beb9188bb30de2ffc55b952f0cbd61bec37983c889357340798e0507e204fcbe8880d2e46208c41087eb0ed21ef4c388cc11992112418c83c9078a099c20087cb1b124fce53d8aba889333046648be5199e307c224961b08024f8c535984314ee4fcac38d16930e227c4309c61312f161c6ad988bb25c62ff45e58beb0d2e0814a60586f8d2e196abe8d5cd26d2205c0798d9d0f461e940dc876930de3cfc6608c3918a2300c6648cab2fa210244638841120e31ec55f867b0b96189c4ca8e1b17893cfe85295b3117619ec2e58bed17de50fc2fb8f3f1e4561be40b870d0e7a12f447b91690566347a9b4c8170cea4da2c35c66102ca4a32759c5dd0af7030c75940d381a600da2b8c5710af62a247608e64b0d317d428585eeb0570594330579d86365e748f146778bee17b488385ef1716412432b86610cee4a4abccd2e3296e4822b7dcbf106ca30321c2cbf306ca303a0bfc5f70bf65ea463d417982fe05e2053c0a71d610dee1bd8385175505e60bc80feadc3068c4d541b98e5e06e2b66c37901f95ae61f59432aca7242448294a91072602ab10d723120d57de7988fb4aa5f14a4a94ca770f91527676096ff11825c02a19c3192a5d4fd6a5b929ca7c74f8c66b52e3a96e196a960c5412449496eb108d28a43b594c68250cb8d8650ca450cc69099a323a381c3bd0df314dc33040f3838e5734079870d0e7a105c25e9861076a347c8ce83f100c214d49129746876b1c341598fd9076a467225ec70d0f4a224ca164417882e23da114c3ef1a3d03ceb0180f32b9a1da4b91822911621c3c38886f91982333c66494af028e1c0c3d58c67097a432cae086631a3e19ec1f792751d6e100413389072df62adc34b8a770cc214a43e844bd8cea23dc69489230d2e1aac25e8e9c8e07051c6648cc11142432cae08d1f07de49d48b4870312f122866018be50cea23dc694892312d61a5c35686b118a248744c7800d21e607ec60f84312ac91be607995cd1142496cae08d1f0cf60fbc8b4897911721be292dc2292b9a071c33a88f724b64596388870f2589228607995cd0f7a184cb0695c0845303ccb9195cd038e1da439e88a1198208a43d581ef03e6319c68f88f72b8223f41f8806122ca2a3469495430d2e1aacc1542299142332466095cd038e1cf4079886f0ed21ef457592c12b82347c15981f122d23adc4bc822915194b065f28aeb180619d447b88fd12d60fc41f7831718a2487403081f521e616bc0e88c1f0ad214c4c3692a9886610c400748a1ab9a071c39e80f3114207bc0f98d1f11ee570447e83f100c24594962925b9a52550cad95165b0ae14cc379925a914357340e3873d01e61ef4c3481f11a3e5704309d2172b6508a657581f505663adc26b82290846108400840f3ac064fd4388870f116257347c98d9d125e1e8c3d287690c2652bc6648c5117ca3304601921d21e6307c0798697131e07ecab28401086610c4b5c86bd001903ce0a38d2901e6347cb5c840124e9184e9fa87270e221c3c45895cd1f26367449787a30f4a071c3b486130d2e4aa496088f711fa22841f883ef00c215a432a92c522ca4b8c2199798a5c70f2c9719564a2cb22ec5fe8bcb22ca5302960cd1f0cf619441f79275160a5c7400696cca55301e403d80750d7a58840a396371a3e49d4b0884012bed184e85287110e1e22c44978613255234a447e865b1a2e52745328a3700722aa41d990f306b64e4a954d3c70cfe3c1495492c08c2701e403d8075028e34a43308d1f0cf62e2c93a86130802111cb0895292bed4fd6b0195cd1b3a1e943b496e1198233245f28c51180648748798f6d183d43ce10293f521e55b86ae7986aabef2a54710cdb51c4257dc6c496e0b0db0c7c1e582e1028a003ac35c7a52b9a071cc34c73d03ea0accb0688fc9d6f0c8475b422983ea0acc1568aeb07863ccc18c81450451618629e849f0fc261662c99736b0af196c32b813f0a660182c24c1471a5249d41e28661296e19cc0b885590d2960e6a5b9370845308a4170801089af135c03a47038802107c224451b8e0a146c3814f3395d63ccc0fa5189801a4622b20c00f00220034a8e860714ad487e18c921e8ce719ccb20583388020f1ac0acb8b0be94cf6008925726795efe29d88530fc15ea633885caaf3310c400640f39eda1c3c38880f32e3754a495456f1a4ea52dab29c53700e957c629b8010a557017c9554613b066183c30954f797b6329c8798c14a5831c3c38894f715921a6c54952a99a2e17d28e9c2b307fd03ce5c580f300753cce15983c69a2f1c3c3888036945733047328cc888fb1e3c7c041c7837211f40e3856309821e3cae8451380220514330447d838e594c23e44bf98d632bc9878cd288fb071cb8295b0837328ac0dc985e851f217c48f41b9897e0a3c28991d31a2e071c8e98675145611f40dc84a9097e124c2898681092a198494985f50ac64aa46cb8015029201e4392866309425004b9b96392e225c8c79988c718e21a6c63651d38a2611f40dc8495145612fc0e38563051e474c8ea971aa3a7071c2b184bf14561ccc23e81b9092a12a428992a90f52005c00a8725051e19840b2814900c21a5403c80770306) (ReplayFast.packedGroup 6 0x445104ae38d7e2b8cc5756f18ca25bc2c5bc0150a8162d66298cad1842323cc528bc6b16319d4c5858a7b14e569cabf94be95c7625cc3490cb2652217c57158b3a686004473958b19232222c73558af8d7e625c865932910be62a499e58ad8876246ac55c43d1e4d62a635f8191031a628c33058a7a6ae03cac52c1a9269d628ec349814b1431b14b7a589f886e27ac039589d8cb658c42e9589bb1321b0c2da547180ba017ca38589990a22462115c7190a7a08aac4bc6bf123151c6a388060b12b10bc362891eb12710e4b2c8011001a2b0ac48c0d5006d51c629a9470b11f02247e456e5916e5b92c46d74b0ba5622e55c8a051db1287e50f8d88b11334243408d1d11f518762e785cb2346560a30bc61d0c2e31c2c43d1990b7216243f0588597f218745d5437d97da0df45d758839d862b2ac40c14700e961fe31e85cab0fb1044848587b8a7a01cac3cc535299161de0599236b0eb312c1bb8bfcb0e72bdca5a5567828e0c84ab3587186ca0cdac37c8bd191d61267c188f6b0670b5c1e257e584f20f0aabfc67b1bea4fb447b8e9f1f06058cabf57d184ce1f42933c01124cd5ef675c9828af53347c3278651138f0fbc140970911620f22099c9c70265501e18d9406af3b0c6420f83eb2839559e0579566ae9306c4b18573380ea1502b85c71b2f7e5c2c0075523802e1c64a91570b90aa5d4aae4c1ed04fe0ae2a14c7190a7a2bda757c535174528fe19098492852003251ac9051be228d22d4ca3f0b5103ce75780f32dcd56960a2927525c527ae38d831f13d554be1909848a983212426987448dc7108421191888b5333e42d481a10dc552d6a5b9436a95f020c042845aa31700348c55497a83a26a4ad2541d878a0f0c09f941c960f1c6458354398406212c3a3541d85020182908c03300621d227c8c5350ad13ace31a97a89d5f03ccad54a358cf6174c47e80a51f2128ae4b388fe9397060c0af81bc8c27174c31e91a2889302fc07f424381c2136401d417f9e460bcca0e8aba826330cc4208c3481e7580cae680f31246366c49793692a4e5c2a079d5cd03725f4407981310e1a203439e82431982333c61c883908921eac0f781f318ce51dc68f8535233a23dc4ba806112f231440b18f230cb62ae434b86ab137e32340bf8e94889320343868be50892300c57588c70fce31ec29a867b12e9112661c8ccf18a23c8c2048abf2872300a121c1b92b9a04c4406870d0e7a03cc12181ef03e651dc68f919d0a6a01840b68d1f0ba656ca121c1b92b9a04c4406870d0e7a5f443de8243101a1c3457587e70a6a58344ba4243901a48441598d1f0c2623da098c0f32fa257340dc87692e4604c419782431982333c61c8cc90892112c6cd896b19563abc11787ab18ce16947598ab9156e2aec7608a771e6228ac52885a1110e0a7426384cb057e0bd44f989cb146a082c29582710fa13ace1c38d9b12d6112c6648ccf2e4660f448386972f9610045aa94af11665e7475987eb11de220432b952f150d3ace39e81f31a3e525c02e89749d5f090cae684491806366c4b58cc919822e7458497d12e4606e43b487bd17ca231c63d867b23ea47ec2e985f70c7a572464691a3178a60f44c78f4b0cb64a7455c81ff04061b4c4df81751d6511261218cc901e630e4be88ccf198204c419797230ed231442048f2315722adc55d8abf1d8227247988995145629446018b9d16ae2c243b496b3079e43541d48be5058a073413687ab0416319c4ee85a1099652d21eccd1f11f9090e09897d12e4603ccae681b907b23abc2248ab714ee56cc33d85d32e9614a445d8bff0f921fac1ec87ab2fa257347578d9b12d603cc09887692b6619ec0dc85cb117658e447e846304861a5ca6081fb0bce4d42224cd9b03725884c1e84010d2e090c70288ef089119de33b9636a0c729dc79887c91e7f331c65390f11101090e3d581b91e7e23f41fa83f3292e5ccc12194cf0e7a5ef48318da4ae674d44949865a9e7f366c33f8d1f11e607cc183873d05721c446d29165052601ec7ae4eaf87b21eacbe895cd03723cfc55c8eae9e7f3b04ad988bb0cf65604b8085cb0c4225e2757d7d12e4603cc45d8d2fafca2fb21ecd7d12e4603ccae681b90ed21ef41ec87eb1c0a1a046978ab714ee56cc2e9974b0a5222ec3e48bfe9a5f60f434b8449ab66174c0b0865a87b30f6455c8a992b6647d42fb863d119e0dee45d837b17950f6679f983d0d2e583447e83f507e656cc757983882635f44b9180f32b9a1da42248cc1199e30e4b998cc9183e105411787ab1a02319c55c8ab71576281476089c91e6228ac3a38ffb0b42131c265820918722e745ab8b09180605ec6288d9b12d632ac2d28887053a0bd44f989f5094a25f44cf813107b25b120bdd6b31c9605ec04a8d2ea6b7141c440521191fa45a433a89789c133b0c7664449afa25c8c07995cd03721da422487ab24221fac70286811c12366c4b588bb17da30045f58bf926b62fc2908d5cd2fa203cc22487ab2e4606e43b4960d11ee38244b595b31176172c5f68c0117fa2facb1c85f7082a189c5698e1f86e22eaa704cce31c122ae454c88cf2b6617dc2e54e099fa2387a224c7bd214656cc45d91f517da30045fe8beb0bee4842079d5cd01e638141f88681027e5f4440688230fd61da422487ab1c120c641e483c505ae)) (q (ReplayFast.packedGroup 6 0x638c6558ccf31463ce43d58c670b4a08bcb798c51198233244188b9d16121da4c738247191a58dc35384cd14d629c476089c91afe298c54485011102168414e899b0fd61b9c331865b11fa04ac1e696c49e73338cc51809329e606e479c98b931ca583a79ccce317ca024cc5180f32de63144a798c39199206e4667876931de636479c989d2c1d63be6608c1f0e4e34ccb0d54f3b14606e46718c390126333c66080f30e1a63bc40696f3156a1cf46288c03079e53cc5f28aeb216a344c3f18c1f10d24624aab88b2a9e71c34406873d29e607bc68f94770a6a6352c77cce32cd163b675397690cb563ae6ae8a14b1cf100449058a399c65b9ab06c88314eb29d4542557d904607c439e4731aa563102087c7ab01e6195c5c5865b31465684949864d021e04340b1825b0e6223f2671c0932b9a55f4ad581b919c662e4b0655dd8b1e1502671c0932b56577467198e70f7963a665e8c4d18363ebc5f058e78cb606e430995b2b1bb381447e873d31b70acc1fb58c19eb23f74b4ac05d0a81338e07995dd2b9a024cabe98e32b56091c0dc96950f561da404980f32de633a467158699912349c5e05745994e06a45e04ce399c6540ea8188cead2b6364b06d8e52b655776b0695cca49b005c3878f449e73347c41186810cfe5bccc6c98dd123262cc18a88f331ae49347ee8f38848f03ccb798fed31b6091c32d865731465a54949809d1eba017468b89b78a825774459424781e6636c7f696f30cfe1a0412387bd30d24a4c33096951eba26dab4acfed31ba03841a695f11a6e00da123c91911e623bc33f8d1f1fda5bcc0dc87ab03e61cf4c60971d11621c44ba2971b249a5a5412b82470bd20d5ac72c67b3139638e33a89511f8d63867a9891cb1bf321c4188c8ab183347c48c8fed31b623bcc6056ab9f9623f27aec0792d5526dec3489b70c623d7407258dd88762482c6dd8a91fd9636621e8920b1af01e400a853702921982abed5cd012655f43db880d0e1a06e439e8aeb0fce14d4b0698d5a33a196c15998d382c60182abed5ab037255f4ad958d18cea146c966886710d2633c32e87d326a5184e30985cab18b231c5f5513f92a644fac60d71d087d5fce62783cf18013ece7d997f2b177164c2c7849f00e962e603c807710e562ae33898c6b14f257c9cd589b8cc25d44bb44ab590ce2ad2c35c1b9242e55f43de54958b265252bdfc09d1eba19842ac865aae8b1c3c9e3854129255626ac48811226258261538d12ab1314f4753986b2a4555f6a7994b725c6174c32b853510e153ce0f99130a8e31c34c6053ab8cfa52dc9469131054e1f8a994c53b15ed4a861888920a49b44c439e98c5057112f63388dd32e5e146c0c184bc99cf339c48e4e73923a0b7cc554daf8a762cc2673c2df315261a46a4949524ad2cb661883d518912a9e0c38191024d2966006800f254228824dbd8692b424a4c26c8e72914710b42178f2691270c1c23f4677a756627225ec6711ba618d420bd6310b990dbe2b386568127629c20b98a70f460dbc6338cc101e6024c35f8c8d099a3e3442f86af2c6e1a5c3d28be5037212f44498c1f0cee5172449d8b9123512f64ae8c51122a228c44d87a318ce1afc64684cd1f1a217c35796370d2e30e43d28be50ed257cc60f84bd03f61d263a4867794e226bc74a44bd85c22cb4458870f0e225592049c36f1872629c3d18c670f4a2f9466080f30126253cb798ae31a6a314464684bd099a19da049c0932b611c9ec5d8cc0812703cc04980d1929e55fa049c36f198203ccc538c390f46319c3d28be5012612f460f80d115c6323426695f318a21be48c4842f26511be642f842d123d03461b780f3012612f460f8cc1314e30e43d18c670f4a2f944ae80d118a23234354c4cd2be512f625e9329087a462225ec43b265103461b78c3919aa03cc4ae8c5107aa224c0498cc1314e06e425e8cc90f4a2f943b48fed0802631cc548663231210ec60f8faf1406281c55389c91a6223b41d487c31d99024e07990cb01e621742b5807b00f20dbc66a8cc1314e06e461c87a318ce1e945f2895b12ba31440498c8d099a034433bd5f3183d03464ae807b00f212f499498c70cfa52dc06888b31fba3d6437c40d18e221c9c14983f929e5024e6288cab1872319c48085d71fda1004c63843f0cc60cbc33b9109178a06a41bf8e41007e286450e89bd14c6040407f86e12b12024c35480d1136e296225ec70d10a22014c61873d097a247a1b7d8a706de105e07995cd102e105a56bc4392a5e01c220bc94f082d0e0638697be86df03cc1b7894f2afe56ca1b7c0f31cde629c3d187a50ed20dba145c70d10a22014a38989b0fc65d4cabe924d2c120a2a1b7c6af0d7e339c36286c30d2e22d46618be718d23c9c64784cd10be0e0456b8c2128ba0dbc6988dae8703339c5f38c530702233c54a89b52e8939bec5387a3037203ccae6881726d2253cc4c8e6b1cde34d468f867f0d020abc15985b50e7a22ac387885f26524a8ec5985412545633e0c1815f268563362ac8660b19756dc19a8c0e87b72db41ed9472b187214440298c2b19346e460258c78cb6174c0c69630b18b1c4414958c38e1a5924c60c7e316f61cf2c5fc3212de160ae29d98bd3056341ac39c53b30e562664a79898b17b2024bdf58bb9f5e307ac5cc43d0876432c8c458af801e) (ReplayFast.packedGroup 6 0x1dec3ba8be2b2a331943bb8bd2b29f30547d78bdab29b156c39b58d190721dd4c68594b92b2236aa11c647284565266438c8b17ae1ddc9bf59478c8a6502910c645244165164608baab2875b2c8e259418732238ac9fd92706d22eaac9ed6cb32775dec5bd87e6b27331c46368c4118fe2fcc5da8409326f386c86e8e8ab22f645c48c59359eba2482c99c079317224840c68d4b0cb619849558559105615043878736b2632ec42018bacb25f075439c592d873247caa59c8c12869493632d86610ab21504c89924c9c833904868ce4d0df9394e4b8864521a11bf61b48e5289130c34131826503a252cc0fc8489056a1bf2c93c35f06c62ec2939d27319516056317933d031a0644c0a8660b15318bc5bb85eea2630e6446f48a38ace157c45744798ef62f72049c093114611e47bf867b11a2173c32d85cb02c2071c68497fe88f3228c0498479315219d489858a9929a3f1a898c09330be1e9c3d08479315259b4451894d22d21ea4b7981b9123a3dcc41787691a3e23d4159913127621cf47a998ef1162163c1978247264e0e449e19929324e64ae4638c74b24f231cb368c5717aa31b42838bb5099a649ac94cbfd17962fd45f88bf9165213342d29927807e4a1ac92c94d1ee623dc3e9865cb24732944a58c4ab2432314624591f97de252c5fc591d97f61fb45ff591ba09e644ac8ccbfb17963f545f75917923a10f416f8867286a552cc8ac345001a566a6dfd8d71b7d644e00a95dd0cc16446561990d9186288223cc0931146617c23c89630cea39e447b8e0531e7058c32d44799146024cc2f8a830f521e9c3d081b90ed25c4cc8692a311ae23443199169292a3f1c1e686811a3e23d4159913127621cf4458870f31e6643c9c0847932264f0cb9199111865644eb89847927024f0cc739911179e30246128c351cc643cac88cfd1118e2afc63889952f49643e0709326b21b2a0c3d097130f521e9c3b493c32376642eb888839320a30ac5e78c27185e309426685a505e664266858a85110d6416b369903320a641e5fa88c718d9641679084cd0d363f042048c46b207604c62b59019cf219d46e78d3d0cad604e4638bf0a2ef30a45f98c71188245dc79190dd1c355fd632390beae5731d44618cb090171fb4405572591863102b13c3671d8d228e4519365afb2330a49cd7f52e55228eb0a80930ed23e040dc87a70f5224e4c5496b131b25c949b28c6917ce323c6028cad099a1804b2f89891146604caae536581263e040dc96b131b258543d3893926ca62a4460943198022fe45f897012c4e2ffa9b2d61501263e0449c972503725ac4c6c87a9118230049b28959123a24644339430ae4b024c7c081b92d626364b0a87a7127262a43d4876931565974b928c3b19a231a45f38c8f180a32b462985a5099a18041e782f331fe18fc2e585d1296e02bcc8096ff19963b044188a89110d6406ac4913103e22a8ab92c0931f0206e4b5898d92c2a24e43d398a90ed25a1c4608bf117ea466c2668e24ad0f1c34ac4972511654dfe76a8d3326fd5a061b08379175950c65f68bcb17d650c4b439681216a2fba56fcadf271963fe66882f3195a2f1caae97f7a56e2bba49cc0931f021e9c49c98a32d6124e60498f810f4e06e4b0a96b131b258fc49c870d2b125fda0bdc40302f5597eb2f8c3ab15362a404958fd801a2882c7dc65b0cae2e2cb6a58f985b608b2c7bccd110723362c7accb5107232eabb6c0792ed957ce2b3882c8f773b043dd8ed4abcb30dc6458be318ca579460e95f3189d63ce038807500e662cac78cb0731ae13c2c77c91d12323d747a958e7ae4620c466658d98ce218dc2e5527397b630549398c46aceb003cb3a5287a50e1d12c68cec10d4e31b2c54d2a311a2247479c89193152420416f933c9147256448e891910ce228ac58c8bf18f162be00698aeb15725646b552df94e60db406492deb1471894951586b8c8a42fac29c1d10071613626689faa5474a8c2f7574183520402b0ad281012553ce00a80e4a9235d0461452a38bda2e2c123513fa87e301a737d615197539ae63b884118fd34d665888bd19851eee5028ec10f751aa661d8c6917ce314c3548c209157250c61f47bb8d4e614a25ecc4118ae303c3548bd4812703cc04989230f7612f4c4c88ab0cea63443da8947901a23da455d8991156333c655894b227e3142455d899128e44fcc2644bd8f76024c4918e6f291e56c4c3584bd0f691eee049892301e65734c4a94910f76638ca7987b68f77024c49195cd312a1eec3d194be8f7703cc04989232b9a62c4c4a94910f7606e48b48817292a39ac69a86811a3e16d415782b311561cf442f870f25464cd2c4ac67b1f8d5246a4887ab297d251e4a3894919516136c268c46a9235734049892301e65244c7187b529e7366cb774f3992323ce448e5495904219fc47b54918f4a52fa88dd8ab123d3f6ec5c98949e7352547a94ce38ce2195a123c65729221982087c3d51d523f6c476409399c659a467194f31992628c0dc8093199e03cc3b498e32de632ac6288f39045e1eac63382473172639463d911b292a21cc7a98eef05b20b4c48e810f1a3e23cc47781f30571446e30685a5198220c45ce8b571612323435384cd14e23b047a58d7f14c62a2434e86990a02221c2d0829d13360bac88d86e6848f338c079809329e6))) (q (q (ReplayFast.packedGroup 6 0x152778c3931de11f7e406915c8cbb501c109843b2a2d0fee104874687031a6c7fb434d887a62ca14dc805070109568c396b1069a024c32e829b04aa40021a1cc5d187e2fc470d8bb284ab1974a34862f0bde17b446f88d9048e13648cc853506860fec89d94ef02160e6c5bb8255049e196c68f88f311de572415c92ad0fbe4f4a1a1c70d101a3d7c459809f06860754191465da8d2258c33a8e7911ee3ee4684816302d2236432e87050c8214ec2db429bad620d3414d80932003617c73ec70d101a1cdcc9e8738897f230c60b429bb24a0a6cb58834d28d2461cb89809330be1c3440687391cfa12fc9e18aeb0fc620bc03594e49cfb51a4b89978b1cfa64e4463916c9cfb20343868737095251a4c9c8e7d238222cc18d929a9cfb64e47e88ab9323e641a25fc39920010d36049834d097e18cc2f785ed2546136426e981530bd12fe8c3829b2b46248cb58896512c60d340778e7d0722024c46f85f70c8e12fcb1c91bb18664c9465f51bb869a39f41c896b10126237c32395a312c6461c14d892312ca03bc2fb84bf278664146178c2b186a57ac61349c388123c8c4e196b2897f32446628b5f174a333462a8caf19a631ac4188775099a36842d291f1250e3b0434c869d151212fc17982eb008145de66298670eee2fa273ed78b2376568c49196b112ca0d3414d91872e224274b918fd115722afc4ca93c31a5e617ca7288c7325a4db2697ca0518822fcc60798cb31a2392c7088c57017e46421a6cd2f2d62568c4b1896512460a6c8c3886f0126617c73e85d70cb6195cc548529065e4fa405f9293013a038c02d81631a2e23f445987eb06860c6c1a6834f3182237c82682912be217dc17082e332be5c8c8bb93c32e4646d4b06890715722adc4de8a7720ce609ab06d6e32fc2419c3ba960cb2bf31fc6628bc9199a31546578cd3180e419caba915aa7d317bc9f485f49cfb5e2c8c395a312465ac44b28963324a4f0c14d99391a5e657cb288ab7157e265473e95d2b2bf1024a955959a9b22f2a73eca771392231c5ff865b0cae04ac29483ab1cfa419acabc8c71755649614d9710b23f26fc463991b97f22eac5f580c922c1645e24e871cb15362a4c7d57adaf5a3062c8acc6d18822ed437e8c0eb217640447e816307ed64062ad8828aff7230c62454799186328a787c8c317793676adc8c7118da31045da8c770d363c3c75e4d2fab465ac44778d1f0cfe258c4b28923230e0a6c0498d9d30be34bc8b8806b320258e4b8893c3264a30ccca8990aa64b6414c954d2fb0be367419795a32d6223bc68f866312c6259449191870536024cbfd85d728f207940f881f32e225c8c6978c33185230bc6128bed186e2ebc5e78611035202ac17987770486309c9928550848718bc2f782430bd934be9e19177118e2fe45d58bef1a5e2f2c20495eeaff756e4b8897232ff6592cadc97112ff6231cc9c57fb97ea2fe45d58bef1a5e1a6c7874d9dad62347cad188ef0cfe259449191870536024c6ce985f32025c449e1972329cb5e2c84e8fd115722afc502899529ca632c46397fab19731045f9937b319564061cc81f30e721cfc38791f3097163ce31988de9b3b0a6cad196b111de347c4b189651246461c049985f1b3a51e40f9839b2e224134c798c33184a30245e78c3532a23a6c87958f3ae225c8c9e1909d1fa22ae455f8a051d822654c7495d332a23454ba688c72b6d51e639c873f0e1e370431785ef0bda1374c0a4d9dab723674c9c99072e22231c5fc8bab17de51e45f555a38536461cb5880933136568c6d390af11b623641ae8fc72e2619fc3408d1f30be45a470283cd0566297439f870f1b8218bcb88978b3272231cb0c8bfd17562fbccac8bfeb1c7102450f589b8cea39e447b82b7320263cc1fb55a3ad623f1c14d91872d62024c33f86811a3e617c54191691c0a5c4c1e682b314ba1cfc38788db11b237041ae862f0c8e367484e9939118e58645fe8bab17de301ccab8bfea86b230c65d5201ac3a31fa8c3d6b112c2024c46c985f1e7325848b4881732c223dc3878d1f05660abc7cd95a3115d3c1e4578ab30b6936fe6218937190536766148c2f1856309461e8baf26b2302214dd6b1129a0a6cc8b96b1129a24747b9829b087a352404988db29de0e3c8578f0711b2367479c98e31ea619242c4858f0a4236fc8b483cd27861984095978b230e5bb44638d96a30f253448e84012402231c5fc8bab17de2f2ca6c9187142d36fe7b9858f0cae1a046df52019ee6253448e8f530b1e10046388c4117e62ed48dc8a1713924804b59429bad62024c4a68f73123a0b7c14d9469087e0634c92867f0d02347c2368d0931361f6c52e985e9b2f647c600445f981e31c46368c4117e62ed41b7d1b91c9a40fa14dd6b1012625346ce88db123a3dccc778f531b36365c22f858f06de23ecc8d829a9b3b5ac47b9894d123a0b7c8658d9d286a552c21e99149b3b5ac46ce894d1ee6247416f843f031a657acb0d495102e2972802d00518d9657e86598991f8e1984926867f32361504caec017093a3d12cadc09312b22364caa8f38b29b3b148675815b29a091a79cc9191e72247484088693029656620499578352287acaac919123a432c42f9814b29b5efc7c385411a2e6532ca9c5ef0e1a20144598739013e07549564ff98e6e3fe424f5951b2a2) (ReplayFast.packedGroup 6 0xc647445965881e0d7cacf5963a8fa2434607840106320e3c4d4949720aa0d54a038d1f0a6a489401b5961906216946d087751dd54fbe5f0837327dd657e019802f00624a2a114c8f7045223e2c9fcf27327b10e4c9c55a3b1fa64e4c579303ab460c840a39302b2730514905992ab1fb10dcb2c8439002263f2c95c0770d8a643c56b5925886e10e458a591f8c8e44c63d99130b21f14f428955a390d20a1cad18719320b14f43f45893886e624ac73d2ab2be5442e18c835522160d6abc2c35f140a26fc97e938d066e5e142ed546d801a0044a3658c180ee051432d86610ab240649558695079205bc51f98c10a82005c14658c18a7a0a24038586fb0de3212c54d3af1841627e32293ca928f617c4a3964d95065ac24a3c94717d945063208afa928f2fbc12a86af180e102434b985f2d6219d44b19369128e59344878ab91d824504b80564d980e44fc9f6916cabaf5bccad84043808651c6aeb8c02a39306a41b486fd14024d3a74bc70d2391010e02196b101cf2a0cc2f4043abae2ff4aeb8bed2bae59340738bf504aa010cc4f97130d2e300474b8c0717f22fbc5e584092fd26414c2f8abf00d6406e4ca8f69a9b22eaa74bd89f0086095460097130d9e3edc1c794070d2e301c5fc8bef08125fa4b8c85f915722af45f889bf14c651c43d991610bb62eac05f84c303520d641aa86e503f622c418e85991d2e2cf47be84a90a42090439d4f1d957226fc8b040e7abae039c5fa4d1597a25ed460540e7abae0954b26989f00864274b898697180e2fe45f7916d18022facb8c85f91e3a2fc45d5947129c9010ec4f825513322fd46cb86970d861b144a6804315aa2dac5fc8bef18022db42fc910523362ffc9c380e72fea2f2c5d5877705e63d2c26984d130be45a41e68aef143226fc76085dd1a2a031c0618eb08087365c5fa8bf90bf22dac5918bef18022db45f582bb00862f2c6bb8bab2036619c5f88f6917f535de7558ebb0df9039e3d993bd071e237c48a97df0c8e085c1ac8353063a039a4ccc8bf1809010e3bb82f31f5e0d9c5038a09140a383c69889af143235dc0218e1d1331627eb588f3930bd5e0621d8f96adc71aa4647564dabae2fcab25c76b1faa29a476655d788be59324a3c67512c6251a470c39511c1508e65d880d1999117ec95964b2dc6117c35786972bae627c4b1867511ee23ec15b83f702d205b4bc088c7188231b463f8c79081220e44878ab9157e2814760899523c22f54a118c57314f1dd43535423a8464ef4c8a4489872a12249a44fb1915a3ec4453445fb256629c22f5043885a410ac53d5d7313f2a0c7cc52e9872e191c9745877885a3e5ac26c00d002261327cbc95510be246a22fd64b1f2e5b8c463845ea8e3191c02287b321321b4c0c98189201134be60690b517a512f60068011001e295a22fc697188231e4b76845f18fe1024bab993915722afcc68899518ae34bc86a864707223f845ea445f918231f46368c410d2e253422f8f9922aa141c62b84cd0eea619c5ea84bd05e642bc0dc9909105e20c448d8c7708762034a38586787323f9ac26c00f158560ae3b588311c571fb4715445f929a31041e78c712b722ed422f81a930562f54bd288c50eee286c50e8c731e62298c370866311ee1fac4068ea9106231dac15c38f277a192446e53bd8f664ef27cbc8c71f2d36fe6df8c90af033ce47cc4f97918231f47cb8f3992c21e8479c88d888bf5e0422f58278ac216e2c0cd0910dc922ae4558c5cb02b2eec4a18bb09de30c1c0f98ef0a9b720bca6d56e384aa5932b1fc78f2c7d05fe419817eaca32404b2847218c361c82920c96324815ace00996e2ad370c84b5956078cf6581aa80c6c12d35266e041899a928b2514a80555f832a557a47ac8f520394e2e499938aa3c324d48f049c7902a271ac03c76f0d4d510e2739442af6b1ddcb0d557d90f655f2a22c0552889514618e94509b8b56046e24dcd90c2625c38993471d0e246436497b495b725ac56d8dcd1b9d5ffe430895712321abc38986b912360654bdac08b0ece067416b87e92c92156ca2b559f866e033c066959ea3b324fc8ec4043a902010a7fcc70f1ff10ec61d885caaf1753247a2563f8f4e58fa244c9730911043e4a0810e85170a6c145417f928205fab9fc901300d28fe0a38a3ea8631d04a184adf86be2b7ab8cc6013099598e4949662add710e4b75472192961c82920c637248145be269916eadc70c74c8746138cf6184a879c37321e55ace45898189c8b163c7225607ae7e47c24cdc01d1335563638b9606aa37495ca8d555f80ee557aa88c16f2a2153ee8f9958c91eb23d4a7d510f9266443a9c5c5f9271529660088a58a7571c349d556678d8660aaa1cc771287158362e497fea8871c54a2154e991ea53a2ab9c0172ae5456e308915aa913005ca4454938d7e524a128c97304a13b9e1d28ee6a1d7371487555eb8c7261daae4c5fb1d29568e434989eab0f1aecc53557d8e82639aa78c6212ebd11b62368ea6a9570654b8c5445856e53c29f4c70b28894c962b394aaa1071c448414b0392d62c0a8a6c223229941fe38d907ea13b0e9484e52cb889664fa37cc95d0df1494e388957ca3e319ec2e551bb9192494a8c3c5912ccd457635a9586816f172405b48198e162062014c96b00510ede1db97b4a00312549654055856e)) (q (ReplayFast.packedGroup 6 0x22cc190831f20ea3db438f984b0fd6381409f865f1f0e126487f85f10ed202fccd28cc518aa334c6118be928460a24a3d59a994d25ed2cd2d723334a57fccd499ab997e30045f190f3198d57fe6258bd12bfe3132cd4d47d081e2ae455d8a051e620cdc754835f1795669660d8c0b183a5d1c5e64659b336012c26988b306420c7c83a8f6d3342611c34b852f2e26198c33f86811a3e5e2c32880bb252a09e41e394fb024210041ae80bf334a32a46578d43182a19648ac59a5b34a65a46628c5519a6308c5f48c6b0512654419b9311334f3cc450359a595722af45028a63066e30747658c0cb097612c47e99a38a665322cd0d0750bda17bcccb84930932036487f86570cc219fc340978b202a07048b488d329f5666e26988b306423db43d499990c6618bc05c999b333a63ec36081c3333e38149dac3f12769667e39b88fd095a5322ccec6811a3e3814819599b918e513acccc7a911660c8418f8f6d2096236483a83990172665c36081c301ca17c424987371c0a23c447793b4b32f17b42f78499332b2ddc330452f8a5e617acc9c5ed1716195acc8c2d304c52c0606d8b00b31f0c648b880db072243dc35e92a9264d6226c448228b31b022c1ab598b806e00e41ab57a9863e0c8483a853d2f523424477927caf5308acbd48efc9fb318cc8b880db1eda1af49e385f08a5f5ac4297870d101a53247ec88fcb3134974b845987895a1cdacc2ccbb31ea2b3a269c4d330bd660e212895907da022433f94f9a9f223d2cc0c53b0cbd59365b688c73099134eb2684d2b2ff0e5c8f9597d9f4625548658ab52a3965e66298ccb18422f9c418964ab16362c466859178772197cc8b88b2a4034804cb6c8c32c8732c465a8cbb17ba1ddcb215969ae462432a95c8c331f92b5e3628ad6a7271c443879393003229945518a13155254ac51b591b80ba646acb1ccd118d26584665591b80b620aaa95c8310fde54aa77bd961187d199e3338ef6b1a31dec86d574785e6402aa95c77728f75ed49beca691d5114be386880f0a6a5decb9b8ee126fa14bc33081472e8d516645f8c0ea77b1cf40e3873889a7134cc83530fa6064cb4c9c951c84e709cc8994fd99a3e0a04b848fd924bb194c1e3457b8eea4c3a269c57b09a646d2901d303265a64e45b244d3b0be232402184d305125ac27bac06f0022495c9ca921f1ee90ed690186e6851320bc79c9975076a334cb91870d101a0a221dad9751e7220bc38f8831107255f4a11870d05130ed43f087e32d960a041448d2089a715ec269952a8cd33e8c4aa90cb324a19a458a43d9a6064cb4c9c8b14876b203438699750f4e1f7c39b84a909660ed4a6483d889a715ec2699618a00749d414644d39192010cc2f997909a62ae4c2f88c9008649748018c070d362b3c1c0890d133230145ff840117d61c3440683192382525c82a8eaf14954976acc8f392e253ac6a2c87370e7e149c15982a724a61c3c75b80249c0f230466846a58b4a1a92572c5a515c9367618c835293331a6ca3d46a5a156221a269c9bf0af6617c4648043133221ec6ce900317f2301c2fc869b22c252042ed80bf17e2130c3d384d30eee2f2c92e991b06320e3c9de8e891eda0d544bb821704261c3c21998d11495134e4df8bf90d3652045f88ad516d621ec7608e071796134c5d5806b2e99134e76085f9137e1a6c2ed84d109a6458406186a51d621d1a703c9bf17f21a6ca408bf10f4e17e42ed84c322c202fc760925d1c0e646a92ec399008a191c804925d0a4a455c25980790b71634692d81470d0202f4051587d89a21d1282ec4cd20b945be3d08e96933315ecc2f900318023ce44cc5003918e15ea6ced85f119265e40214c7d98023e8c4aa90cb16da2ad636285a3887224722bdd85f1192010c63a8bf332da15ec50c8a891572168c41c8c7f32ea400a2d1cc4118e265b44a58c7d17aa1ddc1798ea9110e141c2d1806b181e2ad463f869b28f92ad6cba8ab48b4731c4620894b17aa0bcc44385a31d522fcc38f97a532f20f741ef83e11b3a31fa63ecc7122de2b3ccb18c7c8af72324021985f18ea65b42bd883922df65e463f457b940a2324021985f18ea65b443d8bf3188231c4cbc8c7f31a2315c3d396b10af61ddc5ea9963157a2afc531899522de17dcadc839900d60114607835f1c6652940fd80bf2a2e402403b9156a2df1a6c4df8a0512962cdc5be8ae910fe176c8b78bb509a201accb28c0e90ff252c1ba81a90dca21fc22e845b07ba0f7c209987cb2c71a6c4a58ebd32c631da2bdd85f1192010c63a996d32f231fcc688c5718e21a6c76089bf140a31045f98b7d15d265a45ea920f32f601ac5da95b90e8e1d1435285dd040615eacbdcbd506e6303cadb8e32b2d3617c464804318ea65b4cbc8c7f31a2315c638869b1d8226fc620997b176a56e43a385dd1d5607ec05f99689c0f381c7444d9d988231c44a58b7d15d226940298a7d14a6200433787c11b3965ee63f8ec1140a31d45f98b7d15d201ac60794c10e8a1344cb25979b2ea5ac2cbbc8831e86117255acc7d0fd61fbc63b870d26062ad4c499939309965d64a69973a2d265c6a4a94c8b2df06a4224596d98f265ae79c96b0b2d33a2460746698d8a24720d2c669034a1b82228cab91512297c22886e4b2cf06843724451921a114444352458bf2456c92285dc9d13) (ReplayFast.packedGroup 6 0x1f218bc5972e460a24b928fa724c61d147308317081e39aa2cbc4bf181d0c5e653974521e21b9a144d7231962312465a8c1718be103c3ba8a8080fb18cc31780492daa17d4072807703220f1cc1d8b1d00fa08b49bc41e19eda0e3c831828903c21af436085e700de3a22144c62f0bd24f1c24d8e89042601d20f0c38f20c63db418c86330c5e01242fa80e324ae0a24298849d299201d410981e12a2e0f2446886531f8d0a2632b85970cfe16f2094c52f017a134c0948289062e1a5c36080e50be2130c1a3d7132a5a3b2c55c8abd157e3b045318995068e31d46398acb18f10d1eb9188c319622be45a38c49194632d45fd8bbd0e8a184443f43178bde665c5bb80e50cc2196c03c93a2851304a405e852f10de5c4c26983191eda3f641a3913508624a7c2f5952d1fca134c89a86bd0d2e011c7b68289062e45c44698229304e147c2b293dea53f425c0ee835aa2e3148c24b8f24862f10c418c88df1b3a1da40fd82d507860f34af183171896263c6264317862e263cbbe4317ae4632f45ff97450e8e63ac9f74289ae46134c89a84310d7a1a5c7b683190f725fec9e388d911be17c4144834922e246044828ab714ee4a7c47e83ef062e0b840f09916a53f1fac4789520a303329c6638c6317821c845f051719b02328c65a8cb318be2f7474e8eed26210d1e7b683190bda126c83a81dd03c20d1c26e92a930da0f0c1578316868f17bc18c87b93326236446f88f3068e0f0a7ecc4d31eda02f42979713071e237c3b49063226a17b4261849b20ea501c2008fd918ea31fc7358c769fb35c4c7ec9434a26b1af4360800f2a01418e18c843123013f66b9185ed0986126c83a94070802230c5404e6bad8e3992540ccb1196629b47324129817a14bcb8984d3025231d46208c7318f231fc63b8e6b0fda1dac5408c0f2c3a103c1cc970731e62aec3d98f3126b52a06cc7917101b63f641c886c1226904a629780bd09a604a4cc78a809f7f0d7c1b38bca9d6323145f54a81ae2665b2129ca051f7d04a6b89852f017a134c1cc98f30f6650d4bfd8fd9256221bc1298129002e126c84b85ed017e1a5c7658ab9140a12fc2078eb08513347c32888f304f20f2212cc8fd0ad25322094c8b12e2650d4bfd876910de1c740eb81e105121a5c35e86c11d96003c9e38ab90be2281405f8a810252347c32888f311de5c7493a4129aff6197c80a813f038204a412c8211080212fc758caa930b92a0634b8ecb15722814294865515020f2c1d78dc108022aa26e0d91d18012aa61af8336875f305c60d87ed18390a262f685ef332613b406c88f300f6111c1e14253ae46134c1cc98f30f663f643b492b111660c7c83a82890d2e1b04c238ecb156e2aec53b8f3104a61fac7e588ef15023cfc05d929f0a521f2c094865f04ce096412583bd05c1094e1cc984b0d02347c32880bb038234e417d83af04a604a2540d7231d962adc8318aba85130c7c83a85ed0bde664c24c84e301b2495c33f8d1f2f1623bc33082fb077a4dda05ec52f2e26134c14488b10e1e1c4405e90752b6e4dcc0a38c7518e231045f98c7f1cd63ac434b86bd0d822414c268ab9157e28144ca8a81276a65ea540c1471d621af4360984d17e62ed43d48aa911b2303ca3d840f244a40842a083cd104223f205ec2890e221c3c458852f09a617dc319862f150202f433f86811a3e3704a648e0522d23adc46882a70e7d02f60a38d29244a1af42f385410146017405e55ff83e61cfa554c147071e03845aa80a3086210cc05e868124b52a06b898a65152600645408aa9146e01d403980711476295c99e81a90b4a1a5c73fc6e51cfe3fda9b9c2890e221c3c458852f2e26134c83a81471d621a5c35e86c1001a4dcc9da95b707362bec46f958b0ed202fcaff8c07198a31546578c2317d231ac5e4835f040a183401f97bf81564bcaaffcecb157226f4502944f2bfe103c74d8336ab6f1c3c3889075028e3ac435e86c1001a22c406a958b014641343d39155022e51ec9128f87233244ea9dac147331e038421880a3078a05b405e537389a614bc144870f0e2241d40a38eb10d7a1b04006869711621ea482588d906ba0e3c1cc947b244a4dcc9da547b9a3e23cc13c8eb6a76b051cb8988fd07e202f405180bf2e1e3b2c9da8ab8a89f2fac6058c1522b62eb29dad3b531893b2ecb48ecb30154ed650294a50e613b2ecb48ff7305d3ac62f685ef2f7e19662c58660851314bcb8984d311663db418f8321051231d45748b3718e231045f98c7918fe2b0c7358c0f081e0d7c483915915762af455f95b71e62298c4ca87a933326674ccf85f70c6618bcc7d87eb176a141c34b887f11010a2626988b306420c7c7b6852f33360a24319862f0172196436081c3289e611c7588e050d024ed2758c6972e26612c3318d1f0ca234e4200970f32d23ac455e995114c6329465f8ecb18c1513e190831f14ca513c90f801914262a045548a370eee43ca32cc62f31f619fcbc5916911a243fcb5384b90cc2124cb6a4289b336134c7b688b306420c7c297971320ea668434b86bd308e0a243318d1f0ca234e432c840107362bec46f87692e1e3ac6cb48ab9157a3b0453196c3318a57fccd58ecb2f36318232cc4d32e2614bcccd8f6d11660c7c19099a10d2e1af414486811c0a19fc2dc90750cb21e9c2548eb08513)))) (q (q (q (ReplayFast.packedGroup 6 0x4f8431795a10bde137426c9289129a2554a3c9257086e54bc9e395cf29054f8626980e70d7e095495293e112aa2b8ccaa88d8a8f7109448e547980f234b421c993931714fbe03c98c0a7c3134c07386bf04aa4fbc9f09482a7df1afc4a68f733112247455a84351ea635242c79180a7c3134c07386bf04aa65d4ae7965d28f263ec95593e128f64fbca48992b26794fbe26980e70d7e0954cba965d31f64aaca3d93df051a4fbc9c990191d6d52462b7932d077a3832a3dd9750d7e10dc981952f27be4e4c9f753e189a6039c35f825528f2573ccba87a9057e29bc024947b27c201ec116951711aa625c2c7859323014f8635f933d086e3fb448e8eef05a64f82a3dd5cf00f264acc995479ab9e65d435f84351eda54bcb8d870f0075513ea3496b0a86b2be45a38b8d13554fbeae781f50e7206e469053df8ace20aa9e3c03b006e17d2073d6b101ce01f27f4c39512de3fa29dac07900ee05140388513051a1564c2148f592ca23d404453a581b60e44cc690f6a7471114bef5389840a2f429bccc2f329e311a9bbc7af057d4dcec1983c880af330c6028c5317ce015c610535b8bde17b406a84d91a2e083c83a52a9915e2294169830ea53f32945ed877b29ed498eb5891b592c208a49d286811d3d01f603e985ea35f038c92b4ff3a0ea03947f95181adaa19828bcccc3195a2f1c6298c21199606a41b4840f143d40ee18f91ae9fe325849df4fd9b06a602c4844f0f81560402094c5ed0bde665c26e81289cff39fc62b8611176539fe306861b176929be2f685ef171666522f3cbab11822f1a03ed96b00f90aee61081a591822faa03ed711034a179c03e82550d2e5c4c43f8ab9140a0aea1a3c5250a4615742dc42bbae264f0c15d91b51072539215dcc752922632a0d2c5e700fa095434b971309a6069431787b3068e4f0cb88887f15722afc4de8a051d82265490082bb1efa29bc1ae88de857701f42f384d3034a0d1cb8882550d821af434b904d06ba0aea537ca6f236a2b2c26185f1017e513c730c337219e5f3215dd2012e2621fc55f8995157a298c55c93c3057629bea488c41176a2fcc8dc8c2885770aec3089956857728144de96a5118e2c8c5f68bef17562db45f58a6f271206a415d802b07a2606243fd77510fd29be5f68e7b175521fe7e7975912190d1e3d982bf873263ca0d2d6b10bce01f412a86971cc20afc2fb81a510fe01f412a86970bce398415f85f7034a54b4b898347118631d4a488c4118f22ed42838839121a06a481d4347996263d465a9181177906963d48fd9240208bc0d28a6f2e1e08bc0d28a6f2e2641a41a38abd14c6165a537cc41176a0da46074347ae2641a455d8f312e46012411793c3034a46d4c09835d0eea15ec7f8898e857f39842f384d300fa095436086971e1e0afc1a384c30be203946f58a6e857f08bc825835d240206969e197132e2241a455f8995034a31045da8c0f17e630a40d48e10834b41a455e8a6315763cc455c89bd2e4646d4cab861122f2069485b859730261dd42d285a10af6263c73f829d057e06a44c145978b2e3132787c07d1fb221fc03e8fd91cc209542f386972e2654b47878c4118f22ed4607850718ae30a40d4905f0c3640ea787cf0f18965dcc65f8c61177e06a455e860d0b4a54ca787d79310723c3c30888c32303312462f97770352169481d4fd98f5239f2730c4d30c660e64730487fa8f231c2398c99b0dc9179eb58807d04aa1a5c269887f0bce4604317913505763f64b8892010e620d7457d985e8e635c4c39893c324c631d463b8bb517e630a40d483cf31c5498eb919713236a60f455d8abd157e3cc4531899524c6102446399591755498e56e8b2b179e2ebc3bb82f31d5253640d48611034a221c9fe841321213f6631780db072263cc7ec850f0be146062f3887f09a601f412a869724c618cc8c052638bce012c43f807d04aa1a5c2698fd9230317a4b899181198a31fc62a8caf19a62fa45e48c6b180e55f401f81a90c2202ac9888a9113620dcc08051818e624604900d61918e14606b8993c3230231d463b8bb50a0e315c0d4861b1cfd4606b9185e92e2660f455d8abf1e6226547f28343118e4c445e54fe5984e4c445e74fd981b60e447d3d6b32c51179e26985e70c5e2c722f3c38f09a601f412a86c10d7a3e9c31985e700923f643d4985e9fb33f1c10b8eff06b13f1e03795169f4f0e3c730d04b30bd21fe269887f0c5e01f412a86bd30be1c3440688b323825cdc18d853d20e92c761c78fe095030e44c79487f89a601f4c2f82550d7a1c344068e7d11665cdc0dc831b0c9e1cf469082b3233917a6ca88cbf17be1e24630452f881e4562224c28d078d07861c78fe682532ddc05ec6612746196a03ed6b10a5e5c4c05e97bd025254b40f0920109a618bcb9586330bee01f434b8ecb157a298c2f441e1ae2614bc05e84d32f7a04a4317952d2e5618cc2fb886f06323db40f08d811fca1124bfd86970d7a179c18b9181131e07ec1ad92a90862611c38e444989a65c8cb9588c31b0231246518cb517ba2ef462f803f03520dfc2d29311250e2a2426189bd089217d22f4c3172e4a165c4618c7118f22ed428381a91cfd165e653974521e21b9218bcc49194632d46598bbd18be06a42d28e7e80fb134c31786330bee5ef4c7d86630cfe347c18b94c90986) (ReplayFast.packedGroup 6 0x630251fcc5521f62fa21dfc30501ce28fc2118421236a0efcb674a3f860a5b7c073830520220efc7de83bb0cc2196c2ac92ab2032150497f84991baa526a1dfc0e70f361e3c1dd8305147e05140a383bf276a3a9cc738d12947f039c3cd878f07760c14330865b0ab214f4c7386952c9205bc51f8071276b4f1cc65501187760c1407391b520220b740a280e727de198424c969aa023051480851b59fea022c6a48760a023039c32d86612032156429e8695328e05bc1909373147d0eee07383bb0e16627a1ddc30501ce60841dd4fbd85be21d277ec8330fda135e3e493f3120d0eeec1484d711663db41de865b0cc21a041dd980f0932526c16f8dd585b61d9a1ddc3bb28d23bf4a4c80712609135eca388b3257a0ef434086611dfa126416e430581ce135c3ca91b52a5e3754c7d8af530420c14ca14dd589ae46d4a9780e70f2a4ed46ea807900f62164bbb89ef0ebe13942c28075063e08540ec9011079604fc7de896f115a11c446d4fbd8f2a5dcc7de882729054ed638a87170e164b4a6ead1b52a5e039c3ca994f12de0c1418f8ddd001e05141e28da711b60e5c2399474860b25bc8da952f01ce1e546ea9947257a4aac9da8ff50022136c182885b1f61653e8da80e70f2a650c18f8ddd001e051493a83c507fe05c432d5943a36a54bc07387951baa651c95e99430932144c330885b027e1d8434a82cf0ace157c4545947807200ec3b152bd8cae196c0a28ff5093200ea6ead52f257a213c4048b35027e3752ca1d1b52556039c3ca87630ebe216c777828d028a64e680c83c689af039c26b993391ea5ac2796cca7198e3cb46594cfd89ca33f28c0c0e70e16460247ac8f5323b2594701591798b231746328ebd18c560b6073870b305964464b28088b1f71c5438b93c6aa734b2c29752bdaa5e524495e8011001e00eca9c42dd8ec61d7c16e8874b1d71e7410c8762aa7354e4bc358cb89d65e1c4329466b18b22fc793589f8e2660b433f8f05230160b60738d292301526e43a9676a2bf457c65754898ec2087c0ec982d2971497633f94c91a3e1a0468482813311266634d8998a3031c5c38a991089af135cc2f499993ce2662796cf2d18c53bf66848efc9feb1d8c777875e928f1e742758d4f2c95135e073870b0f1e135c7b695cf11660c849e3953f0ec61d7c8c094890432163c29e887489af039c3c7870b24ba25dca9788db128e01ecbbb98e31fea137c8aa84d71a9e08841cd4ff581ce1e3c6c186490cae619c857901927a9251e073878f24ba25dc46d952f293645547fa894707353fd692e897701ce54bca4d878f0e16627c95590191fea4f7c39c873703de12a4c074ff5aa5e52447fa946700e6136c2548b06b13f54bc073878f0e16196c0a294670432573c32b8763093201caa4dc0e70f1e360c385864930ce42bca4d801721fe22cc25698cab0bb005c7539656a9371c2c275989f1aad4976073878f0e16497403c807b2eee638cc2e84df299a1624c7598c5293634a425984d729924042c75c70b333a195ac2ec07b0e166174c628656b1c7163c2c5875eb18b19fca648f6d27a95dde3b085930ec5530ebbb94c30e6d61763859573333a34a432d8657027e14ecb5395a0a4bb039c3c7870b30ba63ac92e878f0e16638c68f82b509525a6c459525db11220343ef98c511e62bac92e87e6b1d71c2ccce98e3b18a196c09f8e050e6e573cb2b58c5901a467439b84b329916176073878f30ba6314073878f0e1619fc68f8f6d11660ad4c65c4b92d165222c62c70b1a52196c09f8e050e721cdcccf968b313f614c3b1586d901a1f7cca18736b0bb039c3c7870b2ae66674694964b30ae208cccf564b89d600e43b14941887210dcb2c99251eea0044c57800d16ca3c9c8c580190ff22504b2548c3918662bac23c661028e0ef4bc988b287c310e421b840116da5964c928f75002200345b28f27231600641f082f3040a250456f58338b0a1c1ab0cd06324ae5862c0cc96d0f5e651a831c38f20c556de2c5851c84ab01141cc962881cf039c22f86ab29ca095222fc0e7119256dc22f5813aab22f1aa7bc2ab1d6d3b0e3bb8ea89c2757646618cd919a2314c5f38c21199653dc76197b480af330c66c8cd11842015c5f398f7140e1ddc70955b7ab6e617ac02cc0b126a3072adbc0e72b6e5ac2bfdc70f0e2201cabe6cc4318164c5c5d857938e1e1c4403a44d789ae12a403a4d8f8642363aadbc6752b6d5dde39d90ff15d65ddabc5c205107245626b7c5ad0d5a22b4185846b0ce61c1223ccd6f08f2317a244c96d0f5e1224ca38048aeef0c7c1e1447988f232c2bbac98507955cae5b6918b162a00445b2972b27293c0e78198aeaee70c3c15282af07855cae8798a64ae4b005c87f56d59a520a0c13c985700e5251ea97950088bf117c4a356c7a51a1f8a240c395090106ee1cb81bb313d5ace3868281251a1f9ab0ec64525621ee446c561986320e3c744808b06a9578e4b19888ab6f258ccb888faab430ad439b855b00c1556645e8bbcaa431dd47355501ab9e0c647b6870f1a2e556215ac73b056a1cdaa7bd72314a9539611496b08677323c6618c69178e2f9c19d8c20a9234f840a2952f241601c29f0c07700f2643a269c399209508a64b186751cf208a404483f12992158469e87050dfe601432281bc81cf134c07386bf04aa)) (q (ReplayFast.packedGroup 6 0x3c4a7b3d043001a382e3618e0a837f4e6c0df86c300ea14dc952933a837f22cc7bc939b1312256421581bf215a410c0088b651e4e4afc00c8ac9210e284c1ca8a9b1ece652c99b8a590c761da493384bd127e1694b27882f12361094191564f9dd61a9a843d39513124e3c00892bf1592032400c877706da081419c8a071a62421cb2792df0979593e3d38f02a0bb18143bb905ca10f004495f8ac912b22364191863b084a246c25e882f0d4d10ae9cd8959315610ac1c586bf1236414cb2741bf9ef24e6c4c48959037e0e547b393370c4a18ec2408011271e2d9443993952a3a12f400c8a651232032434b945a89030e544ac842d09020c0448e848702d2421a0dfc8b31ef24e6c4c48959216610b403991d5123a246c34b86bf05a6541427881bf0646660ca06952da5e25a0cbbe88c5286106fe3dc8b930372193c2e985cb26c2235c0df55059312129c31d9548a167462c008938f16ca21cc9ca801914ca5ed448d820506da29cc20090b29ef34e6c4c489592196539cc3b8fe9001e462c92b8011001a12f49c7803b2db62b247ff8b651ef24b7c5524f7988560e2c7bc52df899a4b7a7ffc7951ffd4b7ea2e820525bd4e6e4ac86c527354e8643293a09b5f218c6d754bb89d63fd27ebcd5721fe07d402f84b89deb086c1c78ef51fad52264b188d8a8cf258cc4d5443984e30dc3c48bcea557638c24c8ff48983039c26081c6a4bb5f3462051938fd61cdc71450fb90ca1fa280ac03b007201ccca387650e2621d2808c33518391126330865702ca635a114c0e7041e08a43628439028a2ad4952957923aa2534224831f21f60f12224c14508721b1403b865b21f64aac2244fff90ae52e2114c20f01ce510c1149015065e0c6421a925d232600540a390111b1e0f1436194bb1eea25349818ffea4bb10d438b8fcd04425414a13876111a6246a8c9c20f2886405421a8319065e039c92e91930d863dd4a8388d329a14976a219015065e083c073925d0d863dd4436807304461c543b05443841e039c4ac842533064a94a6886c328cd4fce6298be718d232b43908bc6974f005c00784eb10da2e9a80ac20f2a5a039c80a878f0d865b7c21b94d1129a520a80ac20f2a5a1b0c07392c1202a003421b94d11b1e25349f79474a5831c5c18f800f2cb221b4a445015841e54b436180e7202a1c2cca38ff50022355424987612537086487f5015841e54b436180e7202a2534b6f843729a14056114820f2a5a1afc94d80ed0d86039cb6f886d086e01cc809891b0e2a12643b094750432012c9f9901525814fcec9c865ea02b04fc80a93f3252a510a94dc20f2a5a1b0c073969b00224a6cc26569b90da01cc26d9012aa5b08a410780e72d9e4044b4d878f232654b4007519381ce1e3c1149011041e5b3c8c987150e9e2b0c03a8f733189464e114901101ce083cb6791932dbf230cc265193841e039c435807519fa3dcc8c9501181ce083cb678013028e34a4006866110d614ec2988f7320215b3e21b944cad37039c92e8717041e003c43598e31242611c92e800f01ce083ca96c86b2a573dcca41544f98a62f9cc7f8c68a887235408f53f3827e40540e08120a58319247b1525d841e039c92e87150e162b0c03980751185498e2af85b8a4bb651c8b891b5289a00428b8c86b09ca1d7a114c20f01ce255c35791d51d0a624c114878f2a5508a610791d501ce1abc4ab8e85086e08a4793965900220034ca3870b117a63f280cc96f1b4d3ffe7ff90192581042e38584e10c5e45c42f888df0216011a871ca0515513c1622390029bbb34f4912420f81ce3c14931820e91eb01dc038832120050eee6ee800e841f083c1dd80e7032a64cc71343bb9c4e513c713820f01ce5ac447a9911083e108432896cf30820eec2c896771cf13df6629840f1841389e9318e269e5b3014a0a8c529cf316442ca875e9c4f039cc1080e72d6260a49f9820f0d2e3db473c80770d621b040a2819500e25c4c71388751efa59dc3c7879b098612648d4867f29924aec1338f2d2a59389e92e8e269efb5ac47b6820f27e639e436086b12e26039cc14807100ee1a5c43a82dd0ec2130c26d8499044a59b48d4999d0cc619fca6492bb04ce3cb46488caf19a6438c6354f2dacda5cfc7be8ab9156e28b44df8a7728863cb44198d509e5b3cb463b54438bb6322a73cc0e7116660a4107969b1cf2578cc4486d311a25ea273cc0e7041e60a4459969b301e5b3c73c86d32a7e510cc2897731a720f1c68f96df29915dce07398290ca21954c25849f098315942604e7992c619d473c94c9076e5b7e299865ead37651ca728ff512c619d424c8e79076e197aa72c6d32a7e3fd2801d0030795526e16982cf0ec11bbe37786f311b151d616a82d90ec11ba637486eb11b14fce10780e700f6608c2c885950ebe1e744598f6d28254fbe3859482a76b32446038c23207e2f228c0c6f711b145168a28cba96632cd429e8b30841f539410743bf828e0efc69450fba032196a7ffc05d1ffd083e931820ea0234aac34a828d02e23ada107c20f01ce3c16385985e8e070e5c58943059066135a107c20f06090eee18f867f1a3e532413ec27d07910c1618283bb305222cc38180748777039c1dd8713230260b40a383bfb19a3c121ddc3bb01ce0efc6eac78f29050efe18283bf063e0eec07391b50846) (ReplayFast.packedGroup 6 0x236446d87bb8c7e0e6a334d10d0d7e24643128ce725450a2e23c81bf2afe432ca7387bb10a21b7448d86c50d5e100414587af277e3dc446d8fb10c7e0d74181938f1e4e547458a926716da4e540d480c9128616d2145c47910a2246c20086dd0d8a1eeca7390cb037e0a2c7d1997d0cd23dd425e8b6523161334102877b16da4e3470b8a06851711e436e86af0d8a539c1458f7891cf48345c187e888f311e4361891d123262542c788e7308e3e02534c63f2561250666899791971239e23c86c3312a06fc86589190b1e195c338965d00f201ec48e8d492db620bcc77809311b2236c31d838f0bd212046688c5317ce31a465696ff115729a49884479837e350c23c88731232246cc4b86970d8a0044006800f2a3a299445588e70c7e4ac49b083e091cf3dd45b28011001a003c00c8831037e4e3c96380c928b6295c31d8d7b11b21ecc4a048ab837e3dfc21f94b31e4d11e66a1887b0f7611e431f8f710f4222ac55a8c7d118a62ba455c7bb08f218fc7b892b12182539cabf8d43037e58547a486c527a11eee571910c88f3539cabf8d4308f24efc3dd891d12361a5c362882f16ca4e3c25e951d23161824c6847bb887a5bd223cd57f10f6350c23c8ab51e4e230463e45b5866e3934a9d4479aafe350c75c81bf1f2e11e43d788db06ba16d448e86c5162a4e3c9338f272a3a4e54a3984031c8116d621f8917031a198405e801532b911e60df84790f423eaa23cc1bf1a863e5c417957f29ce3ae423c8f4924c61b1448e80930802352c0c688db318e19841ae86630cf214a49bf85b51a6a42cc3dd8a1914f24d7c9c987eb211622bc17188ab11ce1152455c8ab302a250c96f8bdaa7271f245968943194d498e5b2938f097a54749ca92df23153e5e6a3891b0d8a10fa6a1ceb91a86539c42f8f9705a2498c7d8535f98962ec46218c3f17a24b7c60552638f423de2596c8ed117a2cb2859caab15623b043dd89952f662efc6258c3324d230627bcd57f1f013d26b718cc29e27174cba580b5093a5a5277bcb83038d3ae633898d90d5e5a326a1c1bf1e92246448d9897086e10ec7bf8d430c7e4ac4b224d4385a210ec21b8401037e3c4c4598ef70d2e3ae40df8f7f2cba4bc49af8d432d513c4e34b843708763ae47bf81bf24c63bde31d88d911ba1ecc1cd4eb99efe3ae4459809b1ef218ec7894eb99d7235ec7894d43885634bc6a18fb30fde20c4c6f8ef7177e306474d8e409e9306fc16f891d0d7e3d2431f90b326c3001c8f850b38c7e3de405980af11ba045c86088d9256242cc459936122aa3e029b0c4f10f7206e42e5864f172601cc18f9644a16713ccbfd88250f72071cc1c851f00be16e27bcc8d923ee174485990869e930b6403b8eef05be20bc7a492c71ef218ec6bd88d9104a071caa44f799ef201dc41782df1dde0b647a492c7123a1afc82993612c660d64039838f1f024e0e25790ff11ae55229b0d2c7123a1afc34b8f12a6bf1afc963869725e20124b4293338f5253f419152dda5a20f1a7bcc077105e0b7c77782d91e924b1c48e86bf037e22c49c18f79254a01dc41782df1dde0b647a492c7123a1afc458938324c71afc34b92f12ff65a127bcc4f32cba011c9c988251ef218ec1a381c70a3e498c2e552c78cf623ec00393329ef31a5cb2e92f127265a127a4c91d0d7e1a5c0df8d8f1efe3d248e08f791e264a9631d87b311b149ce6d885d29ef33dfc1cd88dd0c7610aa7a4cf7f123a1afc34b8eb91af63d240f08f129e933ae46bd88b1037e3dfc48e86bf0d2e17a4215832f295a0d4c05f8097216617dc7bc8cc318d23d246474f798bd23de465f8c651e92322a859c8d9037217427bcc5e9118264a2215d65d2d524bc46978fb30fde3bdc1ea8e9b08553bde6258c471dee310a697d5e5197d10ae2f48fb30fde10ac5df8bdf194a312c17981a932ed10ae7d985e924e61eec5448fb51a5e30fa0dfc959037e10ac7b3c6c31d0910ae4ac81bf272e4d7c9cd800d001e0044793842b328e1e3ca36442b801e0034008870b1c5d06fe9af8f671ef226244ac81bf0d864a946b5891d1232656c0498401105e219cca588d906ba0e5431d99490902330c5f38c6918424b7c5e341bf885606fc458935f1ece3de49cd898912b200342169043123a246c75c86970d7e3bbc6bd93c11e2535ee3d38d7a9e274bc4240d7d9118250c2215d39b12b210ac36192a5258d10ae96e81bf26be3d9c7bc939b1312256421590b3085a120448e891b008e1a5c35f82d309e64d8403987112a5a18ec1a394031e254d860df895913124e6c7bc92dd085642cc216891d0d7e1a5c7b3935f0e1e5414a9650b3801e42ca9afc95933063f22859c95900221c7454d90b2a5bb06fc4ac90ad0e1a1c6c38c92d29ecf19c431b86af23aa4b7499b41bfa736256445981bf00260c7c7b3800f0d864b1e48c858f26753d9e4ac939b037e3d9c459831f1efe075418d80131ef2262421691d5123a246c34b86bf05a64d7c78988d90c7654b439c873b32365e342e192c6a6bf4d8405a4f67a086003c361907a837f22cc9cd8959037e02847b3935f0d864a7448c867932254d7e4ac939b037e22cc0508f6706423dfc04d91c1002a3de44c4800d017a10b434b86bf0d5e246c24082d31e26236431d952d21fe170cac14f139e2606e4843c825038d3c4e2e985d126be))) (q (q (ReplayFast.packedGroup 6 0x5e640f9826505621cfa1ecc129038618fc1c888df0372172c2e880af07b2024c36186c5122a193c27897df1726469403943d9886a5402145c6c30d8a2454bef821706b20d4c18e905282b71b0c36280108253070c4aa894d12ae248c0df828b1496314c6568ad702b61afc31294ed09863b7c094913126b60f6276fccd11986332c4188c6914de1dd42d28edf1d822a2444093111c52134c5f3415b838625341458a4b15ae25544ab815b0c763ec47c04ad7a60640ec56b8f791e4d056e0e1894d12ae292c656895519a231a42d28cc30eea323c30084cd184206fc6298b5b17422c3449196ff32c6332c5388a731d8238a43f887f3106227045318a0b15124a1c9888c0513362f9c1af92fd0dce00247d598b502b61a92525c28b038625544a68a4b0d7e18946ad9479211642cc094935b1f0142ce1458a4b0d7e356c0e1894d12aa51e484594ed098618944ab8a6f1716559c7c095cf09a6345c83a85e92dd63fb44178e24a1174c0c81d8f7924ad3ece249972094970a2c0e1895512ae2504525863b1f631e9c25a94650a3a1b0cbc981470cc24664adb4a4b85162504ae781c3129a12044608a4a8903070c4aa895709013eae31f84d29f2f2a1c7614f798d86219c29d98730cc21c64c404a4b95ae4c0c5258b6d0e321b0c43398729c1707040b3816b0b9d2b5e03c992a94974c0c56b8a4b16da051c7054f49b2563dd277fcbf1118a317a1b7cbab118a2ef2145c1c312aa25344ab81bf0516024c1b7863f11be0e64b22436f8516024c0e1894d06de1894c5181291f02385e386946486df070c4a68957124606fc70b8c3b18a63084201836e9c2f385c4a0863b0516024c0e1895512ae06fc8e884b50a3a519433c85d100f23d7438697932c62644c4904e1780920a2c04981c312aa06fc4a08f491c2e24847bc98b90e1a22cc77f866125c61f4c8194f79851606fc0e18093009225047a48e17124225544ab84810e1a4cb443496731165385e7ae8e17031a4b8c0f98f790e1a204439c4f79831a352c05e870f0569385e7ae843f0116385c16888d504be07cc97194b72d1d3d260e1895712aa25340df977e9dff1c3409c8143251a64bc1914ef3802a005c19190549d7324840498e41265a163c330904f267539067e38eef3321385e7ae843f01163bfa145c1c312aa25344ab8923037e1afc36186c5122a24441458e170c7e30146618cd1195a323c793965f0732134c89888df197231a42d284cd3056332c58c98010cfa52dc94a82fb04964f2a17dc27b05f60b8270bce171f021e9c28e4e178c7e12047c0870d11662c842e780af01660c8c94697529a5f02bc2e8428b838625340df828b19cf29e4629428b837e070c4918957129a255434b86bf12220a2c697870d164247446738c3b19a232b46108bc7191e31a40d486050dfa169497586e499cf06fc0e18957129a1a5c35f8911051634bc3868b2123a2339c6528c83182a30bc5dd8c5d08060da42668f1a99cf070c4ab89550d7e11e40df8923129a1a5c488828b1a5e1c3459091d119ce070c4ab89550d7e11e40df8923129a1a5c488828b1a5e1c3459091d1328a385c9348a19140a1bf4b604e178352303460885a50c121b9452f89bf301134be6978d43b06e314a697cd2f187632b46108bc7191e18146bb4d2faad634bcbfc4ce7985630cc6048c2719ce2eba697d559275e49a450c8a050dfa600a145c6c30d7e1a5c0e18955129a255c49181bf12820a2c3d4851d1a5e4bc228ec63b23a212d4a32867909e616e428e4d2f8386255c4aa86bf090125060e1842b929a3e02145c04712825aa49788d2f08563ecc418828b1895250631d87a723a24f1433c85b888f32f0c60e8ca9191630dc1f0d0d124d10f66714894119850a2e5df8bdf190e30cc60c90d11c6d070e23c83e105163dfc0e1910503c20e3c46d80930d861b14a37428b87c229a4952828b08f206fc55a9889260640ec6a191d5123a246c99683d92406597493386970d7e20bc006938f097a00440d4861b2a3a00643ba85a52462297c3724d4388f240ec9819889156a0f8453492a5051606fc2008d43123220bc4338f7516ca00349c784bd00224cf45b68ac900321dd481f97ed140d350e34b86bf0d861abca5599251eea2d94006938f2a3a12f4933965d0032339e30281a9099a169484786699de61b920e1c479037e3dfc0e1891d1232024c43488d9087e0634330865b0fb619f42e195a11f01070e3348f7f07c229a4952828b08f206fc36186c50d5e070c48d882f10d251cc7939395162a2d940068011271e547425e9267001e49a400c8775246228620e1c6af037e0f8453486c503863dfc1fc92a5009211e448b843f15c60b5c168870d11662c843f187e926664a3432a809b02e50dbe61d8c53195a30845e38c0506de323a571cf7f1f0129e64608bee87c311e41f0832f220a29e455a8435265a3dd253cc47907c244147bf8a79123a4cb4c504a79a20a10f453c89190126219c46d800d067e5edc99d4a79887a1b0cb7a43e1851611e40df8ae3156a6224981903b14f21da41f091d5123a246c99683d92406597435f882f001a499c8c5801116da4c3c00c82f3118a568c6bd84bd18fb13342d2990887c311e45719889051606fc63e891910ce0f8263ec6c307c12b8e57186370d5e024c46c4ae3837e0a2c7bf964494f3) (ReplayFast.packedGroup 6 0x2f2145c4ef0b96198c8f8834531b207dc09481bf0d2e1b0c362828b0f3a2364aa48911002a003427582190ec90a2e23c965d1c52360414544ef868a63641a681f7025206fc2fb863f11aa235c7b38f7f1c52597423c8449105e21b427786630ba6029455686c5318e2472556d3952a3a2c54933938f239251ca224cf671232246c362843f05b611248da44ef955a2cb21a2c4ef167a0d125a4c1a708ad2cf609496cf069a23547b38ab5312a51ba277c34d09de0d1228ed84f20ed13be36286c30252608431f88d511ae0f6443689171aaa3fd445896f12412400a1eccfa129710d36094834d07b21c2c3c78de5095e22cc2e195830142651c0ed97772d161d8a1ecc34d025224f41ec842b11b63dfc84343d9869a4834094893d0a3a170c8d4863f00924cdc0df98212cae3414277968b07b1147646e88df129a421a1ecc129304248340df85c3244a1474436843700e6613c4689012869b04a449e834d07b21c2c3c782b50e6e236ca5b894d0ba620ac2ad974a965b314c6568c21191e31a465c8c3b178e16943bf86fd334e2202556cb2d155a2abc5588f3114c6265459e8c47189230fc3bf8e5c967b5fe459e85a511021b9c3bf81a917792cf66068bb324d2309a571c921031a02f43308ad78932404a525c4eb0ebd28ee4359934927b2554861447999a211e4627428b927a2cb41458aaf188e310c7648c3e85172cb4bfc8aad155e2ac47988a63132a0a2c1798e5b181a38dc61343d9869a0f6249ed3f319710f662158ae2869b04a40df9821069a1c2c3c78de511660ad446d863f064243fca5b979912aa2444024956d243a1b1410c8fc6869b04a41ec86c30d8a0d347d18ffe869b0d341ec81bf0252012436186c509de4cdc0fb90730d8a1b0c09481bf127a0c840a3800d01464dcc43684370162246c93a9308927b04a4c1081bf0a3a10dc21594d08a3b1b14361869702b662bc9c78b1524ce462c51d84bc89df1e7400588db12aa24447e3821928a611263b28715230d0f6e42b8d4687b310ac09496cf1ece2ad4781434d8c7e0d168f88f808527382c9e541f7825225040fb871310c2348c8e08f6d166a14f483c8af7220a5e04a5b894d169262320fbc12912820d141c8838f03ee1c2c3c791c12706651a0fbc345025207dc9068293069a1b0c362968b07b2017433c947f30024d0c46a893c87b312ec7bb815b10da469a1a6d20d1f665c8438a84492a9622cc48e834111a61d8a149d20d025225041978f6d0e2a3ddcb9086790d861b1491280731ee907de1c78391025225040df98d907b207dc46a8f67127a0a4c34b86c502b600349c78b1524ce462c25e98af1ffe28ea149c129127a3d9cbcc891d00be016c1a641f7825225040fb91f10b961744aa4867923460c7404b82930d861b14006843b2e710a4e00a81bf017a644c03d8d4705260c54412965487b30e441978129086a0c641ec88d51ece2ad449e8f7487b347c42e595492de254ba1a2c12912820f6402483450e161e3c8e0994711b612bc1ed90fe868b04a41ec84ef266e25040df8345241a583428e85c32b06195c8d48d05130a292cb4588db1fea2454862451da42a237c8fb9086868b04a41ec84ef00924cdc4a081bf0a3a0d1436186c51496236c48a89112fbe088c81697d694971b1436186970f3a1e54468893d02b64e3c58a9267231612f4c57800d14771c8400c493d887653421a2c129128206fca71834511b625344aa88250b7a0c541fc893d2f310f66094863f1bca0f624a0c31b2b8524f6149967c8ea7360432ec88332322314b3245bd8436545a1a2c12911a23d9c48e954b068a10f400690768a3b04a446f85d12a920c748e080970ea60d5a277c4351eda0c6438b83552a0e261480143d988564302145cbdb17ae4a445e941c3a9c621ac3ab80d7316504a60e1894d02520a2c35f83d9048658947c043d985161afca7686250252628c21a8f6d09364212145c129038625544ab828b07b22502240d279068d0f6631d8afb0f4e12d4a778b690a390cfe18c96f0851704a40e18955129a255c49181bf067e330c6688c53195a323c63484cd0c021dd42408ad7236230ec277870d07b230148e083cf1546513c2579589071e0a2a277c33f038625342408ad71876255c6568c8f18d2180466184cd0252255449181bf1f6216f41c7828b09dd16f66688cc318d21dd4629944f079e3012240c1c3129a255c19f8cad12aa334463485a519861dd46478601099a06fc62981291246332cb7f99631e5e20c47608e2909424a1c54483d9007a4c445f387a9071e0f6e1458a4a867f04a419781c312aa25344ab8923037e12047a491b112821c341ec88b3238216f41c788d3067e17a49c190ff265a01ccaab91e3161600645098a3b15262b2425083db0c02169417997f7225d16f64a0812909021c348e088b32362070c4a68f490b7a24544888cdb167916f60e1870d025247048d8894d1e925a1c25792da89df070c4aa8129129a3d247d8908b11be13bcb9085c31d4d13be0df8129038625544a68f491f62422c024865d12ae5e6402f805b0b7a63c4277893d21663ae4aab91e500e142ce21e843b1f8d422e3dc828b01253ec60e1894d02523d244aa863f0722237c3dc80930d861b1448a891116325f7cc00821705f652da7a4c32f086a4c0c81d932d1e913b7e1b98ba89497)) (q (ReplayFast.packedGroup 6 0x8cad341cf8d8a1b0c3df94b88047001c35780392c0e192c47286c312fe1c5427583b10d8a2e9c34b85bf10da01cc9cc8765012202bc0fd808b0432088c50892731236012c6c09593094212ec953813d1246151447e9295079a047c1ae967f0046319c6648cab199e32dc5f28c1f18a216943f68f6f1e864aba011d67f1b0258dc4678a9d152a2a7c5508d0f136a298c4ca95bb165a008cbc49010804728bc7868f3121762cd476e85a5004613148db866f149e294c59e897d00a609ac15081ce967b222445b9664966b30fc60692af17a52cb660a8fad188d25fe1d886c50d8600e418a8ff52556124cc4643b1800e5c141d8494799a232b46478c691e523b721d8c0070d861b145d383b11f1a056c00692c48f7f001c7c686c30d8a244445b98af2b0256721d8c6c30d8a2e9c3578039000e1efc38a870b1dee0ec4039897f0ba51efe43686c30d8a2e9c01c87bf11662cb427589472f0d2cb6257842b0ba6469c24c974a8f7f00e459680070d861efc4129761038e13ac24c988c965b21b436186c5174e00e4b0388b30252469c2158b11128f026c0509272885700541914129a30e124c24c974b142100e601c812885ff1b0c362819c825310ac17f8129000e3d34b5f44798e2a33f400842ff825210ac3c686c30d8a2e9c23c94b70cf6193c17f946f0eb310dcc5f807285ff215c38a94ab02b637fc13c82ff11360b840e38759093d11e621593a902521e34145442b8252001c23c96cf08561c2cae7879311660c844a394b70cf219ec3388f7b10d64b0c55ad5cf000e12bc0088ab5087205144bd8f3330860aac39e494791660c84b6780072cae195c32d85d30b96487469d8145027e0ef405a80110a82067448e863902360454489805f12f64b3c23f442b88f204a421581c7241a3a64412442b8252001c23c96cf085619c46e986571a520514af88946885704a400387bf0856565c00384790252195c32d8d29128f569c489c8e711661c5c3a797331242156cada48e7863e2c42215c4792d9e001c00a871519fa144c0088533156a10e40a2865b25c619ec4bd83eb060e10aa23cc0070d861b145d3851d0e1622cc19084791f1a056c588959c88f3147438588b30642001c35786c50d862e9c838843729a201cc23c84af0ba6172c32580b30e62573217ec3e905fa11fa398ce0511fa668c12c451d800e5ba223ec7310a0111e6a5b86790cf6194413c984312f504a609484ef241a11f436186c508f20eecb4588571fea52e48098f7700e6051ca3f44ef8e1612bcae7851d116511f6b679721241a13ba23cc129000e1b0c362912b25825a2c7fa87150e162e0c23c922500e652e448888f72b4d04a600381292d9e239c23e88571e9a248421c94b912262ab4a5b95a72b9e251a556c6571a5211224a3c075028e19842c1858b0eca089418488a9056e53da489c71522e111f609487f508f9239eb67832f29fe10d418c886b2b4a3dd23fac70b2b9e1cdc15a88b3264a615c28ec321328d11f609496cf051619ec32d86571a5205147818449b1c61c5c90e442b87b2192caa443d9835e3d42094c0070d861b1496083450252215c9ab83d8869b332465b87f519a90d1636286c30e160ad439d83151fea07d40ad8d55037f0864ab64129825206fc145895301110a2e00395a6837f109436186c5258252dc33c86512de2610c458832104f2056cb254129837e04a48f841bf800e1b0c36292c10d5e25ec1ec886d02b6244a094c0070d5e192c094867b0d861b1496086af000e174c05781bf07b2245c28e41bfa0e22444a5c80730e2a4aac3b0825904321facae381bf18a222dc62441bfadca32dc62f8ca31b662f72094c6c30d8a1abc4bd83d910da3e3445b98ae800f001c094863b2ac21e6c21588d8800f04a400386bf1ab653b427484e7251225340df81f70e2655e4221847d236907de1238541017a017494941bf82521afca7684e709d21894c10828b077e41d2003c129037e07dc003871310c20a2c1a686c30d8a0d140ce968b30a237ec47387e2869b21843899579147611b42758b9f0ebe563416d9676868b001c14581291a46218438986c30d8a2c845d3819d0ba65d2c04d987a851704a401ccd2310c21c4c81d930306423de459a815b321d001e0fb8129037e0d34003870b0f1e22cc01c828b095e0c5451d80bd2d1652ec050876300ee251ca0943158d861b14a5d428b856a1ceca5b81d50ba6026c191403982521c2c459878f304265d41909947095e0ad439d873721fe52dc11f8fab0ba64c2cc8d80b4800f07dc09481bf00720c5401c828b03ee04a40039721002a005c38a8f44800f0d341458007007248340fb8129037e1b0c362968b1fea11e47bb95833002017446a934310da112201cc129068a4c64145920d069a04a400380392d9e5c84277c71522e2144a01cc34d0516001c1a281293042483436186c52d1611e49128038800f234c0e38007104900e646c8ff512221c5401c876488f319e433d8f77104a071c7fa434582520a2c1a688d511ae3d9c55a800707b221b4a37428b83ee04a40df834505160c564aa879510ae11247b8428b868a0d340fb8129037e13bc8f885cb0ba22094a5b828b073202bc1fc84792b86077c0ea82b9062a01ec03b8ba688f30c8c459871526450a2e27785d1068a07dc09481bf051628ecaa491a3002a) (q (ReplayFast.packedGroup 6 0x1dd42d28e2d1b410c5600386bf0d5e58dc34b80231176618a188c5d32e9602cc05798dd1c0a1c3c38888fd1f725cca145ca6500322a4c5648a57146e2a8c3f7996084b333246678cd50fde057a0e7c0072b9a00e435790710d7e008c0039581122a573c0e784a1225612bc9128a6500322a4c5648a8d14ae023451b41cf8ba6172c32580b3015e3814398825911ce01cc32a90028073001cacb80390d8a008c00381cf2b06091cad3426b91ee23ec7e5923e848f413c9b796ab20c9073e00395a700721abc35f8023000e2844ba58129124623dc47d82b73201070e4a98fc88073001cacb80072b4e001c01181c3007222c40e7826b092e1c7414183c30d7e1abc123928284d7008c00381c30d5e1afc36286c30ba6172c325811b0232569c3da9637048e246c04488f7105e39043f596ef0621091e4918129ab5604a20e7c6c50d86056c007871c825333246678cb70fda057a01cc007038604a448880392b4e4a0c47d4039800e00e40e1c6c3086e63f445b8f8c8253001cad3891b0252560c09f912b244a248c00380230d7e1abc45988e7298e1facad5815f98ce32346648cab199e65846604129800e00e601c95a681af22d4ae5403980461afc36184f10d5e001c4598a1123e25ef432588e70166056c24f86550a6634e4030402380461afc01c957901ae11b409481c302be1e34c6185c332a5070e011803902521afcc4c828a829332b461d98c918a504a6011803901ae1afc0a4815f0ce204a20afd5790e26341c32d98c7031a294c8da41498072008c35f957901ae11b4b9081490ce25ca46e986210322105a06bc8610e261afcb6798731a5a546a01cc0230d7e035c385803910ae1e347f68af515c646d201cc0d70e16008c35f815f10d621b401c81c3296e19ec0e78b3d056a091c2e185ee839f008c06b815f10d621b401c86bf03861d54a4985f50ca654f492641c38e1622cc32b865b2eb62cb4050989d2a7e5f2201cc70b1166073c35f95cf064254fc9e385f5095e144c299801101b21fd4bcc8793007219ec55a415f81ae1c2c4598023039e1afc0038fed312e057c135867d0cf219ec0e1874f12f61e4cab68215085e547c3af426b9fda1c2c45986bf0cae196c4bf98c7031a0284a8d8a530891057e0e786bf000e09ac7bd867b0071035e0af80d685ff050c05e40d781ae19ec14540d7800e569c01186bf0cb60bfc32b920d313a062c2f785f7039e035c21542ff8046073c06b86bf000e09ac43583bf31f6565c32d92bd028a4b02135c6bf2d9e001c6968f7b297219ec55641cf8d7e5ca46e994f1013a062c27484e71aaa00ec0fb96591fd9035e003959700461afc32b865b241a00e406b87552f9219da06bc6bf068900e635f865b0cae001cb678d29028a57c49e38913001e21ac7bd4023804600e433886af1ba6341c7539579031a13ac0458b9e8073008c430871301ae073c01c867d275604a4c5e968b04d500e60118039039e55e423688610e26341cc6384eb04d7294c3af41cf8046348c430871300721b0c3628b21039e336c275978714a6026c2e940d780462184389803901ae55e448c846d2e420524b3384eb173e1d7c04582db0f32226c0c6843d0fc64b8c13f8224829355e4c63812990c22464abc8713000e52dc33d93290e9e25ec217819c81af008c43087130072001c36186c505fe2c8406b826b1a3604a40a483148253218438981290a7a13ac5cf808b05aa4d1c44d87e282531c4c87d905705ae4d1a06bc6c30d8a2e9c011871310c22c8417f8039000e04a427580d7002a14f4598865f00ba4192094d8111fe9035e2758493025247c2011c0390046035c2e6870b11660d2c3a9867107622cf432b434b90ae24644908ae30ec225741a5843e8ea726dc2e6870b1166035c0118039000e1d3c59e86570cc219f4a5b80a11eb20ad403c84af2d16555c3a994130ec52cf638598e31f0e1cdcc8d95a0936f173438580d7004600e433d96f30cae26dcc718f868b9b008c00385cd000e565c59e4a3b8f0a317a21fc921147610fc38a91b4887f248421f8a3b05b613ac3b24ae380f22b8a59ec0390046035c00396370856569a3dfc77f196d1d4e32c8cf500e1196638a871700e110ae32b920d0cb6001c7a6989512a62844c7289233216026403c8ae300be150441780170e2a126445983231a060c446e088bb1992333c3f68cb686233604ae383112c225b9a188ca9d1e621d4a06bc0072e0a035a0e1c0070e9e248418887bf282662cc7ac86592add035e0e18a530e1622cc0118039000e195c32d80a1318e62742e985cb124204e43ab8b2d00e2035c31c80b481af192c215811b01ad2cb600b81d52bba156c39e4a538e5e071a4dbc65b313a04e4c6e497f8cae01ec03b8f873139070e0af81c28f7f01e40c6843d017a198400b871509324b9a0e1c0072b2e070a3a7c86d289a2464216897a8387001c01181c30b9b569c1d8c9513129070e00381c32b4d0d16c6389208387001c0118657241a196c01c989523e228444a98677318e192c04c811b02c2642c03c892100be1d3c0e189b68047008c1a2878d039d0d16011815f81a20a2a0a4c04b002a1c5495590130ec25d2c32f8493044617340a49593073a192c0af811e84d725749cb4023800e0ec40e795970045073e36186c5174e1c2c1a284af0629008e1d88007039e) (ReplayFast.packedGroup 6 0x11ac16682d504ce1afc2e991730c7a468c32f86c51222573c24184492de6466429480a519d2001cbd584fb0642025c1ad8ce5073e0ecc54b8a9d153e121c53b8d311382011c2908769093a03443e843b399ca0ecc4674487896a174c05291730c7a33a424344fb8a3a1afc674800922e618f425a85d32346197c29486c52b022444ae78483122a11ac13397ab059a0b54b7980a5000e4b4447e8e8d0fd60e7c1d98ce5119e2a5c54e8a9f14ee34c44e08487093a1f3c068d8df1062034224ecbbf175a586c5d44487953e270467287ab04c600f408c88bb17ea2eac06480fc88d7363c23544838f221c2c9f4929b299911b632894b730761d62235c5cb0ba618f48d192dc804719ec47b88fb00460adc414446582863762224c49920d910fe26d849e8387070cba1442b8f6e011c29043b9a34e3d12188c05d09624dc20a1c7150e2e01ca08ccc15175a5d0460540d19832629462540238962156c309865e8013001c08c83b9004603440498009062210ac0a1842f8cf659a20a1cea70cae196c29a8139028601849468115151910ae00381192dcd0c4601180d10772024c004800702320c44b3443b9823203440048007296a4c0c1dc8345327a462208cc00701a20104003800901a20464c4c95cc823322d4215800702325732215c0d1001252d498183b9068a64fa1fec70d05690ee6433853b1aa63de21d8d2090cb50d2e64198071945046601180d10126002433d865b087e195c1888535027263b40a180611a121c6c47e8115079a0abc159920d116646c42e985cb03b602d408c88bb04be4e021a2c67b102a606a188c67b31ca3a9cb9084b731aa1f7a068c00901a20d2c08dc953215903463578009000e0344491893b0cf64fb4b7740d1862a001c35f86af2c6e008c36184f10d2e00240688c671f1a32ac6608c8d199e4c0c43484cd0eea16944cb84fb0942573433d8a1123e22c1cba5864b0a6a02bc05980731a125d9a068c0072b9a002433d80d12b0223dc47d8d0902c605b432f920d1421034600489110cf61abc35f800701a214d408d864b23e247dc58c870d233a294c0e7c16d05f9046e004800700461a5c35f86c30d8a1abc48880d10a6a14f4b1b808d02364834386880d11665d4c588831d19ca057c3bc88cf11762a549e48bf482bf22ec5f8411b942202bc0598d0900c244e496240d1ab561c3440687e0811b22ec5fe40399222245433d86c52606496c81d815b162222cca4b8f5b10261f9432f83b911f900260118007007200244919895011a625c48e82df01a2523c0e7893a81a319c43109992811b00e4011811b011a057c33886570df24b2404980d082bf00e408d86710012248c188808d8072046c33886570012248cc4a8023000e5234046815f0b6216b404985411f0e127488d888f0e6e569a08dc0390012248cc4a80071276523c01183450126046c33e94b70cf20c2c1fe8f068237008c01c80930012248cc4a8007127635aca4786f90cae046c32d434592466254003947b127503461a2975b01a10d164af86710cae446c48f8d6f1f0d0c4632b80231fb64b24c4e975b12310a3e3b9877918c90a2e3bc86a682bf374c0a286710cae256c04685b10b5a1504af88437051d02364ad8dd30ce2584c3828639139500260038039001201061d895cc801302340039669011a00e401180070cf662544a7865b087e195c6288b8b0012664c2fa862716ee062c04e804131ca4834b1296a6808319ec32b865b29fe5d6c8d18a108013319c6608ccf0eea33244188cab0b4a2e745ab9637191a057c2668da10fe61fc49438a711d8235fc5318a8909f615ec98884a105d6266c50886e50012468c34e80ef0081073e865842f267904a61839034823f001cb82408d800e5c14046411bab26046cb068f872f1a35b42e78465061a11ac325804b023d046e01c80d18cb603440c6989c81a32574068865b123e2174c67989d0ba6172c09c91a30236073a08ac71103e21ce2046c0070622045401180390cae2e2c32d8007011a664c2fa8627013a062c92b8b77243a57c42c78fdd254253fc69b920d31c902361a580070072008c145809302520d1425088bb2f562fc45fa8bff180202345fe43bfaa060ece45d8cee85fb381403088fd05661ce2145c039022a196c32b8d29027e0514af888e704220a2c1d988fd1c0a56aa145c3c3299214c49e742118772351447e4115804600e432b8b8b0cb601ec03b8f87085610b408a99930bea189c7f6891d16ee3bbc16c989d06323eec5cb41158072195c03d8f8700ee627401c865700f63e1c003842b087e10b437c865b00460efc09f96d508925fec2e985cb2b42468c3de811b022a0c0417e847f30ae34ec14590830421112601c842b2b5210fe4a9989488570c5403d80390046001c215897b31c22462215c07b0b7600e432b8f8700ee196c0118007142262740b080992b561cc470297fb00e61cf439b81ef0f79105e0d090aa87fb209cad3434b800e57321a2c5d30b965d2c32580b3015e4594ad0403980720c56003831181a2573212cc6c3027e05b432f937302b6150201cc0070d7e1abcb1b80230d2e00e4331867b0f62096445a8cc3191e31a426689468073001c01c95cc839f120c1fe84868073073c01c80070d7e1abcb1b80232c0e5bcc325831109420c546338c8d199232ac6678cc1099a))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c0738f670eb208a4a3383db1ce622fc30947bf8766056c3578957000e039c7b387592736370c3dbc46b1e050f6e0ad83b323aa1abc4ab800701ce1d6411492992ffe519c1ed8dd529062cf433047b5802259d23d8c1f31ab11e6621a891c8eb321b448c475390be62b20adc00702b65ac2188c3d51c6e4c8447641f7893213aa0adc0070766039c0ad894d123a07dc0c683110f1e1c2c8b494950cb6015452e41f78ea6001c1d980e702b6253474281f70eab11acb6f4753800e0ecc073815b1ee621844a6891d1aaa063408f474f98da30a46079005263a6452398c8ab1d9902f60a280bc8df3206c45446c58e161e343af46c3989631849888bde8c2f185c5da860f1775127624e8cf88d7f5d8cae9469da6f2329234ac83b07f507660ec82248cef31c46208bf323722ed232acc1d06ca3002309ce85123a10f4c2645cd82aa50622d8c13f1c0912760aa849c8b5b086cab645ab806600bc2ef8b3a8a3b1e143c38bd288db266c28142db8e2e0854bbb42cd8a3a1efc63341f782b6001c1d980e70452513443682d71a8e3dcc48c85ab03ee1c4c16696490fd21e3c46898e70ab620b42f7865b00b64a4a0fbc3b302b616ac00380e700ee21b4114944d05b611b448c8f7300f607dc2f788d127de46d22d5c07b000e0ecc073886d02b6513416d8077045211b4216952a8b1730bc60a8403188d14763be8a3a8a2735640f980608a171a7496c44fb86d633aa259c5a10d491276a5790ab133e0f4422a448787a2267a236c0150e2a1d9c24c933a885b1c2ca6942fb89d61d9a0adc0070d861b1417d984d02b60034007803b085a039c461846b8f1e1c2c7fa442d85f61b143618007309a22e47c642fb800e0ecc07382fb085a4d1c4a696b0885f1c4c3ce93a0885b001c073871310d21b1436186bf05b60b5c8da8b9f0fd21e6c9db42fb800e10bc17d80e712b24e5a17dc42f0d7e001c235842d00860becad8442d88da10ba17dc953085a0fb417d88fa88db001caeb8cdc88d7001c21793992b611196652877918b911268498c48885f0ecc188800701ce21b436286c30d7e1e3c3858dfb236a1d84a6882230432087c4a690ff2d16142428288b32d3612cc6f2809f0142026c1cd8db1024205ac34a442b9d62305a20bd92117dd0ee62d284c91cb6105c37243b3800e583c00395b2862b141c63c4311800e617a147c28f18c21e1465f42fb9a3e194469c42cd80ee01ecabc87132369070e7058120823f070c330404185aa0f0a003c3150082001a068c7f91809008e65a8ca3177a2f74b328aef189100266178baf1c723092003c0070012008c25a96e88047047c01180d100110a4e6768ce5180502363d594e08047001c01195cc80735de4a1d8baa80471b1436186bf00460024003867b23e228442fb863d00725d2c29e808d02360a4c38698dd02da4672149c4492332029408d842b052656ac6558c3918a2307c64691c917890a4e08d91b1033a22cc3ed87d711fa23dc0b692d107ee2454006821705f5067604d8b10811b348c389886101362c440ce97870a16119201cc0393111008e0048007011a248c01187b1291e19c431a86570dfe16ac7c38eb280475604011408d811a0106357800700810a0e7f5847e811b0024003808d096a5b9c004808d096a56aa046c08d0012001cb8280d084af1e4438582b48387162c24c80bc81a361fc1d8408d800e02340688cab0a3a10bc0038009096a1b0c2e9974b04ae00542a081c32cd1095e00484b50ba65d2c294800722e618f45e280a50bee332461c86bf191a333c7c686c306223c4c1d992d10a825bccac088fd002e1264628891512221fac1dc91c91166330460f82571062419c10b8a771f2e2f9212cc1a906d24d3a068c007011a3e3421b80090a3a12d406894b70cf2194424396f104f20c84c21846d05265522068c007011a300c7c684371956333c66480090a3a12d48b985d308d617dc31e80a52346099c16a8bc50cbe14a40688321012e120c9b98cc1079a20c4ae680070d7e323434b96f318a20dd40d4835b183e4d3c4dd89bd14ee286452f887d0f9d034600491730c7a12d42e991a30cbe14a40038bc51f1a10dc23582d50506099c05285f718061afc6468cab199e33249b88311151a4b4412c84991d1a359c60f8cc106c620c424e82cd01a11276b7988fd18a21fac0d487cd2aea4d3a046c11f011911b632794b7001212d421b97fb08da0ad42858b92890f10d419f4293801212d431e85d1015e193c36286bf000e10dcbfd846d28ca2e4c3d5850f073a0a4a241c70b11650236003808d2b990ece25a85d322e618f48d1865f26e20c44789805b32361504751873d002e1eac0fa42cd896a11ac166828304f2174c8b9863d23464dc418892d100e6059cb5c847f1ff21eac1d040d1800e25ec00484b5086e11ac16c891a811b147400484b50ba645cc31e91a30cbe1afc67486c50d86001cb799581122a244406883b30386150400a80170e1e22cc191808d2b8a60940ad8257042e1dcc41881fb214a385446741c39042070a12bc4b50ba645cc31e91a30cbe22c404d98dd0622414c02d8541002e0c8c148835905c20e8c12b824d0e750ece3c88d9f27d2074424140d18a3a560448a8009096a174c8b9863d23461b1436195cf01a2056c00688e720050346ae2982500121474ac08915096a) (ReplayFast.packedGroup 6 0x248c31284c3171648ec49d93ad23e223bc4c0849b0512334c6578cbb18d6331466685a52afa38aa24dd7512e12126c83a4289ae460a2451d8a3f920e28065008c4494772ae455d8ec11e621d1465f8ca518c232f42d287ed110128062078c1284fb0c7c13e498180be48ec9d688ef0c4a47c45c584c3129a1da44b28923194227b4b918a01002e13b42c88d5b017e28dc6128c4d1302312a51bca3715722814760874530162ff45548c18946f3c8c1b54a019e8e41d24f6cef32ea241d212dc79d0f66189412d895a93b72f245df8bbd17862ebc84e8f4093034274735425b8f661e744cb87a91302038412d94ed2476017434680b51f29096e31287a90f6648344dd879d132e260407189b711a6258c4b2894d1246257434b86cb0da201ec12d85cf0cc61a3447784bb1eee33dc7b695e1082e0dbcbee8abd157e298c4ca834f0686276c70d8c9293bf23145f749db9802444c5fc49cd9c3659ea1a7cc2f184e444c61b425b81c2012405a805d00b612ec7bb8313002e07e412d834f1165272e86e91b8937747dc33d91aa932f18944cb49b78c4a4a9488688dd14d21ea43ce838f1337256c4c08997a4aa356a4c0c62512be25fe03c819312f713f4a76495fa91603942e780150d1a12ea4aec7af12c244324adc5d12a92025c00a8d5b2fb617c24a3d3911b163d8404b80df23ee1b4484c85950492542a49dc63f1a5d24963fd93f8922b039c6504913937e4b52473c6372911232e0e890cc9187086c6b848ab902e48ca452cc55079e46e451f991f1791226e19088e6911f0794196487d898e132c67d486b92de397a430ce7f18ba18545dd485f91f223dc1f78af284b340fc3028a0104b121763ce88da90771c4c3ce8ef48ff33aa47768fd08feb141425c84eb0b8e4a3a3edcc3d185630246178bed205e2eba3ebc4990f9f638c2a042e788aa115c17396e08f9b064c36645218e163a3c67884291a9112a626d84a90a411efe0308e051a31127e458849e8d5f1abc64f46cd8d9a001c36946918ace1a42379c1b5207103ce00380f28603086418082628d5f22f464a46ada31e327a34cc5890b2a1c1a33ac68911f5184e321873700f60b4c30988a48c871cdc55988af0c27144487e45e586ce08146a08ecc8ad731fc6488d87275a237c6f281b8899f308c61e8c070bae0f3c20188c70ad631fc4918f7e841b08344ed89df130201a434c84cf0bb51766385878f2eee10b22b5cc07276a2f245028a19204114ae0738c2c89a3001c616441d91822fda1edc1db11625ddc3b088650fa646a400743719e564d4c0b68e0486d719ec616433dac12548a172c00701e6294c9d680e6835704142f94157800e055c49281ab19ae333c49989351956314456d83da8357001c0ab89251246549c6cd83db02b759c4b37415782b65ba41b88c1f2c1e001c66b8ccf0d2e332474e8ab9137e335456d8cab089616fc33d85d90bee14ac1b587690bee001c66b8ccf0d2e332474e8abd14c62aec7988ab714ee2ae45028cab10662e745848c670eea169466086df0dca1c2c0ab84d1110a17943678c8d0c966104077833d0ad606ac17282bd139a267c2a487ce867b05d420e80cf0da60cf42c881fb0ec9179600386bd0bca0b722b5cc6716ae1a5c0038c8d0c9603bc4e7856b09921b4c2c08529235114ae2fb85bf000e335c74e8abd14c62aec7988ab9137e20cc5ce8b090a561694633836b8c4618f41b58c8c8bb319ec00391f123ee581cac195c102c23812295c5d90dbd0dc6ae296e902b60dc42958adb2b6114ae18295cc86e356ccae696e90d2e14ac45d8bff17d60dc474e8785119633bc55c8bf1137e5584311863d17ea3aac5d5437197d616fc34b83712e4660f455c8abb157a2a647988a630c262fc48fa85f70c7a387c4674613a44e2ffc56a861317f10dc62df8697000e2ffc56a8b6b17d62fe48b58e9d15722aec55e8a991e62298c309837117e2233c2fb95608c2718642d28edd0bb32204372815709a10dc61b283712df62eac31e95608a57001cb0044d18fe21fcc4c343db860a52fa1b5ceab17890c164b58675311d056e34b800702b603cc182836b1992335c60f8cd5199e33047658ab9137e3b04bda8be509a21dd463383db0d561ab490b8c8d18f64c5c5e28643008a4f14379997328e11346003869719ae3b2c55c8ec1140a33246608c5127c6307c5ce8b091cd60f6c3558c8d29821344cb28c0287b7001c4bc95812c1d0dae182815b0d2e001c1b58cd319a23b2c55c8ec1000e22e445d8c790c2625e4ac0436b860a001c0ad83db19b2332c6108c531986529c207836b0ee62ae47358ad3140a130c2fb94a5017e17642f88c8e87b70f6c3b9878518c214ac90b96048a57001c4bc95812c090f6e34b83db0d5622e445d852b2e463b2c55c8abb140a3b0479892270c262ba46208c0f18ea31b4207836b30fa5304acf46138d56485cb80452b800e33146488c7f2afa21e490b8c6a87b7001c4bc95812b650c160ad8697000e3384ad58b0916ae2e746648cd7183e333c9f18c51196e330441887ed1d9639ac9ff900b060a2adc55d820905e215d424889c914ee3cc46a888810a8e14ac51c89ed089a014c938812f07a63f4a1d9c6272345056eae696e90e165be400395810cf625e437895432c0e12dcac18a53027e0bf2003c7bf0766056c35789571232)) (q (ReplayFast.packedGroup 6 0x236464785f70c7618dc0648c692bf200fc07e92f3137207ec4da87630986423a682c63f226133de36b8659991e566432c4cf58c7236f2676c0d901aa0eec01b4ceb8bd6064c7fa46919f961a42674c70b1bf63396a43876299c333c4273821b0f261c2cbbb85ad28a2651c18d8fcd210646ba66ec6ff0e0e336e0b581bc974f0e3c82548e192e219044704b9f80aa05c438c873d0ac6125482c806096d32e140038ba496631a6c596cc231643001c6094b19896e1a4a582c625275a173c4cb857d29161b042f64ae3a1de2af23a1c2f30eea169401f81a90dce297c53089e5145a3cc475a85010e8615ea564c8390eea2b2256bca5331b12b269f286a6956b37ec273919f0e161e3c71e81d1047e3f5a559c637246d2ab61148c1294cb315452bc0071889121e02d869287a70f4c2434a4ba8ae1f8232cc659178d28966238c1517761bf4617465998a62894610414395ae050cc718a4a82871c5c32c814300ea52e2512ccd92bf2289251fcc2b1477622c5184a25b11627fa511d6a72cf201c4b2b96a0891b1c5451141fd807e06a44de8a05145a03fc0fe8501225e1354060848d214d288e24992b493db28b4897495f89d6542403d895e939b454c84e9758938f30944958c3a936f36e4640495f90b254924aecbb719063b3c6214947993e22fc63748ed8d8a216423548a587aa23b22bec99709fa01e4a4543b59446289425280530afa0a721b7d275222e0f121a7c9ff081e09f68718ab884b733646568bc7184230146298c3b0eb6386a125cf8101bf18944ae89b7124625344b289630496237c15f835d071e037c4a3825b04fa198c346867b11e6257c45887130e2a1c5c7bb85d12f065d546ad84e90d2e1b4458283b5114a5cfc55e8a6306de0d3c1a197f122262fe44e68c4692bf1894459895f1cf21b440c985f109ce12ec2e8809b2a91257e31294ed1ab6139c04f84bb2a912296609875b942a36d450c8a0520c2444473043b599a631546578c6b1792301c6118c3d0352186c2d283b51c2109f612d824b057e26dc4a6862511be0e3c4b180df128e01244b2895d275a3e5490689bb04fa1afc24984e90976017402f80b5282e026c368807706261d6c12f471dae7e2ae455f8a05132a14247198335082a309235fc5f10bda064c4af427d847e09f425d8f77207909f602e805f016a004c0fc425b84960afc4db894d0c4a237c1c7896301be251c024896512ba09f438584b7095e1afc7ca825b1ab617c42c8871d03e607bc03080b120e91c76257870b0fbe1ce48958e05104626ec05884830da241d4a7e807706251afe34488ef2065096ebc1948b03de0b6c10a80770fbe21d4ab640df8c4a092c46f838f06ba0afc4db896312ca25344ae825b04fa12d4257899701be3e541b5c97f2915037e5bb80bf12461a2447988ef03e6045439c87df20ea22c406f836b26e63c121b5c9ed18aa32bc5e48c07184630f40d48e111c9a392a13ec24b136e4eb434488ef2bfd096e312824b11be0e3c15f89b712c625944a6892312ba096c9d685d123e2552434686892346004c00a809701365d546ad88b30986515c34b871d138e1afcaf0425b84960afc31288df071e096c4db894d12c62594491895d094e12c413e8d691ab6130c26e869706d61b44221818f114a276ea64889b07890dae34b825b0962258c4b2894d124618948fb89bb0d82468c895836b114b1afc93f8c068d7f21fc55c8abf1d8226544ed909d0d7e22945fd8f411801276e61b8c31159630ca452c9db10fe2afc4ca909d0d7e27346248f41189d14264528c1486d75ea4a648e47283909f6312824b11be0e3c15f827d23ee19ec8e78193291509f612582bf0c4a237c1c7825b094e0d744db896512ba28eca76850904fa016c3478f95282e4b44bc1948b00ee0c4ca7e836a93db5c8c4f68a379fa25d64483436b8d1e23f4459871b1f9509f612d84b1147653b4a2b84c328822ddc2538965129a018413e941701be027c0068a3711e64dcc220427d96ee02fc12d894d12c62594491862520ea02d42e788f311de5d4413e849b2e460daa51bd4ed0986510405f894d12c625944918013282e037c04f800d11de49d4459849b0e3a427c417836b946e281455c8fd106d528de5328e611832305c605876b146d28ee05f894d12c6259449186250d2e064ca4580e50da2173c03d88f3088e3d3c24d887f13db2ae455f8a05132a266e5498e61114b2fac5d68c0b1c36302224dccd318aa32bc6038c23187a454c7258e4d1149096e312899a849726dc4b18965129a257431287a90f66234c3ce825b0512036c8848edb132e16445ac91f1252a1b44771844304960d62144c76912c625944a689230c4a0a2434493ad1f2a265c05980af017e01842b284ab038e41d44f6849b2bc127b681d9742893727b424d8a6493db5c8c5038a051a622ae4765869729da130c3a2980b120d126eb918a57152627b45428db5147d0a264a6876912c625944918625051217c42f680bf01aa036434b849b2bc25c8c7658ab9157628147988a5714ca2a4c4f6c9ed18922fec51d8c1695272fe46238a3b18292996a548c4f18022aa460e49ed93da397252bcbf1187e303451dc40f155127b66e087ed075e60bc5548c4c8937016c684849b1303071c8f8449b80b6342484486d10b1a271c4f6428980be25343b4896312ca) (ReplayFast.packedGroup 6 0x499c007800d0022095400c802524ae4d74129938f073229a4322962884a716bc1768035162a103c3aa951d04a640fa3b8c5af006a0e3c3b744bd833248aa01ac5af006a006c933897111b21d54a8e82ed006a006c9338971001e00340088255003200ec9ae94d706ba0e541c5839723164e549c780c90ee212f496f87b716c91dc63b490b916ca0814a058746806b006c933800f0022003401d863715861dc400d92670c6e1df200dc5af001a003c0088255003612f401a879b202906ee33d8345286d00d600d84bd001e00340088b6d2ab61b5c12a800f0022003401d80250f4e0d1c31d877c80371d54a8e800f001a004412a801900362d943ba85af05da20e4bb2401b8b5e0bb43aa951d0d36003c008800d0f6a00ec235825500324d74482800f001a004412a801914421dfc2d287552a3a06ec01a801b15762af47988a63053a449c44091b70dbe29644c347b5801e0034008803b0ee311acc864755801e003400892bf0efa00340078011257e00ec3aa46d58f2a448a28dc63b10d50956006800f002209545b6851b11822a8cabf8f9c8a372db44b096d084ab003c008800d00761df44768f028377495c008800f00de0034292964d0a361ed436a938f037643041c8998b06b225544b78319088906ee28d87b5001a003c00885f70a4a06ec12a82ed1ee21e8471741bb8daa4e3c28d87b5001a003c00885f70a4a41d4a8e802525d206ec25e860124cd0956006800f002217dc292964d20ea547428d87b5007600945b6825524ce180425e87ad0a4612d4aad42558a4a1dc436a938f16da0e64006800f002217dcb26851b0f6a09544b68e752e56230455187978d0a4fb23b8c6d5271e146c3da85252c9a09542fb8011001e00340129257242a049c09293d102ce2a8c0e089670d0a60649f6972a8dab146c3da800d001e00442fb852520ea547401d80250c12181425e877124cd146e006800f002217dc29290752a3a146c25e86d50c02499c4b196f48edf0044007800d33160c649d146d58a4a0034007801116da00ec36a8b6508d6556a36ad64d0a4a146c25e800d001e00442fb90752a3a18249c7860124ce236443d87412c3a2b5c7ce451b90f6593429285f7001e0044006803b004a1e5c28d88d30a460d1ca4484b528dd146e292964d0022003c0068d7b0a364b4a2d7c0071f39146e3cb887b0a4a59342fb800f0022003401d802524ae146c36a85af1e5617f492094c91b9e1dbc1fb46d58a3617dc292964d21722d94008800f001a35ec51092a52316495c01d8d692a3a095493386cd0c0a3dcc9c7882f217a5fd458a939516da0bcc0f385e48a3717dcb26852526c242e45b2887b0f2e4a948c58011001e00346bd8a2111b2495c01d8d692a3a0bb436a88390a36499c302938f217a5fd49fb8b148a371a1428d972f0baa044c92047978022003c00685252c9a2bfc717477d81ce3e723b8c7ad24f51dbe05981b7024117f67958685056e4d4a2d7c5af16a114969e7918884ab17dc0078011001a00ec01287690bfa2d9412a91890eda1de43b98a6e84ab17f45b287690bee003c008800d0076009492b876f00321dac3ba8777315e12f450983470a46149425a8ac304aa4e3c2ff951d0dde4ab23b7c7690bee003c008800d0076009492b876f097a1df47928d690ede12f42fb800f0022003401d80250ed21df479285fd16ca28843b88a130a4a16cc933951d1a0a18149c7477d8ede12f42fb800f0022003401d8769004a14942d992670a4617f492b84b51ee2039c56186d10bf217cca8e476f8bfa2d94008800f001a1dec3b78a13315e17dc5d3934909a64bd49c7896d0c36499a2fec7690bee003c008800d0076009492b806f0eca2d34a8e85fd151a23643be896d112e499c292860109791df63b48011001a003c01d88d908d628840128019202a1dfc4ab8347097917f6006806f001e495c008803b0bee1da45a6951d004a59043cb85fd0a460064561877d096a62ba5a6d0970ec529be3da98af097a148c29284b50b662b0c30792668f2f003c008800d00760094b208b4d0b661e5c29249d18c6a36ea26ecdb7070109ce6a088dc84b75abc7c08cad19ee314c5e381a918420da466c840f2b322e845868c0504b64bd41d2897710f61e8446f839b045e341c66184dd140a3cb45548207041202fc6ad869714de332cb449179306a377c1ee83df157e29dc4ca845b05ee27cc4fa89d104e6267a537c7a122de385c4cb44dd998630145e38c21081e286455c90211b120f3464f8ccb14de1372565c4cd28c22b2a6a0c8df0f5e25da537c4430d82524226ecd4109ba40ec79382871d6e55247f980e5132d13762c884dd14dd35062f685f10d821af45bb92571bd64dca696c5d10ac63e52683c79506ba3fa469686251ba2341c7b885d104b613bc1254d3b8d2e0d3a696cfe91a5a18dc697ccad1a3e33da696c7951a5d341e3ca8d071fd234b41ae86251ba23dc412d862511665ad404d9549095e092a12dd59904b534b66838c051fd20294385824b1a5a34be7b88e7519ee25b46564d2d991e314c5e38c210c6e23546568cf726360962683c35d178e02946108be71a0e00541cd896f221a236464785f70c760324634803f25e607ec8668d198e163e02683cd191a0e347e0038c9e9a331c5438b8aa29a0f02946108be706ba2f1c1cd896f221a))) (q (q (ReplayFast.packedGroup 6 0x2afc4ca8ab9140a3e346208c7b30be2fcc283896329121a2c3228c29322a47840f08bd48a0f3e34620985f0a0e31ec6be8c77106624d433b450798da31c434d819f30be1c2c5f98fcb157a298c55d8f31157226fc5028f8d188224d463d8d7d18ee20cc5748b7d166e315cb3685071e3e46dc2ed86e5098606843b184b303f61e245ea8cf1282a303a7e5cf8d188224d463d8d7d18ee20cc7918fca9fdb3af4776910e9f1b617cb588c7b150631ba0cfcf8d18f5029e1bc80ff01fa067c0534feb929a3f7648e891b31723f6e2ca86cc9fa7259454d4d7d9afa5ac27e8c00718dd3f2e75f8c289f8f622c4834f8b92ae23627afc70d100a43626becfc71f16617c5cfc70d101a35f447b817100c20acc5cf8f5e9f8f25344b08c7f18f23f1c7e5882f107231d4389879b0ec2617c8e187df101a07cc7588b8f0fc53f2e4b1896118f23f1c4b2894d18fe248cc2f86779d6230a45f98c4108123c8c55f899523c219dcc968bd49f931c34758993a9f8f3e347d9985e9f774c447768f229f671e3c7588e7c9f6361b4c2f4fa38f3a0afa7c5cf8b1f193e8640988f71a7a158c1294f9da52e0c127cbc6bb00213e360738c6e9f175ac4389805f00ba204cc2f878f0e6e1efc2ab84ad1cfa2e8cc1480709ef70c840384f79802e1c5c8664f759fe249da0e7c71f0f823dd47bc870d0e6e12dc4608cd91eb219ec8fb81cf23393de63868f790e6e1ce425b84af03e607bc03080710162173c34792769ef31c7c3e08f75a84649da7b3c63b1c2d3d6638687370e7264ec5758f51a002163c3f14f4f99761c3481d856f064201c42578737251a328433e853d24f93d36386903b0ade43fc19084af00e13d2627790fe9e8f237c46e87ad12ed3d06bbb8763219a5a2cb924757802e004cc2987570e71214e429885500213cbea2a91a89e5b258cc35451792c623da286c39904be01242868517093d3ca63f1858f0fcd3c9e0fd8eb49e4b158c2e84f1388624c1a786c4e91cf253b2770c3971b95276e43d86d718aa5c4c988452585e61e247b787eb0a49126e770855705fa483212cc7b32e1e31fc31d88df180e5c3c63f94eb18461ecc31d88d912ca31541af89611246037c6488f03195e0e645e480c9093632848f891f70962129c05291a304b210044ed4f0392c64bb2681cd0329e939ce7398c6e9dbb2ae455e89bf14c6177494886e1017e46445f84ecf918e31ba223c3c9078606342234ec998ca252c61f4ec39d0e3ae421c843700213ae67438eb89d7f08a46374eb9923a5344364801095172a2c36f4eb184523ac4637430592960c1275bcc0117562fe46cb8bef060a2fc2759ccaf18aa5c4c66983058b4a0c12758c2291ce53a363d98de09ce7231c5fb4e5f97e257245fa4e4d87d62594a7c4e4b8cfa039a723c6371baa39062e78dbd1c7302c40384e37812e5522717cea71a5201c2716ccc518aa308c5f48faf187938aea8b80771c81023625a808c83db07b400d976e9c3f1c542738e158bda1acc675c5f119d617b26ecd1bb191a2f143048c669bab5214a8a46178c2e5cd26e0ce791fe936ee389807b10c64fc26d9c865002136c6211801085bb54fc045c75f31760b7203ad53f0ece01d40454daf8ec25ddc43a4075832a3e2a039c833199d01c6038807500e600422b2c5650ba5366e09c865e890b0fac21184849b1f19146b1485990b621640084d178e22345c84b41659c1a14ec35e865702ca218c389904515ee62f468495f29adf001c64d4d6d800e32726b5d20d0cae46a4366932f0aca36ba6b4d3ad1f2a48348d54d67802a552266dccdb0dfd35560e882249a8f18e49114d4582e21a4a6a0cb8f0fd1341e022910701b63afc0c491569a0b16b4670821b19e235240c8835709ce555a363c6c90d8e0042537cba703c224043d4821b19e216b43858ef52eee0c7418d91e314de124c24c888d056a311468288ef0ce625da682c65723521bc4a724cf7a96e6232537c8b123c61ea439b8493095e33c45374b6d805e00c419c8b2696cb1a1447d4b518f52652a5a6c7ab1d452c56ac389572086217e00886b920f51a2e42f8e050d160fc447d4ac381ce304a552c7891c1e28bc75a903709fd238e4b888e295471c3440688f70e6e2a362b18a5c94df039c6224a598c565222510c43d0021284e4628c94912b258c44a9180941f3d7448d8595123928368bb8cd2930f15942e54897921a20e464d47b7977e32fc6528e7718c11ed62e585cf0aca21c23bec67b041d1dc631284e10f363d843b7d099068d1b9e66285af800e325a2a8c959208642049ce85ae8a4b15448a5912e860b06a430d86e685db405c63942a590623b0a12ac05f03e9094e406870d238d00ee3c9870b0ec500d61588312804b3814411880d07e2403a00dc2a504bd006668488fc80231494006c011001e003412a8019003600942d782ed126624d44939267162a2a8c506830501cd00960078011001a00ec3db401b96da006c933802512c65b42012c5af05da00d458a801b24ce003c006801104aa006492b806f004a462c1298aa50ede4d743b88f23141e487c823835a8ee32a941c8837300320bcc55f899523c2283c90f835b08024c0455192412b35094e7ce800d001e004412a801b24ce16bc176801926ba094c9c7864511b2566c56b955a8eab08148ac40258ee24e542d782ed0036) (ReplayFast.packedGroup 6 0x926124985e8c232b8c8ed4347800e325216ed081220a3e3c008424985da231c7e587032d620bb44638347141609245d5863309a62f2c2308bef05ba2fe44b1868b1e5a360c5f68beb1f5e2ff216ecaf305da231c603893305ba2aec79886110e060d1c1248bab0c66134c5e58a0b1502640c03591f317d60d7420794a51a4a02fc6af8bfc85bb184438182ed118e0d1c1248bab0c66301c57982dd17f224cc7cb89071bca0e5c594840f17dd0b7630882ed118e0d1c1248bab180e1c0cb588af312c61a2c88f82dc8c231c0c17688c7068e09245d5863309a6301cb588af310f620bc8b5916d233e1c343c78fb0868f0bb446387032d622bcc43d8f97068e20bc8b5919f1f650d1e57982ed118e301c55f96b117ee083c54182dd97da35f45f7424985da231c60387032d622bcc5058249124624d44998bef17f22a6c3458a590c562f2c5f6878f11ba36445fe835d21ae2faa124c995068e0bb446387032d622bcc43d82490d2e18445fc8bf7041e039c76e870b0f1e120c67f8bcb1cfa55cccce86570cb6638c7c380a105b9184634b870305da231cb5889630d1629643158d8301262fda1a3c7032d620bb446386110c2a2fe4c8187a714b109264ca82ed118e301c38196b115e621ec5fb820f01ce2a0c385878f17de5fa452c8abd17f2298c76e81a917961b942d29903209a0d1c1248d708e075ac457982ed118e1c0c5d589e7179635d45fc8ebb1e6a2e7c4918965129a301c7938abf2fd208a45fb4f3585da231c7e582ed118e35d45fc8bff0e06279c5e58bf517565ac45798c071d7a2afc793c99517ee3b766038933041e2a0c5f68bef05e610249094ebb97ea2fdc34d8007180d35d617688c71f965ac44f38963173e1a2c17688c71e6a0bb44638bf50e062eac2ff89e717965ac44b1868b17da301c6a78beb15e621ec8b58d750f1e1e9cc314d7585da231c60396b112c61a2c5f689e717961c0c5d58af310f6369c46d88d917de0d7432089351afa1024c81936d15721e2401f870b1e8227947934d4f81920db47558ebb219d279e17688c717ea1c0c5d585ff2d622bcc43d87a913ce07845518beb1dba1a2c5f68d4f180e45ac20a8d751e6b1a5ca338bf69a9f0bb446396b113ce3b743458bed03c22fac3d48aa317ea1c0c5d585ff15e621ec7c58fe7153619041ae8bef141e640c6bb84030d2e3c6c7b9891d09863d4c01d8d4f0e1608fc6ab80151e893b7617688c717ea1c0c5d589e703c22fac06496b10f522a8c5ff8af317f23b7478ecfcb180d3b7678e8ebc93cf0bb44638bf50e062eac2ff96b1124625944b1894d17de2fe460393590d362fac4f38f8c8e075ac417688c70e062f2cc33894d1f2e0bb44638c070e062f2c1cc87a917ea5ac4579887b0e162c4c42e800b2662248c4b185f717de2fe434d89e717d628c455c8edd137e198c2ed8bf70986083c6fd98eb1cfa21d4c2098e30cad279e38587a91dea33c418c84c313ce5fa2381c0ef05da231c5fa96b115e608bc3818beb16523cb40358bf92cda640c2d287891f42301c499869b1e422ff4385878f1e824cc41108bef1fae43fc1798493202620bc79a4fa19fa20bb25cfcfa1173d1c0e17688c70e06301c7e8c8c71f97001c5fb470385da231c7c682ed118e2fd4381822f2d622bcc385878f1e8207ec7e5864517f21a6cb138bef072e4cc27e5c78f2d622bcc17688c71bca52241ae839717f22fbc34d8ec68e075ac457982ed118e1e9c3238fbb180e3e5c3858703162652245f7835d17f217e4518869b15723b1c4df81fb23b93eee4a691549f2f0bb44638f8d81ce2fda3b7c76f0bd90d1e31787a71da613848cf8589068d34ce3c48fba8d3b1a7469996c29e731d143614e3f8e8e1b0a6bacd751d55363e0ca86cc9afb24d47914af385da231c5798c0098f7039c64d4af3b0be2bccb584c7781ce327a636c8f721d223e2579c2ed118e22e46018f3917ed184e38881f4861f184c156830e912b34cc692474f825612e632f8c9c85db56cc0cf425191f223ec4118af2833f5ac463d819f05da31e43ca8961262a38fc3a78fe91b4e617c38588170e6e1ce412886430c260c2c2388d5503ea23fc3b180170ac6141425c42518e161e5440b873912c2369c7f482511ba24d2c42d8d551e811d3e63d819f05da31e475893150bee38fc3ca8c6d1ba2363cc2f870b102e1ce444a8ff1047e1d3c639c4c3007522563858795102e1ce439b8d8f12c24d2c6e88e3f07363d041108fd703ea124c15982ad0d8a23fc44a88ae98db067c1768c7918f638fc98a89610f2a617c38588170c86184c39c82ad049a0c3a574c6b91f2d0bb61768fd118fd230e38590ff11b60e6c89e8ce91fae1394b45450783f63d02176cf8d1882067c63d8d7d18ee20cc49a8fcb15763cc4283878f0f3a31cc1768fd517a9141e283985e8cef1dfc440450798f65ac40cf850714b231c47e58abd14c63e3462089351afa31dc419870b0cee3e8c5da8ae918ae35c446181fb2a72303a574c1a90e1624d4480887b09ea186c2d283052ae61b94331869718de22cc32d865701425b2c16e467798f65ac40cf850714b231c47e58abf132a2aec7988ab9140a3e3462089351afa31dc4198bd50cee303c1b394a5017e357c62b8a818f124c4233bca8117aa1c2c52c8c7118822ed4a6c84091eda30a2283d6b11f96)) (q (ReplayFast.packedGroup 6 0x30fc75e85290b4a2ae455b8a2d1d8229dcb5b8da1277631246cf870b11662b1c04d81d514de0c8a045c67b049a001c3be991112c603b46278c4d18aa311c190831718863af455c8ec1041e47c4508863f11a218ec8d180b505125adc32f805d2b9e1c2c3eb808a841f19ecc8880ed17de560c09f820e864319ecc8880ed17de18949d68f95064202cc107cddd324103b633d80ed17fe083c31f85cb23ee02cc6ee88c51965083e3be896301da329c0038ccd124619ecc88824d06425d142fb86250c760c5c64490f10d361b946638a5b16e236d47b692e081db09340768c0119be19ec107863f0b9647dc0598ddc841f0934600877d12c6001c5e183210c4a0c5c10743218cf61872107ccd31246189464595f52b9e01c43878f6d183a03241a740ed8efa258c33d824d000e03b4312863f041e28441d891a30d9e4a743699447062e02d4968828900b60f1cae7828c862f19ec0098320851302d496896aa841f1df4076863b11a218fc31285f71a52258c491867b322209340039583027e051c0a28ddd241a195c34b86cf0d9a61042c88289307a2af4531820e851360848098070841f58e43db88c5062d03b6694877d12c6248c33d9911074a093400385cb23ee560c09f8147028a468c0e08ddd144603b410782890a32037c804920d0cae1a5cc1e8ab91d822314afe4519918a590a144c3911eda237c09385191ded083e00383a50efa248c4b18d290cf6172cac18147028a47dc8d19911027e07046ee8a2301da09340838105041e08bc17988c51962590c3bb8ee311be56fc0e387eb2015083e8fb867b0b96560c8d18105020e02fc00383a50efa248c4b18d29028e0514c88813f0382377451180ed041e3db446f8ef70f661442107c923049a4f2c06f98f305122f3469d962c81db20cc1268bfb041e2f2c06f80ed2c71288e33d85cb2b0604fc6ee814532221df44b181c123ee468c0a38d291066248c1d280073042595c51186970e2a129ca6384931eda1fac6e0876911a61e740258127017e3fe45e5820f17f53fe6ba3834f179934a633d8007180e34a42e59583027e3774c0b4d29800e1df44b18caf0cf616fc12685f70c4a18fc468863b1b0e2f2463581a91ff23314c108d289ff3001c3be8963195e1694491867b32c236843f587ed14e223f465d8a6329920fbc37284b70d2e5e62663ccc7199a322465e8c6321e25c8c34d877524621142076d009163a03b26eec4b71c0a532a694c32100e21c5469484932d4e61748d48dc09a5301c438a80071422022c24c91aa8643001c0a383211a524a7436786d3288e400a3bec0070efa08a49b088fb0c7e53246ee92c68eb324747428759087200427f9c94d0112407421285671c992e5ea62868910464e9a04ec319086a1e6448d8595317221cca5682d9172e0f2c1f8809d02953fc68aa8bb88d17258c345473192961cc27eac7a11ee13f4646c8b9f0f7114be41c852e9f931d045f78bcb180e45b47dbc40f0ea93ece197937b081e45641028bd89b9b25346e64fb1883a327a0d9c07903661adca514fa1918245aa66dc1bd0b131a642c48cda9f3b06f476fc18729452b8e5718bb11dbe2eaa571cae306f20dd45e84ae397de0dfc5e541bda9462b8c0de4f8fa37243545d44f8d9296324a348c26b0d2231b244dcedd049a1c34406819d0f1e226c0738b9f129a23444b18f458d963916406870d1716094c92887e08d9717b42f881930d961b442c687e0913706743c7880d049a18946e2856f129a256c3c7870d095e265c04f92bf0636077c07287e70fc601dc722419d901a3b743ef8f451f1a18942b781d5033a226c8fb8f589f1b1c34c364f458e1a203439b87df095e12547e44f35802e00547f1862f09b20e3c2f685f103263fca793d2cb324e2fba761c94d1d853b7606f8248958f312c385871f222a09346278bd1007e1e2489785010942130c39d8ac721fd39a612686372482237272dcbab17ea44fc9d94e57975e186c6174749899a1d226fad2df17e931b647c8fb918d936fe2df82488d7f17b42f886bf0326522c2e84d7597a62f5c74a8bde9ae337d434298492445272e4e68c2b19062edc6df8bf5188630444e589fe99cb1054693424d849a09223a9d2b919ca1d4c5104961988a1024616424d92c255fc1268c952afe35464628bf697c32f845e98e6917ad028e05180708a1314246114cff800e284e5098bf699cb4d14574933481bb246c0ca8918806f037401b4af3918e303a546c689049122be346824891472f2c288c8c517b911c64628c16849b25843d088170a22236c47b88f902e20abc23880610ac6157c7cd824d25511bde54688f68c8718dc1244511902e1e844b088af11b223dc47c86f7114605c478380610a220acc7cd430f8c860c3c39c480b8c5e1e6c2708cff0b2a33aa107c7810fda3aa45438a771aa2099c9dd8529116e2a444ca8a851b6a231438f8c0317da202c200840f17d62fdc1078f6d092e3e0474e96dd1cad083e5f5831905e6240410798d907865a4c1e68ebd15de2fd45d58b2921ed2b8ea51805d02d6507a515c00717b10e9e7db84450e0201e42db42ed8d0a28aa152c2f3035220c41529977150e2a4453b89950f960e9ca6c424985da231c45c824918052a0e4198fc493cf33943af470383520da47ce449d8806281c5028f311432396c70e87f10939) (ReplayFast.packedGroup 6 0x3c10f86f50b96188421646f58e1a294c39a83db03c51766408867320224a343868249242e5bdc1fc8071027a02c432f85d3251e515452994ba87f314f42578cf6817320443399011251a203438680b90026005409e865b2dee391c35586b101ce1e3ca5d88b32696026c4b886f507f205ca05cc8110ce61c3405c80711d4e14f4c1f8e4701ce1e3ca3a90fa817302e44088673101e1c344388ab301ce1e3c1ed88b282cf0a1487d40b9902219cc946865f0cb65bdca2a87d30d2e1aac008962502ce039caf580b91565059e00b821f0bb102e69468167102219ccb7b9011000e203c406880501724744c6c863715ae16dcb4587091bf6248c4b881cf139a4db4be289cd157223045029040839f073c6035011a02608a4946813f10224042809c80d2b994046a5b865f0a7a403e2b78f7b863e3dea447c8fd0e7e0f3444749ef8022218c4f74fa78dae3bbe6b795f49d2354dcabb4e0791620d5c0ee932698f71a3c7024b61ab8e126e748849b18f5225e06d839100963e9a24dce9118023bbc64d849b0372337a24dcc011c0e18fc64d8ff9000e3bbc44b8e9123ee022c33d8d09015e2d8424d50058aae0bf27fcc0b30cfa173a777c63f2d2233448f88c9a8ab31a4c2ac85670fc261643654897912e326c74880e7072e2bfcbf84897ad22225a68bd427086a255c48e891b0d761ae4777493b9ade334a44bcc0119a2225c64586471ff24f0c4628cb50f4e12d4520893b1a2d3fe68aa97f0912f33447488c0118f6175c44b8cde9f773e241f78d1d0d1223da7c4c8fb0d1e3e2244bcc4f0c8e3a4465f87a722aa134c03591f51f7652244918be3183a52a466995f5040a5b6444b4e919d22322c7fc90050bee5a446688963195218042fc8c6518f230044628cb52013463425a88ef1c0a02cc2ea500598023fe480289651c0d40164628cb504921e3c6278ff9124635bc6698e910c7e37941c88c1d200a32a4a448e06a00b37941ae8c8b200a07ec9898e32a00b1c2c3c78f3d0ec620bc26189989fff18fc045867b23ee02cc00c4ff99ff243041244ff99d223fe446197f09ff342f41244fe38f1e42bc461cd8330ce1e3c38591550c7e230c8728f409d233a4406ac79b229e187406a950e9f6b37947c04e91980218cc7488de519bd3a467488c010c66360c66f4e919802234c64d88c1118a334465a8e27833a022a6a4ce271e1a5ad42738cea8ca7005c2738ce880eb0e44319910719e613a4329819500ea22c49d2465396aa194a03ac63319e613a48838195274a352418d831d00e92c468da97771cf20d44a8c4653aa7e17ac7e6449f832a46d2085c10b0c3902d606f8b70812f022c00396d301ce237c52985d10116001c46e8ad70f4225dc57f904b12461da4b9180b5012e024cb1f8697226a256c2138cf32a9e130c0fd8e252c55025e20f8e91012e540205ac08b016a0fa6bae8cac816b039c52985cb0ba22d6404580b52062332a05ac0070f425c8c07394b714a61da404593651fc60fa46988aeb05660ab40f88abb307a241c34b8401012654bc1e3985b016a01c432981030786127c6ad84c31c4a57b21f4c0070f425c8c529876901ce022c7f18d311d822aec5448b11307a241c34b8401012654bc1f495cf016a01c4387873d0562616c0818d5b2bda31647da95f49fc75c8c04596d711825d32793d4b70b96173cac184b110e1377631d8f469b83001c04596169a771ebc6b04d29834e1b92663d3391d152b1e7fb8ac71cc93136460943c857f19c435582bf239d2dc6312910d11be2cc61ca897696231a6cc1e4ac78d2e288e26194ec8a331e741c78518941b3c9c5d68beb06ea302a456cbef081e301a405cc15166230423ebc08b1f010bfe17f86612d4e55223bec63f0732002a33bc63301b24cfa30ec80b1d05165e3ce838f1fc625040248519a4be37a415681f8848b1d8412288ac85ff005403c82fe864317bc94a8120862f30d46178c37184a2f3c6138833004e3bb45404289871e002a123c4cf18a9022e04582488287526c12f40ed89ce404a045c24d000e16fc33d808b1efe248c4b2896301da47c49d68a110bee18fc468863b2e9614a418b88fd0fd6091c702882301625e6434b86cf3082050c1448ccd19a632bc6c38c6b32c23312144d723307a2adc55e8a7714c61f242cb42478cf6022c0768a112e960c5c47e855b23e218fc12691a3048e0a2218bc0ed23e218fc0458a111efe23444b2824d11e2083c39f867b2e96468c1448fb9048f4a74c5b420f82da636a076c0ed01163dfc4b18965124619ec12680072c1a560c8fb8f95025618fc46888d50c7626140248247096e083c19088f102c658e41fb82fd05660abc08a88b104ca4c9c18b4321800e19ecac1820f095e012409588fd1706381439a88b3027a2c44b1c962503b6098418bca0d25de5c8c4e14247811658348fb863b0cf6560c126920d2352195c123867b011658348fb863b241a195c7bf89631f2a46a4366896511a239e45c197431eed03b60458f7f12c62594491867b049a001c6278c4d18aa311c8a180ed2c1a560c8fb8f9511a218ec6218c3f1d7a169455c8abb1d823cc4b5b820f18921fb433b420f8cf612bc25b870b219a0bf445981db027a2c42076c08b1efe2594126800718aa450c4b18c47189a313c33d91f1275a28442fb863f11a218ec621974b1762)))) (q (q (q (ReplayFast.packedGroup 6 0x30ac8868fc795ae30b24c4d7e71312491c6174fb7907224d47db49139fde2fb244fcbed113e30ac06f945e913f227c4898bed07322ebc1ca8c2518663024bf387a91fde30dc84e8c2f0c6e3e2c61e89cd126a20e47e3509d94764272489c89f18125f9c3d491351bde30ac489895512de25b461e8c25227230ba489d7e70f5237bc615913512462bfc6138c33113e302461b913d185e255c4b890d7187a2ebc41c8a3712262ae289ed7e715fe227c60484d10bae30dc6198c3d160a309489cd0d714762eba89acfe72fcd3fbe126945e913f5f9c3d48c33174e0e3ca7581e11f5618dc3128c27124601246178c2b099a134461e869b226a22c405d84af0e6e1fac72b8c351fee658455c8c371d82227c7f78e54a26b18dc6178625185630f434d8c33184e13342fb97e7148a15bc61a4a459fee2ae44df8ec10bc2291472a512392aa4efa88dd28929d9445e4ab8e68a1ef265c2e850999286252c84c50f1871e09ca877ca3f175d3b863238ee0a133426461d4989931209343d08c3b281218fcb5649898a5630dc1cb8c33131218fc57f8b0531e6193e616809701260b961728e570e1a193c874d93b27792c1636b8b0521cb30ec871c13b1859436631f88dea1af30b407390d72e9e0abe31f8ff90732022c7ff867b23e247dcc008d09041e0fdc0e382af0fbe0994022920ca1af04ec61d8fab2ad5434661686f59192022c37a867b0456432e05d856e9f6f0dcc7db50b38de2488a857c67b142247c4aa186392399341e33d897512f223da527c4a50cdf293c3374631871a18c468350a792a210f48828ae91239271e61289c7213b134461e49c78896271ca3589352133093461b50978f020bcc70e81550b9a12944928f6ea1271c5438b9782a117188473686ab0ce25f1cb5050898c465192843d2230d0a02cc6de8e051baa04540574135806e04d405150858b6e161435985ec8c5b18b488350838c4a1b3283dccad0b4a334283bcf01060a2f6a173c37f05cd12ce4a584b28d4b252c352471d941a1c727e8c24d1fa1396e72d8bfc8eb70cbc3ad45cd9296173244bc075112d272e48089ca8ff324d43fc4451926e114282bd5d920ad3cbe7978cd8813b001c04e499b941a266a4ccc93713313f964a58fe4a0eb2404b2949fb817655922eec5d70bb917e62fc89fa8a5f24d42974f8f92963e3a308c9370c211c0e4a587029fd709347f5474392961d0a839c7752c9d199e4a18666a0e3001cc30448d802e1232823d047291d2c063eb80f291eb001cb88431b86362c020a0c14111e92a064a58a809eaf3d5c7bd4e4d9c9a64421b8c68506e11a563b58694a0db578c045407d800e01f2832c00728013c4e18c8f1282b723240ad431daa8a02ea09dd469011502ee18d80ba80e304ec0384135826a01c20a0c14100e103860708070815b02b403840af815e01c20a3c14700e1028605080708137026c038409f813e01c204cc09900e102ee18e8070812302440384015802a02ea0a5c0150295004e009814a81cb004c072498d99a226345f3474386fe1d0a4c6c98d18d116264a88589259941665e18bb1175243545d7505799b263dc7be89069ddb3bb472e5053901a02c464f4ad181661a1c568504f9936327c4938ca0a09b0dd45dc504792462a6cb2e50439942326c64b8c9318b620e49ee503d99b23cbc66150399936328464b8c5b159232027a7c8c1193d073e7a781ce9ecf1ea47b35037920a5d5cb64503589362f0a817cbd92f16325a7d9c7a71ecd0c8ec588ca118260c8caec8c451f7e325c7d98fc89efb3df466c4c71915a2faa430ce7f10c231c22d1cc870eee2f5a006c6c70b460032816ccad18a606a45e3501592b2364274dce5d1d5230fa72bc0b1101a3ec2074d3d301d10cee19d8c529aef23045f8485f98422f9c6478bc725be31a22eed7ad2f2a177474a80c9176510f6882843d10bd353e3438e469a833a6c5d88bd106da302a408cc2f182a311c5dd8d7719051c164ab8673087210dc42f46d3966a309a339c957123a246c4348ae887f335ec12443db8e02235438243239072325a09eccd9187630846478be71a9e2f1a058c80d2b9a1c3472b8249102240441fc9017296e19cc003928d0f1e47444598d4107b60c8c09e80b125c6173cac890150da5405e8e091b100e12cc60058b311b05350629d88631a825dda80ad28d0272366c32d87d3230e37ea6ddc53b1b7527be9d089eea0275ddc7154e57901a035c37ac80d100a6114406867310224a3437a8249000e52dc0598ff927ae18fc3138c6719aa335c6608cab1592323237ac6f504912d5672b8c268fb32d54a0380708deb203440286732022204494687eb296e0fe43ec95cd0dea189489a91ce8deb4d9400396d323a2001cb238f2f0dea2c12797c839202632b23ecc81120220fe4a5b8007101a2014339928d00f657348e884ed0fb23cbc66c8cad198663dc809cc8f18d25184c534f2fafb2204480883f9251a52dc8e88007101a201433996470fd62c1437a958e960b30f46138c2f159230aa3ecc6252b222c148d897548deb20e48e886f515763cc4460975d27ba2fc237ac9051a021a5c32d91cf027a202cb1280708ce702e480945d98ce63cba216c13d00e1059e0f79770801f09242ec88110ce64a3438696f7085a366c0b3800e885b204433996f70bb2005ca2a87d90fa6) (ReplayFast.packedGroup 6 0x1e3c3ef880d1eb264ec39b867b1ff240121f3c0090c7e2fb44608c3b12c60bee6c1938483fb07f450c423b84763ecc17d43b58aba421217dc0091b7e30a411d86371b065f9a11dc23b122630da177c63f27cd08ee6178dbf1852198c00484d1187a0bbc11d866b187630b40458713076a205417d8c092362558c6dd8ea70a7a60048d4908285f730bc2688c3d05de08ec6168dbf185219ac61d8f7f076a23c47ff8baf011602c409d8c2510f6198c17d8a3b179e30ac1f38d68876b36fc6148009185e134461e893305de08ec3358c3b185a022c38988b30276309443d8663045623f405d83cd17da30244e682fb179e0bcc4628adf186207ec3c791d1066306747a042fb987a30bc004879d0efa02d487742ef8cc600240a6866d187630b409d808b0e2600646848bed07ee0acc9de9384859718ec85c423b8596309487282cb184a36fc6148663001230b4177823b0c7e0e5c2e78a3f0b950bbe4728dbf1852198c8e88f8084772ebc6df8c29185e30b42ce8bcf0596309443d866300122b745b98b2b184e510c5aa803f0db630241b6823b18565c0c4758459186a20bc38982ef0ba60294ba592f30a7a14ec0fd82fa85df0024616871316aa239443d86631ad61e3c1da423b86da00fc2d289330cc63e549d680a5094244bc5148a33145e36d44d880f914c2040407e86d908362414484883d06624764177823a8db7309c6df8c29185a198c004838b0db618947ca93ad147f3794bd046db985e30b43318009185623ac61a8713202e46c4753853d1bfa1b6a475c7ef1fd91f6e80b8ea70a7a39e436dd1a90d9916761658c2500121e741ca93312e9d116634d8a47159d0ed64808009105e20cc61a87130ebe1d8426181fb0fb50b2e480887b185e36fc614800908960b2c613879b0c7623644bb83b5175e0f9c5e794eb016a28fc60443e78896240443d863b00121e6c46c8977045e011c1f39199137630b21f3c00917da18ec3cd8527096a4e121dac0091b7e30a458b835d089624cc480877d07222f3c5f68c09139a0bcc1da83e70b3a20f45c38abb1e62221c44287810fd6463461843e7801236fc614877d179e0bcc472893315ba2dcc59583e708b6115436c83dd133e33e41008ec687cf28645028e330402293a1dac44b0012387450c8a051cc24bf405f8d5f18550b2e2258c2f126636fc61480090b4a2c1471182cb0efa0ed41f38aa50c021b6c615807518123efc3ad43e7801213d443d94431fca20cc61a8713126616945e78f6f0fd620fc4178add16e62cac3528cf91862267c3c78f3d0e720a540e881f4876b13d4617887b001236fc61482cb0efa510c71189330b4a2f3c7b787eb05e618fc582844b1202198c56e8b731656299c4ca8c33072243046f2897718621a9447e841303420f3422c42cb9c4636fc6148b05185e169427a844b1266240443d8009175e01245aa81a905961e7405a8c2b0d3628ec3728c0914b60e3c6da85bd1d7a10bc61a42cb8b4a13d4499887b15ba2dcc5958bcf28863f947b7803f107e0f9c5338a33154a140435283b505950f9e1bf803f05e606a44d880f9132a04047808aef27fa0c9c47583e69c4736fc6148b05185e1694499887b0cc62b745b98b2b151e2a4453189950db62a948558e23175e06a437286970d3630b48e78c2a9c4713d46df8c29001218fc61983911bca5f9a619c0091b7e30a43be8bcf0c7e112c4808663181227341b38bed062e11546169301079a3fe400c8c3a8db713d42258c2f126624046df8c2900122d5436d86010efa30ac5e7807505e630244e68fbf08b52c1627a887b185e002434f883d160a30cca218fe518622a145478db514c651f46048e230bee2d541c88de49c4720f434f8db528fa3024499800925f245fc61581a900ea2eba619cbcf107a1a7c27a80090efe3f943908a85175e36d4a3e8c0900ea30ac30092f8960b30bc34f85a509ea24cc480887b00121e743be80b5175e2d5461581a925f24faa552c6a132cd1a963bf85a521561a94444883f094a24924c4c79b0c3920ee18e883a912f0dfc01f870b1c1e2a948768f008d471a8c711452b89c25d7a004c0090a55193e319889680135f9c619898900123c5c1c59185185e2bfc61b8b051dd618943274b05afce26240049185186e0e2c57f8f17185e30cc6f7994b160942663d38ea29f8f12bc59cc0bb116500260048b391f67258cba7443d887a19ca59cc0092fce18dc7e388d8913f1e846b0400989a200220ccc95b095e2272098c1991dc50026612889f179e244c61b82f317da0dcc6198131184e1dec617909913125f9c61e883921a23f9461d897715222ce48608995001122760708996826330bc84c8989113e5f9c035863b1af612d43d38baf008e149c29181a90b3216142dc94e722de227461e81311d461c4427991d10486198c309c6971d0116e625a98270b723a8c39f805f0c253bae2688b04931330cc44f8bcf122630dc3bb8c092fce2fb42688c3d10723edc6128989008e435c6178933227218ec6bd84b50f4e3ecc4b28527186a4ee461d85990fde3baa89cd0d7185e30cc44f8bcf1812244c61b8bed09a230f47db8c2513122ebc1b08777040a309c5828b550b4a18944ad84a1132e44d689780bf25ae28a286bcc33113e2f3c6048913186e2fb42688c3d1f6e30944c48baf2fce25c46bd8c2725be)) (q (ReplayFast.packedGroup 6 0x17c435b810fa91653cc25d85d0821318ac084896311ba09244b1862b17361a140898709076a4eb2084cf81002b126c31581bd09a600546fc8a5911be236491095d906ba06dc3858e151c3e13a4734832b0212198c37594850bde0364c488011022a07c410f87eb303e3cf4004882f087a2fc45f78bcb180a1e24087410994b206f431588df0e16387c70a84e906ba48846fc84d31f2a042405980af0d6e3754008811503e2087c3f5981f1e7a0024417843d17e22fbc5e58c070f121fe221ec9cd0012230466c8c5317ce30843ad90d48657005431584d3244206dc3858e1f1fae59ac6ab41098c5617bc08483da836f18ac46f835d14b237e40de832a802b18ac269804b002a248c4b1897111a606dc06d843c85570aac1e3443d8f1e06f402b88c106472fbc5fe8beb1f7e3f2216ccbef17fa2f2c5f58fbf040a14ba0dbcad90bdd00563c7862b09a6012c0de88dd223e61ac1ae82d91cda17bc2f8958b0d6613f42768017087a00540db81130dda4c3425e873d1a420acc47f8322897b38141914015b0d61e3c0de81210e1205bc00a8685065510f62db856100be348216cc62b11ba042416c869729461c1c2c293da85b318ac46e8107017e0d74c35911f0f1e134c24d81bd087a1a2caec82d9037a447c24d862b09a61e3cc3580bf11ba041c21e868b06ba119c93b95d92ca62ae45028339066e103c9c4980a88cf2304610443d837a18ac46e835d001227341958b9b1fa245dcb91890f15722afc5028995219e2facc0292048657576402b88c105b32ff47e48bea837b255c3218cff113e3e2c46e87a7037a0cac6ed810905b10cae67f8957037a61ac321889f093623741cb8f8b0f4e1ea46c18007065610f42338589192e1da412484bd0d5223045f88ec5179516264ab81bd0c8623741cb8a56897b5354a748f2a88cf255c0de864311ba0e5c0038c4512ae33fc34586431b064d9467f868b087a0cac321889f037a126c7c587a90f4e1da42338bf117963b14602446799fe1a2c0038f4e887b10f4614432b887a0cac644443d99fe255c0de986b0c8623741cb8f8b0f4e227c38286731cae1c3450796491c610cae67f8957037a61ac6088bf50c863e2c3d48bd71b06321c46e8397113e126c1ae88c12f6a323c539868b14165e5a16cc6b50bda60cca5141bd92ae190c0de82d919fe2c546c186b5202a3e2c3d3889f0d2e001c7118c8085b32c544ab864319fe23746c1889f123224747a984670d3106f667f86431f161e9c4ab889f037a1c14339843d1cae1c347ae964915d23e720deccff0c863e2c3d389571b06227c16c86b5065606f448f98b919b506f635a8cff0c863e2c3d38957113e33b49ed81bd0b0a3372195c64312ae527a16cc9570c8633fc6c18007192e001c6228cff0c863e2c3d4800717b20b64b608df685b333fc3218f8b0f4e001c62d8c2919fe190c7c587a90f4e1da44ab8d83113e0cac00482d9086e1a2c417833b0d4e3b1453889af1cc10cae6148cff0c863e2c3b4889f074a3b7c6b7832b12ae190c67f8d83113e4bd45d58c051d4a1ae434b858912390cae61484cd000e255c3218cff113e3e2c3b487a70f523b7c6b78da114e603e453889c11062231c6379117178e2634752803f0c120cac34b9287097a36326b7c64319fe227c6b74edf91823004762d2651b4138c6574801100f23b7a2c4c64312ae3d4cc5c8f5d30d616226fbcc8f222e09226faca071a625ed464c4d1797d62fc45d58df51795247e48f8f5d1f3910de48d8919086e2ba235dc8bd19951ae6aa080dd315a004216cc957086a345c3cc891b1c620e4435d8ae90d720b646fb4ea78e161e3c42b930b1bf608fcb458d9e9cd3378c2db4e61af4e322a711c0070b5e326c5dc89b71932516c62d4df786325dd4a564dbbad022eac1b68bea88d73d046c7807b00ee087ca5d846b092643fa6c7d0e71e8135ae5dc80ab18dd35a6315924293eb1e7474749d393a627d2682c413205133b635b8ee8986b18941c8895a9867071cc6c4c31838e2362616c5991d01122647084889853001c64c4c278c7e39d2612c39b21852f3e008843302812ebe35986b700212e1e36086bd00212d561268f8096573b1456046838d063e52589c4e709d233b2582c96f2185109e21384290021004e582818b00252c16bea818b02952bbe31084e90bd905de36f86e10a9e05da3cbc9670f2d2b76b859890949f1e4c0794849909236b251fc7eb11fd271e4b1934a92270e4458948e38f363b9485c476f871e341236dc0b109be0cf439c46d98716238a2cec58d1b1d1386317914909c225c43b78047072a002a22cc64529110bee55a8f3c801309245f68fef001108ee31b8d6280130024bf3878f047630bc473974e847730dc17d859d008e2f3c00497e70f1e11646128baf04761b5c20d8c2716aa19ae182889714c1167600497e70e161e3c22c8c2505f62ebcba7824d1dba239c6158c2f213a3024a75821b0b5a0e3c024901289bf1c4c80b44d192c639a222cd0e32e9d106e3c7863b096a148c29384df0b710f9e31b8df685f72fb4004863f05f60e446f2938485f72fb4a2f800905f65f9c18bc2cb0c7e402217dc2fb124642f44e342fb801218fc17d90bd072e25947da42fb97da517c004863f17da0c5c61e894d05f50c5e12683e7184a302431f80090efa103c18b87132fce) (ReplayFast.packedGroup 6 0x186c33546d38fde0f544528aab155e2ac44f28a63132a41dc36941b78d2205643548699105e03b43768cd92bb21e1c3158249221a1f6c05b870b1bf61d847868e69108a356c1a48847246e4a3ca4281b703da1742423c3492f06522c0e881851b3e17241ed48458d6e45743fcd14d04320e6a3edce831b163d8484986eb251d1e1e4bb872ba21a0922348c6990d522964045882f0f0e1ae44a68f731a1a3b0c3128c6d1d0e127c348872b1c791e1e37686ae82f314046c28eb482b31aa434c882f01da1bb403a83990c6605640458a590d72301c4628cbb0e1637ec3b084e9156a05e403b941082f31b440088d5b043e62420acc6330d52035437681792c2e05644bb8d8282f320bc35480d50732012c34c80ed000e284c3858dfb0ec213a40bc80d9303a6242339c6ed0ce51ae64a688d88d531c1c37686b9000e325c38386ed0d72001c354470792761bb638387870dda33423c3c9011f411c1e48088330dda3e8466547059bde0922376c08b193620cc64c46998d32022c3768c970d32022c3548c9a824318fc70580af02411bb634c878f0d77022c64a808b1aa11ad62d28c4b3246321c5df8f8f03521804a998a1c8d2325340de808b0d211abe0458ca08d331a643c786af000e451435a88bd30191ad634c878f0d5e001c35d91448d5f1a643c786ae8d335c8c34c86b9000e1ad235cd57d19891ad664b86a99062326234cd72312751a0e39285d08ce730a4666461f8632415430f4653b1ee330a30fcf6d236238bc0a38f130cbe4a7400894471eb5182e31593db0be21adca7945b98f1e194a2cfcc15195e457c68045978f1e43222c4ceb318d5130626084df09ce2c1a2b9c76f0b2d15861c7894110ba086c4bb83010a321c2c3ed8dae8abb15749b9865b0cbe1634008455d828a34aa21ec43d29190dbe8d1836e836f1894472855d036e36f4bc185ce8abb18942f7855d096a12bc25b89972b16360c2b085cf0136120a2b0c78f0dd21a4c4bb805b32361b1c4888739037e07d22aec6250bde172c5ac854d11be1ba4349805f0ace157c690873f2b16093c0fa454d8c4a1e3c3d3895a836f06dc2e88b5927ce5e0a0dbc4af01c206dc3d48543918203d20dbc4af096e150c04f84b50cc623940db8c9b2062120cbae97d911823adc5f895f714c1135638f91150f5234520dbc4af096a06f4a4286870dd206dca7644bd91762fba239c69b14c910f647295d9037a56f21e9c4b50f4e18ec29385230b0a16e2173c0c909864f34a1042a3a1fe1cec39b81d1111a3cf211ec4af0e79070e5e68c0d1502302a036c05f104201b20bcc0d502b218cc6c18de50e1617bc36486c712223cf42418ab5043e026c0e141598c66358c00a40f597ee03d4602802b01a2300c5f58bef1f7e2f2c00380f3180e10f48b6943f105e201cad587df0e1a50b207ac0d12b5d00ae0688c0317562fac5f78fbf17962fdc0038c07126200ac3058a3b17f203d45058aa1116e22e47888bfb17e6485c5f840f597d62eac0038c071db22fba015cbf501a2300c5e58beb17de3efc5fb8007180e10f44178c7117560a8c2fb80f50e2622cc0158bf122c618a4600894517f100ae417893116d62b54591803f0f163cec54e8a951542383c5178d0f132a38cc164802b047a07ec3b384c309ce140427f8f7b0ae615345f68cf907a60b9a07ac5f717ea20bc6018bf7000e301c498874117d63efc5e58b6b15aa2c8c5ff8847108a11cc5f8803f0f163cec54e8a95153e2a847078a2f1b6a27044ca8909047a05e4972844d01ea289c0d484d50202115c2cf815888e711cc60142a397ee2fd40688c0317962fac5f78fbf000e301c21e882f18e22eac1518bf108e7467cad542a397de2fdc5fa847310f6001c603893116d62c8c01f878b1e76187c54a8a9f1b6a27041518bff108e2114484869702f217bccb780f48547343c6da8bef000e301c498874116d62c8c3e082c900560a8a239c007180e24c460089450f0e2fe42958e6d17e202fc6888f3a81a33f2c0688c06845308a400441fd9d6a4b5c4f040d1873609240688bfd064609347c08aff0f4237bc68b40d184920e6c5d58beb17de3efc4808c7117962b545918741162e2fc40898bf91476186c5fa80d10c4a379490a8d81180220f4a6c85a503f9044e12486371bca044c46e443d975624046388bef17d624c43aa8bfd120e2ae45028a9911722fcca528d27017e2fd46c5955517e103461cd8bab120231c45f78bcb08e610f46008935120e2aec55f8f31132a53645fc862b1bca23745fd991912c60342239cbeb17de3efc4808c7117962ff42398c05049a0c8a239cbeb040a24ac8ac432397de24046008935064510f61cd9215076b189412441ed83e21c4402480e500f213f43c78de50e720e6c15894fd042a07b20dbc0492856038404f8a0d076a5b4c05f81b70ade130c4608bf1180231c45ff952117f90ed63c7870b1bca547ca4d839b04320cae0f9825e836f33447be8c21066e281455c9057120e009c661882f1996547c946909e816f02dc089c9631f0102de084862b016e4f6c2f886b7036e044ca458682836f02dc9ed86b71ad206dc084862b275a4a3ca2587092b0a421205bd10d016e18ac91e40b78c56237488681090656124c05b923b254e0174ac2855d24d611cc47f8f80865718ac2e581b78d0a3e02089c62b27b6))) (q (q (ReplayFast.packedGroup 6 0x334a3d8d4b70cfa1ec2673c007046a1c2c3d4999d2da53376003958e99b708d4b054cd3800e582a63fc67b049131b6b2b912b0cbd30c63c680f298533d846c5819301c92fa68d486cd0cad204e3c880f28cff14d4409867f2a692f0e0b8816d1b3614f405146b18ce20514358865a962b02bc2e84b07802e1c6c29f4ad98cf623f2367d76b1ca1150e159816d00c108fe38693bd067a2ce411f8247800e22cc0ea809b23ee17444bb8c30847f18941238f7f0e1a42649de993b0a760cf4275863f0a6a001c32c823f0a8615ae0f781f300c210b4971423f8e1a4ef4c9d853b000e1b3c5bd87e310ee1e3c78a8763047e0e6a123c70d213218fc0249065277a64ec29a853b067a16fc003897711aa234433d98d511660bf447e86970d9e02ec0ea8b7f00b61f8c0fa882f1c5607ec56c856b048e32ba56cca0d139a243455f9159132a1422566c42d1c72560c5084ab5828e197cc3c855c94db21543f1827b20f908a66298bc71efa308464789071572281464f86fd0451212ea1c884b082229b2550c97126952a7e5e18c4f183a1bf46454a5797a2302c62591470ea91b5638687df101a2bac39b8f510fcd1b4e3d38de08afb1e9c7814235926208d4af08333114a092438687a70f0e203475145079ef622ca11acc07049208d419943278e16141a11acbe9046a2f241bc8c6b007e2294657857d19221804c0b88c119b20934a6f880d19a63154b8986d3035228cc4d880f9132a0404780832721e91b4e11a8bc9114a32bc635857d192218045f486d519a61e242d2905d0da644ba36ac70d17d231ac11a8bc9007e2294657857d1922180436a8f5f22de2bac25084ff0ef633144edc84f0fc51b4e3698cc48dab130c26686d5198908d649888a514ae308c6038be906c215f46578c6b1922180466983330f1216945508a9f198a081426688c519761c3472b82350e7a4ef425090a123d508d65f48c5505e61e240f28aeb046a1f8c4f2882f1512276a54fc333153e0922558c5cf0b9602cc557cd09298d2aae389863f0cf63fe47ff88b323e23424a9a84951ef52a86199824929be5b4a4c6c98d2b31295e124834914ae09343d0961694af229452b8349218225dc55087b90dea3282550c333153f18fc54f8c0694af18fc52b4a279246289c88f898d849a5c4a2bec57d1b7e31fc6038633114a563c66c83330f82231465d9423033a26044c64a9f918a073a532c107132d289e491911f2b3126360ce878f0e1a20341268f448afb09245f48c6b179200fc4528caf0c3618942be898d0be253b405f8697144e31540d48a4b137a297c4988237995e334cb898236944f189452b498d8afa18945f48c6b179200fc4528caf0c36130c51384a1131a33144cb877b017e13fc51989b11496315452bcd9112ca5b4a525c1a906fe03fa4c6c57d144e124c4c64a278afa24ec273898d89be0cca49dc62512b516266f28f65073515f62be833311365b4a2bec6250b1215f4a7685f10326522c696457d8b122fa46d18bc918460db4635803f114a24ec2be93ad0cf232824abc6251eca256a2bec4c30c4a32bc6358bc90c3612842b184ff1f2a28cc51780a50afa26c453080fd020202fc0d485ef18aa1a5c7b28cd312ae0cca49dc6250cc64eb47ca920d0afa124c19987132d6a5d2c6504589821e162433192392759043e31294ed0be2064c087458997d2368c5e48c2306da1894635803f114a32bc30d84c31276334c19985a50a0228a45198a2f1aba26c45308e430b12139c25d85d1014a03f405f85ef0d2e255e8898923215a591a49dc24d2c2d24c612696d2923f093493b4911905e3cf2452c3332bbe32ec2c796d2839f32ec3c781ce8ebf02bc2e7458f92c637145cf453f8fc61f9c2c7853e8ddb20bc3768a4b0ebd211e9b080e6908b2304191483792da4d3241ac78704911fe63d38c5a8fb725c454d47879af61c1ccbf89768e0f35ec57f8977072a1abe02383d286671abcb6940c78f4e12d46f781172619030e06380c319f50b4e1998de905a616f2382c49d151d1b4e2508596862303b40de83108d931bb407681bd19421aa6003808b19b11a6631d956081db0c4400380ed105e1aa434c8c9f0622001c20e4699800e3dcc68681950d9a16446fd8a128d232824339ca630cd717dc7c28bb9188a252c73b449d86fe00fc3c481a90c3616944e08d7f14c604048978305014a39220bcc7890ebe1d8426181fb02f10d261c890d886231bb4650808b06210cce92f89f504360e3c6f488b106a60ab49954311980e1bb493b41b78e76074487f4159872e4362076c6ed0d3203b40ac81b7221a25644b29661228906de0ac86ed1b8239ca0acc82f0d321aa407681590dda092488689592da50566385876112ca4cc48868ab481db1a6438282490d221aa468c8699036e0564354882f0ebe1d840768d5b0d921fe436340ed8c4a06dc3548699105e03b4b5a80090ec207ec8f38691037a597400381590e0e19cc41a883706ba02fc1a483112f06085424e8ce717b2304c17984030666281450c909529b232b224ecbbb16c62ec45668b1b17662eb45d4993105e61e2424e8332862318940db86a90d3220bc07696b50012479c3b08691037a597400381590ce61c1c7ca85d10cc6158c34984bb32361ce40f2823f0cd62f1c5d88bad17521fbc188466b99ce1b4c6568c6917ce) (ReplayFast.packedGroup 6 0x2d7c042803100662d0c34d85ab149226fc6988a5f157239545a785b516a609345ad85e312522c6c30285fb164e406459791db0352002437086630c3d17ee0188033204a2c8a2f1c63f06922c9ca048a31165d16d601880330e9916ae0038b5f1686122634d802f0066178a198c8bd16b502160428087810e2c8a169c933120902160428b570ed200c401987a10f4e2d4c1698b4313660cc2169c08516ae1e9c59987a116a61ea43b48031006606f445288390e9629c44d782d3166e2b5c59f43319666180485d42d38bae17ec2d54087918a2d1a042c741119203cc59f40838e221c3c58a40679d762fe2032cc9b049a3272031ca390a5901463be8248809f1814812404d8d8e55c200ec00b003a00b44d5400b96d631fc42e8b9d06622d9c0428b850276022c33d823700162d8c7ff863f055e532447891f715623abc057400b810e2e0442e8b9d170a0214045823712c62e245b9813b16ea2da41268b990106018c032804f00ce0134028800b15fa0cc45b38605147642dc5b78a610ece53ac3ba8b78810f002c42e8b9d06622d9c4988ba101be32ea042c00b10ba32ec5ce408390ba2e740418ba1049a2e646508c6a810732bc42e8b9d0662021c5b3400b90ba2e741988b670016020c0428ba1010f2e946888b7517321f6c24440858016248c5b4885d173a0cc45b3824d1c062e6449a8b748107002c5b4890106622d9c42e8b9d0f3a2e244c68929072a4cc45d0408186be16d2005c9db16d621745ce824d01020cc45b3879d0dea4cc41698b7d001617dc5ba8b8917322da40418087010a0dd41af8b6316de647c319821b16f22e045b986e514be29844df87670bb61dfc5c88b8c85a72dd45c48b6912020cc45b3885d173a1e743be80b5162e2d8c5c0804914760b4c5b7408586622d9c42e8b9d0102002c2fb879d26622dd437a8b8916d2020c043808517022dcc3728a5f14ce26fc4ca91610bb652bc05f84c3081e340c5b7408586622d9c42e8edd173902065b4833116ce21745ce879d010a0204041835d07320e541c78b6b16c62dd45b7840f08b628644de8a051db20cdc5c080bf14b2037c6af8b8916fa39fc78742ed902e373c1764cc58c4612d45ac4b9186622d9c26184cd00762e425cac639210d109e2c8842696e71a6c5b447679e6228bc3b39226955f442412449158f4a37ca3b3c82f06622d9c0408087106620e45ca8b9104361c4c3b38e8f09861e7c2808b78909b0c64426433196d624541988cbb12622e845578b8912c60cc431b8cc4955f334c5bc8931174209345cc806300ca013c033804d00a20cc457e8b8516d204ec045867b107224cc5578b751a662e345b9919d0e1a19fca6441898c7e442477181891c15334e4988ba1155e2e34124863b23ea2e12662c847170932ee0738b8486630cc442e8b9d126232ea37bc94d0ded182e273860a99772e840458b84995f2e244948b68974b250c4958ba4994324d44a58ba498ff23045d043318662276e5d0893191822daa48fc80510cb1c4c4ed433192622abc5c68aa306622dd44b2891e8663112c1178931155e2e3448f8247901a1f7c389824d0b1e1b5457583311a26091c1244331901a1f7c38986d515d61f8c68988650662432c6aa43318e26203439b87630a0a0cc2635cb7502762e12498c04f00a2018c0328067009a24c4a1a8aaf918a2daa498c78f123f21745ce491591762e7242ec8bb16d5204e16082f4899f1c3405888131d450966a5b8be8846b08d426782592da51bd64b188da899f073c12443338e6e1ce425b81ef03e6353c03041bb837618dc69d8234839f328405cc1bb039e32ec26780b90665133e11a81bb0ce20d146c28332868b07bc0f98e46839f06ecc6c86710c6e1c7c906980120da585a0ddc235037624c41999711068a1df43ce800b039e23641ca871f12ee096465091f1241a26ea1a2d711066606ec11a834519761ea472b870d0e721cdc0f781f3095e12dc0308e390b9e334c6504345868a5c444988333037608d438f966104b2328463f91f1241a195c32f980120b604fc6a98aaf028d0d16b888931046a02d406f87a92c2d06ee603891f180e092419981bb11aa328493b82379f763dfa0ddc1bb046a0ccc21782490c7631ac657863f17921bd462a8c0706ea06a43ce80490b7e361c2fb885d0b7a545c4bb8c2303f603246508339099e28241a294b514c608da37ac1bb046a0e543ce93312da506ee60381bb1b4609220ddc2490c7e08d460381bb1eea1bd466c8977117a078465d46f5849218fc60381bb19421bd4c0b43b18d2e5a641d842378d2e08da0ddccc51792308c2fb8caf0b7e189431d8d8718d6366c52d8a15122a31544c681a91182384466c8c3d049a0ccc11b8697037642826e0c53d1ef5245648a8da391823364a6f83329b3713344da8fc28c53126444684931df114ae314852a9b0b1c349de4d6f9c72174a24fce79093d35a61ca904a975336ec5e68363175135462668a449a5731148c28c129a330d8cca6905e9a2324fc4938ba5974a06f45c44cff800e2cfa67dc96b215931fe0038c7e99cf52dcb78927516ee356a66ec4a727ce174263fcc7f19ba336266dc1470791334e0038cd318fe3362669c00719a61c341998ce699a7001c6698cdb19ce039c19994b7016207cc9de4ce7800e588a66dc00711ca336a669cce718fe)) (q (ReplayFast.packedGroup 6 0x12262448c5893070f7c5a4497da1d61ea45cf493197ea2fc496f8baa8d9f1b3c00449258ece178a47fccb5049a32e2471c3671a4923866588c4917ba3edc5fd48b9ad120cc245bc3c90011030e19188c100ad002e00590a8805b00b400580c282ef00b400581768d4b00b400586a4914b002c0169096814f002c053487d8016249242ec02d001621f2106c02d001608322e6c02d0b990ee6005802d077112ce016800b0965211e00597848f3f002c4c1417b801605ea2d4c02d001616a23c1c02d00164b923b9c02d139d1dae0169090800b00b40024767805a25f23a6c02d001633e236cc02d001626b2252c00b005a1292226c02d0016113230ac02d0016268a034c02d001601a2301c00b1349014e00580528bff002c4d045fb8016267a2f1c00b1339178651d8baa8b6b0db445e8bdc88e7311c2398c42891330fc51d8bb288bf022c609437f8ef61a9a1b4c8c117950cc65f38c21198631a44508990861719c422f41fd97e2230463441e7a90a4a3a0d7cec918b903f60c78fda81573054605894b128630741268c20810f36d468790611c5902163cf871313dd00ce38a8717285500c60d780d9024500be78388ff06161a22016c76b0e9a021c5a1802d136a079c2448b3a805b02145a581fd16661e6c0f38b3b005a00bc4dc8331165e00c4470864107ce394c58f8b230db22cdc58d9681015617fc07e403199fe2c8c1988b2f0492079c59d8b4316be1a6c0428b4b03fa2ccc3cd803100660b2c28d863b02b225944718b1b009e2c9a198c1e7167600c40178331164e021c5a18b2306be0ce45028ab919fe28c45af4087810a2d2c0fe8b330f36021a198c085169607f4599879b0662021e3209489010d0cc65a18b2306622cdc4dc81fd166602145a5802f22b6244c58d4331937202145a581fd16661e6c0f38b3b005a00bca758349163e2c6c591833116861814525433183fa2ccc0428b4b138e16d20fec1e7167602145a58031005a09241b481fd0c0218245a18b1b248e17843be8b2f163e0cc44f08eb506e62c8a198c1e7167607f43048b1b049202145a586011686491c59785f719fe2d7c0188d0f1646505459383911e5a379419841fd83ce2cec67f8b5f06d2092427a8085169600bc019837f16361df458f878903fa2d0c34d91ed217507f61b48249010a2d2c1bf8b1b0efa2c7c3c4863f006200b40179247165e178c3c78de524420d740fe8b268bc70cc41bf8b1b049218fc4b19361167d0dfe67f8b5f0492079c59d80ef06fe1a5c34d8b3f168619c48e68ab28bc309243b488e7010d0dfe591803303ce2cec01785e11492383c1b48249010a2d2c018802d204a2c9c1bf8b431e2e18dc597828906ea2c7c3c48eb486ff00cc0f38b3b19fe2d7c01785e1137e2ae45248a2f06d213d40428b4b126642ec3bf8789168e2c7c76b85ac86d31d9c5a941e7810a2d2c018802d005e00cc2f18b4706d2452459981e7163617ec5978603163e1e0c1bf8773166e185425184ff146626c407c8a4b1d6a2d0c6b28b528ee717ec59781e71636180c58f837f010a2d2c1b491491666178c5a38783006200b43128e7516a602dc75a8b43093a27a2301c5fb03ce2c6c0428b4b06d245245998031005a00bc3ce8573164644345938a0d166e1854bdf45fb810a2d2c1b48e03163e0da45918603164e0e2c6f685fa8c07178c0428b4b06d245245998b470f06079c58d8379245227846878031005e0ce20f3c08516960da48a48b330bc62d1c018802d005e01d43198b271646180c58f836103cd180e3ce994083cf1e0c0f38e6686d3178c5a38085169600c4016802f0c0609344b28b53165e2cfc045871313122ccc3bf836900ea3e8c5938b1f06ce07f21b4c603049a2d4c2f18b47010a2d2c59f808b0e262624599877f12ca2cbc3b98b43005a00bc58d861b035242ec51989b1149603fc58f83690ae62c9a198c331168d1dce4b1860396b6178c45e8b468bf7231c59b45e3967e02145a5878f0e16262471380878bc62d6a042c76b0bf6021459d8741010e1da488686028edb246c48c96490d8d021e9088087164629cc5058a7113821dac2fd876d166e1dcc5938b6d06ba0d847f38b1e8ee71dac2fd808516761b4c599802d005e45440f08b1b163e02ac30a96cc8edb282c07c876b0bf6021459d8031005a44346f687a10f520d745a98b1f16da3ad41c58b2e8ed72d5c45d8b228c5b1acc316431b871a0c6a2fdcb230bf622ec5ab4767964609342da45fb8bf61d3667f8b5e8bf72c8c2da8b230bf62c7c018802d006609344b28b53165e20e43bb83730e961bd669f8eb48bf72c8c04285fb1675180e0738b3e8bf73b742dac8c116b502160428b3e8b5745d4267c1f30d1102160428b570b562d0c301995f010a2d5c2d58b430c06001c5af8033005e1a6c2f088b7168e00c45248d311caa2d3c3bc8b33099e09222d5c08516ae16ac5ad85b50bf62ccc303995e8bf702145ab88b9166e485c45b8b468b6b1dcc3b68b5326d22d1a2d5c085116a2d5a042c00716be02143a08031005a00cc07385ab0c6e636433884a10b6a2d4c41c85fb16361bd43a58a711afe1d345ad88bd168e45cc599860909fd1d36073863712c6211a37ac76b0eea2d1c8b98b328bf7021401883491ca62c8c5938b2f06be14ba2f1c8c1164516d607386371ac116ae3a080e7000e) (q (ReplayFast.packedGroup 6 0x25b44358e9719b232b4b448c9f22e651942e886630e1e1c4404c8661015e1a5c023902d185a149a12ac249096a45cca328b590e22209c349825522e90cae3b488df19863e041248fab174e35a412d8cd10eea31a425a85cb16b2093c15f830fa42e327a15fc707000e1a4a127c4b50ace157c127917484b723644b6825a8513035c66a803719863e0412485f70c7618dc312863f18d222843bd877517ce33447f48d2f04433fa46478cad071e448c66c95992bf25c64b8b83190ade291466540379f02035c66a87690a52092460280371f5608841448d69001e227c12dcf7104b5003e124852901ae335460282212ac231a46b48c531bca0d741448c211b06248c7d58bc70e16347c66c89771efa0ccc15f8c8f026a032478d834f0986327c924869717262acc00798d907fe276c21142bf8492035c66a8529180a08846b48d831a3e25dc15f8c9e85630ac4195422184923eac5e385f70c7618dc31281ad208e08846108d1f048b323c06483630e163364afc8eab149a26fc5058ab9067224140fd8910844309247d5863b00921c2c92f8f6d1f8e07cc67b8c9e835b01243858fe9027a196475089f511324efa09ec70b127a255442b8ea70d8a16141224135842a3de201bcc050e161da41248be707f617dc31d86370c4a18fc6348f410f1206dc66884b7095e171c2758dfb11da215cafc8037044207443ab8659027a35644468891035a121201bc8ed0e1633a4b5d80bb006e461409a8355104e235418744eb97ce092431d8c690c7e2f1c01f8625191e18dc65685f7098613ac03d885b044a02ec8c28c5312be248c46a895519b257e42ed8a4d137e26c455c8cc71495216e0fd8c8f195a08840e88c211ebe409434d85898d52327a1fdc70b0ed209241fd889f10321a642c486c10d8a431c42c82490b9e52dc64f485980b61be41568d588d8309246c182a3095e1a6440c889f0e16223442d8859225a1b048668b391aa91b061248f95149e07d4a15805b1ab61b0434945898492360c15184af0d3231a47b88f65113e248c5f38c050e1627bc8968a3310b228d47a084430b12293e0ea95c28b130924bc180af01360d6c2c44a35905e029466c8cad049207443ae9783015e17c45e3902d2bf2186c6c68f6b120928ce896870b0ec20744510c09b116527be6c1870b0492209c44680b31c721d84110858885471c2c15143fb97ce092466887892ac231a2164c2c907f510ee21d8a20800731a464788a106fe000c8d64925896e12bc0308091029a24924edc249139f017c02e8dd4938b083c39e49b595ea21649ec801093571e8c8ba49398492254c6ca88f9116b1a346e746ff8f0a2fc2358c70d0fc1161e25a870d169a094a2bcc5790aea3d2a2b8c0b302e515a60d4838325f63cea06bc8bb0a52035c2b889ab2b56092433d865f0256195c34b91a911ee1ac425b8569142247c4aa185872346189c36646b1800e301c124867b11ee248c56c83cd12ea53245f797e917da1024894457181ae22ec2b88bf68b8b1cd42e94571916a232429482490cf6195c32f95ab1c0a02c440b816102ae174c394847b895e558a219c8390ae2241455c8ab71d8229dc3a2857520cd108e33884230a82160c03c86ff0e0211eca2544238ce224e21ffc14718d90ff638593bc80e70c4403942ab905e16b4b9140bd855602f400b814507fa239433d808b2352196c63685332abe055c1ff94c9103e23f208fcb87023e53b21fec1871f010aae05e93e10a7a1c648d494b705025c2415b92ba832333245ff8365183502f60c38145017a574432d40bd817a3dec0ca81932de2108c8d440bd9ef601e405e8195028a0f2cb2d814080e701cc66441878322061c15583fc884705141e292750a6a482c5e1806085570aac8088d1304560a04a5b42ab895e1c3c00b8191030e051415583ff25c50aae15a8a4f05550ffe00b8077296e0a348d485d3257614cca64816d07d60ffa0c8c14500ee573c0c894b725c646a40ca82ff0ba60ff4299853d00c20a340b692ba87fb573c807814085ff12bc8079582832305140c884af1ef6403c6a592748323573c0a2819124ea22c415a87a905573ccc39e82b70555064600386b1028a065421984230886196c1fe867b0f1e1e9c3d087a92eda4eacb1d8e12830f05140ca92e305fe27141fe80f3032a051497182ff138a0ff452785d10866108c32d8191030e1ac42e282571e1226d24e2c145032a4b8c0c88a531a9612bc8088f7b022a028a4dac5c304ae192a2e2cdd70906139c7bd42ff828a10cc21181950cb64b8c2e285c907fa03cc3c882ff149e012c1ce8aa685ff051432d85c50cfa50949f3900f05fd0ff603c82b507fa1c3c05e467f8e1e1c4466d41d7b2e627144788c030492075c4da44adb2e623c447994c90cfe1cdc63684ad028d271e0a3865e83af30c41f68c5132e623c447994c903ca248c0038cd7096e206450887371d2e330438781d7199221040a380af0cb62f1434b837514692716cb988f311e24ef4386870b0e1e1c44079814718da1cfa4dac007049257344d9867b32e657041f894c907de375425b86f10c725e624d9c24915b257324d7cd6d2f9526b664e89ab91762fda4d2d0a317ca5f8c60f49a3999e33246018027134337c4196499f834e06844e285e2933b312451d8ca280c712442ba805300c5264664b8e9518b5) (ReplayFast.packedGroup 6 0x1da401b81010656024411a824911ce3f4c4c680df2142226455e8a630c2922667e98249049a41d4b9f870b101a215e27787368bc32fac2f08bf48c2b092401b876911ce037c850824d0c2a326a339cbbb190630540648a928c2b00dc0808fd304923eac06b866a8b53092401b876911ce04041958fd30122263411a8fab01be0934ac08dc503c24284b9f8ab9157e28144ca8b97026708d44db899a812300dc080832b068e3f4c1248fab01be1da4473824d000e253435c8dc511b607845cb835d0012283c64d86731c0a1a440a6807702ea0374439870b026a22ccb1a90cd012207ec6498bf7079e252c2d485771016100c56f833505d6280c30a89c902651a4636680112dfa2472339c24911ee17ee34485c32bfd16a65fb8c1312960f3c20185a920422ee22d4c0d7049219cc50e45a3982613ae06b82490d223eb21a3cfd304923eac06f876911ce09345d88c47189e310c2398c3f0c361dd4625870b068e08d44a688b311b607845cb963506ba302c86680c920a23aaa1a3cc4f04923eac5d8971514de283460580c91d5629344df8a0b15720ce448281fb23bd0cae12480370ed20934080832b12ca35ec88688d90bd21c2c7a081b7096e170c6e788fa8657092401b876911ce09340808347008e0f4c2f484eb07f61c2c123831101160cac1a08f151bde248c4a68f41046a42840db8905157e265427784498012102470d905886830934385824911ce011c1e9839b089218947a0834111651126385824911b211ec520432b86562f421a3c249006e1da4473824d020218fc1a4849b21b21ae41ae8235131a0d1c2eb84f70bd213ac38582470d363d04188973f03f62aec79881c31d8e11245e844f7849218fc12684b507a6045c2e844498f1230fa1a3c0370ed2093424d8101068e13d43c48bd71c4e2f621a3c249006e04041a3824d0936168c18b8c58868f00dc12687690492239c08080c71c4e316a063c0c707a5040601b88e50ed2035c29482492dce0934473834711fe328c0808d8117ba18ec3bb86b911b2237c6588235124625941ae84492cca13dc0778b250b52035464245a9881e09245188abf132a11541e68fff192913de12681010492360431d834707c726ec64a410184921da4473834711ca23fc06f97b107c6317c3ba8cb10efa04d45de80490a32305cc8e810087c70924473863b163a647c95286b9182e2ef44b2899d04690d1e124876911ce09344628c0117f21dfc3c08bf1179618ec58e991f01be1ae4a318beb17565ec411a8a3b17dd073e34b8e99193906ee33d8c9c806f00dc7c04101933a0d1c11a4037806e0404ad7414389ce2e4a080c529006e04040e782491f5623043b48bef1756050c21e8bf9128606a416185f70c7618945f88bf51d760f945f5912303760f8c37086e50cc613dc5fb85db137e2ae456797e9105e187c2d6943e87cb28ec78e43e394be296c4df8db529022b3c5fe882f0b590b0e1248fab11822eac5f7843d17f206a44a1887b15aa08bc46f8ba71ee20d745f58c71037628ec5fa82c3140a529405f8d5b0d2e27fc55e8abf14c6265422d8457203e0f8c1f288e9035241bc37085470ada186c2fd85a88587250c50c8ab908b6115c68289071c6a0b0c1f1806913ee0bda21ec637113d050e12481011f5600dc4608bab0a52073c5f78769087a300442b81bd0c6e08d45d38beb10b62fd40a18687290a1ba42f785ed249e481c2e88bf103da12bc3ba809f09062ff20a1c63718023eac3b49173068a3e540248bf10eea2ff43858f0d113250bc10c8142913317bca88924e90b714a41248ed9140a2ae44ff869719c62fda42bc24911821da478e8bf91f562eac5f7890116e225dc5fa81e114762faa0e7c2491f5623043b483951fd21f6c6b48aff1bde2d442fb823517e230045d5877517fa1c2c0e7875797d62fe45fa8ebb1d5626fc55c8acf17ee20bc07680b10fc1073e3858249072a3eac57f80491d42408c1838fc719ee2fda080c03711821da412481010bee18ec31b86250c7e073c1fd86c5a0322f2c5fc8bf517562fac6dd8d171d7603247558bfd149a1c2c7a08a0b1ff9073e12481010c7600dc3ab81cf0d8a28ac00382490c76326c3c48c5a8d8b0924312863b11821da44aa8bcb17e21dec5fe870b1e82215c0db86c5095e257a3abc101006e23045f78249118218ec31b86250c7e2f2c5fc8bf1175603d475d877b2cc62ff400487078e163db22e3c82f1cae1ac2195cc3f0f12313a080c03711820924080832b242e2fda195c101113e00dc46083fa820300dc4608529065604041fd44eb98ba2f6c3c48ca8820314a401b832b11820402242d80b066e3062080c2490ed2121425b8bcb17e21dec5fe870b02021b0436290c710b2018412485cf0cfa2fda080c8d912de2fbc5f88bf9179609247b881bb095e237c1ae892313de44b4519882f149e029412480af2f062eac0d4861b007e04044dc8db5120a1a5c2f78eba890b1da446c83fb17962fc415184238ef62ff21fdcbcb17e21e24600432b91820924195869917f90cae460876917f22f2c3bb8c0117ee0a264608f71180e21ac5f78bcb049212d48b994650ba22d64a5b88b10e1e1c4404c88270cc202bc8ba869717562bac1599663116d00de3b480d70a52092466a803719863e0414488d912460cac5f3877b0eee31a466884b529ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10fc0a180a50a8602cc61c88fb178a192c1e7892306ea0dc466b84091345009612495cd01ae5b9c385804d056a1a2439b88171c0a00dc29488b30ba62d6404880b3087e050c5e2864b191a0dc4012404d81ae00dc62896e70e16300cae6801b049212d425b84af2ac6307c05085c905fa22cc277805b02da38e461c919d11fa23ec0ed81d5079e1fac40b8923009a1d846678be5105e0bcc5878f431d51028606b8c1f02025b9c12484b518ce12bc25b803718a21c2c60195cd003622cc27785cf1872100c05081db03aa1d84bbb8763219a46f439c882f0fea189c66787eb19565bbc5e28e5d1e8646e2050c0d72dce092438588b3095e14a405084b88203035cb738249096a319c25784b7094200dc628870b1806573400d868f0d121a142e18e05195622cc27795630e72297408a8c39183e07cc491809f08062f941ce89e7009604942618bc5209246e495b91ac806f035cb73870b2b9a14a4124881d15b6333c65580372112120c63385a50286558c7bd8c1f1872024425b8dcf020219ec34786890b92170c7028739022a24e40f982ad013e012c2f7849f023a39e487c411daf1e11fa080c0d704922074667801b233a23f447d8cc90fd6248c4a98a8319ad02461248737056a1cec702868903aa35ba01bc0d72dce1c2cae68249006e11ec04880d72b9a09245088c9c8123035c01b95cd2dce0924385852901221cdc15a882110e25ae410940918e1611ea01bd6e70e16300cae68249183e024401b84b5096e12bc2e490cd05fa503c71c403795b626bc124881d0e6e0ad4702868901660fd447d892312a600da048cc1f2dce1c2c60195cd049222cc080809103b6075472c90cc8203092425796350e6e174c4778b9681231c2c45982491ef6028461c81010ba612dc6e78101012223f470281b502e5040656d8cab04922074667870b0cc61a343478e05231a297449c8c671246335c2d2841526a9024656d89af191a1c2c1248bc5168a0d8c0648eab149a282c19c8ce503f6335c8668953096a095c33a40379956333c6468cd7178a2d140648eab1a3226fc61c8ab92b823af48d9402581ae307c66b852918a23b645028ab9306227fc34b857e8037035c1248769006e040400d80911c0a208c40688170d1e333c0dd8133004a09b46608137096a1cd4633878917ca013610a801704921a3c09a82db0ec2558c241804d10ea526ca7e825d009204746e4404d92a621b418997af0c4e013209bc0d70036040401b8091102e333c70282490d1e06ec012826d198204cc47887690e7607bc0ea81d103a60caca6183c9026e5ddc8da432b81ae040401b8091003609244118529042509b612487750eee319c0468be4804b035c00d8d6d004901c612485ad281a558a012c24901ae00dc00d81010122381440681331246205c3478c030a52335c039802518a201c461c874f138501c606b801b020200dc04882491c0a1a3c294927d1939009606b8101006e0244406881700e6092409988f11246006c6678cc91c0a1a3c3f58c030a5225ac65581cf1d3a2ae455b8abd140a29dc53187cb04ce009461c807128660f1c1e48c1f080211bc3718f7b0ae22e4c5e284e32b5901c61248161283601c2012c0d70036040401b8091101a33243f587cb04923814136813312461a3c29483a5004a15242a38c9d0dbe17dcc00426d8d1e122c5668c9c804b040401b809101ae006c584880d19920e9412488230a520094109ccf7193904ce08080370492035c00d81328377092438787110e5235ba048c01b01ae00dc0808091049204ceac08c9c8123092401b809101ae006c0dd409181ae006c0808037012223f40eb8c9c8123040401b87690a520244386993b0fbd024606b801b1872248c6018101006e14a41248cc911fa02443858cc1193a001c32f974b19ae04ac2e98841096e270c6e78c508123092401b80d7003623f408087690e6e12dc17e81632b063272012c26d04e2249200dc101006e1da4124832b003618ec6bd917311de16aa00dc03702020cac7e982491f56037c3b488e7049a0d1c0488235131a006c0048213101a0c440458f2321422ae455f8a05132a0d0c01285f7174e272c3008672804b092401b876911ce024411a801b001204041958fd31f5626341a3824d042620341888f23157e26541a18abd14c62ae44df8a0501be022c8508049026600941c787b7088f1c2c750949b0b79084e00d8009049200dc3b488e702020cac7e98091131a08d41a38fab01be093429483b72142476c55c8abd157e28144df8a63132a0d0c09982491f562e9c2fb80250f6e1c2c7e38596804b1dd474a8c8a803716a412480370ed2239c080832b1fa602444c68235068e3eac02480df049a14a41db90a1116e0c4400d890520c60e3c18c8ba7157216f4a8b89fd1d825c0410988b30e1e00942fd88fd299212dc2e980a5209a223a012c3191c0a208c478802500e24bfa00dc0370a521da4080809104920cac1db85a91fa63eac02486150492573c00d8e0511de390200dd5cf0492226400d85cb099e1cfa00dc70b116212dc39694c911fa1a24474822d0036111a474d71d2fc9226644c8248916f0924386880d11331cdc2578506876f092433d808b2352197c2b783b72339185612480370ed2239c080832b1fa602444c682351f56037c85088991572185450286728c2b) (ReplayFast.packedGroup 6 0x35c01b8c9c8593254c16441a1834e0684259432b849223e463d88fa8593092449c8e050d1e36620abc7ab0d1e055a11bc7ab23fa33140abce050b5504f638780d31c0d031602f8486818300fc102836d0036399c11c80c50182278c4f08d5d1a1e517476682c90f8e269c42e4037806e5732089c0b11b09040638680b121d100de06b96e70a52092433d86570d2e197c06b800719ae003c0798cc10036560449181010b9e174c37884b5096e32ac63380371872044c3f5880d102e60f40398eed199d044e12495811246300c095867b000e335c4d9897502c6314417e89c30e1a210466440378cf649f401b41018cf6197cba58161006f075c7028ad8801f035c2948249001e00dcae695af2dce1c2c3c9878d193a19ec52991a90cbe195c12985d32c623db40ab40ed8812468486a4037801e09243c78f81006e23440e94071846e022a01bc00f0f1e1e6c3ca879d0e8201c41898f810a5204f401b8a13049219ec04598010e263db201bcf81297a09b445182f3009609242158fbf006e04047c088dd129a08d4207892302260924195890714262aac076432b881e2ae455f8a05132a52944c5845a806f3e0401b8a128627277c88a42db98be31244a592af03b73d0c540413d801e1e3c1248f8111a64d8450941079eee1a342e74071801e1e3c038409f849223e445a88f680e30b6c7c04037849219ecc00402580e23052011d5d9037a5972007c023004a09247c0870b006e0fa404f86371ac604f4460800f020e09240d68f80827b008c124803707d23e0409e81ada42e3ec209ec0250492008c01b83e90c6e027c7c0870b027a2e9c0a1cb391e8212bc0db413d84920094011803707d20f9c5f7809f17ea18dc6b181bd2bb208d47c0870b17d6216c5d58fab020f3d040d688b2813f0094011803707d209247c08529020e422c7d8403780463e043858025003614a412486d71f62001c459813d131202e488686251bde050c7868107300233ac1ae8b3921fa52dc26182b50942172401b8f3d105e027c3d886c0813f002449186d71f021c2c1249845166225dc1758159013e31a45e38c210c3646b46e38d00813f2304ca297c117e22aec30d8ae4806f3e0408380090492050c38581fb03b61d7404f885915ee356c1888697006e2ae45028059057504f60118f810e1609247d888b3000e1b5c012852906261a6405c81ad1f56086c09e8b31001e17dc4608757175506b612486990e1606dc25783211672504a09ecf8104921a6436b8fab1fd2086c09e81ad046a0ca6460804c8627008c7c0870b004a14a41248f3d06521a647a090cd062622cc77d9635111a0782194c0231f021c2c3b197770dae009429482490426003c4608bf7000e2fa43c394b72d160ad2109c70b04260922190c07b00ee52ea189c2491f023eac36b870b0d323fa409e81ad046a23047b6804c85d70da45f342138d323d02083c70b049218940a196b4806f08d4b2389048047009401b8023020e084a16dc13b142509b660088c511fd084e12488e7036a07440e9ca13046e1f5a0e8d7b12d2610ac4a68965046a0134462899d177906d688680df1bde04764b2839a820f092401280370c7e056486c88d9023a06d4083867b1425041e06a82490c7e4eb42e788fd020e17c427380af0976570c18f8fb8836b0354124863f11de4eb42e792a7020e139c2f8417391de3724684411d804a00dc011824911ce05cc3be81330a52047450941738e261aea09bc5a515163972099c07b1166504cbbb411d8cf62fa208acbb7188639dc62c4023804a09241a480370a52008c31281019376284a011c249004a00dc1a489410142239cb498da9049a14a40118bfb18022fbc75d8bab17961c845f8863b13762fda050c51929d60122011c24911ce5a4c47288c511fe36a4624894b06922ef41268bdd014218ec62f849d13d2287478083290045028612483490a520f8a048c9331f8901c660b8c0b183a2eb45e6880b0e423032026c5e117dd00de124870b006e12bcab184b7004a22cc026863f00e2372417e4071849212d47d5804b0c7e23640ac84af0e16239c34786890b9223bc08a809f13ce048419080792d150136124870b006e12bcab18025009a1a3c34485c31c0a236446f873912ca07cc1cd404d849200dc25b870b004a0bf402689651b310136124870b006e12bcab18025009a037c1cd8dee809b14a4124870b006e12d42579563141a12dc17e814d004a13bc00488b3076e239c12690cd193607ec0ed8e390b9e17dc03887eb101a01340558091102213ac62240919f1a11ca026c24d062200242fb8bf71936283400d804d129a23ec5078691079a05d4048857708e6202c2018fad15be281c50482eb05e23cc44e084a511025a942a385e2812317dc4088c45141a168a038c249096e0bf402d83b7049a23dca3b86f71246013611a90a10e3900de2948025076e1c2c12488e7049a006c39b82b50e761fac7028821101a1a2418893ad006e474445985d316b202442a180b30bee2e4cb1a88fb09866444491894d046a42844828ab9157628144df8f310ce6176c64d8e5d18b100de6d4824906921c2c15a8689049a4744ab1962500922e4c87f807109ca0e3c10d8e2a804b035c29482492b9a5b9c601870b006e31440268737056a1cec7028821101a205c34481e5004a558c2e98b591eda)) (q (ReplayFast.packedGroup 6 0x1344031969303a608d4200894d123a343443486c72f62537c20b8fbb0012101c2028f89079a1a5c417894b0f82006c5fd8cb1177a4ecc1ba81a90c0a3bfc2bc8f4b254a1d34248966513b265dc2a5852c83a7004c01b824901b2537c20b840103a2103c215831913521a2430f8a1283a30024b93840913bd045630d811480c7092401b84d10026003cbc880370492004c03181d2838324cc483406380265a4c01b82491246253411a806301be5ec40e8971929d63bfa031c037129a08d441c8923120e2afc4ca8abb1e62092406c94df0026006c451865d0382231403141c19ed22fba0dad76d0889018e2a5803704920364a6f87c10026093400d8af917f631245de8375036a248c4a68963046a63d4b49890715722afc76089950e8a260c14f8062836b074c12441a18c0629f440040dd912a5ed206cc0370d76004e01b824d001e14a412483b701ba08d40098087214203641958923036a60f455d8f3103421fac47791d12085068601b80dd046a03641958923049a004c0078529076e092404390a1036a60f455f899515763cc455c8ec113ca25941d288fd0cc61a2414a81c111be06840ab83d309ee011a0d0c037046a003c850983d157a298c55d8f3115723b04188801b2d6e09441a98c5b0b4a4a447408c8719122bb442481a086a740d4632861b2bd1070601b8311124608d4007801b0f4e1ea4469963904a207045f18c8b18ca0dfc65f41c1801e5adc01b8311003614a412486c30e8a1d1c5f084c303f608141b982f31502264c1018b93073a221c5858353080217320dac32b12ca248c1db8249010e428411a824d0e1a20342c3919d2e6e1f843f383430d1e1a2403c882f0b260a043d488d111a607044828b930012012c55c8abf167241ac50289950646326c9e58ba90ce63e3c52b40d9802603742948037076e092404390a1049a003c00d80d9036a0d1c1d2880d06850e96b898249006e18ec31f85f7214208d4007801b01ae0c44af4983d15722af47608a630cd609421a3c965068d06d6124863b0bee021c11a824d0f5223445cb8dc5001258e4af481b5068f554404f41b5ae2640dc55c8abf137e3b044ca8d7523c25ada06cc529006e03640da870d2ef61f9c5bf88b2836b00dc0da87a90f4e0f3400980dd0a520edc1248087214208d4126800f00360c44b1c83470d1a23cc6e794c92e26002481b8ab915762afc7608f31132a5adc12884492182126c1ce83e30d850d1e12687a70492021cb1c83110f5203641e682350e4623dcb8988d3307a2ae455d8abf1d823cc44ca96b704a20d1c24d86c30e8e2f840fd820506e64784179839d001211542008d9c868f09341a38248836b00dc06c83cd0026037429483b70492021c8508235049a003c00d88d912462594479834306224744c1e9639036a2ae455f8ba706923b044ca96b704a20d1e224951329910946bd98c82836b00dc46c89651246037411a824d002614a41db8249010e4284007907515763cc455c8ec1140a237c1ae801b036a094433943438e1a5dec3f387df116e2dea128c00f157226fc7308ec1006e0c44b5b8c971826006c55c8ec10e8a15d455d8f31140a035c20794a530d2122450f8233034106d646c896512460924043824d09a6126c36a83112d863b540e186c30d4e5e6a06cc24929d223c446c40878d0a18dc4b188e704a253a428b4013806e09340078249054a031c0da8109006e0934124800f0a520a940da849b08c2031c31280df01ba08d41db801b144e021c12993ad0ba22d6418886891c0a494c057870f1726138c459873d098658d457582b3063e356c05f80d90026004469c84012c422ae455d8a051d823cc479c8a92863f4aec368408781ba00dc124800f0a520a940da8a27049a126c23080c70c4a037c11a83b7003612bc4cb80bf01b262443888d37063e077c00489cd06860d1c2f686970b2a40dc04387e915722a14188869d140a3b04361839d31d234547df94a4868f0934191871f0986391418896212d7a2ae446f8a051d820d74c748e6509090d0e368897a836b031c312895b036a5e7c4cb897f1bd5031e06f824d0afa0f4c0638046854b092406f824d054a2bfc2be94ef07a50a9612496250c4a364c06f804b035e23744b18189033103762948037076e06f406e8c92835f0e942578c3481bb00dc4a6832b079a09341248dc506222e5c0048d7b059206f429483b7001e0d1c3f594451fd6100406e8a0f03c2430457182a51f4e06bc64b42a595c600dc188800f0036116c0d7903519164ecc63241af80360d0c0d78c3f18c62f4c1528bb2868716941a195e720e632221a1c01b0686310c5db8bd712960a9222dcc6117fa1ad465f40dd837a3fac4a6824d0d223d4c06e4347806e14a41db800f192e003c01b8529076e253416482491af637145cb832b079a23dc64c8689056609341a380df0c4a116c4cb958b0e79116e124803706e237b41ae8625221a00246bd81bd001e14a405f85eb17260e949c092f50936304c22d8a071a6213544a583e288b74d8c19c43e3a16a2f621d2cc352c4a22721cec1c318390dc688d8d5a868f0d1c01b8529076e32021a3c00f006e14a41db81bd129a0b241248d7b1b8a2e5c004832b079a326412683110bae3fac2008c5b0687175c00d86a7099a18045358f4b13923e9c23983a90b4a252c3e29072806f) (ReplayFast.packedGroup 6 0x1ba41f4861b026d06064608bff06222ff471294a1037a22b207bc037000a3e0400e82eb0f520304c22832f0026003c00d852904922f1c6618c0506c603dc312895b1ad212bc4cb80bf01f2332c0c094ed098613f4a508593080224847be4181849200dc07b800f002618944ad8997000a14a47c0801d05d61ea425780f9017e35a4629910d1246301434b834f0b1105f64bf899681f31c3472b900f32761ce207bc00518d2003c6618013178e3e04060801b0a52323c4508fc3149234c4b7f80f18b8e1a9a06bc5632476043a060c01d000a00dc0608fe905d503061978013000a00dc12480c11f0210f41f48d2f018723045f78bab07ca2fd2060c0051f0200dc1248625003a0cbc00980050f42096c16182ea803b004c0028037001e007406080d711822fbc124851b018624c45fe40c392de092428d80c281af09245e38c531986146c4b78c6925be323c061c957221a3e0425b84af2e3d030600e8013045e011c0028037001e006c29480c101862f1c6298cc306da081406b8c8f01924b7c19c8c69140e34c47668653037a074c7c040d7865e035c12440c3803a23045f780c1065e004c0028037001e14a412480c301af18942a88f810e1a395c3f088b32e6e5db46f585930be1030e460800f17fa2304009822f008e0cbc00280370036030c4b8895901ae074c68b40d7917a6154c3798f51c126612061c2491a2e35ec7c040c18026001401b800f0036092418880c11246030c5e38cc306da08147668a7314160ce405f80c9191e44347c08d7b132e1532061c8c1308a24fc4938235037a2fe2060c005308a00147c0801b006e0c440618ecd14e6282c1028013045e011c002800f049203045e3836d067202fc0648c8f0c4a356c34b962b037a074c4cb895a818300dc0618013045e011c4608bab1182512400d83111d9a29cc505836d1a4a081419c817d01ae08cc7608a890ffe230444088830a8e15b417484a513aa28f42f18bff0ada151c102801b1d9a29cc505836d0672032406b8233017e230438f80f914e2298c5358a77045e09243e58181018208e407b80f10b4e1b5c0cd81d30d2e356c62c419b8cda1b820c0c1cb03d5030e002800f26c900760028037001e006c22580c30302008c188801d198632f465f87ef1d522a146da85af14aa08d200ec01b001e00140618181006e112c01183110336004c1978e63045e011c1028ecd14e6282c6928e33081a102c11a81bd03a661147668ec1151229cc07c8205065e398c1798eb51d521794443854b054215b400e829520f631a214acec1151229cc4ca97c324de2f020e9c3d30491066ec328d351c524df47664181801e00dc0028013065e08bc22582491f020e6c07a87a115fe37bc460833a818708bc01b8529018603443868e57238a3d7a068c0051f01030e0028f81006e0014009832f1cc6003c00d852904921c3472b87e1213220bc0618bc71986334463482051d9a00fc37a40c3889608bc19788c101a1004e0028037001e006c294824901de18fc7c084d305d6004c1c883970302030c7ea965d0936066c4608bef16525a5c17995cf03a61c3472b85072e1212bc69041d397fa2ffc8cd99a92f85066e01b82490c7e006c00780051f02030c7ea849b000e134c0098391072e06041f482eb18a6330c610819b062207041798c690bca12d43d391d103ca1cfc06293de8383126c1888730833700dc0098391000a30840078cc3072e314c061824900363e0431f84d303020fa417585290e1a395c3f09099105e214463487310935030e0078037000a006c7c082490c7e134c0098391072e060417580ef0a5208d44c680c30f42066c4608c53198630848798ccb0e1a3d7c72b8f4d3275066e11a835d17fa2ca4638820522b23ec4417913f01621ac20c0c249037a10f4061412d800a3ec2080c8c12891030e06182348027001412480371f0243640098ad71f61004e1248037000a3e0431f801321b21e8446e897701b3001c7d8406386223a6ca4e8a888027003c01b80051f02092431f8529002643642e58a531f61004e124863f11ba25c4124863f002605bc2e4806300be159c06587112cd64ec2065c0af0e1e3482031c69300c2025cb5981008027092486c863f29f617440b58a531631001601b800f0492093400980d929be018c24d8353000a06f44b1986b06fe08d2002c013001e00dc06c806306a6228c12494df082e093424d9693129600144a68fbb1f12430400483cd08564e0485a8294800b00dc12680630936004c12480d929be003c20b894b06a6228c17987c1003608d40e9837f000a2be45fd8cb131ea0dcc0e08ab915762afc7608f31132a1d1c4438ea904060a7c2e640059296006c12488c515aa2ff48b6884b03822ae455d8abf1d823cc43a2920f224e3aa42618575092214b43fe8edb14725ec475d800500a61134065819b025a06021bfc42b064623144704353801e00dc0098063049a092431f80df22624ac4bd88eff124625344b182352d26074c9b69719052b23146584063806e004c12688e504da092401b84d101b2537c3e08013001e006c03184012d26105c0e9894b046a2534686891d1f763e2441788690d2e00241e686c7080a101cbd88295118a2eac5fe81a90c0a4ecc2bc8f4b1dfe1d3424892a513b2228c571852d05e61feccbb4295801e00dc00980d90492))) (q (q (ReplayFast.packedGroup 6 0x246448e8c9b10ce1a4421c800907aa0f8411cd0b51772619c5ec42199cae325c64081bd1926072c622819d193e250c3868697041620bc4288c9b0432316c3008775099a169463e8d0b05e60bc452d8a29220211f210ccc811926072c6228d7b22aa31bc5dc95b90ccd082e48d859d0fc107ae24f934683973ec41648bf7043207ac64d87a111b60e5c5dc844b1a56072c64b8a9b17b2316c12492df221a32020f5c249217a07ac5fb8a9b10f60fe412490bd0396325c11a8bd90416304c1b082890012105411c825485132fdc54d8bd917720de40e58c970416304c1028c5b04924b7c31b8c8112b6265c25780bf201e37d419c420b9e2e09220f5c87b0396232464981eb193e082c6098d911b4e0ed43d390388417232454d887b192607ac64f8bf717b22ee41bc81cb192e1ddc10282192072316c124910d0a9a265c2d2861b094244d20e5c235153623243c78f151b06369c1ae83970bee2fdc1058c931f620194551893307f2072a12ac415205d08e606e8b03209d08862719736843335ec767420b97ee304c5dc878f0e162f6455083e71bf2316c6b589b71e8200fc0fd92f283d732741a3832a8397019462d85a517b2304c1b08789193a072c11a9399118a32540f58225282634da0f5c70b0f1e3d043b186c71b85072e64e86d703960024609824d062232640328d0101222ae43f68a05192a0924867878f01a244344db41cb993a09340328c931fe64074c888bf7046a1fac2b389331c9a100420f8c13039632640138ab91576281479881eb18b6410c8878e0317b107ae64e80651dc22ee41b1903f19023a348a4902e8397537c73941b58b4a06d2007d1051232003c48e41b58cd252020d6cd09102a1a249528ef31c7254320b8c8f711f205c47dc83f705523bcc29f419d9b8a25f20c0c07b00ee1b320add66f02b65c32043c6d913ba082a014c1810052021a0c0c1811b8a021c4b289ac830320348c6867b208a021c01789750b7612dc7c84087901a4634385808703021e3c2cb824d0686638c123819d200204d456c84ad047d021e406870b0d0a4674043805f00b60fbc15982a931ba0ff4257853e810f1a148ce80871b8a203438581b50f2606b43ef8737117612dc2578c9d0a8642cc2b541b5810e20340da81cb07fa26b20e5c0871b8a1ccc85789ac837722ec64e41b5901a1c2c3ef86d515d61f8c82285d91b6506b6342919d101a371438587930fbe1cdc25b84af0a86488c378856b17ed0606ae6880d231a371438589790f1a46f4427891f0fc22bac15391950d120a5c0c08b7a8337373c8ce402f8e1622ac01741998e16232c39c41818e16092447e94c907de0fc425b88190b961cdc39e85d32b821e4c0fa8639284900be40b896910321e346e782ed005d04063d086c481b312844f640d192ca42f2031cf311a6238fa01bc36b132d007682f9111219d006e7868215043248b4008942b1ab5001645196931dfe105c699826c800700147c0801d000a000c15d401395122a147608db5158d000eb128002801f06d4433843a800703440098005006e003c00d8529049203e406c838b071e0bac0cc81810e1e000c031843d308a040464f98d9246e583433883fe820323045f88bff17ea2ff47628bee80c70fa409680071faa611401180630202327a096c3e9046a072c4608bc7198631a464796892bf24eca001c037002603640c08529001e034412480f9033200141c782eb003617dc31b88d711aa0fa40d68235025a066c25081cb11822f1c6619689000504b60078005006e092431b80d12c7a209c0dd867d025906b6003812c83371cfc0fa805f055a3c1c0cd4181871e092459c84af0302235c87f419984921c3472b8b390fc22e4c2c984f081b3092400780370026034407c8005003606643d480d90e1a395c7e3873681b309245d3863707d20364b1e81ad1182072e5f88ebb1cb506b61248ba70c6e17dc6618c69114208820ccc249001e00dc00980d101f2001429481990c6e06b43878b93095e22cc7b684f121fe01ec2c985910f42234483c89192c7906b60098249001e00dc06880f901764c9c05f8b390e1a066401b82490c6e17dc0688013000a003c00d82eb07d206b446d81cb11822fc45fe8ebb270e255472d41cb81a2004c002800f00362c345e38cc318d2323c4508c05007e177c9458a49149a28bc4d884ff1c02123c05341ad849218dc3d0819b81b258f20ccc24911be060405d8b392f3e4c9c71b86828303092409bc4af1acd03e6312819881ef12bc4ad40f18176038499340d1803a004c0028037001e14a4124863b01e23084a75804701a235ec57d84b50f4e248c1c585270a4603042cc84d9275a03e4b1286630df6090c656902d03a6095434b86a92d123a02078c037003a001400785291f022304124863b1af62bec25a87a717d62e9ca77852701824eb45ac86fb0abe074c1f482890d25030625a85230a4e16142799464803b004c0028037049200740608f8105d61ea4078863b15f612d48e88b59049e06b415f40f1800a0304c228f810026003c00d852901ee23045fe8bab17e204dc5fa84cd1f86292469880f12c3d04de07b88c117e2004c5d58037000a3e0400e82eb0f520304c22832f001e006c29482490c4a256c8868def1ad212bc4cb817d12460d7407c80bf29160c44a248f950cc6060426185ed0d2e) (ReplayFast.packedGroup 6 0x17ba083c70d0e321c6c0578107162904460f58cfb02220e4c02281cb1a1205bc0e981170e3202bcc48812482df006492c8dce822f1a340e99887022e4c3409284a73121045e05784d926cd0446a6f811b215a33ecb7491fd0e1a20342c384b52ac21a3c34481d311e61cf48cc85d1162a05bc1568aeb0a72147ca4c8117022221dcb24847e839702cc0e541eb8cf63fe4c0080190a6a373a0f0c11b19f6537c386880d0fbe1cdc25b84af1b9e341c29f919d054e1a220edc4b5010648ca0e9c68d0d1219ec13f8b0683970e4c37941c1919207020c1c0bd0109049e0c1818b024d070645d8b40833b098415682628327341486e8e1c806f4eb401b8f9481432504050417587324362006c00d142505be24c822081db1c343c7900f1b7a12bc2ac816f261a1532006c00d01da31144b28fb081f70ad439b852701f6378c41540fb8e6e149c291880f23ad03b60768bf681e301ac3198ba70096062432740ed801a003c11a894d1e9d019612487a70c7612d406085270df64eb2007cbf71e9e00344b18c93119201945fb800f1dba2f6407680ff18b62a04548899523c20024ae780fb192e3edc6098f6d0e1e03c407088d52b1503fe063824881f71c2c0078edd01da2f645fb800d12c6324c464806518b62a044598a91132a47840048f6d0b723dea076c24d119201941888839192e1e3c36a400f849a003c64b870b0f1e03b441783112056203437640ed801e325c3c7870b120200344b190a119022fdc649824d1192019422580ed01f60e64269992d0efa17dc0ba8e8f19e2086c07f8593021a38aa0bac44b182628041af947d13322ae42618a05158a00ea07fc78f0e16093477a8e8f19e2086c18c859306b239f47de40fb8f1e1c2c0068963192609342258bb91476304c77a8e8f19e20e3c10d831d0b26012471540ed801e325c480800d12c64284649824d119201944918bd9120a2aec7988a8118b609241e98317008d003e006896319022fdc649824d119201944918839001e2f641798fb70eee31f46098c5b049201ac357400f9192019441c8c81120200344b190a11926003c6098ba701da2ae416940ed81023e1476740819d82629a007c8c900ca20e43a08901001a258c8508c81192628eca3e8bb91572134cc9689bf0bee2642006c8c903963114006823501020cbc207800f01f6325c7d8806501da24d441c8edd120e26dc13e8bf681f7003c5dc8081001a08d40e58c451b0603ec6408a3b0c86324a07dc78f0e55003e0e580fb001e325a07dd8670396003411a80811f6203b63a08c4517b20cbc4648065049a3edc1914081801a08d40e58c451192304c20e8c9f00ca24d41fc8c5b01da320404080fb1e5a3f8c8508f21192d03ee60981e1083a327c0e580fb192e1e3c1a08f1481f7003411a80ed1902304c0f08bd91192107464f806507f2316c3c481cb188a24d4266883901f600244b08d331cd6324c2c78c9881db2fdc0768c970f1e443476740ed883a327c1268c1303c200341fc915111360c4411a81cb188a2324032893517b203ec076800881f72ee460981e1083a327c1fc8c5b119201945ec81cb188a1a2c5cb94c5192621843318742810317dc30490bf177100360c9800c801f360c3198fe2801b00341888c9b001e06f464981cb188a247420080ff192e05d45dc80810da6067462d8c1303c22f640ed94d8810306f464981cb188a03fc0ba8bb90352003c48c891d05be003443984011936252c64081c11826283c4db8bf7010203ec64f8b9718dd070607f8c9702ea2ee4007891d0802326c0de8c93039631140f08bd9008e536450c8a2d20ba074c62d4175801a326464b8311193606f464981cb188a619c8aa8bd90bd2316c54081c11512304c76091511b42320207fc00f123a072c6c18e85087603fc31988c281ff003c48e8e850876304c3ac80091e2a0d746c18401037a324c64d8bb901fe32043128e7281ff072c62281a91296349c5028a191c222fda007c00f0e161e3c24f8dff001a0c4464d81eb1826003c6c185f71e2a0d74385878f093e1a5c64c81bd1926072c62288c915e2246c75c8fdb19023f8c0ba8db9177206a45fb924518de3e143358a5f14c226f44df8f311c7603fc84784f9099212ca0f5c00f0e161e3c73c849f037a07845fb8eb90f9a3f3487f8fc71d9d003e34b800f0326304c0068c97037a324c0e58c4519360c440ce8fdd080207ac5ec83670eee4c7c3988a1518b653647f841eb982606746408c9b001a32640de8c930396311446487a930ce23645dc89b717ee4914a2d8f8518dd06760068311193606f464981cb188a1b4c62d87750e622f643d48edd221a251a007c697001e064e1268fb0801f07845ec800d037a324c0e58c4519360c444a5800f0da6454462d8bb90b4a2a040d4861b204d003e0f08bd90396311464d82f3192e1ddc0de8c93129600341888c8118fa316c6bd8e72801b06f464981cb188a06743868c9f128607ac64b8e57001a078416e910517b23204007820b1fb6245c41788510326063c64d910b0eee0bcc7ac8c7d0ff1003e3cc86dd001d00360f58e57192e06f464981cb188a067464f89430e1a304c10c876d0da64204434885118b61b1c0068c9b123a0dc400484010d5a0f54381823883d71c343c781eb1ea9086664081bd1926072c622819d193e250c64b82190dba)) (q (ReplayFast.packedGroup 6 0x228406c83190ade332cb448a4507020e3c55c8be70ef648c206cc0130236013c03e8bc72b3257e462980d919b1040e027807d0236004c32c8bc72b3257e46298cd90e163db406cc0092e2e476c55f8995029101f603e80d918420d2412440e58e163bd47478cf10c5202ea06cc07d01b22f9c0ba824881b3013c117832f00fa004c007811b01b2330c3858fe31e8225dc151848d0642327c6c78d550c7e3fe46ac40d9809e314c1b3822f02363364207832f0026003c3a080e5066222e4417870d20a650b47af404f801a004c647800f18d2046c66c824900ae32b403e815900922f1c0818cc30e16013c83d810902422f9c06c8f6d0db5036666887890c02332c75e8fed157203648c941218716015c09494b70ac10426610804f0206330c124805700fa05645e3811b2c8e004c647800f18d232b430082451809013e0818cc30e16092402b807d02b22f1c0098c8f001e32b408d95f919b246147f48b05184230147a0835d019207ec0278339098628146fd88ed157220bc0c39731121d040e124805700fa0564009800f023603948c28fe910bd03967978cd080fb004c007811b0f421e3c81e8cd080af2b5c1f34013802601f407280571ec90396009807d01ca301438587a1001a5754312825b268226d2072c01300fa003c07280f7801a01d42dc86331eca1e843858af50096374433b8ceb07762c4c0908fd680fb03945f380130f4237440078c6902363364661877b01ee18ccc799409180a0e446298c2121e6332c64f870d100a0a6c03e8ff90cee29b400840f780261e8407b896f221a31da07bc0130f42374400780f7001a01f40d78dee81cb004c3d093771fd2039407b838f1bde31da07bc25b0c4a31da072c0130f423fa49bb876f04b6015e31296ae8027092402b801307ce2b5c00640138236591c668800f18d2189402b8d6917ce1e2466c80131bde44340ac838b08ea11a407288b30206077c07b8f7a820732b45e3861b184237bc1ae811b2c8e33445f387890c4a336400486cf1e1a33ac261955d01db28a46da8d0f00390396458870f0e221c34385958b2e5a5f541e240138c4a003c009870f0e22562cbc1868280271e3c08d964700ae1894668800f01ca004c72b80ed095e12dc0e381030d9503b63c78cd100ae046cb2380e50026395c3128d6919b24eb45ac873d0ab20cf48658e508027330c656800f18d218946b48be70f12046c66c8ccb2e5a004c887838b167258943f5809704150396459878f0236003c31280571ef612bc4ad839701ca025c64f40e591663dec257878f0c4a03b4058907080af1894668800f18d2046c66c8c530046015c656897711b2360c3b487a91986194c5f38d33150230ec0098ccb193e1c3480780b1038e41c202bc11b01ca1e3c3d4805701ca1e3c00781092c4a03e2072c2392c4a08e46688023001e04241108def0c4a08fc6ad94ed01ca01e40c28e6907b652140f682b4847f44346f780490dd61acc35b8037002251d4a4d839b29fa059a11cccd10046003c0848221221a189411c86eb1f2a36f4510423999a2008c0078109044237bc6ad8239071e50340704239a9da356c05f8cd10046003c08482211bde0d746298625023633646108f7d0472387ca1597832a3e4a3ca3a8687047e2ae45028aa9180908fe0138907199620bcb634239823633643298f0b120d08866f7800f18d2046c66c870d0e1606bc6658cc3006e3df43ba86e9144639aa007c11b0f4e0884369862f045208e44bb800f096a51942e895430e1e1c44bc18d5a801f046c11086d30c5e08a411c897718a63364007852b01cd08e608d82210c5e08a43d38dd10472327c3d3807d0e16187211cc11b044218bc11487a71ba208e4035902d1da253bc65686d31246336434c84b522e6385cb12913b0cc65a2412185990c2508e611087a7023618bc114825b049212d404194648443088434c82488443088411c838b15fe31da11cc2210f4e08e48a0864129de019446c42398472046c11087a71e8e53bc60280c12ba9088608d82210c8e647ccbf8057106e327c03e8ff9104e076a110c11b044208a411cc63b18ed08a63d3822910d620d2114c97125d9088608d8cd90cb2190444f80230ca60c3c11441d985aa076210cc03f1495082e2578dbd018a34820f5c70f092a1cda0efd8210e161e3c7a440fb896a18ec07d40c391ca030c1f441d397b6048c5eb41cb881206ae00184d682df02c411f4125aeba5b04091c69b046a046e003800c822f169472e97d30a05044662e834b1949041e33d8019027e49f46e0855c81e7537c4d694df103a03cc0f096e88207515c27685930fc100c6856811b19f6189c0b98111020e040c344868d0cf623cc08b80310249045e14097090a7e515c29c831f0bd90446856862702e6046c67d94df022257041f686890d1a19ec0e98281022e3dec0579891078611bc2348122822f189c25384d90e32045c9869887063e06ac28f41118c4e0442092c11b29be5ba401487bd03c1040e856817329be23f42e58dcf096e5ba2018c107006223f42e585cf1b9e12ac2ab80af0fce077c45940318726041c0f5811b19f642b4344868d03a623cc18380310b9202bc08b812500221b44b24977b1126515c08185f2824b0f642148ef2822f138c7ef403187264c340188117092633cc7794117b12214fc13d80111bfa) (q (ReplayFast.packedGroup 6 0xe6c6f78af280ef01c4012803d02e61e6c1cd8ed080e300940b980710f363e7c2704071822e0094038824d0f2a3084886945880e3009406c807700f200f40388c170f1e1c2c2dc8f15221a355c1108c0f1fae22fc0ea8c210ade4e7c43a4071804a03640388c15183a03ec49f893318424e7c61140fb97d6231c60788bd01f501c66fc862b12e22a843ca81b2804b046459082b510f6041c01e8173034a30840b8802500e2047407d417190160a6c60a8aad1816308c01e8bcd02e62eb460489cd2bde3f3a012c1a518420ad443d8107007a05cc08e80fb0049047658b811d0595041e08382b481b30ab460e80d9020f0a840c38927127e308c0de8c1481b303640838c0f117e061a083c0d9020e0b2c08bc9650575041e15680d9034a03ee5f58c1d007a2f34606878902e62eb401f8c2103da25948568c150622186c4628c170f1e1c2c6c1910d1e8206dc25085c3096e045c6e78a3e81b303ec0f682a702e600f40f688bf01b2303a07dc03d02e6041c60780fb07362c5a07dc107181e0ab460e803d179a03ec60b8781182a302c0b98bad181a009439086250d2e0a242f783af1bd6348a083c4bf01f70ab40558c21007a1e3c123845e80e31e3c01e80ab1842091c1888c1d02e6011c20d8c0b02e62eb460a803d179a01c460640ab982a00f40b98d41181630740238bcd175a239445f8c0f275e1e3c38580fb181a00fc30d85a502f220bc038c705038500f615a8173175a046460a827b182202ac01e81a5184264740388c0d04924a944a68beb020e304c0c1808a820f308c6058c09139a64da038c119182a05cc5d6803d034a3084c8e8c0b035209ec6088605101602ac3ce84f50b4a1b94533899500e2192435c81b480e3046413d880b02e62eb460a8c110c0a02ac2d2803d034a3084c8e8c0b03521b94533899514b636d43ce84f5026a05c43858071129a308c2848ebd001a306c256810680e306946108071182505c601e879d04f613d409a81a518426474161807105921c4c7dd81ad02e10b2660b877f023209ec4058173175a305460886050156169401e81a51842647460581a90dca2984798887b06220ebc72e42c3807a09ec08c880b02e62eb460a8c110c0a02ac2d281a51842647460581a90dca296c6da894d18463af47738c1b00121c4c2838c13045719ec08388f104550afe2778cfd1ef509ee13d8b2c8157046401e89231c0602aa13dc27b056b3074156c24d057509ee4808119007a1e7443d80b5181e22fc76e8c20836b2ab4284403d807a305408cc1a503d900f65618c19007a0e547f4827b009e30746088c0d0232061e14d8c2082332b24156800c807b061c56182b5036a013c95287b306ba2fac233866302e62eb460886050dae25346118c13049a18ec40582a102e6022c4dd91f723e214ec05291a30902196c01e86cd023202f44dc8db510fd06d60b98bad056a304430286d71016302c0d482a11832303415d824d036a307215acac301be0aea0c3c18705750ab60038c2284f70e54561862504f637ba0c3cac301be1b5c40582ad1586037c608824d183a05cc1ca8965215a013c0c342ad97d605cc5d68ac301be304430286d71016093460582a103521b8452f8a5b137e36d42ee92a5129a308c7658f6708e109ee3d483951b9662a20b9c2ad17d609ec605824902e6234c31f8dcb057509ee156817311a6092431f84710f42379413d82b5001a06e48f842b588962c844bb4173849218fc0b988de855b092431f81a518424d8460942a78f1e4eba150cc0b015607b40de892b18450a6e09d8c1282e70aec31f88d908b2304c33d8172852b36f42e785cb015e02cc25b871105f905ce31f85cf072e09340458173045602bc81d816f085505d63d781748513169424e8a8f1edd076e31e81da84fb35b449742098412102c19a41c98bfe07244eb427b918207b20fac1f522e9098e00187c880d301a44fb42618e2222c457581f50cfe031212dc5d3014a223a12ac7a3096a18d42d982450a4e07cc02342458c6a52148b9424383e645d2084c319017a40ec429861f20aa392c08494b6847f0d741b0904b17a1019657f8d7b29de019211cc6370ce2636417f8dbd2b9e051a0fbd8e303ed089e32290b0830b1c2c3c78df9030a25c46d342218e160bea105c06b187d080603a857283db003c4b18249038f01c4006418798362eb46068ea5183106163ed878f07ce11aa0a4c82f089e1b2208dc83f04024562084c8090502051c3f28f130a760042081c7711ec23b4c3cd86ee81b318dc7b1407d9656433a027c63b1fc101060ee8041044d004e8838cf30d2e130cc418904801f3e04007801300fa03643c7870b0492013c9108fab1e8206dc25783212821013e06c807d0492013c21e8cd10e161e3c6298013191e003c634811b19b22f1c304810317ce225c50d8109180a47847b68c3a8213036403e8249009e040c31b839b1bc9040e00980d900fa092431b8de5009e10f40118cd10e161e3c08d8cd906660e3c7be9041140a2ae464f80270162332a06ccf970236013c06c8f7d001e004c66188a100fa31a40818cd881b3003c0098cc3114201f4027811b19b231a406c97171f2e040e21e8cd100463f0206cc07d0026003407398d9061612bc30f962507fd01f60278013191e003c634811b19b232b4afc95990c0201f432c81031986) (ReplayFast.packedGroup 6 0x2fc20096211572281419b8aa9047d03162e8805f028e032a04ccfab003601540078693000e02e404b83970131028e31281370079026600d8041108900f6ae7800d007a6244bc18187009218942e785d101323dec00d8055008206e404b8ce7023e22cc88698f908d20b44396825f073500f604c8f7b0c4a006c02a80411ab617c405185911c7202bc2768d7b15fe12d43d380c72a8603140038f270f0e00f440d811c818b45cc0628693049e051c0fa40998c4a006cae780992faa061c87b40c38e1606647a08321044902f609e800e803700cc00d81df1d6102de6138c2480371e74758877d00aa006c1f3991d072a3fa46f78b17009200cc3858b3d0252003445982bf04b100ce02a81dc80371e74758877d00aa01040db80bd221a06bc00d8989185200ec7b08d8b1e6a22c401987d721265f540758f051f2a4dcc3758d4480373ac4312879d0efa01540208049018608ec05b860b0e16006c1998147056220aa061ceb10f3a4434312897704961c2c40c8d4909de2d72038c62500e2174425d8493021d02f6758877d008200940db800f0f3a02f446c8637018502f605e800d1d62015411c87d6817b06dc3ce8eb100aa003400380bd0fae25dc277870b1a3622cc23c8f7a836f015409ec08b001904b64b8822680ab0154758405b83b255a41e34055a076016c084805480b7016c81d813c80b7015482a83c100b604b49ba8d09251a3e02096c055025a174c2e5816105dd04b6257812d1a123e020d7c007001904b609687d3033b49f40064055a07604b402d8041033a41540d787d50fa60f1c15b80551a3a06dc25584af00c2610c41681f902da353442a888d1122222c2e7822d11b614343dd41b78ba6172c0b682ee835f40ec02d812d033a04f6006813d1a2506767bd87dd0a0d04b602d89eb025a04f400641478ace261a09ec287050202f4a5a94b70022163494e89c707824152096c05b13d6003409688b1320a3dea096d055028e0f2a02dc05b077a40ec82a8109828e003202dc05b001903e65f78bf115022f2a075c07101d618fc79281d680e31894696405b80b60234cc0853b0cf252dc33083eb050203641e488b12651016e81d8071001e02f40038041260a016c32f853d201e313202dd03b00e2003ca5b9429201e52f2020c3191d62003400380bd046a010482a861f09be46c42b7867b0ce219e4a5b8109028e003cbce82812bb625dcc1b985524ea3c4c1e490c1080200441e698131c1a50f486f986e80830034045800f297a0034003808b001e3ac411c831911661c2c0ce805b00820e440d781b680b70104a7783910716003404583191d6222cc31d8f2700b633740ee87110e1647bc3d3814706de0304218811e80830674006808b06323ac4459800701f22bfc31d8b1711be3c9c3d6805f104a30cc6ee841f109a0fac02040f9833a0c640068eb1116604b46f78ef7275a03e409e8751160104f6758800d017a5b6ca768431067d03e6388870b027a03e2096ceb1001a0c644598219033a0774388870b0e1e381c04b9783025a236c11085c307fd088600683191d6222cc388870f028e067404580070ba619e433e96b912ee209c7cd91d304c104b6388870b000e04f404582190ed204b210cc63731b23bdc46f41dd8fae00320dad4bd001d0676006808b001e001c11a8eb1017a0c64a75838f2c320864200841f04420d2446f8def11b601242fb8637024a248c4bb819d29ea388452d81b50cc652dc4ae830904ca22f40f9822b18bd06d610c8eb129d60e3c00682211bde0c6405e9619069201240ce88b31d12077494e813f036a051a115ccb11aa232ca0cec351130a06749fa42218f521e745804219a0c60e3c00683191166501c80181470e1e1f5a0ebc63f0ebd02863be80a083872fbc5e58bab17e206ee30d8218836f2394460812d05d6108c0fe410b8f36080408540218c021dd486d401f803e008419641b59166125c2e582ef0ba506ce34b800d0366022c7ab856e83671a5c0eb88fd0b62196a0d6c0091871069e11a8cd6822f045c2e741a586120ae20a0c3191eda348c38b871502820384a8c835a830f188c8f741838ff61ff40d3899f10fa0eb40e6876682f31c3c11e417392a6554a0b8c05d0c7202cc2ea8ab1097504763d58242823302bc1d14117956202ba006c00d17ed036616f81950b2a004204ec30d122902362108db080f325448538437013a24744368ae8801b00340dd403b8f221c2c751803b101a0234a32403b815601dc25a87910e16519431d82571d4601e4992807f022e1e4425a80ab00f2367c26d80d9048200ea08bce390f7e5732083d1a30a860f2207dd47505190366abd84b50f221c2c75184a9087e160cc1340ab8f221c2c25a8d9f21fe0754241408d8c76573203cc7910e163a8c40b86992b9901de388808c80e33eec33d822b1ef62ad2012c42b004a0aea01ecaff0c7608a41cd402580e205cc01e804700ee2c84012407791ca07b412683d2804b23940f68c1502e62eb4606861b049a3074611893300e2009460c8077006e30444058f2080ef01c433d8c1280e32b0c012c0790f1e305c7d280790f1e305c03b8c0d007a2f341568c1d0f1201c41508c0b004a03640b98bad0c4a110c05b8c15015612741448721184228741d786970d7e5364389957909ce5ad44e64079807a05cc038802517d6))))) (q (q (q (ReplayFast.packedGroup 6 0x10400a8009046a2634bab90dd089103de0028033002a00244648c8717ea310c5eb810f1915001607b80050f1e1c2c0a1400581ee005400481af046a01044c687410066010c7c08d8111ca03941a4849b2f62048c45181d1000a0c4c77f921b05e6242441e85a50c022b545fd8abb157a3cc45318889236e2a943fd86a481cb03947c040f7835e00cc0208913059602ac4bb80e591ca5ec400a8009046a01044c680330086048c45181d104da105c90d89092bde2eaa061c601022102de5e58bf11756300438280f8806706bc0198795049a003c0728f810492230401d8115005602dc31f82a3095e03dc01d80c3104e3fe40064115849a003c0208015001203944608bef05d609247c0823500661e54021811506920494b3185e6822b1e54886870b1f8e0a8a072c24d001e22fc80680330f2a045405080e5277d0456019877d0082263411a8015049a003c08a804280670054126800f008601047cb81af046a26340198175010604560128a0d022a1d6c4609284822b0ca402140838082263411a8015001e002402190f129d618944608bef17fa2fc45fa84092e3100ce08a8041035e3e5c126800f1f0223041758bfd023a1a5c0928d5b001a189401991d12112061c25a867d0106493a08ecbef0082263411a8043002a0024bf5966315722eac50290d91f5e2ca208ac24d250104463028bb281d319ec0064051907240dc55c8abd0102298c08a8bb68087010407480511952010c5ed8c47002a00245fc81af046a263407583e92436329412496930052022c85040e9808201446548c4700862f6c00a800911922fe408e804117f223044629201001e328c06380bd8f1e389c00640858082037c31282728087010c0208edd07d1010e0218051849a02f2021c1af00a20e3c020804330aa25dc7f34043810a005400482350082311c204898d2ca22ae4760911d00a223240068043011605bca75811080a302140208c8300a203bc00a858b144a281455c81af046a2634b284085835e010404280cbaeba003a042c13d049a23940208c83046a00540048c47131a1e7402880ef0e26032c41d8085088228940748a0515723c8c8ed800d105e052434b876109b60854bb481970cb605ac0e240cb885e1c4c1268041190608d44c6879d00a203bc62380150012012409a811f144a281455c8f23019622ca08fc79d071e16f2065c713049a239400a882f029207dc83c405180822eec06580510082047c64180bd1776032cc8f8c5d049a40d46238015001232940d78775099a08d44c68409223a59447358ab9194e3b0408887a91f5639f208fc0cb017a01045dd8fa301be3e5a065c24900822f6c05e824d206a311c00a800911922fe4065811d994a043e05180eba3c220e486e8d7c819700540048041188e2fe41e78bbb0c7e2f6c05e824d206a032c01296930f1e360c12386b91246167c86e92ae819718fc1c88de52d2502f600780412eb90196019804b197e019405e8bfd0082648c5ef8ca51896005400483cf06e643d4bd18131177d02f60328041006632fcc918ca50bd2286c79886c306222ff4bc888c101e2226c0074065919201942d781a680cb2f7c625802506ce00540048033197e0104c91805523c22ff202ac0150eb63e5a019c24d001e5f64126804100aa00cc1f44055849a29e4007403396aa093400782490c4a3f5411a87a1221a248c6f7835d002a002420480550692009401988c105d644fc3aa4055849a003c1b4824d001e09245aa893b132e02fc3128fd5046a179c00a80091d2628644de88c103850106124804103da10f4a5e404180aa01040068637002a48dc33898d9068a044cb0640418c6e07b447281bd046a0054004804100ca02f4460984506d20fec0bf8bff0e1a003491b8671022636f445981d5013502f653c81ec80cb003400a80410c6e48dc33897a131b101060208055a97a07b2020c1ed037a08d401d88c100ca0c8a019c24d00663e04402916f132e05f42578add001900ce126800f11820cbc07a401b8c4a37b488692b3002e1ea406b895a802f18942e793ad14ca00da00ac055017a230400680cb03da22fc00b80151882239411c8d42802b005406581ed117e06f411a801b00aa0104012812d17fe2ff45f9863707ce518c3b48bcb040a263c34b800d246e468c6e94015819606f411a81ed0036010400a8923124e00cc0968bfd18024d347f48d168197032c126800f117e006c0208015004a00cc7f4896f17fa2fcc5e5851b217a24c2065c01717de015409e80cb001e22fc00a801b00aa50f45f987872c71032e00a801b00aa25642128fdc80672fbc00bc017089600cc0d7898c806706f40f6892b0469005e00b81b70065031631d87a70181005e4648017014706bc0d3401780aa02f40208025081e112c0628ab9140a028c00b88c100aa52f40208025081e112c00a801b17fa512421e8bf911c601347d58bca818b22fc480801b0082005402a9621120e5c1c7ec8e6f087a0492051c041004a103c00d80551182000c480913f09ae2ffa019c8bd001d005600a80328133037c01ec8c1001d005600a8eb0802f22fc75f401580aa189401e80170e1e12bc6de8b5901463eac87f87a70f42012c00a80c50132022c5cb8e05203a248c4a688d30e7a08d4065812708863cca065c01b0082015424d82d9002e00940a591e91e66) (ReplayFast.packedGroup 6 0x647c62f8601041a007e41c8080803b007c02680131202010409290a1001e0074c83404d800a005400f802b0026010402689ca803f0014012804300665c54025835f002a00241e78403005608bc00980411192048c0358ac100fa40d455b82331d8e272446083a9001e0734026801f00a101560ab9172803726fc00d405195822afc4ca835f079e0b1c55c89bf00fa033406784032b72006a026cfab0491012e0158005004a005402592cb00a2647c5fd87a91f562fcc45f800f1cfa04f2025c005004a004c5fa804100ce00cc6008d97002a00ac021804b17f63f2c11a97eb009a3b1c55c8fab323e07ec4df8bf321c2397c2ed8c7317f90146002802500262fd40208067006630046cb802b045e010c00a92cb323e2fc42d2877f0c0206bc11a97eb15962ae455d8abd17fa28b47988a630efa1b945f98453094638643fe846c809723240518005004a004c5fa804100ce00cc6008d9715aa005400484030056010c02697e91d8e01f4c8f8ab9156e2aec55e80cd17e226fc4e48f3114c61694565877f0c0213148db86e517fa1df45f985f91c32060c1dc402b8026005400280250066010c0208009035e08d44c689cd00560394bd888a3082e126c0918ac106ce0bcc08d921b15762afc0c98ad517f63cc44ca8781255e05541e8876b280a2292015c015001206bc11a800500262734020898d004a00cc021802b17de310c5e88ac106c22ae452b8a050f1e01640fd8212805706bc11a824900260014012803300823efc0158c0100ce0c8c763803b0f1e0c9a015c2491182003c00fc00d003b00cc020801502de022a00dc8470419004e124801b0026312c3128417062600ac6c140138026006c61f8033189e2fbc00280250086010400a80090e821dd40d788c1046a263400791472232037c55d8bd1040a018a00dc013000a00cc020801d0e8206bc00f80df12ee006a00fc01500120014012801d00261d040d782350082263420186250066010c7df832300aa377c1e784491ce2272424d801f223214bc59a8ab91f82281426584c702f500763128013003a012c03284d30141012e00e86251b061e3c015c00d002600cc02080071c4e25da00ec033008201445fe801d0f3a06bc05a401d97f6004c5f88033180201046cb8005004a00540048fbf00562f2c45e800f003a4abc1e68fff0019007600280250066010c00a80091192286450d8a15140a3cc46da8a81003a012a028c05101321442028c013006608bc0328cdf000a00941af801500120f3c20180130066010c464894b21aa286450a8a05118236d4462800f003a0b6c025c1a71b9a0c42009c1af000a00cc11a801300961e6c3d394bd06fe09b2025c041000a08d40098249006644346f78977073603fc24d80d506fd004e124803300821ecc05a4005802616fc7cb8005002616fc45f800f00960034260808a8097012c0028013117e003c006808b0e26137c0b284e71fea038c6eb404b800a004c2df810b117e02f40074013800a00cc0218041002a0024009804b00a22fccb768c4118ea0f3c03a820102162ed473f97a517aa315c18a8a19143627945168f311f321c2c2924051835e004c002803300820144050834901e20e4404180850f7102865fe80330082230400780df008e01941e9979080a3010400286250066014400789771b0652f2028c005006601d405080470206189400680330082005404589bb23e205bc906404b80260014019849b197e300463c80a10c4a011c0819845118a003465a8e2714a647c2009c1af00260e3c0028741010a3e5a009c005002613d43a080330086010400a8009009606bc11a898d049218940c4895b132e02fc0288839016e2fbc4608417054a003a05bc409016e3c8c86e8f8e80a300cc02180150012313c81a8c0117c6386c97b81ba8027092400980510369020e0028041069206242878eda80a300cc002862500822e9c078804707a607f2009c0050066005400480df0026031c0d78bf1187e31945e980eb0469004e00280df11ca18940d780050066010c0208015001208d44c6826d082e228c0e8883901d6241c5fd8abf0026406a002c2490066010c020800529d6028407c805117de2fd4600806717e218043ba85a5035e08d48b6808108a1014601980510047248c0e3802280a300cc0218015001223240288c4f206a5fcc64580a300d7102486f4051802a0014019804100d606bc07c8005014253ac01980430082005411a8083001a022c33d816f021e0ec4028410f802a00240218bb3187e3164bf0993681f300140508033008232fc5fe992301f10286a75877d0092028207cc00529d603dc02480a101f21b9a050c38f00661e7422380a081f3005400480431896321c5df97cf326d03de0198041002a01ae53481af12ee0abc0064005835e001407b90c101f2248c019849b069218fc0218041002a002411a89770812594455f8995021e01ac9b690d517be2f4c5eb81d310720082087c015001200cc02084092ca22aec798876911465e44179883911061fac4c0800c81f300cc24d80430082312c5f78c4308e62304007894d046a20e4010820b082d03de00280f701f206bc0198c4f1896010c0918047046a039441c80c5004230fa07cc047000a00cc0208015001203e46cb81af046a039420480c526d903e602180f7024600140d780330086)) (q (ReplayFast.packedGroup 6 0x2fe485280dd06ba036c3188bf101ee61d43bc80e703f601bc41780d9020234c43a584c301fd01be85280dd01ce085c5f78383175601bca5880bb0206301c84d8920820703748528bef07062eac5f8835d01b60c6c07b987501ce01bc0808d3129620c6410b81fb0ef2294407f8bff171641e2080d4b101760c645f7894915760924aa391090d2e5faa037d0a501ba085c5f78383175603fc55781950b2201ba07fd0a501ba085c06d85f501f32e1c00640e786ba03748528bef07062eac06d894901ce0d6406c80f91db6092207cc40101ba02ec18c88b117e20d748528bef07062eac06d831b01ee61d43bc84c309c62e2c21d97b91cd62ffc930907881b303745f783831756036455740f7843653d41ac88b10176139ca9880d90be903c62eb80670382429406e81fb043661d40788bf10ef21d22078d0a517de0e0c5d58055849256ac04b863d00a903b6330800c81d72fcc0ed8bf081cf036c1c6835681c322c438b82230e2a03841ad4005800a460a072c00504f9038e002811881bf00140c840dd800a0a4a06bc0051349035600296e881a700144d740d1800a073a065c0052c05031e0029830818b00146ec40c3800a185a060c005059902f6002834c8173001439340b7800a3c2205ac00527c502c6002892e815b0014b6240ab800a056a050c0052b5d026600289fa812f0014ae64093800a58da047c0052b81022e00294ce810b00140474083800a45ea040c005209101f60028b4480eb00141d14071800a2f92032c0051955018e0028b0880af00146284051800a25e2027c00519910136002839e809700141d04047800a307a021c005199d01060028cd4807f0014633403d800a192a01bc005191900ce0028c02805700145e24025800a1ef2011c005198100760028cb6802f173c2e98623254d00560028e39015a1932009c005097a3142007c1ef01a5002631e80c0800b0014124400794ea1f22002c005003a52f400b801309ea001400a80090f1e1c2c0c28159000e248c4b2896f12b2003c11a80231bce189405a8f0d06ba0e2cc228ceb004a130c46083e9328a2f2c1fd85a50c3600fc0768500804700140038965002e004c27a818507d200140038965001e5b0400b80050f1e1c2c00984f5030a0564003892312ca003c4ac8235005600944b7802306d22304c2288eb17fe010c006402b824a005c00980150012417c55c8a05137e23045fa8bf917561804173908e800f003400280170f1e369c54d801309ea44343858f4103f6009478a835d030a00540048007027602e4007841500b2049450288c1157258bc4844017802613d4002800d0276039c007802b12de3fa485e8017008e10f43d088d90bee2304080401781ce00144b790bd002613d431289571bda4434b4e81b901ae005a015c00d000e08d40738015006e010401e802b0066024c1728047801a001409d8f8080830034073801309ea001402b92470c6e49b201ec00d000e001409d800f046a004c020803d17ea2ff45648c00807b001409d803c8087005408980b1067a432a020c041001900de006803701ce001402b8b0107cd00de00680370083001409d80ca806f0014006813b001e001c00984f50dae58ec00680e7002613d4002862500662c0404b8a53072e256a019c00d000e08d4002813b001e24a436b80e7002a05646f780b507161b3a015c625000a00cc0158d9307d100ce00280d107d100ae00a8009004a10543128bf9002613d40028bbb12b600dc1b189970b9202fc03883371ad2281c4608d31001e537c94f401d8056003a009c249002606bc31d801d000a08a47c0401d80560012009c1af046a0014009896503f9004e00a800917e2004c62c8625000a36448868ded004a0d741ca841517a62304007824d15ce319406e90d31dfd004e009801d18ba35dc0f6401d800a007401d82cb12ca3e0200ec63b000a175c00e8395072e011c06281af000a146c31d801d071600540128397072a0d740048235006607b4bb589272bf500ce00a8009046a10540028ca9194a2f6cc2a80dd29be329a00ec00515f623746e5897130a9004e009801d000a18ec6c9838b15f63e0200ec00500560072011c00507162c142eb877d0f3a04d402485190242003200ecd77001d004e002801301a2003c4608bf1000a0344007997f2979004e012800500260074011802b82760032011c0050a36011c01285d7004603140d7800f0dae005400482352c8e604c06485b500f9008e0558f80803b00940098bd3176603241b6800d000a00540048007027602e4007892900f9004e00a800902461b5c0028fe9072a013c0618bb301920034003813b0172591c20a8a471211001600e802b176200145068013008211cc6218025002a0024011925d149a282c0068ce511e9008e0198023003a004c621802b1762001401280c9008211cc5f780150012232468c80a280570074015804301ee3102021c005004a010c009801d188600540048041035e263411a8ac1157a298c0198c4f00562fbc55b991f187e169423986010dca46dc4e48ab9137e27340778ae12716142c78f800b0ee60f5c13483a8803b2324051804b118a00740028025008600ccb8a804b06be005400483cf080600ac11780130082321465a95bf15f22674560807d1d8e2ef455c8ab7157e033c06689bf139226541d482c7039a) (ReplayFast.packedGroup 6 0x26c02887a5005e028434b80f91fee0c0c55b8a77015202dc0a388af11e601840f98279034902de47e800d299214a40f585550fa23dec454826705be0f2a054c145021223f43879987299102863d2802f014204fc084870f03d61cdc016856302b102863d2815501da051c45781eb0a825774030858306121be204cc0711202011c05a82050131026e0c994c48133011c02b80e502ce456200dc01b01070284020402f8e223ea200ec70f095e1cda00dc01b0fd600741f68198803b006c0278901030600743f580e90106008c01780ab012b00bc021870b035a23f41e68dcf006612dc2e987370e7a02940c0879303ca04f4ab1804701ae26848904083809e03a400d8183003a1fac0418065013e248c47e8dcf096e0504881803f012700dc06981968107013c420874101d206b400d8183003a24043f5802b0106027c4b488fd10de0fcc6e783f508c611d423b8033096e174c8d193e7249e509404d815505221a5c7fb8ab9140a024c02390c51165024e20a836322b2349c0fd803705c203e2041c92311ed014e38587932065006e0c1804f0142026400d8023000a019402b80e503722afc4ca8abd14c62adc53b89c9157228140158041003a24043f58095065e020c02981ad172e01440ed803f01d223f4a6484b72206065c01b4053808203a402b84090082039400e890100ca018c3f588fd11ee0f3402883ab075221ec0ed826f053200fc02985f7012636f48fc80bb1a6e02ba029c0a90a9e166c029815302ed02a669486110aa6014a04ac04101ca015c00e890100ca018c3f58047016a02a40d68faf006603744e1938d1552260c1e78209053e44dc04a820708aa0ea43e280e911ee014443d81db00a60bdc01f854f13e62174252869f0b0102a648080b5008e01040728057003a019403187eb172e00cc06e805113060a7c692887b00a601c42a291332992099c47e81190d11006e04c802b014201040c1801d1202013c3f5870b00362e5c028878d10ad006e0748057035a00cc1e7840900761c2c072890100ca018c3f588f711fa01447dc91bd0f1a150c39b82fd23f212bc0b4803701a6024cab18e8b008e037455c8ab7157e0d3c06780cd140a27244ca80bf271a0ea405b82c704e208bc00d40998066026402b8065035203bc050804101ca013c4808183003a018c3f58375024203440d6814d27fa05f48108401016a038418c8707156e2afc0028a77032a014c054815d0256000cbe883ca832b15140ca913282fb028402080d1035a013c0c1801d0132048402b8063036a06da0a6c0d1035a013c0c1801d0142010404c81210086015c03281a901de039403187eb142a28746da8a6301c236240a68023036e00ec04093fa81c303944808401016a03a407094ca829b0dd40d48a1f00461c2c3c6889881a3013c0c1801d0142010404c81210086015c1ba8065035203943f58e1b08120f3c0358a17142a287c01b89c91b6a008c1d4870b10321e343e1873715ea2434257854101a1048602b837500ca06a4072890110f601445cb81ad1c3610241e78a1d143e298c0118305007600fa04cc0a1008224043f586630132014447b409980ae060c02780a100660dd42a980650352010407285bf003a018c3f5887b036e0264029829927fa285c50a8a771b6a000c09087d10f0619ba04cc05700660dd43318065035203bc072804f120205340a988fd02fa532425b88190ba6008c8d193e7249e509404d8a1f080202d41e5900305aa553404c417d806606b470d840902fa285a0dccd891fee103c04141b787ba0f7c02941b58fd615143fb80412992066607488fc832f0e046b99480832b099ca6483c2832723e445794c883231fcc3f885e280a7014c53f8802818717dc0619173010106268d185d3095e04243888f6c830b25a404f41838e3e03520c0c1592e7a00320bfd12b1f0e5ff40aa417d939202b20a0c63d1c9d0386074804f02820384011817d1fed050618c8065009e00dc1c080231eda1c5c38a8109026b400c0c0815481c33db40a0871701c21c5409a8bce82fb1a5c06881550aae48220bdc51d17c61e2c6324175809e010c3f6801c82df013c3f7804282d7210c6d6411983e6069207bc0f70232209c0ed40f784aa091440d89aa81d72fe401980f70c1e1864075416789f6011c1b38070824718e4091416590260be208fc1bf023d01e621a807882b71acc577400d8cbe00320acc6570019055632d800c829710b400641498a6e00320a3c681001904e609c800c828b1944006413f827e00320a1c145001904f6299800c82771aac00641378a76003209ac6bd001904c6298800c825b14f400641298a6a0032080c10104a1049e4a48568824b02ac2cf412392ce35c2016c7a50a250006000802c824324dc682411f8b5a3a4208ecbaf2d4501e67c98078805300a4124411b8e2a54c208cc63d15a10456388816682271eac77841118f261482087c71321f5042e34692588207253c3a9410188ca019207fc37d035903dec42803281e35bec01f40e7870a067a06cd69f034d01be6778032801f22ec8528bef07062eac007805517e1003e0378bf501e2019c0e08bf9049256ac04b8f1d17de0e0c5d58949214a03741ae80d9105e16b4c3a916d287e5c643d284011d2e1f7c1ac84af001d036643c890517fa2ae467889bf1e6d01be5f783831756))) (q (q (ReplayFast.packedGroup 6 0x1fe29496712c4200ec7b095bf1dde3bf4644406381d259c448080511b56010647b88fb056e05640aa8d3d31a500e607484012ce2240401c89090d2e05640aa818d2c62174c2e78557241a00f46e7919d11fa58847c38b830e5e2c44aca403981d2023c0468421007200f42e791a302aa1634006403981d203e40ac8155029204fc0728e05284a005a018c13702b1009609487e6801704fc005907f0211002e09687190fc1001e00580331182002c01280dd008225a4003809e804b025c06a80dd0062373c06b8039000e00940898061028e23f2018c025007222bc124919701a900960058097004a019406e8007017d0086010812928ee00340ac818f016d009603181af01b2025c005803f0086001c01c802501ba1b5c49985a500fe067c048808f11fa373c04a804f00621c4c09487e1001a03f40ac4095835a1f044198095003603047e24091812e002c03f80e9033d01fe00580e080c706bc06c80970016010c06e80cd124625ac0328063035a0fb412480070331018e005803f0b4a008c41c877511ca0094019806301ae08bc06e844b082a44640488ab9156e2aec00d8a431d82272479887c101e63fec2bd829d00fe039c1d683a90c1a054419280d10cca47fc2e040d18f3e1a540d040cd812e001c04f80dc80ff3f14443829d00360af417a87c113a609d202ac70b1e310086389886300fd002e06a800b01ae00941b281af180e00843d2879322d90086124800b004a0d940d780dd004245ac0f080968043001c06b800b105e037418688a712d2025a005c8cd0492025c00380dd030a001c01c80dd001603a406a9103096e25d2005c05501e200941b281af180e19544968ad5000e00e407780dd08962fd430380d5019a2fe403385a5004224145fe8ab915762af401489bf1e62298c06f850b053a1b948db85a1001503364b580cc800f001c06a4039804a00e40688032816f0044142810e814f448448281b30359001e0d78e57016e029c0038043004a1b5c05580d901be01cc07bc7eb0492000c04b81ab0f92208c20a8a7b0d1206b455d81b31d39001e05380b70dae02ac3f5802506ca195402a80f10f0a169404b880d01be45ac4408003000d015601c805501ad02de01280dd01ee0d9405b8bf881ef019406e80b795b6025a053c817012d01fe09b87e080d3375405981e6808b1a8434f8903110e0a74160806902c9009602388bb17d5000645d803b0012018c027801b0046010c015803700e2069c4188777012e2b6c03e80ab00ca034c2198381131e402c55c81ff040608c44de8ec130fa00040534009807612d43d58025012e27440ab807f008a2d3439d87eb1042150c004804f0046010c0698831016e05cc05581a7013a60f205bc1af00ef014447d400980ee025c01d80250012274403e88bb035e020e055808280ef00ec012809702ae01145a687eb13a201dc0078173015622ec89f8bfd17fe301c5fa8bf90702027655b80032a5101de01d80250012025c0ab807f008a468c5a687eb13a2013c0118043006600ac01b806510620dd402b81730156069c1c08ab714ee1f24294800c808b025c0ab807f13a20094004807711621c3c71c97831c0a23dc47e8045013a00cc015837506c6015c02384631b4902761ae8039001e118c1aa4045812e055c03b807f0e1e38e470288f7124600ec012800913a201f402288bb035e020e0378bfd17fe301c5fa8bf909ba233a022c09702ae01dc03f870f1c72381447b8923004a27443d584b5009e010c01980d304b627e46da8e9d014500263d5803b008a0022012c237012d006e3f5801b013a020c0ba816f008236fc0cf868529aa069c56d88fd018e048401280b7243218845cd8ced2c4a36f408e975500f613b205bc02315b6015c039804f0d0a010c01b89d1007e1dd435384cd1a62548455d8409307a06b434b831929920fc40ac8155026204f40a182110212045400840258fd6006c04e808302ea05bc0208dbf033e013c090868511fa0f34a6a8adb018e015c0d38073016e00dc021807105e6008c3bb87eb29aa069c03189d1007e009435384cd172a29cc69895210056265455d8411082603dc22e86a3094a068c0c840b795b61a143108b9b2c4a36f405b4121a9aa1a1447e814d02b604840a2414d80761c2c3a0814d00e202143c997770231053647e822f028b1c2cab19625224a05e2090c5ad1f7a3382036c70b00d904663858cf10f265a2c39b40f786f200ca072c10902a9020e072808281db1a5c0ac40e580361fac6df936b033d038e10d935081c3231c01940d186c600aa067c4992395027604e8248817b04ec0958154813b1fac00d809d26d6020a04ec0bd0fd602740b7804100361a1402794d5034e010c05a80c7004e2ae44fe804700ae281406785cb096e2afc4ca8ab713921fc43f9871f00660374a0a9223014a23f40198063079a532422b8455015a0cb4179814f0391033e3108639006e00ac81f8032813b006c3f5809d02de010405fc96b013d027605e801b013a273c05e801b05da025a04ec0bd017e00fc023801b0c7200ac310803712e6033c40c802325be027403840cf85da020a05ec01b0fd602f205fc01b0fd602fc05ec0bd26d605d2066c68511ed02fe00d80f702de274402040b78176038c75640a9841e174a00dc01b0145028610d8dae8037006c124409b9202) (ReplayFast.packedGroup 6 0xd4458800d0062100450f4069980e1de44678a9d152a34c46da828b0e8a241c4828bf5098631c434b971b1ed90186031801101aa032c02880611b8a2e5c00488bb001e2fe4600806f17fa0c8c5ff8bed179610244a28ad31cd62eac8df81c080c7035401d806100ba007606a878d102e00747bd848280bb1e3440b801d237a2064385803b01d223f417e82b3009a058c02e8865109e05548c38b8f0ec9018600880d5019601445cb97ef081222ec008800f17e22fe430c810901b100d6005862301d201848fd80350b9d018631e81410b9e532405980768063002c074803129920fc425881410ba6468ca128134806303a403b813f0789002e0748fbb00160142006d16717dd002e40388fd299204a4006800b0286214a013c03d234603742e54019827e03742e985cb016600f2008c685003200440818f2b00f217f49a990a71f720184414816d0ba612bc00fc7291671004600881230022009c00f881726d5009e4b386850c6a037a00fc011003e48347c98685001a492c9b58163103e0fda00fc0110d0a174c342924b1f064daa008c0190d0a007c5cd862119da172c0138cf30c5a036c2498011017602bc10e973b05ae03544e880692b1607c40f1402781ca007e068807f034e015c00c8685012a009c0d6840900660f3c01b8043007e00c455c8ab7157e27244ca80ad23c204ac038800d246a33c400f8022806310240218d7d121201cc41c8697101a4674011803102320512013c685004e18e407e402780c6009c064407f81aa0064342809500fe18e467a8d47052a172c05d80af01661ccc39284b7011637540f182772e7611140d883a680ff006406a80a50e1a1a1404a8dc500fe04b4ab140a5818a025406a8019014a580405a8ab91d822a64b5b970106ee02da05ac0c52e460efc0098f2301fd0296342870b2ac612bcc6e85d3009a468c07788fa812b035434280950c7203c204ac0d5172e1a14073919d11fa03bc046c13f1c09018e3428063011a3ee41fb8d09055223dc08985d32a860382046c16d02c6174c906800c80c71a147c4807f241a0234031407f8302056437885ce804f1a1413586f100fe03ba00cc1af01a2009c09180270d0a03d402b80b5034e00cc05f8095035a029401b91f9220602cc00c8d0907ee3ee415481130e1a1f8c41780bd1385029607a803300ae009c05a81a7008e02fc04a81ad008600fc0878685233a3ee4406870d19ea1c7c1e78639000e351c14a805d014a02bc3b4827f0fc620bc51b915915722adc55f89fd1d8227244ca832d0752478435381e8821f18e434280fd9a8e172c9068180812b18e434280f1012903d601386390d0a043c8fc9103016603d400c8d0901fa3ee41fb82a902261c3479485b702761c04ba48154822748347bb87e6821f580434280270c7203d406a80f10d0a46747dc880d0e1a33d431c80071a8e0174057827f11761f8c5f88bf5105e181c51b81099b6e02da04ac6390d0a05c45588fbb0032342404a94c881fb1a1431c903b022d02560948095174602ba07ac0270c721a1406a80d701e3172c14a84b70e5e532a06fc5b324d61c240b4924a804f009c068c9d101a9032634285cb244600d68d180dc804f1a1401389671af20352013c035016a069c0728033008e010c01580570d0a00dc81f8a03140a272455c8027009e03548ce870d101a0f3407381ad0752536c791407b800622ec5ff916b0f9100d6003868501ca031405b8a951b6a343c01a807b233a1c3440680e701be418451b8697105e05543f1816305520fda03dc00701ca031405b8a951a1e36d4342807b01ce037c830869702aa01fe0ac91a300fd01ee01a800701ca031405b8a951a1e36d434288fb003201ec06f90610d2e0554046815880f7067409f920d00c7550c0aa4035800e039406280b7152e272454a868501aa00d41e680e7139a013470288f701de04ac03d8062816f22ec46786ff180101ee4e68db51a1e037c0688027019101360b6816301ba174a01ac0d50092013434288fb11fa02dc41180ef23461ed42e986f1095e1cbc39a81590a8201ec01a8265117603d2077c15501ba550a073c685299202dc69e928324120032072c685173604ec070d1a302a903265ff8bc118363334064982f30e1037e62a8bc901be308a06bc0d70b9d037e61e86fd19210376006912b02a901de03b8e9f11f9036600b80ca81af06040bf85ca81a32a7c61b40cf938a174a066c1cb035901060d683cd008601cc2048e7b142e28544e48db50082242a060c005035502fe027801b00e606aa05bc095234600340aa85572a8502562e785d30de2155c0ac405f9176006a029c05500a612dc344897480bb018434485cf02da23f2010c05f00ba0064684871307da0082048d10922fa109c76d404181d20f3436b89010d2e1a6c0ac8155008204ac0288dcf0aae174c8d1910300c70eac6154017ace203a403180171b9e2424745869702b205542ab81290b96174c1d98090802f59c448480e911fa59c434b869b02b2055400b855b011a033c04880951c0a05842e99621092a2e0c7c3975b0e5e047cab18132812b03a40aa8159241a172c1d985d281233bbc0138c88811b03a400c919d02c201fe90685d2802f03a447e815502b259c403f8019233a205409b812d0fa604e40b0814b0f6a00442e980170a0a1454b28821f0ec9)) (q (ReplayFast.packedGroup 6 0x4c00080a304920354480800b000200dc018804f000600fc00a80170046001c023879300e6006c0218005001e03a402980650156029c70285a515722aec00c8a051e6206b406b8059110a00f40fd82e3072602cc2e2825c802f0004011870b000600c41178005070e021400b811119e20d64ab18049021a124c08285d0802b00040218da128c2003c0324013903a0012005c005001600464b4809f103e3a7c5468d9880170014005800d95b60352005c1af0016092400080d5001200340118005070e069c039804f003602ac0328043000600fc3ba8e5d01d22a140488db5003e1a5c7fb400b8492000402380d5034e0024039804f003602ac0328043000600fc00580230eea39740748a851b6a029a005c001008e035400480ab034e1e4c0008073009e006c02180f70356015420a84ef0359002600e8248800306bc000400380620022000d601049200045b08005000203540749197002a0e2404880110006004cbd588bb17962ffc5f8963917ea3fb43f5800a8027035400180e90002004400280090026035c3138015004222ecb1c40218222005c08680e2802b03a406a80030022000400980d70bee02ac0038109005d004e074808f01e238143138018800703a40028031233a373c25b812904a50006ae28249002a004c06a801101560014074800306f60084b91801f0d2e241455c8a99005612d48fd8000803f03a40aa91a30ba612bc00f80288043000c1bd801101aa004c07480c3002a02ac002870b0076558cb1280b7095e01b454b8dcf14ee23f43f5807a8007004406a8013004a03a400a832f01560014225822f00120aac0248017051e5eac0108ab9156e2aec7608a99139229dc798802b01fe000c45d807b15aa2ffc5f88bfd0fd61fc43f987d102d615ec3a388fd058a07343cf83cd010e04bc20c402581d200140c489f080430044002801501aa002401c80130092005c1c380e90156035c917803d0d2e1f640aa84af2411005e1c3870b0f260c04050401580260354002880d0e1a00c400a8aeb004a03a40cd4015901a00140bc80bb1a4603ca009d5c50492005484680d50022001400e8013002e00060e0803b0002020a00bc013003a004401e80e9004e173a009c01d002a423406a801101560084b9180e9018647f40bd80b7153a2a547988d311b6a00cc74e8697002e4ee445d80128057020405b4021803a0054025908d01aa00440558005007602040bd80b7153a2a547988db501d200e401090690d2e05540ac91a316ee174c2fa84e91f0d008624180ab000a0fb4ae780171ef6023c01586970fd6046c74e882f1e7d007600280f301aa0014074919d0042373a00ac249006a004400a81c1000e08bc06a80ab000a112c00480b7153a2a547988d311b6a0074c8b878500825c8c7108033020200b474e404181aa0024008800500a6208c7029325003100d606a824900632034002805301e5005600a8248805300140ac88fd0aae373a00bc00507da055404688fc802b00a400a97230062001c11780d5002202ac002844b046e020414780b7153a2a547988db5002e00cc74e80450b4a057a019cbff00be3cfa00ac24901aa1e4c38580310052001c00880ab046e020405b8a951b6a005c200803303de07cc07d81f30d1207bc11b80050906014c702873507ea172c2e991a3002a0f1cb1a40338e161ce46cf882310424c9425787cf09de03b4834403180225eaa014c0d5005209240798004805f0074074862701ad00b62d2804480574f54167828300b5007600880ab20d2007440597bb082a005a00ec125185d004e8908bea80230924007c00512d61a140448cfb013e2b6c5b282b73202373c0c08564800b0014124400d8e161e4c2d68ce105be0282002c1af001a00140638797016100360d780050162031c9b580050162031c74f8685000a248c0268b64800b06bc002400b828a23f2002c0d50022002c002880d1b8a1c349198050800b003406a800b0076069c02b801b009e0014066800d01aa002c01d8023096a069c00880650066015c5cb8051102e22ac3d181db135622c4015800f06ea06a401b80d300fa0e0455c8abd13fa298c803825a801700340198057001606b41e7801101aa004c6e280510e1a20340d380e900ba46740118fb9019e12bc00e802d167201c40118057081202e404c8a03105e2724a6e402d8e1a20343d2802d0fbe00bc0a5993b02aa465414b80f8803b069c0d68409007e0194b8c8036801700440058013801a069c02b801b009e004c0d684090182004c06a870b003a00340d3801100ca00cc02b80d501d2035c02e862700a200ac47d83750081007600681a700ae004c0d6840900660f3c008806501aa00dc745806b156e00ac4e480ad025603a406e85d301666372009c00d034e00fc00880d5172e014440b801d002203540068023000a004c027803300ae03a404d88fd00e253241f8877b096e43cc2e99103008e493c03a8e071ed9004e027809300c900360d7801311760032007c187021608dc5758106801b003400880d500c2205c075806301d223f41e6800f096a02a44d5400f980e2fb42048bfd17f2003c5f88779119e049c54a8bab1b6a5fac34b806702aa056431391f92c62062c5c585f2801b004406a8061102e03ac0318bfd17f2301c00780e9001623f489f8bff079a01a45f8923303b6) (q (ReplayFast.packedGroup 1 0x40d3804f003601cc00180710086092413180e914ee47f4543910f007d002e00081a70012013c00d807300ca010c04e8ebc800f004400240038492) (ReplayFast.packedGroup 0 0x4b8005001a001c0d780d500020194004800b006e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2223158 : (runProg 6 (evenMask 217) (s2223158,get4 s2223158 0) p2223158).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z536 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1287 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1289 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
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
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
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
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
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
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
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
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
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
  intro h45 h58 h90 h105 h123 h125
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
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
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2223158 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2778,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z903,Z3572,Z903,Z903⟩,⟨Z1534,(R Z4059 u90 90),Z1534,Z1534⟩,Z2228⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z2880,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1039,Z3823,Z1039,Z1039⟩,⟨Z1635,(R Z4123 u45 45),Z1635,Z1635⟩,Z2365⟩,⟨⟨Z553,Z3211,Z553,Z553⟩,⟨Z1194,Z3929,Z1194,Z1194⟩,Z1824,Z2483⟩,⟨⟨Z709,Z3319,Z709,Z709⟩,⟨Z1393,Z3995,Z1393,Z1393⟩,Z1979,Z2660⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2796,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z939,Z3620,Z939,Z939⟩,⟨Z1562,Z4075,Z1562,Z1562⟩,Z2250⟩,⟨⟨(R u65 Z411 65),Z2902,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1076 6),Z3864,(R u6 Z1076 6),(R u6 Z1076 6)⟩,⟨Z1693,(R Z4139 u45 45),Z1693,Z1693⟩,Z2392⟩,⟨⟨Z575,(R (R Z3263 u123 123) u125 125),Z575,Z575⟩,⟨(R u121 Z1261 121),Z3946,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1848,Z2560⟩,⟨⟨Z749,Z3375,Z749,Z749⟩,⟨(R Z1425 u90 90),Z4011,(R Z1425 u90 90),(R Z1425 u90 90)⟩,Z2023,Z2684⟩⟩,⟨⟨⟨Z162,Z2817,Z162,Z162⟩,⟨Z980,Z3708,Z980,Z980⟩,⟨Z1582,Z4091,Z1582,Z1582⟩,Z2266⟩,⟨⟨Z477,(R u58 (R u57 Z2953 57) 58),Z477,Z477⟩,⟨(R u7 Z1118 7),Z3895,(R u7 Z1118 7),(R u7 Z1118 7)⟩,⟨Z1745,Z4155,Z1745,Z1745⟩,Z2421⟩,⟨⟨Z618,Z3279,Z618,Z618⟩,⟨Z1350,(R Z3962 u45 45),Z1350,Z1350⟩,(R Z1901 u69 69),Z2594⟩,⟨⟨Z789,Z3437,Z789,Z789⟩,⟨Z1471,Z4027,Z1471,Z1471⟩,(R Z2139 u41 41),Z2700⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2843,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1001,Z3761,Z1001,Z1001⟩,⟨Z1616,Z4107,Z1616,Z1616⟩,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z516,(R Z3103 u123 123),Z516,Z516⟩,⟨Z1158,Z3913,Z1158,Z1158⟩,Z1780,Z2458⟩,⟨⟨(R u70 Z664 70),Z3301,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1377,Z3978,Z1377,Z1377⟩,(R u70 Z1947 70),(R Z2642 u123 123)⟩,⟨⟨(R u65 Z837 65),Z3508,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1494,Z4043,Z1494,Z1494⟩,(R Z2195 u59 59),(R Z2747 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2782,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z916,Z3578,Z916,Z916⟩,⟨Z1538,Z4063,Z1538,Z1538⟩,Z2232⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z2885,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1048,Z3828,Z1048,Z1048⟩,⟨Z1639,Z4127,Z1639,Z1639⟩,Z2369⟩,⟨⟨Z559,(R (R Z3234 u59 59) u61 61),Z559,Z559⟩,⟨Z1202,Z3933,Z1202,Z1202⟩,Z1829,Z2487⟩,⟨⟨(R u71 Z721 71),Z3327,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1407,Z3999,Z1407,Z1407⟩,(R u71 Z1994 71),Z2666⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2802,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z948,Z3652,Z948,Z948⟩,⟨Z1566,Z4079,Z1566,Z1566⟩,Z2254⟩,⟨⟨Z433,Z2908,Z433,Z433⟩,⟨(R u70 Z1091 70),Z3875,(R u70 Z1091 70),(R u70 Z1091 70)⟩,⟨Z1722,Z4143,Z1722,Z1722⟩,(R Z2408 u45 45)⟩,⟨⟨Z579,Z3267,Z579,Z579⟩,⟨(R u58 Z1287 58),Z3950,(R u58 Z1287 58),(R u58 Z1287 58)⟩,Z1852,Z2573⟩,⟨⟨Z758,Z3382,Z758,Z758⟩,⟨(R (R Z1450 u25 25) u61 61),Z4015,(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩,Z2034,Z2688⟩⟩,⟨⟨⟨Z189,Z2823,Z189,Z189⟩,⟨Z985,Z3721,Z985,Z985⟩,⟨Z1586,Z4095,Z1586,Z1586⟩,Z2271⟩,⟨⟨Z484,Z3052,Z484,Z484⟩,⟨(R u7 Z1129 7),Z3901,(R u7 Z1129 7),(R u7 Z1129 7)⟩,⟨Z1751,Z4159,Z1751,Z1751⟩,Z2427⟩,⟨⟨(R Z627 u69 69),Z3283,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1356,Z3966,Z1356,Z1356⟩,(R u6 Z1914 6),(R (R Z2618 u49 49) u59 59)⟩,⟨⟨(R u1 Z795 1),Z3458,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨(R Z1479 u125 125),Z4031,(R Z1479 u125 125),(R Z1479 u125 125)⟩,Z2161,(R (R Z2721 u49 49) u61 61)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z2847,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1006,Z3784,Z1006,Z1006⟩,⟨Z1620,Z4111,Z1620,Z1620⟩,Z2342⟩,⟨⟨Z524,(R u58 Z3177 58),Z524,Z524⟩,⟨Z1170,Z3917,Z1170,Z1170⟩,Z1789,Z2462⟩,⟨⟨(R u70 Z673 70),Z3305,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1381,Z3982,Z1381,Z1381⟩,Z1952,Z2647⟩,⟨⟨Z868,Z3514,Z868,Z868⟩,⟨Z1509,Z4047,Z1509,Z1509⟩,Z2205,(R Z2752 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2786,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z925,Z3602,Z925,Z925⟩,⟨Z1543,Z4067,Z1543,Z1543⟩,Z2236⟩,⟨⟨Z368,Z2889,Z368,Z368⟩,⟨(R Z1055 u69 69),Z3832,(R Z1055 u69 69),(R Z1055 u69 69)⟩,⟨(R u1 Z1653 1),Z4131,(R u1 Z1653 1),(R u1 Z1653 1)⟩,Z2377⟩,⟨⟨Z564,Z3245,Z564,Z564⟩,⟨Z1212,Z3937,Z1212,Z1212⟩,Z1836,(R u121 Z2523 121)⟩,⟨⟨(R u71 Z729 71),Z3335,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1411,Z4003,Z1411,Z1411⟩,(R u71 Z2002 71),Z2676⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2807,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z957,Z3658,Z957,Z957⟩,⟨Z1571,Z4083,Z1571,Z1571⟩,Z2258⟩,⟨⟨Z454,(R u121 Z2943 121),Z454,Z454⟩,⟨(R u70 Z1099 70),Z3879,(R u70 Z1099 70),(R u70 Z1099 70)⟩,⟨Z1730,Z4147,Z1730,Z1730⟩,Z2412⟩,⟨⟨Z592,Z3271,Z592,Z592⟩,⟨Z1339,Z3954,Z1339,Z1339⟩,Z1880,Z2580⟩,⟨⟨Z772,Z3388,Z772,Z772⟩,⟨Z1456,Z4019,Z1456,Z1456⟩,Z2051,Z2692⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2834,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z992,Z3746,Z992,Z992⟩,⟨Z1595,Z4099,Z1595,Z1595⟩,Z2306⟩,⟨⟨Z500,Z3095,Z500,Z500⟩,⟨(R u71 Z1144 71),Z3905,(R u71 Z1144 71),(R u71 Z1144 71)⟩,⟨Z1760,Z4163,Z1760,Z1760⟩,Z2432⟩,⟨⟨(R u6 Z641 6),Z3293,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1365,Z3970,Z1365,Z1365⟩,(R u6 Z1924 6),Z2623⟩,⟨⟨(R u65 Z821 65),Z3479,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1483,Z4035,Z1483,Z1483⟩,(R (R Z2167 u105 105) u122 122),(R (R Z2726 u49 49) u61 61)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z2854,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1022,Z3791,Z1022,Z1022⟩,⟨Z1624,Z4115,Z1624,Z1624⟩,Z2356⟩,⟨⟨Z532,Z3199,Z532,Z532⟩,⟨Z1178,(R Z3921 u45 45),Z1178,Z1178⟩,Z1797,Z2467⟩,⟨⟨(R u70 Z679 70),Z3309,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1385,Z3986,Z1385,Z1385⟩,(R u7 Z1967 7),Z2651⟩,⟨⟨Z878,Z3525,Z878,Z878⟩,⟨Z1517,(R Z4051 u90 90),Z1517,Z1517⟩,(R (R Z2220 u105 105) u123 123),Z2756⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2791,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z931,Z3616,Z931,Z931⟩,⟨Z1550,Z4071,Z1550,Z1550⟩,Z2240⟩,⟨⟨(R u65 Z399 65),Z2894,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1067 6),Z3860,(R u6 Z1067 6),(R u6 Z1067 6)⟩,⟨(R u65 Z1679 65),(R Z4135 u45 45),(R u65 Z1679 65),(R u65 Z1679 65)⟩,Z2387⟩,⟨⟨Z568,(R (R Z3258 u123 123) u125 125),Z568,Z568⟩,⟨(R u121 Z1255 121),Z3942,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1841,(R u121 Z2531 121)⟩,⟨⟨Z739,Z3351,Z739,Z739⟩,⟨Z1421,Z4007,Z1421,Z1421⟩,Z2011,Z2680⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2811,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z975,Z3670,Z975,Z975⟩,⟨Z1576,Z4087,Z1576,Z1576⟩,Z2262⟩,⟨⟨(R Z471 u90 90),(R u58 (R u57 Z2949 57) 58),(R Z471 u90 90),(R Z471 u90 90)⟩,⟨Z1105,Z3883,Z1105,Z1105⟩,⟨Z1741,Z4151,Z1741,Z1741⟩,Z2416⟩,⟨⟨Z610,Z3275,Z610,Z610⟩,⟨(R (R Z1346 u25 25) u59 59),Z3958,(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,Z1890,(R Z2589 u122 122)⟩,⟨⟨Z781,Z3432,Z781,Z781⟩,⟨Z1462,(R Z4023 u45 45),Z1462,Z1462⟩,Z2061,Z2696⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2838,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z996,Z3757,Z996,Z996⟩,⟨Z1611,Z4103,Z1611,Z1611⟩,(R Z2324 u105 105)⟩,⟨⟨Z507,(R (R Z3099 u122 122) u123 123),Z507,Z507⟩,⟨(R u71 Z1152 71),Z3909,(R u71 Z1152 71),(R u71 Z1152 71)⟩,⟨Z1774,Z4167,Z1774,Z1774⟩,Z2439⟩,⟨⟨(R u6 Z650 6),Z3297,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1373 u123 123),Z3974,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u70 Z1940 70),Z2630⟩,⟨⟨(R u65 Z830 65),Z3498,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1487,(R Z4039 u45 45),Z1487,Z1487⟩,Z2179,Z2736⟩⟩,⟨⟨⟨(R u71 Z312 71),Z2858,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1032,Z3805,Z1032,Z1032⟩,⟨Z1629,Z4119,Z1629,Z1629⟩,Z2360⟩,⟨⟨Z537,(R (R Z3206 u122 122) u125 125),Z537,Z537⟩,⟨Z1189,Z3925,Z1189,Z1189⟩,Z1809,Z2474⟩,⟨⟨(R u7 Z695 7),Z3315,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1389,Z3991,Z1389,Z1389⟩,(R u7 Z1974 7),Z2655⟩,⟨⟨(R Z896 u90 90),Z3563,(R Z896 u90 90),(R Z896 u90 90)⟩,⟨(R Z1529 u90 90),(R Z4055 u90 90),(R Z1529 u90 90),(R Z1529 u90 90)⟩,Z2224,Z2764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2779,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z905,Z3574,Z905,Z905⟩,⟨Z1535,(R Z4060 u90 90),Z1535,Z1535⟩,Z2229⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z2881,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1041,Z3824,Z1041,Z1041⟩,⟨Z1636,Z4124,Z1636,Z1636⟩,Z2366⟩,⟨⟨Z554,Z3231,Z554,Z554⟩,⟨Z1196,Z3930,Z1196,Z1196⟩,Z1825,Z2484⟩,⟨⟨(R u71 Z714 71),Z3320,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1394,Z3996,Z1394,Z1394⟩,(R u71 Z1988 71),Z2663⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2797,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z942,Z3632,Z942,Z942⟩,⟨Z1563,Z4076,Z1563,Z1563⟩,Z2251⟩,⟨⟨(R Z417 u105 105),Z2903,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u6 Z1077 6),Z3866,(R u6 Z1077 6),(R u6 Z1077 6)⟩,⟨Z1707,Z4140,Z1707,Z1707⟩,Z2399⟩,⟨⟨Z576,Z3264,Z576,Z576⟩,⟨(R Z1263 u90 90),(R Z3947 u90 90),(R Z1263 u90 90),(R Z1263 u90 90)⟩,Z1849,Z2568⟩,⟨⟨Z751,Z3376,Z751,Z751⟩,⟨(R Z1427 u90 90),Z4012,(R Z1427 u90 90),(R Z1427 u90 90)⟩,Z2025,Z2685⟩⟩,⟨⟨⟨Z163,Z2818,Z163,Z163⟩,⟨Z981,Z3710,Z981,Z981⟩,⟨Z1583,Z4092,Z1583,Z1583⟩,Z2267⟩,⟨⟨Z478,(R u58 (R u57 Z2954 57) 58),Z478,Z478⟩,⟨(R u7 Z1120 7),Z3896,(R u7 Z1120 7),(R u7 Z1120 7)⟩,⟨Z1746,Z4156,Z1746,Z1746⟩,Z2422⟩,⟨⟨Z619,Z3280,Z619,Z619⟩,⟨Z1351,Z3963,Z1351,Z1351⟩,(R Z1903 u69 69),Z2613⟩,⟨⟨Z790,Z3439,Z790,Z790⟩,⟨(R Z1476 u125 125),Z4028,(R Z1476 u125 125),(R Z1476 u125 125)⟩,Z2154,Z2704⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2844,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1002,Z3762,Z1002,Z1002⟩,⟨Z1617,Z4108,Z1617,Z1617⟩,Z2329⟩,⟨⟨Z519,(R Z3104 u122 122),Z519,Z519⟩,⟨Z1163,Z3914,Z1163,Z1163⟩,Z1783,Z2459⟩,⟨⟨(R u70 Z667 70),Z3302,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1378,Z3979,Z1378,Z1378⟩,(R u70 Z1949 70),(R Z2644 u123 123)⟩,⟨⟨Z840,Z3509,Z840,Z840⟩,⟨Z1496,Z4044,Z1496,Z1496⟩,(R (R Z2196 u41 41) u59 59),(R Z2748 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2783,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z919,Z3579,Z919,Z919⟩,⟨Z1539,Z4064,Z1539,Z1539⟩,Z2233⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z2886,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1051 u69 69),Z3829,(R Z1051 u69 69),(R Z1051 u69 69)⟩,⟨Z1640,Z4128,Z1640,Z1640⟩,Z2371⟩,⟨⟨Z561,(R Z3235 u61 61),Z561,Z561⟩,⟨Z1204,Z3934,Z1204,Z1204⟩,Z1833,(R u121 Z2516 121)⟩,⟨⟨(R u71 Z723 71),Z3328,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1408,Z4000,Z1408,Z1408⟩,(R u71 Z1997 71),Z2667⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2803,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z949,Z3653,Z949,Z949⟩,⟨Z1567,Z4080,Z1567,Z1567⟩,Z2255⟩,⟨⟨Z437,Z2909,Z437,Z437⟩,⟨(R u70 Z1093 70),Z3876,(R u70 Z1093 70),(R u70 Z1093 70)⟩,⟨Z1724,Z4144,Z1724,Z1724⟩,Z2409⟩,⟨⟨Z580,Z3268,Z580,Z580⟩,⟨(R u58 Z1289 58),Z3951,(R u58 Z1289 58),(R u58 Z1289 58)⟩,(R (R Z1874 u5 5) u45 45),Z2574⟩,⟨⟨Z760,Z3384,Z760,Z760⟩,⟨(R (R Z1451 u25 25) u61 61),(R Z4016 u90 90),(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩,Z2042,Z2689⟩⟩,⟨⟨⟨Z190,Z2824,Z190,Z190⟩,⟨Z987,Z3722,Z987,Z987⟩,⟨Z1587,Z4096,Z1587,Z1587⟩,Z2274⟩,⟨⟨Z487,(R u58 Z3066 58),Z487,Z487⟩,⟨(R u7 Z1130 7),Z3902,(R u7 Z1130 7),(R u7 Z1130 7)⟩,⟨Z1752,Z4160,Z1752,Z1752⟩,Z2429⟩,⟨⟨(R Z628 u69 69),Z3284,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1359,Z3967,Z1359,Z1359⟩,(R u6 Z1915 6),(R Z2619 u59 59)⟩,⟨⟨(R u1 Z798 1),Z3467,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨(R Z1480 u125 125),(R Z4032 u90 90),(R Z1480 u125 125),(R Z1480 u125 125)⟩,(R (R Z2164 u105 105) u122 122),(R (R Z2722 u49 49) u61 61)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z2849,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1009,Z3786,Z1009,Z1009⟩,⟨Z1621,Z4112,Z1621,Z1621⟩,Z2343⟩,⟨⟨Z525,Z3178,Z525,Z525⟩,⟨Z1172,Z3918,Z1172,Z1172⟩,Z1794,Z2464⟩,⟨⟨(R u70 Z674 70),Z3306,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1382,(R Z3983 u90 90),Z1382,Z1382⟩,Z1958,Z2648⟩,⟨⟨Z870,Z3515,Z870,Z870⟩,⟨Z1510,(R Z4048 u90 90),Z1510,Z1510⟩,Z2214,Z2753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2787,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z926,Z3613,Z926,Z926⟩,⟨Z1544,(R Z4068 u45 45),Z1544,Z1544⟩,Z2237⟩,⟨⟨(R u1 Z370 1),Z2890,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1056 u69 69),Z3854,(R Z1056 u69 69),(R Z1056 u69 69)⟩,⟨(R u65 Z1670 65),(R Z4132 u45 45),(R u65 Z1670 65),(R u65 Z1670 65)⟩,Z2379⟩,⟨⟨Z565,Z3246,Z565,Z565⟩,⟨Z1213,Z3938,Z1213,Z1213⟩,Z1837,(R u121 Z2525 121)⟩,⟨⟨(R u71 Z730 71),Z3337,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1418,Z4004,Z1418,Z1418⟩,(R u71 Z2003 71),Z2677⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2808,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z972,Z3660,Z972,Z972⟩,⟨Z1572,Z4084,Z1572,Z1572⟩,Z2259⟩,⟨⟨Z460,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),Z460,Z460⟩,⟨(R u70 Z1100 70),Z3880,(R u70 Z1100 70),(R u70 Z1100 70)⟩,⟨Z1731,Z4148,Z1731,Z1731⟩,Z2413⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3272,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,⟨(R Z1343 u25 25),Z3955,(R Z1343 u25 25),(R Z1343 u25 25)⟩,Z1883,Z2583⟩,⟨⟨Z775,Z3390,Z775,Z775⟩,⟨Z1457,Z4020,Z1457,Z1457⟩,Z2054,Z2693⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2835,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z993,Z3749,Z993,Z993⟩,⟨Z1604,Z4100,Z1604,Z1604⟩,Z2311⟩,⟨⟨Z503,Z3096,Z503,Z503⟩,⟨(R u71 Z1146 71),Z3906,(R u71 Z1146 71),(R u71 Z1146 71)⟩,⟨Z1763,Z4164,Z1763,Z1763⟩,Z2433⟩,⟨⟨(R u6 Z642 6),Z3294,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1370 u123 123),Z3971,(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R u6 Z1925 6),Z2624⟩,⟨⟨(R u65 Z824 65),Z3483,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1484,Z4036,Z1484,Z1484⟩,(R (R Z2168 u105 105) u122 122),Z2729⟩⟩,⟨⟨⟨(R u71 Z309 71),Z2855,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1025 u5 5),Z3792,(R Z1025 u5 5),(R Z1025 u5 5)⟩,⟨Z1625,Z4116,Z1625,Z1625⟩,Z2357⟩,⟨⟨Z533,Z3200,Z533,Z533⟩,⟨Z1181,(R Z3922 u45 45),Z1181,Z1181⟩,Z1798,Z2469⟩,⟨⟨Z682,Z3310,Z682,Z682⟩,⟨Z1386,Z3987,Z1386,Z1386⟩,(R u7 Z1968 7),Z2652⟩,⟨⟨Z884,Z3545,Z884,Z884⟩,⟨Z1522,(R Z4052 u90 90),Z1522,Z1522⟩,(R Z2221 u123 123),Z2757⟩⟩⟩,⟨⟨⟨⟨Z35,Z2792,Z35,Z35⟩,⟨Z933,Z3617,Z933,Z933⟩,⟨Z1552,Z4072,Z1552,Z1552⟩,Z2241⟩,⟨⟨(R u65 Z402 65),Z2896,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u6 Z1069 6),Z3861,(R u6 Z1069 6),(R u6 Z1069 6)⟩,⟨(R u65 Z1682 65),(R Z4136 u45 45),(R u65 Z1682 65),(R u65 Z1682 65)⟩,Z2388⟩,⟨⟨Z569,(R (R Z3259 u123 123) u125 125),Z569,Z569⟩,⟨(R u121 Z1257 121),Z3943,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1842,(R u121 Z2532 121)⟩,⟨⟨Z743,Z3353,Z743,Z743⟩,⟨(R Z1422 u90 90),Z4008,(R Z1422 u90 90),(R Z1422 u90 90)⟩,Z2016,Z2681⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2813,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z976,Z3686,Z976,Z976⟩,⟨Z1578,Z4088,Z1578,Z1578⟩,Z2263⟩,⟨⟨(R Z472 u90 90),(R u58 (R u57 Z2950 57) 58),(R Z472 u90 90),(R Z472 u90 90)⟩,⟨Z1110,Z3884,Z1110,Z1110⟩,⟨Z1742,Z4152,Z1742,Z1742⟩,Z2418⟩,⟨⟨Z612,Z3276,Z612,Z612⟩,⟨(R Z1347 u59 59),Z3959,(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z1892,(R Z2591 u122 122)⟩,⟨⟨Z784,Z3433,Z784,Z784⟩,⟨Z1465,Z4024,Z1465,Z1465⟩,Z2062,Z2697⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2839,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z998,Z3758,Z998,Z998⟩,⟨Z1612,(R Z4104 u45 45),Z1612,Z1612⟩,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z510,(R (R Z3100 u122 122) u123 123),Z510,Z510⟩,⟨(R u71 Z1153 71),Z3910,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1775,Z2448⟩,⟨⟨(R u6 Z651 6),Z3298,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R Z1374 u123 123),Z3975,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u70 Z1941 70),Z2636⟩,⟨⟨(R u65 Z832 65),Z3500,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1488,Z4040,Z1488,Z1488⟩,(R (R Z2191 u41 41) u59 59),Z2738⟩⟩,⟨⟨⟨(R u71 Z313 71),Z2859,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1034,Z3806,Z1034,Z1034⟩,⟨Z1632,Z4120,Z1632,Z1632⟩,Z2361⟩,⟨⟨Z550,(R (R Z3207 u122 122) u125 125),Z550,Z550⟩,⟨Z1190,Z3926,Z1190,Z1190⟩,Z1820,Z2475⟩,⟨⟨(R u7 Z697 7),Z3316,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1390,Z3992,Z1390,Z1390⟩,(R u7 Z1976 7),Z2657⟩,⟨⟨Z898,Z3564,Z898,Z898⟩,⟨(R Z1530 u90 90),(R Z4056 u90 90),(R Z1530 u90 90),(R Z1530 u90 90)⟩,Z2225,Z2765⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2780,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z907,Z3575,Z907,Z907⟩,⟨Z1536,(R Z4061 u90 90),Z1536,Z1536⟩,Z2230⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z2883,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1043,Z3826,Z1043,Z1043⟩,⟨Z1637,Z4125,Z1637,Z1637⟩,Z2367⟩,⟨⟨Z555,(R (R Z3232 u59 59) u61 61),Z555,Z555⟩,⟨Z1198,Z3931,Z1198,Z1198⟩,Z1827,Z2485⟩,⟨⟨(R u71 Z717 71),Z3322,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1395,(R Z3997 u45 45),Z1395,Z1395⟩,(R u71 Z1991 71),Z2664⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2800,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z945,Z3641,Z945,Z945⟩,⟨Z1564,Z4077,Z1564,Z1564⟩,Z2252⟩,⟨⟨Z421,Z2906,Z421,Z421⟩,⟨(R u70 Z1086 70),Z3868,(R u70 Z1086 70),(R u70 Z1086 70)⟩,⟨Z1718,Z4141,Z1718,Z1718⟩,Z2401⟩,⟨⟨Z577,Z3265,Z577,Z577⟩,⟨Z1281,(R Z3948 u90 90),Z1281,Z1281⟩,Z1850,Z2570⟩,⟨⟨Z752,Z3378,Z752,Z752⟩,⟨Z1428,Z4013,Z1428,Z1428⟩,Z2028,Z2686⟩⟩,⟨⟨⟨Z187,Z2820,Z187,Z187⟩,⟨Z982,Z3716,Z982,Z982⟩,⟨Z1584,(R Z4093 u45 45),Z1584,Z1584⟩,Z2268⟩,⟨⟨Z480,(R u58 (R u57 Z2955 57) 58),Z480,Z480⟩,⟨(R u7 Z1122 7),Z3899,(R u7 Z1122 7),(R u7 Z1122 7)⟩,⟨Z1748,Z4157,Z1748,Z1748⟩,Z2424⟩,⟨⟨Z622,Z3281,Z622,Z622⟩,⟨Z1353,Z3964,Z1353,Z1353⟩,Z1905,(R (R Z2615 u49 49) u59 59)⟩,⟨⟨Z791,Z3441,Z791,Z791⟩,⟨(R Z1477 u125 125),Z4029,(R Z1477 u125 125),(R Z1477 u125 125)⟩,Z2156,Z2710⟩⟩,⟨⟨⟨(R u7 Z286 7),Z2845,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1003,Z3763,Z1003,Z1003⟩,⟨Z1618,Z4109,Z1618,Z1618⟩,Z2340⟩,⟨⟨Z521,Z3158,Z521,Z521⟩,⟨Z1167,Z3915,Z1167,Z1167⟩,Z1784,Z2460⟩,⟨⟨(R u70 Z668 70),Z3303,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1379,Z3980,Z1379,Z1379⟩,(R u70 Z1950 70),(R Z2645 u123 123)⟩,⟨⟨Z845,Z3510,Z845,Z845⟩,⟨Z1497,Z4045,Z1497,Z1497⟩,Z2201,(R Z2750 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2784,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z921,Z3591,Z921,Z921⟩,⟨Z1540,Z4065,Z1540,Z1540⟩,Z2234⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z2887,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1053 u69 69),Z3830,(R Z1053 u69 69),(R Z1053 u69 69)⟩,⟨(R u1 Z1644 1),Z4129,(R u1 Z1644 1),(R u1 Z1644 1)⟩,Z2372⟩,⟨⟨Z562,(R Z3236 u59 59),Z562,Z562⟩,⟨Z1207,Z3935,Z1207,Z1207⟩,Z1834,(R u121 Z2519 121)⟩,⟨⟨(R u71 Z726 71),Z3331,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1409,Z4001,Z1409,Z1409⟩,(R u71 Z1999 71),Z2674⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2805,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z950,Z3654,Z950,Z950⟩,⟨Z1569,(R Z4081 u45 45),Z1569,Z1569⟩,Z2256⟩,⟨⟨Z448,Z2910,Z448,Z448⟩,⟨(R u70 Z1095 70),Z3877,(R u70 Z1095 70),(R u70 Z1095 70)⟩,⟨Z1725,Z4145,Z1725,Z1725⟩,Z2410⟩,⟨⟨Z581,Z3269,Z581,Z581⟩,⟨(R Z1290 u25 25),Z3952,(R Z1290 u25 25),(R Z1290 u25 25)⟩,(R Z1875 u5 5),Z2577⟩,⟨⟨Z768,Z3385,Z768,Z768⟩,⟨(R (R Z1454 u25 25) u61 61),Z4017,(R (R Z1454 u25 25) u61 61),(R (R Z1454 u25 25) u61 61)⟩,Z2045,Z2690⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2829,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z988,Z3724,Z988,Z988⟩,⟨Z1589,Z4097,Z1589,Z1589⟩,Z2275⟩,⟨⟨Z490,(R u58 Z3067 58),Z490,Z490⟩,⟨(R u71 Z1139 71),Z3903,(R u71 Z1139 71),(R u71 Z1139 71)⟩,⟨Z1754,Z4161,Z1754,Z1754⟩,Z2430⟩,⟨⟨Z633,Z3291,Z633,Z633⟩,⟨Z1360,Z3968,Z1360,Z1360⟩,(R u6 Z1918 6),(R (R Z2620 u49 49) u59 59)⟩,⟨⟨(R u1 Z804 1),Z3470,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1481,Z4033,Z1481,Z1481⟩,(R Z2165 u105 105),(R Z2723 u49 49)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z2850,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1013,Z3787,Z1013,Z1013⟩,⟨Z1622,Z4113,Z1622,Z1622⟩,Z2345⟩,⟨⟨Z526,(R Z3182 u61 61),Z526,Z526⟩,⟨Z1174,Z3919,Z1174,Z1174⟩,Z1795,Z2465⟩,⟨⟨(R u70 Z676 70),Z3307,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1383,(R Z3984 u90 90),Z1383,Z1383⟩,(R u7 Z1962 7),Z2649⟩,⟨⟨Z872,Z3517,Z872,Z872⟩,⟨Z1511,(R Z4049 u90 90),Z1511,Z1511⟩,(R (R Z2217 u105 105) u123 123),Z2754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2788,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z928,Z3614,Z928,Z928⟩,⟨Z1547,Z4069,Z1547,Z1547⟩,Z2238⟩,⟨⟨(R u1 Z379 1),Z2891,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1057,Z3858,Z1057,Z1057⟩,⟨(R u65 Z1673 65),(R Z4133 u45 45),(R u65 Z1673 65),(R u65 Z1673 65)⟩,Z2381⟩,⟨⟨Z566,Z3247,Z566,Z566⟩,⟨Z1214,Z3940,Z1214,Z1214⟩,Z1839,(R u121 Z2528 121)⟩,⟨⟨(R u71 Z732 71),Z3339,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1419,Z4005,Z1419,Z1419⟩,(R u71 Z2004 71),Z2678⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2809,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z973,Z3661,Z973,Z973⟩,⟨Z1573,Z4085,Z1573,Z1573⟩,Z2260⟩,⟨⟨(R Z468 u90 90),(R u58 (R u57 Z2947 57) 58),(R Z468 u90 90),(R Z468 u90 90)⟩,⟨(R u70 Z1102 70),Z3881,(R u70 Z1102 70),(R u70 Z1102 70)⟩,⟨Z1733,Z4149,Z1733,Z1733⟩,Z2414⟩,⟨⟨Z607,Z3273,Z607,Z607⟩,⟨(R (R Z1344 u25 25) u59 59),Z3956,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,Z1886,Z2586⟩,⟨⟨Z777,Z3425,Z777,Z777⟩,⟨Z1459,Z4021,Z1459,Z1459⟩,Z2059,Z2694⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2836,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z994,Z3754,Z994,Z994⟩,⟨Z1609,Z4101,Z1609,Z1609⟩,Z2317⟩,⟨⟨Z504,Z3097,Z504,Z504⟩,⟨(R u71 Z1148 71),(R Z3907 u90 90),(R u71 Z1148 71),(R u71 Z1148 71)⟩,⟨Z1772,Z4165,Z1772,Z1772⟩,Z2434⟩,⟨⟨(R u6 Z647 6),Z3295,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1371 u123 123),Z3972,(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R u70 Z1935 70),Z2626⟩,⟨⟨(R u65 Z826 65),Z3488,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1485,Z4037,Z1485,Z1485⟩,(R Z2169 u122 122),Z2730⟩⟩,⟨⟨⟨(R u71 Z310 71),Z2856,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1027 u5 5),Z3801,(R Z1027 u5 5),(R Z1027 u5 5)⟩,⟨Z1626,Z4117,Z1626,Z1626⟩,Z2358⟩,⟨⟨Z534,Z3204,Z534,Z534⟩,⟨Z1184,Z3923,Z1184,Z1184⟩,Z1799,Z2471⟩,⟨⟨Z686,Z3311,Z686,Z686⟩,⟨Z1387,Z3989,Z1387,Z1387⟩,(R u7 Z1971 7),Z2653⟩,⟨⟨(R Z892 u90 90),Z3546,(R Z892 u90 90),(R Z892 u90 90)⟩,⟨Z1523,(R Z4053 u90 90),Z1523,Z1523⟩,(R (R Z2222 u105 105) u123 123),Z2758⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2793,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z935,Z3618,Z935,Z935⟩,⟨Z1553,Z4073,Z1553,Z1553⟩,Z2242⟩,⟨⟨(R u65 Z405 65),Z2899,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1073 6),Z3862,(R u6 Z1073 6),(R u6 Z1073 6)⟩,⟨(R u65 Z1685 65),(R Z4137 u45 45),(R u65 Z1685 65),(R u65 Z1685 65)⟩,Z2389⟩,⟨⟨Z573,(R (R Z3260 u123 123) u125 125),Z573,Z573⟩,⟨(R u121 Z1258 121),Z3944,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1846,Z2537⟩,⟨⟨Z745,Z3372,Z745,Z745⟩,⟨(R Z1423 u90 90),Z4009,(R Z1423 u90 90),(R Z1423 u90 90)⟩,Z2019,Z2682⟩⟩,⟨⟨⟨Z141,Z2814,Z141,Z141⟩,⟨Z977,Z3689,Z977,Z977⟩,⟨Z1579,Z4089,Z1579,Z1579⟩,Z2264⟩,⟨⟨(R Z473 u90 90),(R u58 (R u57 Z2951 57) 58),(R Z473 u90 90),(R Z473 u90 90)⟩,⟨(R u7 Z1113 7),Z3885,(R u7 Z1113 7),(R u7 Z1113 7)⟩,⟨Z1743,Z4153,Z1743,Z1743⟩,Z2419⟩,⟨⟨Z613,Z3277,Z613,Z613⟩,⟨(R (R Z1348 u25 25) u59 59),Z3960,(R (R Z1348 u25 25) u59 59),(R (R Z1348 u25 25) u59 59)⟩,Z1895,(R Z2592 u122 122)⟩,⟨⟨Z786,Z3434,Z786,Z786⟩,⟨Z1466,Z4025,Z1466,Z1466⟩,Z2063,Z2698⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2840,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z999,Z3759,Z999,Z999⟩,⟨Z1613,Z4105,Z1613,Z1613⟩,(R Z2326 u125 125)⟩,⟨⟨Z512,(R (R Z3101 u122 122) u123 123),Z512,Z512⟩,⟨(R u71 Z1155 71),Z3911,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1777,Z2453⟩,⟨⟨Z656,Z3299,Z656,Z656⟩,⟨Z1375,Z3976,Z1375,Z1375⟩,(R u70 Z1944 70),Z2639⟩,⟨⟨(R u65 Z834 65),Z3501,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨Z1492,Z4041,Z1492,Z1492⟩,(R (R Z2193 u41 41) u59 59),Z2739⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z2875,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1035,Z3816,Z1035,Z1035⟩,⟨Z1633,Z4121,Z1633,Z1633⟩,Z2362⟩,⟨⟨Z551,(R (R Z3209 u122 122) u125 125),Z551,Z551⟩,⟨Z1191,Z3927,Z1191,Z1191⟩,Z1821,Z2479⟩,⟨⟨(R u7 Z703 7),Z3317,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1391,Z3993,Z1391,Z1391⟩,(R u7 Z1977 7),Z2658⟩,⟨⟨Z900,Z3566,Z900,Z900⟩,⟨(R Z1532 u90 90),(R Z4057 u90 90),(R Z1532 u90 90),(R Z1532 u90 90)⟩,Z2226,Z2766⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z2781,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z913,Z3577,Z913,Z913⟩,⟨Z1537,(R Z4062 u90 90),Z1537,Z1537⟩,Z2231⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z2884,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1045,Z3827,Z1045,Z1045⟩,⟨Z1638,Z4126,Z1638,Z1638⟩,Z2368⟩,⟨⟨Z556,(R (R Z3233 u59 59) u61 61),Z556,Z556⟩,⟨Z1200,Z3932,Z1200,Z1200⟩,Z1828,Z2486⟩,⟨⟨(R u71 Z720 71),Z3324,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1406,(R Z3998 u45 45),Z1406,Z1406⟩,(R u71 Z1993 71),Z2665⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2801,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z947,Z3651,Z947,Z947⟩,⟨Z1565,Z4078,Z1565,Z1565⟩,Z2253⟩,⟨⟨Z424,Z2907,Z424,Z424⟩,⟨(R u70 Z1089 70),Z3874,(R u70 Z1089 70),(R u70 Z1089 70)⟩,⟨Z1721,Z4142,Z1721,Z1721⟩,(R Z2404 u45 45)⟩,⟨⟨Z578,Z3266,Z578,Z578⟩,⟨Z1286,Z3949,Z1286,Z1286⟩,Z1851,Z2571⟩,⟨⟨Z755,Z3380,Z755,Z755⟩,⟨Z1430,Z4014,Z1430,Z1430⟩,Z2033,Z2687⟩⟩,⟨⟨⟨Z188,Z2821,Z188,Z188⟩,⟨Z984,Z3719,Z984,Z984⟩,⟨Z1585,Z4094,Z1585,Z1585⟩,Z2269⟩,⟨⟨Z481,(R u58 (R u57 Z2956 57) 58),Z481,Z481⟩,⟨(R u7 Z1127 7),Z3900,(R u7 Z1127 7),(R u7 Z1127 7)⟩,⟨Z1749,Z4158,Z1749,Z1749⟩,Z2425⟩,⟨⟨Z625,Z3282,Z625,Z625⟩,⟨Z1354,Z3965,Z1354,Z1354⟩,(R u6 Z1909 6),(R (R Z2616 u49 49) u59 59)⟩,⟨⟨Z792,Z3446,Z792,Z792⟩,⟨(R Z1478 u125 125),Z4030,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2158,Z2716⟩⟩,⟨⟨⟨(R u7 Z287 7),Z2846,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1004,Z3764,Z1004,Z1004⟩,⟨Z1619,Z4110,Z1619,Z1619⟩,Z2341⟩,⟨⟨Z522,(R u58 Z3176 58),Z522,Z522⟩,⟨Z1168,Z3916,Z1168,Z1168⟩,Z1786,Z2461⟩,⟨⟨(R u70 Z670 70),Z3304,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1380,Z3981,Z1380,Z1380⟩,(R u70 Z1951 70),(R Z2646 u123 123)⟩,⟨⟨Z860,Z3512,Z860,Z860⟩,⟨Z1506,Z4046,Z1506,Z1506⟩,Z2203,(R Z2751 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2785,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z924,Z3596,Z924,Z924⟩,⟨Z1541,Z4066,Z1541,Z1541⟩,Z2235⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z2888,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1054 u69 69),Z3831,(R Z1054 u69 69),(R Z1054 u69 69)⟩,⟨(R u1 Z1647 1),Z4130,(R u1 Z1647 1),(R u1 Z1647 1)⟩,Z2374⟩,⟨⟨Z563,(R (R Z3237 u59 59) u61 61),Z563,Z563⟩,⟨Z1210,Z3936,Z1210,Z1210⟩,Z1835,(R u121 Z2522 121)⟩,⟨⟨(R u71 Z727 71),Z3333,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1410,Z4002,Z1410,Z1410⟩,(R u71 Z2000 71),Z2675⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2806,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z951,Z3656,Z951,Z951⟩,⟨Z1570,Z4082,Z1570,Z1570⟩,Z2257⟩,⟨⟨Z451,Z2911,Z451,Z451⟩,⟨(R u70 Z1097 70),Z3878,(R u70 Z1097 70),(R u70 Z1097 70)⟩,⟨Z1727,Z4146,Z1727,Z1727⟩,Z2411⟩,⟨⟨Z583,Z3270,Z583,Z583⟩,⟨Z1322,Z3953,Z1322,Z1322⟩,Z1879,Z2579⟩,⟨⟨Z771,Z3386,Z771,Z771⟩,⟨Z1455,Z4018,Z1455,Z1455⟩,Z2048,Z2691⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2833,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z991,Z3742,Z991,Z991⟩,⟨Z1590,Z4098,Z1590,Z1590⟩,Z2304⟩,⟨⟨Z493,(R Z3077 u59 59),Z493,Z493⟩,⟨(R u71 Z1142 71),Z3904,(R u71 Z1142 71),(R u71 Z1142 71)⟩,⟨Z1757,Z4162,Z1757,Z1757⟩,Z2431⟩,⟨⟨(R u6 Z635 6),Z3292,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1362,Z3969,Z1362,Z1362⟩,(R u6 Z1921 6),Z2621⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3472,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,⟨Z1482,Z4034,Z1482,Z1482⟩,(R (R Z2166 u105 105) u122 122),(R Z2724 u61 61)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z2853,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1019,Z3789,Z1019,Z1019⟩,⟨Z1623,(R Z4114 u45 45),Z1623,Z1623⟩,(R Z2354 u45 45)⟩,⟨⟨Z527,Z3198,Z527,Z527⟩,⟨Z1176,Z3920,Z1176,Z1176⟩,Z1796,Z2466⟩,⟨⟨(R u70 Z677 70),Z3308,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1384,Z3985,Z1384,Z1384⟩,(R u7 Z1965 7),Z2650⟩,⟨⟨Z875,Z3519,Z875,Z875⟩,⟨Z1516,(R Z4050 u90 90),Z1516,Z1516⟩,(R (R Z2219 u105 105) u123 123),Z2755⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2790,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z929,Z3615,Z929,Z929⟩,⟨Z1549,Z4070,Z1549,Z1549⟩,Z2239⟩,⟨⟨(R u65 Z396 65),Z2893,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1063 6),Z3859,(R u6 Z1063 6),(R u6 Z1063 6)⟩,⟨(R u65 Z1676 65),(R Z4134 u45 45),(R u65 Z1676 65),(R u65 Z1676 65)⟩,Z2382⟩,⟨⟨Z567,Z3257,Z567,Z567⟩,⟨Z1215,Z3941,Z1215,Z1215⟩,Z1840,(R u121 Z2529 121)⟩,⟨⟨Z735,Z3341,Z735,Z735⟩,⟨Z1420,Z4006,Z1420,Z1420⟩,Z2005,Z2679⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2810,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z974,Z3663,Z974,Z974⟩,⟨Z1575,Z4086,Z1575,Z1575⟩,Z2261⟩,⟨⟨Z469,(R u58 (R u57 Z2948 57) 58),Z469,Z469⟩,⟨(R u70 Z1103 70),Z3882,(R u70 Z1103 70),(R u70 Z1103 70)⟩,⟨Z1736,Z4150,Z1736,Z1736⟩,Z2415⟩,⟨⟨Z609,Z3274,Z609,Z609⟩,⟨(R (R Z1345 u25 25) u59 59),Z3957,(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,Z1889,(R Z2588 u122 122)⟩,⟨⟨Z778,Z3430,Z778,Z778⟩,⟨Z1460,Z4022,Z1460,Z1460⟩,Z2060,Z2695⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2837,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z995,Z3756,Z995,Z995⟩,⟨Z1610,Z4102,Z1610,Z1610⟩,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z506,Z3098,Z506,Z506⟩,⟨(R u71 Z1150 71),(R Z3908 u90 90),(R u71 Z1150 71),(R u71 Z1150 71)⟩,⟨Z1773,Z4166,Z1773,Z1773⟩,Z2435⟩,⟨⟨(R u6 Z648 6),Z3296,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R Z1372 u123 123),Z3973,(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u70 Z1938 70),Z2627⟩,⟨⟨(R u65 Z828 65),Z3491,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1486,Z4038,Z1486,Z1486⟩,Z2170,Z2732⟩⟩,⟨⟨⟨(R u71 Z311 71),Z2857,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1031,Z3803,Z1031,Z1031⟩,⟨Z1628,Z4118,Z1628,Z1628⟩,Z2359⟩,⟨⟨Z536,(R (R Z3205 u122 122) u125 125),Z536,Z536⟩,⟨Z1186,Z3924,Z1186,Z1186⟩,Z1805,Z2472⟩,⟨⟨(R u7 Z694 7),Z3314,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1388,Z3990,Z1388,Z1388⟩,(R u7 Z1973 7),Z2654⟩,⟨⟨(R Z895 u90 90),Z3550,(R Z895 u90 90),(R Z895 u90 90)⟩,⟨(R Z1528 u90 90),(R (R Z4054 u45 45) u90 90),(R Z1528 u90 90),(R Z1528 u90 90)⟩,Z2223,Z2761⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2794,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z937,Z3619,Z937,Z937⟩,⟨Z1561,Z4074,Z1561,Z1561⟩,Z2243⟩,⟨⟨(R u65 Z408 65),Z2900,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u6 Z1074 6),Z3863,(R u6 Z1074 6),(R u6 Z1074 6)⟩,⟨(R Z1687 u105 105),(R Z4138 u45 45),(R Z1687 u105 105),(R Z1687 u105 105)⟩,Z2390⟩,⟨⟨Z574,(R Z3262 u123 123),Z574,Z574⟩,⟨(R u121 Z1260 121),Z3945,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1847,Z2541⟩,⟨⟨Z746,Z3373,Z746,Z746⟩,⟨(R Z1424 u90 90),Z4010,(R Z1424 u90 90),(R Z1424 u90 90)⟩,Z2022,Z2683⟩⟩,⟨⟨⟨Z161,Z2815,Z161,Z161⟩,⟨Z979,Z3690,Z979,Z979⟩,⟨Z1581,Z4090,Z1581,Z1581⟩,Z2265⟩,⟨⟨Z474,(R u58 (R u57 Z2952 57) 58),Z474,Z474⟩,⟨(R u7 Z1116 7),Z3886,(R u7 Z1116 7),(R u7 Z1116 7)⟩,⟨Z1744,Z4154,Z1744,Z1744⟩,Z2420⟩,⟨⟨Z616,Z3278,Z616,Z616⟩,⟨Z1349,(R Z3961 u45 45),Z1349,Z1349⟩,(R Z1900 u69 69),(R Z2593 u122 122)⟩,⟨⟨Z787,Z3436,Z787,Z787⟩,⟨Z1468,Z4026,Z1468,Z1468⟩,Z2117,Z2699⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2841,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1000,Z3760,Z1000,Z1000⟩,⟨Z1614,Z4106,Z1614,Z1614⟩,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z513,(R (R Z3102 u122 122) u123 123),Z513,Z513⟩,⟨(R u71 Z1156 71),Z3912,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1778,Z2456⟩,⟨⟨(R u70 Z661 70),Z3300,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1376,Z3977,Z1376,Z1376⟩,(R u70 Z1946 70),(R Z2641 u123 123)⟩,⟨⟨(R u65 Z835 65),Z3505,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1493,Z4042,Z1493,Z1493⟩,(R (R Z2194 u41 41) u59 59),Z2745⟩⟩,⟨⟨⟨Z315,Z2878,Z315,Z315⟩,⟨Z1037,Z3817,Z1037,Z1037⟩,⟨Z1634,Z4122,Z1634,Z1634⟩,Z2363⟩,⟨⟨Z552,(R Z3210 u122 122),Z552,Z552⟩,⟨Z1193,Z3928,Z1193,Z1193⟩,Z1823,Z2482⟩,⟨⟨(R u7 Z704 7),Z3318,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1392,Z3994,Z1392,Z1392⟩,(R u7 Z1978 7),Z2659⟩,⟨⟨Z902,Z3568,Z902,Z902⟩,⟨(R Z1533 u90 90),(R Z4058 u90 90),(R Z1533 u90 90),(R Z1533 u90 90)⟩,Z2227,Z2768⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2223158 ok2223158)
