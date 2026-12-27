import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2438325 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3211569) (lf 286739) (lf 286739)) (lf 15906250925) (lf 99135754527527676485877768) (lf 62129454227529)) (node (node (lf 84628054252196339615170568) (lf 3359079) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 1499191) (lf 14966972619) (lf 69826572574823)) (node (node (lf 12819112095) (lf 138549740404776) (lf 12819112095) (lf 12819112095)) (lf 104466155389082) (lf 104576584825608357357961290) (lf 8523817079)) (node (node (lf 10847144912193109418018) (lf 125358956118106) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 9371810785588751483038) (lf 141302345490641) (lf 141304224555201))) (node (node (node (lf 630829) (lf 3391803) (lf 630829) (lf 630829)) (lf 11879702695) (lf 8560262138234951729288) (lf 136904835915945)) (node (node (lf 50029725442067) (lf 3424627) (lf 50029725442067) (lf 50029725442067)) (lf 35737953558553) (lf 123709085573321) (lf 140203907735727)) (node (node (lf 106113677910173) (lf 109963377180726) (lf 106113677910173) (lf 106113677910173)) (lf 106115557187765) (lf 6241869853) (lf 16712016057)) (node (node (lf 31338833158153) (lf 139653278580836) (lf 31338833158153) (lf 31338833158153)) (lf 141300197728433) (lf 6778806307) (lf 3285391))) (node (node (node (lf 3422724115) (lf 3227975) (lf 3422724115) (lf 3422724115)) (lf 11216124835161333678124) (lf 5167996997) (lf 16040960203)) (node (node (lf 981886983952629915) (lf 3383707) (lf 981886983952629915) (lf 981886983952629915)) (lf 94300641436780481776779288) (lf 5973368853) (lf 13577312604388730732592)) (node (node (lf 3422871587) (lf 126456320278586) (lf 3422871587) (lf 3422871587)) (lf 9298010295745849426076) (lf 1135030266232520908) (lf 17249050861)) (node (lf 128105521225897) (lf 111063963566275) (lf 15638241477) (lf 3326221))) (node (node (node (lf 99516339626131) (lf 3539285) (lf 99516339626131) (lf 99516339626131)) (lf 3959873587) (lf 15906611405) (lf 13429734148748914294828)) (node (node (lf 12684894365) (lf 131951596797976) (lf 12684894365) (lf 12684894365)) (lf 136901614280857) (lf 8120901657) (lf 1007735)) (node (node (lf 99517145063587) (lf 123158724870216) (lf 99517145063587) (lf 99517145063587)) (lf 106115691405487) (lf 140202833862815) (lf 140754602934462)) (node (lf 837765199746654370) (lf 1026932878649893058) (lf 130857454854310) (lf 3178785)))) (node (node (node (node (lf 1597587) (lf 3473717) (lf 1597587) (lf 1597587)) (lf 8707709976289488486564) (lf 119311039013063) (lf 57731139051561)) (node (node (lf 119307280507029) (lf 3195245) (lf 119307280507029) (lf 119307280507029)) (lf 105015642742935) (lf 16040845519) (lf 69826572574767)) (node (node (lf 14966579355) (lf 105565196386356) (lf 14966579355) (lf 14966579355)) (lf 33539064504365) (lf 122610379350171) (lf 8523800631)) (node (node (lf 100617059377319) (lf 138553095848026) (lf 100617059377319) (lf 100617059377319)) (lf 35738356228129) (lf 141302345474209) (lf 141303419248833))) (node (node (node (lf 1679533) (lf 3309885) (lf 1679533) (lf 1679533)) (lf 12819226795) (lf 1486230763086635074) (lf 132506789388457)) (node (node (lf 10404368998033204142098) (lf 3252619) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 66524279136281) (lf 132505178579145) (lf 17114718415)) (node (node (lf 106113677893785) (lf 125356540198966) (lf 106113677893785) (lf 106113677893785)) (lf 103916399665325) (lf 6510321693) (lf 8389615707)) (node (node (lf 89464347790445215167578120) (lf 139653412798566) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 9445602264933595545760) (lf 1876069) (lf 3449251))) (node (node (node (lf 10403094675) (lf 3162443) (lf 10403094675) (lf 10403094675)) (lf 132504104607919) (lf 6241755205) (lf 15973843114)) (node (node (lf 6241361947) (lf 3506559) (lf 6241361947) (lf 6241361947)) (lf 136901614297269) (lf 5973254165) (lf 141303419347177)) (node (node (lf 11476983971) (lf 139650460008506) (lf 11476983971) (lf 11476983971)) (lf 35738356244511) (lf 1826911) (lf 1153060608667254972)) (node (lf 8560118005452542083208) (lf 5167947843) (lf 1062977070777794724) (lf 3260687))) (node (node (node (lf 98966516727957) (lf 3490139) (lf 98966516727957) (lf 98966516727957)) (lf 1482805) (lf 6376005711) (lf 16175177901)) (node (node (lf 14832607389) (lf 98967321215016) (lf 14832607389) (lf 14832607389)) (lf 136901614182553) (lf 66526426767385) (lf 1007699)) (node (node (lf 125906229469349) (lf 136352864600136) (lf 125906229469349) (lf 125906229469349)) (lf 106115691372703) (lf 1144037465621381278) (lf 141304359002361)) (node (lf 3288703013) (lf 56630151028807) (lf 1908841) (lf 3227941)))) (node (node (node (node (lf 40134926082057) (lf 3408183) (lf 40134926082057) (lf 40134926082057)) (lf 7449485359) (lf 119311039013061) (lf 132506789404901)) (node (node (lf 101715631349897) (lf 3309935) (lf 101715631349897) (lf 101715631349897)) (lf 855785096552431766) (lf 62128917192783) (lf 16175194343)) (node (node (lf 1318945) (lf 125356405981236) (lf 1318945) (lf 1318945)) (lf 68723570860061) (lf 122060556427418) (lf 66528373178424)) (node (node (lf 127005875298467) (lf 131956428636256) (lf 127005875298467) (lf 127005875298467)) (lf 11806208975238511067168) (lf 9445746397716005191888) (lf 9482770506746634698944))) (node (node (node (lf 647215) (lf 3408193) (lf 647215) (lf 647215)) (lf 16040583343) (lf 13758980291) (lf 136905372803241)) (node (node (lf 120407060603027) (lf 3375485) (lf 120407060603027) (lf 120407060603027)) (lf 31339638497305) (lf 1080978823360118984) (lf 9372026984762097385646)) (node (node (lf 864779649745649816) (lf 138550679928886) (lf 864779649745649816) (lf 864779649745649816)) (lf 106115557138605) (lf 8389369885) (lf 8255135803)) (node (node (lf 97318121824421) (lf 138555109113976) (lf 97318121824421) (lf 97318121824421)) (lf 4765294659) (lf 13134568226422340206660) (lf 3383707))) (node (node (node (lf 29138736029715) (lf 3178833) (lf 29138736029715) (lf 29138736029715)) (lf 132504104607913) (lf 13758980293) (lf 1941613)) (node (node (lf 4093878293) (lf 100065759117336) (lf 4093878293) (lf 4093878293)) (lf 101717107875993) (lf 1531274456344330260) (lf 132506789224625)) (node (node (lf 55528894275619) (lf 123158187999296) (lf 55528894275619) (lf 55528894275619)) (lf 69823216705591) (lf 69825498701903) (lf 14093884496544902529086)) (node (lf 32438613270563) (lf 6778593349) (lf 108203214782563847118798918) (lf 3277077))) (node (node (node (lf 100615582834835) (lf 3440993) (lf 100615582834835) (lf 100615582834835)) (lf 33538930286613) (lf 6375989319) (lf 16980484301)) (node (node (lf 6375612447) (lf 109962437656616) (lf 6375612447) (lf 6375612447)) (lf 94905178124558541550665754) (lf 136903761928345) (lf 13651140118577370775602)) (node (node (lf 1026919682631073957) (lf 1835104) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 105015911309487) (lf 53332690051105) (lf 141304358969585)) (node (lf 7315234853) (lf 127007486189767) (lf 57731273498665) (lf 3424553)))) (node (node (node (node (lf 13423018121) (lf 3178809) (lf 13423018121) (lf 13423018121)) (lf 4228243495) (lf 128107668971721) (lf 136905372803303)) (node (node (lf 7969822186296669536392) (lf 3457393) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 31339772813353) (lf 62128917192777) (lf 140203907735783)) (node (node (lf 53330676293661) (lf 138550545711156) (lf 53330676293661) (lf 53330676293661)) (lf 68723839311901) (lf 6510321755) (lf 17249018089)) (node (node (lf 1035927981531652258) (lf 126459138850916) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 106115691389089) (lf 9445746397715736690848) (lf 3195139))) (node (node (node (lf 1695919) (lf 3547567) (lf 1695919) (lf 1695919)) (lf 62125695672361) (lf 14698537163) (lf 9150666052579048063144)) (node (node (lf 120409073901723) (lf 3473789) (lf 120409073901723) (lf 120409073901723)) (lf 66524816023593) (lf 679955) (lf 13577312605488510992464)) (node (node (lf 2617548835) (lf 1523770) (lf 2617548835) (lf 2617548835)) (lf 139101174472861) (lf 139103053766861) (lf 1711436586065559612)) (node (lf 97318121824393) (lf 6644392003) (lf 13134568226422339960868) (lf 3195149))) (node (node (node (lf 3557007381) (lf 3391829) (lf 3557007381) (lf 3557007381)) (lf 3691421747) (lf 14832771277) (lf 68727060930637)) (node (node (lf 10537361557) (lf 119856968712216) (lf 10537361557) (lf 10537361557)) (lf 106115288703129) (lf 8120967257) (lf 8892402629997261095088)) (node (node (lf 55528894341157) (lf 136352327729216) (lf 55528894341157) (lf 55528894341157)) (lf 69823216672799) (lf 123710025195727) (lf 141304358756543)) (node (lf 102816082649251) (lf 125907571876035) (lf 108203214782563847118569510) (lf 3162395))) (node (node (node (lf 100066162573463) (lf 3375461) (lf 100066162573463) (lf 100066162573463)) (lf 11363464594523139899412) (lf 14027448519) (lf 139104396091597)) (node (node (lf 6375596055) (lf 125355600674856) (lf 6375596055) (lf 6375596055)) (lf 104466222637226) (lf 136354006106264) (lf 2072805)) (node (node (lf 56628003266595) (lf 2031736) (lf 56628003266595) (lf 56628003266595)) (lf 140200551866527) (lf 12986944728738600452128) (lf 141304358904001)) (node (lf 12684992683) (lf 126457663250626) (lf 66527500755017) (lf 3244331))))) (node (node (node (node (node (lf 548883) (lf 3375413) (lf 548883) (lf 548883)) (lf 12684992677) (lf 99135754527527676485861384) (lf 62129454227497)) (node (node (lf 84628054252200188107194376) (lf 3408231) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 93696104730989123407855654) (lf 16040714443) (lf 62129856897103)) (node (node (lf 14966595743) (lf 139649252048936) (lf 14966595743) (lf 14966595743)) (lf 1548349) (lf 104576584825608357357961242) (lf 8121147495)) (node (node (lf 96218610196643) (lf 126458467762266) (lf 96218610196643) (lf 96218610196643)) (lf 9371810785588483047582) (lf 123710025113761) (lf 141303956250849))) (node (node (node (lf 147339658756124) (lf 3440955) (lf 147339658756124) (lf 147339658756124)) (lf 12819243183) (lf 8560262142083443769480) (lf 128108608430249)) (node (node (lf 50031738724379) (lf 3473779) (lf 50031738724379) (lf 50031738724379)) (lf 66524816023607) (lf 132505178595529) (lf 17114718439)) (node (node (lf 106113677910169) (lf 1490998) (lf 106113677910169) (lf 106113677910169)) (lf 106115557187757) (lf 68725718605853) (lf 16711884985)) (node (node (lf 57728185999397) (lf 131956831289446) (lf 57728185999397) (lf 57728185999397)) (lf 141300197630113) (lf 6913024067) (lf 3293443))) (node (node (node (lf 5570256915) (lf 3342663) (lf 5570256915) (lf 5570256915)) (lf 132503030849709) (lf 7315497035) (lf 15906463915)) (node (node (lf 1286173) (lf 3408255) (lf 1286173) (lf 1286173)) (lf 106115288719541) (lf 6241804309) (lf 141303419363561)) (node (node (lf 6644129827) (lf 131953878499386) (lf 6644129827) (lf 6644129827)) (lf 9298023808193998979228) (lf 1135030266232520860) (lf 17249050845)) (node (lf 6789194545579406164104) (lf 1613893) (lf 15638241445) (lf 3162383))) (node (node (node (lf 99516339658901) (lf 3359067) (lf 99516339658901) (lf 99516339658901)) (lf 3691405347) (lf 8707854109071898132676) (lf 16175177957)) (node (node (lf 14832378013) (lf 136349643374616) (lf 14832378013) (lf 14832378013)) (lf 106115288604825) (lf 66526963769417) (lf 974947)) (node (node (lf 125905424130211) (lf 125357748158536) (lf 125905424130211) (lf 125905424130211)) (lf 106115691405471) (lf 140202699612367) (lf 1153061708313116862)) (node (lf 1417261) (lf 125358017388738) (lf 1071984270166769830) (lf 3211553)))) (node (node (node (node (lf 1597603) (lf 3506485) (lf 1597603) (lf 1597603)) (lf 1433647) (lf 128107132035271) (lf 66528037642313)) (node (node (lf 88520954929289) (lf 3309933) (lf 88520954929289) (lf 88520954929289)) (lf 104465954168998) (lf 8781650092566125297862) (lf 69826438291535)) (node (node (lf 12819095703) (lf 109963242962996) (lf 12819095703) (lf 12819095703)) (lf 33539064504349) (lf 122610245001371) (lf 7986798647)) (node (node (lf 127005338443943) (lf 139652607492186) (lf 127005338443943) (lf 127005338443943)) (lf 35738222010401) (lf 123709622460577) (lf 9482770506747171700960))) (node (node (node (lf 13691617436) (lf 3277119) (lf 13691617436) (lf 13691617436)) (lf 16040452267) (lf 113813212455107) (lf 136904835899561)) (node (node (lf 102815008792731) (lf 3449251) (lf 102815008792731) (lf 102815008792731)) (lf 35737953542185) (lf 132506252353741) (lf 17114718383)) (node (node (lf 123705863938201) (lf 126456051843126) (lf 123705863938201) (lf 123705863938201)) (lf 103916399665309) (lf 68725987057741) (lf 8389615675)) (node (node (lf 89464347826474012186542088) (lf 136355548954736) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 9445602264933595480224) (lf 59930162520133) (lf 3482023))) (node (node (node (lf 10403111059) (lf 3195211) (lf 10403111059) (lf 10403111059)) (lf 106114751766697) (lf 7315497029) (lf 130857723052202)) (node (node (lf 2214830101) (lf 3539327) (lf 2214830101) (lf 2214830101)) (lf 106115288719529) (lf 1531274456747098180) (lf 141303419347153)) (node (node (lf 93469629776035) (lf 109964048269376) (lf 93469629776035) (lf 93469629776035)) (lf 69823350956091) (lf 53332690034767) (lf 2089087)) (node (lf 8560118009301034123400) (lf 6778560579) (lf 1892455) (lf 3293455))) (node (node (node (lf 1237015) (lf 3318163) (lf 1237015) (lf 1237015)) (lf 33538661834789) (lf 7449747535) (lf 16980484325)) (node (node (lf 1302559) (lf 100066832859176) (lf 1302559) (lf 1302559)) (lf 1531963) (lf 136904298930377) (lf 811091)) (node (node (lf 810742502202319010) (lf 138551887888456) (lf 810742502202319010) (lf 810742502202319010)) (lf 140200686117047) (lf 1144036915530023070) (lf 141304359002353)) (node (lf 4094042157) (lf 1468216364308684866) (lf 62129454243941) (lf 3309861)))) (node (node (node (node (lf 145140366901257) (lf 3424567) (lf 145140366901257) (lf 145140366901257)) (lf 3154468903) (lf 128107132035269) (lf 136904835916005)) (node (node (lf 6789122479188201341064) (lf 3375473) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 104465886920854) (lf 53331750395977) (lf 17114734831)) (node (node (lf 53328528793625) (lf 126455917625396) (lf 53328528793625) (lf 53328528793625)) (lf 35738221977645) (lf 120960977551514) (lf 66528373047352)) (node (node (lf 127005875364007) (lf 136354475212896) (lf 127005875364007) (lf 127005875364007)) (lf 11806208974138999439392) (lf 8302034753247350751392) (lf 9482761497348356702400))) (node (node (node (lf 148439304618014) (lf 3440961) (lf 148439304618014) (lf 148439304618014)) (lf 1450033) (lf 14698520779) (lf 132506789159081)) (node (node (lf 120409073885339) (lf 3391869) (lf 120409073885339) (lf 120409073885339)) (lf 66524279119913) (lf 1080987069898670284) (lf 1974385)) (node (node (lf 1008894837821505688) (lf 139650191573046) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 106115557138589) (lf 123709890977997) (lf 2072701)) (node (node (lf 101716168335525) (lf 139654620758136) (lf 101716168335525) (lf 101716168335525)) (lf 5033730115) (lf 13134568226422340206628) (lf 3211529))) (node (node (node (lf 3556941843) (lf 3211601) (lf 3556941843) (lf 3556941843)) (lf 864788446912544936) (lf 14832738507) (lf 68727060930661)) (node (node (lf 6241361941) (lf 105563317338136) (lf 6241361941) (lf 6241361941)) (lf 136901614297257) (lf 1531274456746983444) (lf 141303419117745)) (node (node (lf 29140078370853) (lf 125357211287616) (lf 29140078370853) (lf 29140078370853)) (lf 69823216705583) (lf 69825498701855) (lf 14093884496544902398014)) (node (lf 1342097980676988962) (lf 6778626117) (lf 108203214782563847118798886) (lf 3227927))) (node (node (node (lf 100615985504407) (lf 3490145) (lf 100615985504407) (lf 100615985504407)) (lf 11363464596172608782372) (lf 7449731143) (lf 16980484269)) (node (node (lf 4228112411) (lf 1376296) (lf 4228112411) (lf 4228112411)) (lf 94905178115550791936065562) (lf 136354476007624) (lf 2072825)) (node (node (lf 1368103) (lf 1867876) (lf 1368103) (lf 1368103)) (lf 105015911309471) (lf 53332690018385) (lf 141304358969569)) (node (lf 7315365933) (lf 127007486173379) (lf 66528037642343) (lf 3457321)))) (node (node (node (node (lf 13423149193) (lf 3227961) (lf 13423149193) (lf 13423149193)) (lf 7449468967) (lf 8560262142083443769540) (lf 132506789404873)) (node (node (lf 7969822190145161576584) (lf 3482023) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 31339772813337) (lf 12396644407632502292552) (lf 132507192058063)) (node (node (lf 53330676293657) (lf 139650057355316) (lf 53330676293657) (lf 53330676293657)) (lf 68723570810925) (lf 68725987057755) (lf 17249018073)) (node (node (lf 1384489) (lf 131956697071716) (lf 1384489) (lf 1384489)) (lf 141300197744825) (lf 9445746396616225063072) (lf 3219847))) (node (node (node (lf 13825851550) (lf 3195205) (lf 13825851550) (lf 13825851550)) (lf 62126769446957) (lf 14698504387) (lf 8855486620552901755048)) (node (node (lf 120409073868947) (lf 3506557) (lf 120409073868947) (lf 120409073868947)) (lf 66524816023577) (lf 6107586627) (lf 13577312605488510992432)) (node (node (lf 2885984291) (lf 119859250413626) (lf 2885984291) (lf 2885984291)) (lf 9298023808194401697964) (lf 139103053766813) (lf 14020088513050138345532)) (node (lf 128104984289447) (lf 13356277955) (lf 15906709733) (lf 3244301))) (node (node (node (lf 10182836931263069331474) (lf 3424597) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 3959857203) (lf 15906513101) (lf 68727060930605)) (node (node (lf 12684861595) (lf 123155503644696) (lf 12684861595) (lf 12684861595)) (lf 136902151184565) (lf 6510288921) (lf 9445818464107209818288)) (node (node (lf 10773132750418941878306) (lf 138551351017536) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 96111964126363120197550110) (lf 140202833862875) (lf 140203773386943)) (node (lf 11745452195) (lf 125907840311491) (lf 131407277777095) (lf 3195163))) (node (node (node (lf 100066162565266) (lf 3391845) (lf 100066162565266) (lf 100066162565266)) (lf 11363464596172608667668) (lf 14966989007) (lf 139104396091565)) (node (node (lf 6375858207) (lf 126455112319016) (lf 6375858207) (lf 6375858207)) (lf 104466222637210) (lf 1794139) (lf 2072757)) (node (node (lf 56628540137507) (lf 2064508) (lf 56628540137507) (lf 56628540137507)) (lf 140200551833775) (lf 12986944728738332016672) (lf 141304358772929)) (node (lf 15906218155) (lf 44535120453701) (lf 66527500754985) (lf 3260715))))) (node (node (node (node (node (lf 141841429446674) (lf 3391797) (lf 141841429446674) (lf 141841429446674)) (lf 15906218149) (lf 119310502125765) (lf 66527500738633)) (node (node (lf 88520954929301) (lf 3424615) (lf 88520954929301) (lf 88520954929301)) (lf 93696104730989123407855638) (lf 14966972615) (lf 62129856897071)) (node (node (lf 10671579287) (lf 100067638165556) (lf 10671579287) (lf 10671579287)) (lf 35738222026805) (lf 104576584816600607743361050) (lf 8121147447)) (node (node (lf 100616656707747) (lf 131956025983066) (lf 100616656707747) (lf 100616656707747)) (lf 9371806279240076607646) (lf 141302345474257) (lf 141303956250817))) (node (node (node (lf 1417373) (lf 3522875) (lf 1417373) (lf 1417373)) (lf 16040468655) (lf 8560262142083443753096) (lf 136905372803301)) (node (node (lf 50031738707987) (lf 3506547) (lf 50031738707987) (lf 50031738707987)) (lf 31339772715033) (lf 132506252353743) (lf 16040911055)) (node (node (lf 123705863954585) (lf 119858981978166) (lf 123705863954585) (lf 123705863954585)) (lf 106115557187741) (lf 6510321741) (lf 1153058409375531192)) (node (node (lf 57728186064937) (lf 136354877866086) (lf 57728186064937) (lf 57728186064937)) (lf 7121298999747529801888) (lf 6913024035) (lf 3326211))) (node (node (node (lf 82814444134824463330082835) (lf 3424585) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 106114751783081) (lf 5436448837) (lf 16040681643)) (node (node (lf 1946378261) (lf 3441023) (lf 1946378261) (lf 1946378261)) (lf 101717107974313) (lf 5570600981) (lf 132507192074417)) (node (node (lf 11208532131) (lf 136351925076026) (lf 11208532131) (lf 11208532131)) (lf 1564735) (lf 1135028616763637916) (lf 141304224653533)) (node (lf 8560118009301034123428) (lf 4899512387) (lf 128108474179749) (lf 3211535))) (node (node (node (lf 85772108734610) (lf 3391835) (lf 85772108734610) (lf 85772108734610)) (lf 3691405331) (lf 1695823) (lf 16980517101)) (node (node (lf 12684861589) (lf 138548666662936) (lf 12684861589) (lf 12684861589)) (lf 136902151184553) (lf 53332287234073) (lf 974931)) (node (node (lf 99517413531813) (lf 126457259802696) (lf 99517413531813) (lf 99517413531813)) (lf 140200686117051) (lf 140202699612319) (lf 1153061708313116862)) (node (lf 3020251173) (lf 125358017413317) (lf 127558852591782) (lf 3277089)))) (node (node (node (node (lf 13020446866) (lf 3522869) (lf 13020446866) (lf 13020446866)) (lf 3288719399) (lf 114912455614601) (lf 66528037642281)) (node (node (lf 119307817394327) (lf 3342701) (lf 119307817394327) (lf 119307817394327)) (lf 104465954168982) (lf 1712209) (lf 69826438291503)) (node (node (lf 14966579351) (lf 1474612) (lf 14966579351) (lf 14966579351)) (lf 68723570860085) (lf 122060556427466) (lf 2039929)) (node (node (lf 127005875314855) (lf 125359358771296) (lf 127005875314855) (lf 127005875314855)) (lf 11806208975238779568176) (lf 141302345441441) (lf 9482770506747171700928))) (node (node (node (lf 385055) (lf 3350935) (lf 385055) (lf 385055)) (lf 12819226791) (lf 120410416455883) (lf 128108474212521)) (node (node (lf 120407194837147) (lf 3187075) (lf 120407194837147) (lf 120407194837147)) (lf 35737953542169) (lf 132506252353737) (lf 140203773452495)) (node (node (lf 123708011454621) (lf 131953610063926) (lf 123708011454621) (lf 123708011454621)) (lf 139100906021045) (lf 68725987057693) (lf 8523833435)) (node (node (lf 89464347826477860678582280) (lf 138554572243056) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 9445602264933327044768) (lf 59930162520101) (lf 3514795))) (node (node (node (lf 84672462880915) (lf 3260747) (lf 84672462880915) (lf 84672462880915)) (lf 132503030833321) (lf 7315628109) (lf 15839346858)) (node (node (lf 4093911069) (lf 92369177608216) (lf 4093911069) (lf 4093911069)) (lf 106115288719513) (lf 1531274456747098132) (lf 132507057660081)) (node (node (lf 1351717) (lf 1572928) (lf 1351717) (lf 1351717)) (lf 69823350956087) (lf 69825498701915) (lf 69826438225983)) (node (lf 8560118009301034107016) (lf 5167980613) (lf 61029808365607) (lf 3326223))) (node (node (node (lf 1252017190694215698) (lf 3375457) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 33538661834773) (lf 5302214727) (lf 15906676941)) (node (node (lf 2214846491) (lf 102265856147496) (lf 2214846491) (lf 2214846491)) (lf 34638576115739) (lf 123709622395033) (lf 811059)) (node (node (lf 1026915284316102818) (lf 139651399532616) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 140200686117039) (lf 1843297) (lf 141304359002337)) (node (lf 7315267629) (lf 113812943986883) (lf 66527500755045) (lf 3227943)))) (node (node (node (node (lf 110512261243017) (lf 3473719) (lf 110512261243017) (lf 110512261243017)) (lf 4228243499) (lf 128107668906181) (lf 128108608659657)) (node (node (lf 7969714099905612644488) (lf 3408241) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1515577) (lf 62127843418185) (lf 16175194319)) (node (node (lf 53330676293663) (lf 131953475846196) (lf 53330676293663) (lf 53330676293663)) (lf 68723839311925) (lf 122060489179290) (lf 545000433077911608)) (node (node (lf 819750800968704162) (lf 138553498501216) (lf 819750800968704162) (lf 819750800968704162)) (lf 106115691421873) (lf 9445746397716005191840) (lf 3162371))) (node (node (node (lf 1433759) (lf 3473729) (lf 1433759) (lf 1433759)) (lf 62125695688745) (lf 120410416439491) (lf 136904835670185)) (node (node (lf 102815008776339) (lf 3416479) (lf 102815008776339) (lf 102815008776339)) (lf 66524279119897) (lf 745555) (lf 62129856913489)) (node (node (lf 1008911880453079196) (lf 105565599039546) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 139101174472885) (lf 139103322218715) (lf 1711436586065690716)) (node (node (lf 92919941079177) (lf 139654889193596) (lf 92919941079177) (lf 92919941079177)) (lf 6644342851) (lf 13134550210374361710628) (lf 3227913))) (node (node (node (lf 29139004497941) (lf 3342673) (lf 29139004497941) (lf 29139004497941)) (lf 1080961229026328744) (lf 15906480331) (lf 62129722662989)) (node (node (lf 6241624093) (lf 109961363914776) (lf 6241624093) (lf 6241624093)) (lf 136901614297241) (lf 1777753) (lf 9445818464107210014928)) (node (node (lf 55528357437477) (lf 126456722931776) (lf 55528357437477) (lf 55528357437477)) (lf 69823216705567) (lf 69825364451407) (lf 115457101795695841518534718)) (node (lf 11611234467) (lf 11953940561512800755778) (lf 108202919607636519910162470) (lf 3408153))) (node (node (node (lf 100615985488019) (lf 3514795) (lf 100615985488019) (lf 100615985488019)) (lf 11363464596172608782356) (lf 7449862223) (lf 132507057823949)) (node (node (lf 6375596059) (lf 119858042454056) (lf 6375596059) (lf 6375596059)) (lf 103916399583387) (lf 123159866572952) (lf 2040037)) (node (node (lf 56628003282983) (lf 1884262) (lf 56628003282983) (lf 56628003282983)) (lf 140200551866551) (lf 12986944728738600517712) (lf 141304358969537)) (node (lf 11879686315) (lf 113263121064130) (lf 62129454243913) (lf 3162411)))) (node (node (node (node (lf 368669) (lf 3277113) (lf 368669) (lf 368669)) (lf 7449600047) (lf 7969930299079227113608) (lf 132506789404841)) (node (node (lf 7969822190145161560200) (lf 3359091) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 66524279136309) (lf 12396716465226540220488) (lf 132507192058031)) (node (node (lf 10625612834976808796184) (lf 102266795671606) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 68723570810909) (lf 53332555816989) (lf 17249018041)) (node (node (lf 26940786663461) (lf 136354743648356) (lf 26940786663461) (lf 26940786663461)) (lf 106115691323553) (lf 6913040483) (lf 3227907))) (node (node (node (lf 1543675923) (lf 3342661) (lf 1543675923) (lf 1543675923)) (lf 62126769446953) (lf 981897982156300482) (lf 9150634525732254580904)) (node (node (lf 837756402579759250) (lf 3539325) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524279021593) (lf 6107586579) (lf 13577312605488510795824)) (node (node (lf 6644080675) (lf 123157785346106) (lf 6644080675) (lf 6644080675)) (lf 9298023808194401697948) (lf 139103322218701) (lf 14020088513050138345532)) (node (lf 128105521160359) (lf 13624713411) (lf 130307766132933) (lf 3260685))) (node (node (node (lf 86321931657363) (lf 3473749) (lf 86321931657363) (lf 86321931657363)) (lf 3557187619) (lf 14832738501) (lf 68726792429645)) (node (node (lf 14832345243) (lf 125354526933016) (lf 14832345243) (lf 14832345243)) (lf 101716973658265) (lf 8120901705) (lf 9445818464106941382832)) (node (node (lf 10773348923201055662114) (lf 139650862661696) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 96114251527134608856825886) (lf 123710025195679) (lf 140754603065566)) (node (lf 12550791339) (lf 125907840344261) (lf 131407143297191) (lf 3244315))) (node (node (node (lf 1253401) (lf 3424613) (lf 1253401) (lf 1253401)) (lf 12148056213) (lf 16040730831) (lf 9298240007367613317292)) (node (node (lf 10805829787) (lf 131952670539816) (lf 10805829787) (lf 10805829787)) (lf 855787295844155546) (lf 51133398278171) (lf 1876149)) (node (node (lf 56628540203047) (lf 2080894) (lf 56628540203047) (lf 56628540203047)) (lf 140200551833759) (lf 12986944727638820388896) (lf 141304224686305)) (node (lf 11879686309) (lf 48933703852103) (lf 57731273269289) (lf 3309867))))) (node (node (node (node (node (lf 1335443) (lf 3424565) (lf 1335443) (lf 1335443)) (lf 15906349229) (lf 128106595147973) (lf 66527500738601)) (node (node (lf 84122774184073) (lf 3457383) (lf 84122774184073) (lf 84122774184073)) (lf 93696104703966975552176150) (lf 16040714439) (lf 69826572574799)) (node (node (lf 12819095707) (lf 102266661453876) (lf 12819095707) (lf 12819095707)) (lf 68723839311931) (lf 122610379350219) (lf 8523800679)) (node (node (lf 127004935774371) (lf 136354072559706) (lf 127004935774371) (lf 127004935774371)) (lf 1581121) (lf 123709890896033) (lf 141303956119745))) (node (node (node (lf 1679517) (lf 3277117) (lf 1679517) (lf 1679517)) (lf 11745452199) (lf 1663051) (lf 132506789388489)) (node (node (lf 10404224882845128286226) (lf 3539315) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 66524279136297) (lf 123709085556937) (lf 16040911023)) (node (node (lf 123708011454623) (lf 123157516910646) (lf 123708011454623) (lf 123708011454623)) (lf 139101174472891) (lf 8389402717) (lf 8523849851)) (node (node (lf 89464347826477860678582308) (lf 138553901154406) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 9445602264933595545776) (lf 13060754226330580041762) (lf 3350935))) (node (node (node (lf 10134659219) (lf 3457353) (lf 10134659219) (lf 10134659219)) (lf 132503030849705) (lf 6241787981) (lf 15973843146)) (node (node (lf 4093878299) (lf 3473791) (lf 4093878299) (lf 4093878299)) (lf 101717107974297) (lf 6241853461) (lf 141303419363537)) (node (node (lf 11476967587) (lf 138550948364346) (lf 11476967587) (lf 11476967587)) (lf 35738356244535) (lf 1135030266232406172) (lf 16980484317)) (node (lf 8560081976655523119240) (lf 55530236715075) (lf 15906676933) (lf 3244303))) (node (node (node (lf 98966516703378) (lf 3440987) (lf 98966516703378) (lf 98966516703378)) (lf 3959840787) (lf 5436465227) (lf 16175177933)) (node (node (lf 14832345237) (lf 139648178307096) (lf 14832345237) (lf 14832345237)) (lf 136902151184537) (lf 66526963769369) (lf 974899)) (node (node (lf 125905692598437) (lf 131954818023496) (lf 125905692598437) (lf 125905692598437)) (lf 106115691372719) (lf 1008928926708908190) (lf 140203706269886)) (node (lf 7315234859) (lf 1630279) (lf 130857387475110) (lf 3178789)))) (node (node (node (node (lf 1122313) (lf 3359031) (lf 1122313) (lf 1122313)) (lf 4228259887) (lf 119310502125705) (lf 66527500509225)) (node (node (lf 119307280507017) (lf 3285391) (lf 119307280507017) (lf 119307280507017)) (lf 101167352037526) (lf 53331750412361) (lf 13503521126143398363182)) (node (node (lf 14966841503) (lf 123157382692916) (lf 14966841503) (lf 14966841503)) (lf 68723570860077) (lf 999920078253801626) (lf 66528373178456)) (node (node (lf 127005338427555) (lf 126458870415456) (lf 127005338427555) (lf 127005338427555)) (lf 11806208975238779568160) (lf 141302345375905) (lf 9482770506747171569856))) (node (node (node (lf 647199) (lf 3375425) (lf 647199) (lf 647199)) (lf 16040452263) (lf 13893214411) (lf 136905372803273)) (node (node (lf 102814874558611) (lf 3219847) (lf 102814874558611) (lf 102814874558611)) (lf 66524816023605) (lf 1008921229322191048) (lf 140203773452463)) (node (node (lf 123708011454617) (lf 136351656640566) (lf 123708011454617) (lf 123708011454617)) (lf 139100906021037) (lf 8389369933) (lf 8523833403)) (node (node (lf 89464347826477860678565896) (lf 139654083887216) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 9445602263833815416992) (lf 59930162274341) (lf 3547567))) (node (node (node (lf 1220629) (lf 3342667) (lf 1220629) (lf 1220629)) (lf 132504104607917) (lf 14027432139) (lf 15973564586)) (node (node (lf 6241394717) (lf 98966247473176) (lf 6241394717) (lf 6241394717)) (lf 136902151184567) (lf 1531272257321074708) (lf 141303419314385)) (node (node (lf 29139809902627) (lf 119859653066816) (lf 29139809902627) (lf 29139809902627)) (lf 69823350956063) (lf 53332690034719) (lf 14093884496544902529118)) (node (lf 1400875) (lf 55530505183301) (lf 65428391780423) (lf 3490067))) (node (node (node (lf 87421443301523) (lf 3408225) (lf 87421443301523) (lf 87421443301523)) (lf 29140480991253) (lf 7449731147) (lf 15906676909)) (node (node (lf 4228128799) (lf 105564391079976) (lf 4228128799) (lf 4228128799)) (lf 94905178124558541550665770) (lf 136904298930329) (lf 679987)) (node (node (lf 1026919682631049378) (lf 1785946) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 140200686117023) (lf 53332690051153) (lf 141304359002305)) (node (lf 4094009381) (lf 127007083520195) (lf 57731273498697) (lf 3408169)))) (node (node (node (node (lf 11275534473) (lf 3522871) (lf 11275534473) (lf 11275534473)) (lf 7449468971) (lf 128106595131529) (lf 128108608659625)) (node (node (lf 7969822190145161576596) (lf 3441009) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 35737953558581) (lf 62128917192781) (lf 16175194287)) (node (node (lf 35736342732825) (lf 136351522422836) (lf 35736342732825) (lf 35736342732825)) (lf 68723839311917) (lf 1810525) (lf 66527433523256)) (node (node (lf 1035923583082487970) (lf 139653010145376) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 106115691389105) (lf 9445746397716005126304) (lf 3187075))) (node (node (node (lf 1695903) (lf 3522881) (lf 1695903) (lf 1695903)) (lf 62126769446959) (lf 13893198019) (lf 9150666052579048063176)) (node (node (lf 120407194820755) (lf 3441021) (lf 120407194820755) (lf 120407194820755)) (lf 35737953443865) (lf 680003) (lf 62129856913457)) (node (node (lf 1335331) (lf 109963645616186) (lf 1335331) (lf 1335331)) (lf 139101174472877) (lf 123709890977949) (lf 1711436586065690684)) (node (lf 101716705222823) (lf 5033746499) (lf 13134568224772871192612) (lf 3178765))) (node (node (node (lf 3556974613) (lf 3375445) (lf 3556974613) (lf 3556974613)) (lf 1080969475564880044) (lf 14027432133) (lf 62129722662957)) (node (node (lf 10805813403) (lf 1245208) (lf 10805813403) (lf 10805813403)) (lf 106115288703145) (lf 6510288969) (lf 9445818464107210014896)) (node (node (lf 55528894308389) (lf 131954281152576) (lf 55528894308389) (lf 55528894308389)) (lf 69823216672815) (lf 69825364451359) (lf 141304358887615)) (node (lf 12550774955) (lf 112713432342723) (lf 108203214755541699262988326) (lf 3490073))) (node (node (node (lf 86871620378770) (lf 3162467) (lf 86871620378770) (lf 86871620378770)) (lf 11363446580124630417428) (lf 14027448523) (lf 132507057823917)) (node (node (lf 4228112407) (lf 123156577386536) (lf 4228112407) (lf 4228112407)) (lf 105015911211163) (lf 136354476007576) (lf 2039989)) (node (node (lf 56628540153895) (lf 1966192) (lf 56628540153895) (lf 56628540153895)) (lf 140200551866543) (lf 12986944728738600517664) (lf 141304358904033)) (node (lf 11611234469) (lf 126457663258823) (lf 62129454243881) (lf 3195179)))) (node (node (node (node (lf 630813) (lf 3359035) (lf 630813) (lf 630813)) (lf 11879702699) (lf 8560226109437932765320) (lf 136904835915977)) (node (node (lf 1269787) (lf 3391859) (lf 1269787) (lf 1269787)) (lf 35737953558569) (lf 114912858317001) (lf 140203907735759)) (node (node (lf 10625756950164884652056) (lf 105565330604086) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 95507501207548606221221916) (lf 8389369947) (lf 16712016089)) (node (node (lf 31339370061861) (lf 138553766936676) (lf 31339370061861) (lf 31339370061861)) (lf 106115557105825) (lf 6778806339) (lf 3260675))) (node (node (node (lf 1812111379) (lf 3211591) (lf 1812111379) (lf 1812111379)) (lf 11215908654132681343016) (lf 5436448843) (lf 9150666052578913616040)) (node (node (lf 981871590655615122) (lf 3359103) (lf 981871590655615122) (lf 981871590655615122)) (lf 94298575369917379513745432) (lf 5973368901) (lf 13577312605488242360368)) (node (node (lf 2886000675) (lf 125356808634426) (lf 2886000675) (lf 2886000675)) (lf 9298023808194401632412) (lf 139103322218653) (lf 1711436585126035516)) (node (lf 101716705222793) (lf 13624729795) (lf 130307766132901) (lf 3293453))) (node (node (node (lf 99516071190675) (lf 3490133) (lf 99516071190675) (lf 99516071190675)) (lf 3557187603) (lf 15906480325) (lf 68726792429613)) (node (node (lf 10805813397) (lf 126454038577176) (lf 10805813397) (lf 10805813397)) (lf 136901614280873) (lf 5973286937) (lf 9445818463007429755056)) (node (node (lf 95119098552483) (lf 1638472) (lf 95119098552483) (lf 95119098552483)) (lf 106115691405495) (lf 140202833862863) (lf 140754603065534)) (node (lf 12550758563) (lf 112163609419970) (lf 130857454854342) (lf 3277083))) (node (node (node (lf 48930482233365) (lf 3457381) (lf 48930482233365) (lf 48930482233365)) (lf 846777897163456660) (lf 13893198023) (lf 1957999)) (node (node (lf 10805829783) (lf 136350717116456) (lf 10805829783) (lf 10805829783)) (lf 103366643761306) (lf 52232909905947) (lf 138555109966004)) (node (node (lf 10846928735012546469922) (lf 123159932829786) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 7084410014100092207262) (lf 123710025179297) (lf 141304224686273)) (node (lf 12685025453) (lf 57729796874309) (lf 66528037642341) (lf 3178801))))))
set_option maxRecDepth 524288 in
private def p2438325 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2d76491870912f92d6e382892290e322dc438852d0e7203342bb4b5987ea11e424386d88a7f14f429f802a96af0da4039828c96ab116c25748918b3a22425a9c29f04c22d461a38282913f227c3784b4f8d420ddc3af4b4d89ae12d457c4b4b86fa1d825a4c25b04b2247251bc157146e2c623e1c8ad0f8528de51b82729533174454c85b0968f096c139487f899621fc2da4b458ed21d725a1c8b70e792d0639387348d8308f43604b3f8bd616c259ec65307a21cd453e84ca90b722ac42d487d915621f259dcb3b118d2c9612c8add052e2cf253dc7270ca629ec5928734908b22ac4224b3d916e204c14248179072205a59dc8870ba12c3e3818b0e96731a8c3ae49f58b3a194c4fa4b3787a2134a549c76b15252cd633f864689d313a438b489b918e1afc44cc89b11312cce30584dd0e1d2cc61a58750965f189c36f47c78f8e00ca596c44108512cae33f86da90e721d44394b298e560c3439c4a4b8546292a530c72b14c12c9e1ba875e964b28ac4584b239182224a590ca9f0e712c7e54f874e963b15dc39c8b1b916621ba58cc157144d2c5e26c870e962b17fc3874b138cfe1d3a588c19d0d752c3e26c89c8961b136c57d4b0b80ae09da584c1770ba52c1e26b84990ae92c161418b03918a204e4558812910b22ac4424b0182ae09cc51b8a2895ff232452084ca95fb138415d871295f7046c2bb4af987a2132a57bc67f0db12bd633f875c906f06442f347af8f5e20da579c73d0f531ea443e4af189321b02577c7030bda1c3a576c3cf0b611e6645787988f731ee40194aeb80aa09d2574c305071d2b9e157825b060a09ca3dbc7b700452b961b58ae3831a2b3a570c057099927d61e885b08f2f1e5c4fa4adf86d60eb256ec3150e712b6e02b827491230f442d8887f09951a3e019868f0f9621ac4484ad98dc6055c56b8a370b652b5e373805702ae0ac413b433d877a11441f1433b867a009419d4ad58b3a1a444d24a8389562a0a569c2cb148706340e543398672290a568c69d031e1782567c2cb05152b363ae876106de2872565c45d07bd2b264af84eb12e12b1e22e83e2958b1a7436e4ac392e617ac4ba4083856200440414ac19582259430488fa958317bc2f888f08a7314ec29c4abf890611dc36e476586da1a843b24abd8d3e128c36e4abb86d61d8255cc2e3025e026a55bc4ed0b312ad61f885de9567186c2f04ab18e5a2a6a557c6df044a1b52423c89b108d2ab62f4871095571c143884aa98e0617b43884aa78c0e1c42552c1730bc12a8e306871095431cd454fca3511612a763498a1a95371c241a68752953328ac43c435b80660d6c415c7c9111e20aa54bc2b50e252a56380870e95271a643ae487b88d221ea548c2d714c5292616b8a48951f17a42ef47cd8552292a3d3c0330f4e1f32546c30d05e1216642c88b510dd2a2e05d83008ceb19d40154a898e021c42543c7070d161d3a3f8c8ab0fe12a1653f8738950719d436f467b8cf219ea540c36b149929fe3d4880694fb1ea442d4a7b8d0229e62ce85d094ef16742eb4a7586be0a32539c18d0bc129c61ba82fa94df1ab43ae4a6d8e021c4a535c4670851217e116803a8f5b217c39c87ad117529a6402883090f711ac3a74805916a20123f9c8b510f519ee33d802a8faf21d43eb47ab8fe61eac1c8482f86060bea407c80f118220ba3ecc8ad0fb1299e087838294cb1d4c23a87508fb722bc3ed48bf8ca617ac51347b190061ec445f875294c709441d64835865a0bea3d5c7ab10692986183873894bf1eac3f94a5d8de2200c460889c94b70c9c17d4a5990061ec445f874e94af1a643af48b3916a22ca52ac18d051d294e4f5880294a30d944f24a4f8a9a1d4a526c2c30519292e3828712949309441d74a4788761452406c7af1019291640187b1117e1d42521c337005529063d6885e947f133c43fc87f1136217251ec2771477217c43a880a947322d442c4a379412202251ac8c1117d28ce28d87389463202c517c7ad10be133a3f6c8a90fd92106177881f8f62207a3fdc8a910811e863ef87a10ff6074a516c25b061a09ca515c8c1110128a61e885b4944f16742d94a1d890e2872512c6af090e00ea511c1df0c9d2886348864e943f1c043a84a1d846200ea50dc7710eb9286622a8512942f1a7c50ac76b0eb9284e46d8057121d221e44d8886942302ac17d4a0f801a283605d851094170d8c17d4a098f5621fa503c17705052816230864694070abc3884a018ed627fe349875e93db00140ac89ec8a7314e401549fd86ee0c024fdc6490c9e081c22a802a8ce719cc32449f9886600aa4fbc6ab0f8b1aa401d47b98f8a1e6e011879b0f7127d63ca800493e710ec32649f180a601644f7c00513db008c3ca88ad0f6d27ae460880e9093212445688508ce719cc338802a93d310e44f3c5630a19279619082fa93c71c241a8875093c3194c4efc3150e6d277621a83c093b71d0c3b049d9800a00cc3cc88af0f89275e3e280328f531ea445b49d5877a191a4e9c5f30e061c424e8c18d0bc9273e2ff8710939b00540e449cb93721c4a4e4c5f30e1d271e48985f312292716157891e9387247c15c88ea938325c4271895e937f26f448f82af120926f614e82a3121126ee4dd899d134a17ac4d549bb937626642f9899a937717b42ff89a2937325e44dbc4d912e1) (q (ReplayFast.packedGroup 6 0x275c3ed8c2b0152016413c84cd029e30ca615c4b900a613321e4c527165222dc42d88bb10e622c451a880704b60c345a38c23180209d40a78053079116e61758bef160230ac2dc8970987f13c430f872497d71bd44c64a6b8c5e1c922dcc8f3187e0a542938b2914d6132626a88b7100e21f4458825b061a30e40ab872504f217a402c8053098213243e485b90b42167c32f865d13dd29ae61f82b1052a149c594830d11ae22c451a88bb10e6309c45b880710b621f41a9835504b630e40ab8beb04f2014c45b887d12be275c2788c370e4a1f2c2f48a6a987f149c59488b7100e229461c4c3d8dea237261cc6f512e530ae4798c2b13260acc4e54c2b985630e261dc5770e9e15d4088846b07520eb43e181ff0fc20d04061811c9873149c59488bb10e622c451a88b7100e216c1a9835504b60c345a38c23180209d40a7805313720f261e48c278aa2309a1e4c7c313ae1edc1e48798986f16842cf8798986b189c36b4c33896e12e43cc4c3189b62a5a617c14903c130b64ae8347126530ae15989789853027c2884beb87a2182426586eb14510f2625b83c90995086e142821b17d601b2613c87b0ae930960ea86489847096c185805904e9308608183aa8fef1f6c3fb81d305e600fc0544c0982ae167458c868d1811307e08e8578983b055c2dc4c1b8d22177a60ccc151365305e29485250f35300612d8c00982b0acc609c4d90e25304613b8a6b8dd613142da4a53876a0f5251eca5311411ec602b8a3d15c100161dc87b10b421e6400287e3109e04742bc843f14d5303e25b84b90f2d2b8626d8ae0981b015c46644bd897a1e72605c2b3154d30262da89d708961e6a603c60f12c5301625d8864980704742be4493892615d2600c30917ff054c1394bfd90e615d25fdc23d05560e325fcc48707e92fde33f86d497eb184c2ef4bf386aa0d4c3dc4bf1814a27ba426c7df109a10a25f7cbe5137225e44798bd51219203e11e880e97db1cbc398898a97d71f4c3e34be9975e21944614be7823a1e943f24be58de625ea5f1c3d309952f86351897497bb167c5ee4bdf8fc204723d8c34b0f6222825eec5a113b12f6e425842897b32f6415c82af11d12f6647782b312112f5e5eb82a7056624125ebc8e9053a23aa5eac2b30e25228618288a097a725f44b8854d12dd2f461308282979f264c28d8986979b11ec242842297970d1c183838c9793077c5b24bc792e6181c47941138226125e24b84910f71104620884150db12f165e288eb057a23425e2c2a9054e23325e1c70f0e021c144994bc1831e179a5dfcb930c8d2ef601c84810c9e07ec0f04bbb8c36177a5dcc48509020f0203cc10d00f12ede24283f8976b0d2c1a8891e9767042405e4baf8e120d443a946c38d861b243234b018e561c9c4a44a5b821a01da455c8ab12f128de086807a9277180c306899c9183263427388dc915722ac4b848b58e521cac49d48af84aa0804456c1f50c9122ae27388d691530c343958653114a29fc39b48a78c8e07ec33e416b828e05aa452c1571459228e49482d511b9228612d889f8556055c139489d868e0a7c1c6488f88760f020fdc64703f6193a407c70b101d222608d82b7072505ae0fb816a901f09841a3829f02ee0a0c407838c82ab055451348778be228da435c35f14b520b610f8bae804720b40114005905a0012019c86b00651e8e43587a28f7b223c3de47a5911e1e923cfc88f0f3d2136447884c8f3b22a43ce481b9152206a3f4c8a90fd11f4e45487d28f6b22a43da4875915e2222425c8af10951fde45787f68b4f22b42d347f5915a1fd23e5c8ab0f95219645a889e90c722d44324821916a20823e4c8c10f9120e64608862904b20e4412404590ea0112434c87510d11bc645386f08f9f229437847cb91421bc23e4c89d0de11f0645186f08b4f21dc2d340458f9e0112019c7cb00651ef63e4803280471f0401147bb8f76008a3d2c7bd004500163d280048f471e8c002479f8f3e00123cec79d000929ee2f58a7a86bb1a041ae4a998c122c024fac59d153122462f788909397272c4c945f58bea27d25c5c7091715036617480d896c717ac5b14b7785d22dda5abc2cd16ad2c662f88b188ecb1de43b249e38e5e278a5d8c72713bd2df63938a1e8fcf07dc5be47958b3a168c2d2800502ba1e5445687e6975f07d412b4bad81d2151c5d5c02906852ea600a809a974f165c2c8812f09f12e9621c86469747122423d86dc97430fec35c4b9f88721a943234b9d802a108a5cdc01501392e6613988079156201a5cbc0d707512e5608482fa9727199c334802a9723075c17c47c38f8600ca5c7c55b0ec12e36296831d0e71086e10e821b05052e2e1ac8b898aa61d4a5c3c0d304e91efe011886b0f7d2e1607385928b17162c36f445b8dae116c36e4b8382060eb25b4cb690d712e0609683aa96ff1c9c39b47998f32001241dc8af1075036631a84f10e49012602480d900cd2df60a3816e96f700540494b7982920be25bbc01509e2026a5bac7290a361cd25b9c015084920ae35187668d0726e4387435d8d061a14019882b06b92dc607e80d702652c8e3298b6a91032c8c4404b6f8c6a1c925b6c789095a1b725b5c6bb16d31cdc5b3c8b311292d9618082f901b627ea33ac6770ce92d8e2ce87070d02174a5b0c18d05152d7e130835105e1) (ReplayFast.packedGroup 6 0x2684452880d117a2cea1dac903042e1bd44d9430998962ca2176c8730af1085e60a899683a300744da86f3003a240c60c899683470464069857680db00f4036411f8fc2047a0d0c14303a5067e4038274803b00744b8418182ae210461b401d803a23ca0a9c8b31021007660f8bef000a00743978c57061a054c2a985510a4e2ca44588a350ea2096c458881f05de085c17888b7100e00cc3de89d70ffa1f7c62084b9186602a40a78c4482a71cbc5ef411d94fe2ca200ec34b003a2532010c2b115b500763c2801d18de149c2a6897704b60c3459488b7100e22c440f88b91132216c3a6855106a60d5439784730f8e1f6c010811d00a6016405482f302a6196c11c81d10d7a30cc3ce85730f960ed4265415384b62ca4458881f0e5e0c341aa80590aa211cc3ed854d00a602a417983530f7a1f9445b88bb10e60d2c2dc8bdd028613043e5411d84f2068c0cf814f02ae30cc26685730d7e31c2010c25b061a15343978a2d04ea30046118c66803f29fc13a401d98de2cec3fb801d0a361cbc4588a350e9e096c45b88bb10e620e41a5835306aa12d428e82ed0f9614044e58c73077200845ed8472803b2cec45d88730e5e22c451a874f103e22dc40387f106960d4c1a88355061a096c00f801d0042054c18485270f42014c26b811d08e61e9c3e38c530fb621543da87ed0af202a4009849d05e61a0411c86b503a206040d4411d8d0e25da00fcb3b117621cc39788b1146a1d3c12d830d116e201c422885b0a4e047400f805904f2068c0d0814f02ae10042bd8c7308e515ee42d883b18661f2c52984d088031cbc26b8401099a30cc239411d8e5e1d3c12d830d100e0d2c1a983550af6272c0ab827900a613043e58c370fc611cc08e846b0af115ee2bd8c530aed272e6398c1718e11fde59d872f116228d43a7825b061a22dc4038839103e0d4c1aa88a5145a09d4600814f0fee146c4e547f7861a096c403827500b21cbc3a7825b061a0d4c1aa8c730fee11ca639c68718e31bd44cd4c6f861a096c1588b3b116e31b64038ada9677149c59443e98d160fa459d8a8698d7000401f830903a531a611c865b0d75319e0a785b898cb2ca458d857498c71efc0ab8c619116198260fcbe517dd305e4eb87bd182e1f9460f4c5f8c8e1d142864c5d907221b262dc34b17f70c145fd4c4786961d4a184c25b0612311a62acc550a19316615988f28a3b1474051850298ab04242894c1f892e307a627c5df12e9310e4108830970f096c1858b86987711343cd4aeb84b60c2c5754bef91e626e45f74c03839e19225f7cbd512f12f7624b8c02800b0014486484f861e1cdc0f382ee88e70d541a989d6880321ec239840082ab197c0aa42ed916e22c441c85030a020294176846f17ba1f2a264c44f095d0f26183811b071d00164be84c905d62fbc58087330792001447b88f50a36315c594834506aa0d441a9834b116e22c445d88ef10b620e451a88730a9a1d3c14a84b515c2140461d846f09b21f0c40c82c0800b13241758bef16020014621897f17a61d4c28f884e98870bac5808bd317bf149c62a484f953e2ca2002c3c90566132412d82eb17de2c041aa8353000a25fc4c98bd30a3e12d459488b711621f2c41c8a350a02140c3a7846f014a275c61b8bea800b0f2415882ab056613245f782eb1602213c2938b29116e22c445d883910e625bc2a6835504b612d43e585010a06028c05286f5000a25ca427c35306aa096c4c38bcf096a153459488b7116222ec3e58839146a21cc28085030e9e11bc1dc80a30f4e1ef442787e50852047421f85788793132412d8bef061a0bac58083c911ee23d428d854d18ae2ca41aa8353116e22c44038839146a2d1c13a874f139712d402987cb0a0204f462743c989922fbc1e4897f1396147c5948c43116d0f2626482eb17de2c041e447a1984e15dc3e180cb17bd0f2612d830d0792315c2938b291162207c51a82ef0ea21d4c53282170aa61e8262bc51b0a9a31565948a9f0ea50f261e4834b06a60d5412d830d0a4e2ca445b88b11176201c41c8a3510e6308c6008275114a015c628854d096a1d3c28087cb08de0ee462a84290046213a62ac43f0af2314e08e87e18f861f82628c6f513010f261a9835504b60c3429383c91652136445b88b1130e201c41c8a350a9a12d45a382750e9e14043e5814f00a6313e23783b913b1313610a81d2989722ec4398576892714ac24941e5827607940e94c498e9e2a1c33f89a50c361b5c2f086490442093c0c881e0988f054c13c457b8aa2309c43d852b17ce15ea2dcc35306aa096c18685510fee275a264c97d17de0bac58085b9099225c2621c807114a2faa620c25b116e22c440387cb103e0bc4177814303a600740a980a91083014c13c47a184b60c343de87c30fbe1e8459487370a5e14c43db8c0103ce210440147a184b622dc4588807103e310c17844c984b60c342938b291162207c51a82f105de1d443a982170aa6310462388f3116e13ec18687a1052a13223d0c217100e1e82623c527165222c451a87530aa2154c3a8830d04b6207c177821705e222dc403885b09f630ac3de89d70fbe02a402c8279099a04ec6194c4580b209e23d0cb471802310c0a787a0988315442a988f309f626e46204c4384b6308c13a8053015131062938b29116e201c42d825b061a))) (q (ReplayFast.packedGroup 6 0x16742f587070d02056c3a780fb0ba227d453d8883110a11243f988b3112e289c39b86b901aa07bc011887b0ade21541e8849a81f71a04383872702b61d44107874f0bd6167432980fb112e225443e88b3144e16c439a8737089203540f781aa81f71c9c340870702b61d3c23881eb0ea2083c07d85eb0b3a194c35c87c30f4e2144421820d0b62282445c8735088e15bc24d420d88e20ec41f5415b8d0217ac2ce87270ca6231446188c710fa22144598899144e16c45b182390e6a1cdc35d81ef0272112410680d50f361efc40087eb047e2ec40ad41eb8d021c1c2f5859d0e4e194c0f5874f118a231c43e8899174216c20f5c1eb0d021c1c2f5859d0e4e194c44b8895112621f44598a35144e16c439a87370ea207bc1e780d5041e06ae3cd81aa83d71a0438385eb0b3a1c9c32986b90d7612541fd85b110f2282451a88b90ea21cd439b820f035603540f5879a841f1a042f586530432083c5b188810d750746186851f04ea28ec26641ab88e2060607d89d680a3014412f8274827f18b400a8420810707440a7800505d60604399808306761e241a883450356085c605813f125d085e0d5814f000a0bac0c0873301060cec3c48351068a24a409fc13f076a085a09fc1ab0302053c09f80048357053c00282eb03021ccc041833b0f120d441a281ab066e24bc1da88e2866f06ac0a7800505d60604399808306761e241a883450aa6006c1cf8921066e23522a9c14f000a0bac399833b0f121cbc25686270b0e22c451a88d7025e166c2cc80e90a920d043a7867717ed0ff6097809c866f0b3409783ad013a07fc0728340846b15545434083829e001404181ab06960d441a287b5066d06ae09e8978810706041a58351068a053c0028083027e06ac60583368357254c3c48234827f0c341a5835306a21acc397825b05d604f4010892f12b22674401880d027e1e2451a88bd095a2ca439b85170a5e14c4328865f0b222fcc2a48c4881070d2c1a88345029e001404181ab066f25643c483fc83570d2c1a88345029e00140d5839f12961e2419b439f85660e7a0d5c34b129a06041a88345029e00143c481ab0aa6248a2c3c005029e1e242568b290a2e166c09781ab802e06aa041c181061a0d2c1a2814f04b6001403e813d00ae00844ac880b101a005c3c487d7117a2ca428b851f130e06ac4b484df010604441d5859b0b2a092425284c18aba00ea10bc8e3181623720d7c6910bc106ae3c4872f095a189c21285c707ba1b5436f867f049e00ac096859b0b32145c2a48b1f165104fe158830d0e5e096c4048803101a297c40f88bd16521cdc22684c112d2267400881570c12197c0d581af042e1ffc40087f50f36032409f82f289832a9c1cf896287fb24bc2a988e2873f183c54443379242154c46a418197ca06040e8c7b512f106061a58351068a053c397825b000a07444d889590efa060418183390a7a12ac33c85910b3615241cf812f0db6238c33f8a59004106063be892f0aa6238c15880570df206044ce85350e8e14fc0ab8987049e09dc25a83ab1006161c3e48ad50db507461a58351068a0bac0e8813d066e24c44ad88e50f120ed609782cd075a07fc1a080e901ca166c04e84ad00350cde159813d154e0d2c37c877d12a6237419b8339025e14fc185c4ab0b350746159834b06a20d14553813d03a21df437c823592a624a42a988dc83031df43a4867b025a0602109c4b50a050746498895b11ca1e242a941a5849e1b6a0c0c3ab0d9a166a0a7c02f11e5050e2ff88f8827b138454b4031827a0572017c3b5000a08d4017897700620c34397825b1872055c30186530e6e22dc458887d100e207c51a85b305e215e453280f50302275a018c02f0e9a25dc397856d00621ef445b88b9116221f44038899146a30e40ab86030ca60c2c2608c69034a30743cd887b07a2214c24d4031915230e2017c30d0e5e096c2b689770fc61d4c46288c310b6201c44288b310422ca439b830f05de0bc432c865301921e943df879b0f6e1f7c3fe88530a3e00bc01881d3181e00b434482130f9602a400180530b4e17dc2ec81d109360fec1fe84ce8063201c0a7814304f2130c3e5402f805e00c463580a88fc725dc3de872f116228d43a7868704b60c3445b880710fa0d4c1aa89d71872055c3018653030216ca3f0c5a30f951ef6397830d0e6e1af63298c38834b1ae40d286bc8f6b13545ea47b38f7e318211ac23512ed1e86459851f16511afe45888390a01195641288bc8b7329043e74473855a2b6a0e8c72f13ae11cc0e8457b877e11fc1fa43b597ca0ed447945798e5e0d4c34487508aa704bc16683a8808b12d412d8053014a01121dac3b5046b08d44bc451d80462152185c25b06163112260c3d30caa30721dac9ab076a26b2200c2b3055625621f0c8a113010ed61598aa70df2266a09fc13f03a508d61598aa283a31a2411a81d0861f0c3c1c8c65b0e6d08e65b186531622289a002c0051219085e12081ed061e1cda0e8c89b0ea106a615b811b0721004e1de845107c1001600282eb04b6007448181d116020c3410b89b308020aac158895d0f0a26bc1da89a102ae180c3298737116e22e443e87f1100e226458c8c1d0b6609e44d4859f0b420f441e9818100b2014c4b687b30f3a187c00987bb18d208e433f8aa5035110064818997076a) (q (ReplayFast.packedGroup 6 0x1bcc37b870d0cfe32fc660828b12522414493892d196600ec48f85eb0ca6323c52f82251102248447588d1198700540e54cc1845e00ea65fc97b124624344b8894d051a01cc65dc88111ad224638586f50de61bdc3af876112e6248c4bd890d197608bc65e803b021a0a3416982d511e6224446b4cbd8ca61a4c4bb4cbb8e16248c3b0875f0526043456cc6ab007522462f88ad881ef194c07b408384d2020a374c5ef0dd100be0cd802e8a8717bc44841d1896a07420a7c74b029d0076134801c89cf139c65d45418a82009c2a140838336020a374c59d0dd1085e30082168b0f0aac2c3402f8e9600ba647c601191d074612d81d0829f09a40a7484f8e56213a00ec74b00390f6e21583da904b096c4124cbb85761c5a623c72f188d1f8e38487e28ddb0aac3764881855a2202189c2ab06250c3e395830e977b12245de4ca98e5632a20aac5f102a92bb634e8aec846b1cb411a4baf8e5e2eba5afc72f16bd32e635185e68fe30b2c3f841a183ce0682617c227185d2fce0a38bf2996f0f0c20d4cb587860054210847908492ad655a803a944b06343108a73144a179251fc04b147d32ce49886f3125d32c61a88bd0995f0dd414547f78e021fda656c72b061a214a655c057053609d22d3c3070b4d15462a88a8699530c3439b4ca7869a2ffa448c59d1121329652c85a69947051c0b64ca183be192264fc219116e277c3708710993b06141454c9b800e019a64cc5270e69325e28582fa992b1a4c3bc8c9386ca1d7a648c4e715dd323e1e8852718d132361df83f499170aec2744c8986d62b3a559c699156529b626c8a6c990f2c843a84c858a4e2d0258dcb1b16810c661e783190845320e2ce85d296c70ab45b14c8185722a9a558c54d156131fe18a825904e931f62988738879b14bc1e684ca98f7109c63b43d58f7a0f5263cc05704f531de328864698eb29f45184c738c161c5a23ac72b060e1cda234c46908ea1ae2638c43b0a19274630b89d0837b0a4c0de828c98df02ec17f451d8a3a1272634c65318d216c2635c0bb0a25085e24c83d10d72085c2d848918a4e135c374c3d1112216c43748c69941222e439a40f78e1603da633c29910ed318604e809b008e01ea62bc423063210921edc66d07b6191c24383c09897094436b4c158c2e3052624c1df0c990cae194832b00552f0e2ff8bc2988b077417c82310c910c4639a87390cb20c443db4c418b5a198225ec46101d200aa25dc4bb097930ce06b80be95db1874249c18b0bc1123e32e8aec819b124c2ba8577091e03343dc4c2387de179260fc36f0ec13066357836d0ebd305e3a88a6501e208444eb4b5192b6251c5a88930982b187433e4c01895a1e242cd420d8b5a08325ffc259052e0a0a08cc1190a5215da07bc29901ed2fde228843c97e707dc0f040df81be0eaa0c0c46903012fbe18a873e83570f4c1e581aa97bf0b2c1af8b6084bb054412e82768b6b015c2da4bdd8c621c9208ec11d14591f9635387e497b71a8c3af4ba18ed61d7a5c4c6910c8d28fe08280769397187453945b58c120f4451f85b4913b156c44e46ed860a096c43b4055863a015413d45d1832e08bc4e545b582ae17443768a288b3f08cc36c43c7878e167c2da4b6b8bd21c5a5b1c52711021bbc5704b378ed61d82598c5e90e1d2cae21c86950c8d2c662d185a50f392c462868ae98912191a56ac6a90ac61d9a078c0ef01e21d4a53dc22304ad29ae1ba87668f4f1de43d34a5f847a0c545b54a59916620c24f7c72b0e6d05063bc836b0ebd04e60a0813904e500f601e89ee94a7147c51dc7290e7128c625a851f09990c4e1898bfe83d30c4c13981e9071927f6349879293eb18742f049ed83ba0c024f5c83111662b724e5c2270c9125b60ee89fc833b0674463c315071922a62af889d8eee1d7244dc297068e2ba244bc8b70e7122561e5879c91270d0c17d4881862a015c29384db04ea202c4038a41116e13343748adc90f7137c59b48558f0a29aa2e8c1570c121742429c01f0e6d21460ca85e081f31c241ac828501f21d4a423c03f014d0e4618d8390908b153439687530a060d1404f82fa908314bc39a43fd89de0ff2412c4b510491c16382829d1825209e3d28827063d20ee05c85150c8a0c02412c05703a1205619382f8901f0c8417c48098e5e0d545c448018eda1d723fbc6870aa21d3a3f8c18906ce0a423f2c1dd0c911f8e1a682828faf1cbc59847bd91661cd451c88650b56132a3dac72715b91e9e1b58a568d9b043c08482fc8d13157c50b467b8bbe179434e8194880716740bb870b17a2204440a87f314be211c44385b1035a100c2e986510466123459546798b3e16843cb45d187a228a413b86eb1461171e393868116d5169e11e889c8b0f055c301823d041e20cc1c6456f8cca191a2a9c3d102ae21fa24dc3d3079627ba24ac7c91161111e083837e87f719bc336802a879f18bc21243b5902e1bc21cfc4b506bb14645704337895a108a18cc3bb07f10a1e256859a847f0bec0fc830081ef09642f5859d163221dc0bb8879062a28ac4f585d3050e0a0c07b835c84730c1c4074219862a0aac0ab820e842f1fcc44a41178632045c1c9420f90fa201c2d9820d8dda09ca0f7c103026107ae288851501d2114c01541ab82a227b20adc31b0cbe1cda07dc5a104ba219206ac7270ca6) (ReplayFast.packedGroup 6 0x2a044a68a550d5a177c09a84d511e60ae45b541358b7e29a41638a55051e064c146837d01820644006885f07e62a0457880630d5a177c386809b026a2d9c215848b0b1e1d72215c477086a10ac50b86fd0c7d285e50b87770a8a16425b3cd650942122c19e841c95e31ab41f985df0036105c21b83c094d31c0c4ba40c18e0625d41638071051e16fc540832d031a253447982b90181163600d80990126163427940c1858e01c4147828d06fa217c356818d1502017c003804d018229a457883f1003503061be85630dfa030401280db02da09fa578c05f00e2013404f8a81058e0a3c146837d10be253449c86ad031a0d14534801b11e61b9c37086fb177625ec4bb8307047a0bc4621838c94d3026404980d7026a16343ae45bf8e0225f2196c7030e021c344be82c706ea32bc146807300e225d40c98b61032200ec00683f30d5a29ac3af85df0ac6157c24085bf06420cb436187928b7f0b1c53880bf004a018c13f86470b7e05b2512c55d1a6527e612386d89197088412a45cd86de1d7a19fcb4f0ebe1a7c01d432f86660cc401541ed8a22143405989f8807b1c9c1a687090b9a168c01e40cf862a1c9c41988b7118a231c1c78bb115ba07b460b80cf18750a160fd8c2e85070e34534827283df0cbc5c841398272234c15188d082730aec154891e8117166c0f78590807b0c5414b82590ea2231446188cb100e204c45987af05060a1456e89df03d209d409c80d3089a00f2043c2951ae60a3c01d85e707e6003403b83f112be17842f4847908fe0a2c1b5894d195e24e43ae808712e2022c4bc8771144a2d144bb88f312f608f463b808f95e22d9c23a408b929a1c3415782b9121a23cc30e86fb0f25021e4a682950ee61ddc3b68979055e0ae448688f302c2052c41681c3011e022c043859304fe07e419f4d7386f634c2519c8b3146535c6450859d14b935be3298b4097f317845fc85e49adb076c01d4d6b8bce17846b4c61507e9359e357875e8d9f1b3c2ca4323864a0c8c0154d658c2a2ad26b1c35f0515358647982b9129929963808a1f14ca1a3a6afc4890075357634a8697007528ce27d88b51465356e6ad88f90bf626626adc5ed0c0e23ea6acc99f0c0e2402413c1f3104d355e6ab899f0de626726abc6f90dea26c26aacce7122e1bf44ce4d5385f20bec0eb80b30055354630d869b0bc70fc42f14d4f855e274a6a6c20302dd227e373889e80a30ab40284aab85462aaa6a5c5950b321164258433f81d20cfa6a4c207040a09fa28eca5908e9068e2ba81a30a391d6e14785e50eb617826a3c4d5139225d26a2cb670d71350e06e8cdc93931c0c4e44d419256249c4978b0f12592e560878b949a7f08bc0ca4d3d8012001c1f1802902dd34ee69d89b50e52262a69dc7270e5a262269cc64d0c8e08ac0f04d37845207825eec2e50f0a2f7269ac47f077e10f2699c433005614dc05685109a631abc3b34cdd820a3372697c6110bc134b628f8b409a5702cc17f4cc38c66330a694c10f020e1442693c789189534961be8d2386f600ea11dc31704760e32423c12f0b3114163fa87b681eb141428080f5108d348634f875c9a3f18cc36f4d1d802a107268dc36f06da00ea68ccbbd0075345e085804c96371b7436b848d0ca22c6c2ba4319863206fe0df80169a2b0ba45cd44c988ee1322689c8c313c53446037800c963f1c9c5a08709163d343e1678d0a9a1b035448a4d0b821a043c1464d098aca00ea683c1f504a534160c48ace9a071b8c370860118d134060c381c899ff064c2f04cfd821e17842ef848510bd33ee54f8c4699f322cc23a4cf7946a20e43a9874f0a020874237868e99eb10ec1fa4cf38c5e12b427588550b220b9c172801719e30f3c677c42307762b1a675c62f19d533b61b787c499d713ac20d4ce9920e09844824ce78dee2432672c4950e6903de4a1893f11da250407b891c99c7145428680dd01793386012854699bf250c329893e99bb012c05e4b3f8b3a2cfa66dc913131e25545b188de99b3149c28f897e99af335428a850d01ba11642a34cd588ee113c2594cd3867a145428680dd08ba151a668c1890515333e0ee8b64999b03941a14ccb85a60c040a48196998f0dec65e4cbf8d521d7265ec6ab0ebd32de17383a8996b1dcc3af876115b3157c2b08ad8939b0fe4440c4210846115c1f142178de6085c4bd475b8216287210bc21712ea1c2c491837d06f600ec35486e10dce085c37b890d12ea1c2c491836b129a0dd449c875b0dea25cc371875d14361dcc38c871b12ee33244b88ac3191e149c4408c6912be32d446b475b862a0d142af875b090225c459d88b1103e0bbc448c1cf0c9d085e37186e10dea1bcc448897312f6085c2af8485091211ec4b8875f0a4e1dc438c871b12ee2b0c64789cc842f1bcc448897b0dea25cc37186e10ec21d9c3b987710e321c6c33f848708fa32f44b88977042e149c56189cd92be32dc63448918de625ec38686f70dea25d444887730eea1dc438c871d139a32fc3b38cc7051a043401d8189121a1b9c37a8cc992e625344bb88f3062a194c1558876998f1c2c4914cc5802a07324e6c70b0dce1b8c370828b12522414493892d1966247c29385eb0ca6323c4408bef1242234445b887d043222fc475814d139932fe448871d0e321dc43ba87730e161b9c37186e10dea)))) (q (q (ReplayFast.packedGroup 6 0x16c45048939117211d26c2c00f162e26526c1cbd90e21104e209845707c936064a98315122134ce6bb89330e1626a2645c23d12a531de0078709125d1716645800b1a6631dc2e28d7f1b0200ec05c810f0a1e10cc0ef83df0c92185431386b09b0308b40ecc1d9029535fe1bb8d7d86f200ea63bcc771a6535ee09c8710990323cc640894c9a6717046994d79846208a43244d3380160f8c19e80271a6535de3838709125534ce6998d75821e041c2874d33800e34ca6b4c9c112f12a3612d8a8c991717046458037067a001c00583e3004e34ce05e8512993f327c4be4cd193821c3a657c70f1349327e38389749917170463bc33d189131ce293898c982725c426d88d697f7248c385897497e3003c4bc4bbf805610cc5df4bb9820a012c03d4b5b804e00a41a04af98f12211a55bc00f18252a4e007871086171e241854a6988ae11742cd4a5f801e1c3a38bc2450e070d9c1d646c184a218740e5400f801e2d6a31fc6db0daa087c0fa862904a516fe25a896e8b670f5c20f844f078110fe0b08d00872712b455b426784ce1f22196c5df0bce185c0ca431382ca09fa105c6170bc1028e0518bf083470cf420f407f8dca2be2007c6e70dca1b8400785bf0e0629a448688f3056601fc3598699072615240a0894d04161d7c3b5877712f625c418a832d12e618442f085df0326121401d856512de146c56e88b7116222ec403883910e60c4c13a8501136e1c5c2ba860f087e119c0d1432d801e24342df807f14d21a6438188f30726082c3af877705661c34303832c84171a64159837b06fa00ec242855f17722eec10543938b7e29a403f86990ece0dec1be803b0eba1ddc4b88779129a29ac49c8a9312f61c0c479800f121a0acc5dc839312e6055c64f811d0ca2146c235cb9f12dd0e4e38188f314d216fc03f86990ece0dec1be8bb9001e24343ae877705663594105c9c10e2d03be37180ee80ff01fc38188f312ee1834007890d0566047e386832c81df055c2d9407f8c7e1c0c47989770c1a16fc534800f121a0acc37386e10ada310c5fd855f0076082c0c9837b0ebe1db43bd897b129a0c5411e8c7313be297c42988b9117a22643d787170d820e341c9846b019601fc077811e98e7194432989731972191c2f083bf1ad12fee37386e10eba1d9c53588010ef60d1449c897b129a2fec1868831116620844ef8c0385de19446014c4386fa15843b3463f8c7e16fa61dc30d1952305e32a82f097431a845d04be18312322250bc37d00751c0e007890d0b7e1c0c1578a69031a32244a647038e06285c4ba4a8f848a070a50bc5bf0c7e063450b86230bc1178e35685e2942f257c26e818d0b7e27d46398976852301cc14849f58d3227d20e8c057126a07444ad47e989c2137446a438f862a0e3a3d5c35f05f51c060c682cb0c3a1d6c571422384461b6a007c701001e25f2274c36906ce00ea198c69b0d3a00ea09ac6dd0daa080412940c18fd21eea032c6750db1003e00786fb12f5003e060837d0e0625d4273800f09d2253452682c3021a01d407f828b00ca0cc409a86990ef21d8a09ac8d711e60af43868977119618341d6877b026901961d483a50ef2232c01281fd00ca09fa274c0c106fa003c46b870d0dc218fc2748549021215842b288ab12e225bc08d851b0aee21bc4598a610e7220bc49c463f8e062f82274c0c106fa1d9a273c2c516c10306007870301822a04273837b11ae25d44a6803b05761eac1f8895f0c7e13a23d5c6ad151e285a273c0c10526139c53481930076157c3d544e781820a3416282931502003c3818975032600ec35688d711e625c44a684e7177317a43078ab512bd2e4634f8cc096cf0ccc0994af194c20bc428b8c2894670c1c1e48a33106129560e581c903fa095a3d5c6a90ecd16361628cd081831c0c4ba81ad018217a431f895f085717840c98ab48183003c46b80c1129a0aec50b40c18182003c381897511ae1c341b58ae3058623cc21582bd0076157c09a40c18e0625d40d6858d018225341b587668b1b18fc4af8d730b1a0fc401d463f8c0a1bf44b940c1801e01dc00480c10c7e11fc3d583f48c7f1c0c4ba858d835a179c144876681831c0c4ba81ad0182257c2c687ab091618fa3d5c7030f5625d250bc4e10e2d1eae1f8863f9ae600ea2c6c0c112be1c0c4ba800f11ae0aec3868d730076128409ac8ab0e2d03060078c8b11ad021e23c83f4801f0b1c2df80c114d2003c03981ad085600ec09a800d032217842f385e907e212144af808709ba1c5a09ac00f00e60b1c2df8a69085600ec1f981348857064c1bd828a826b29a42df800f00e606b42f3818d026906b635686af007504d6534800f0b7e179c14487670b7e29a400780730bbe179c1448193007604d42b1896f0abe25c437d897b0bd21b8c37085190f4e1bf45dc897712e60f0c63441358bd223cc4a6876705721c340d6400f94d203042df82c70e1a2a04147828d14aa05cc0c8834506fa003442f83f30d5a177c2f4894d11e60ae409a800f035b157c196400f8e1a003c0d68bbb0df61e4c3ae41ad803613cc04c400f91e62534386800f0b1a1d72007c2b90bbe17a45dd84ed12ee026404b823d001e04443d581ac865b26e438b41358b7e29a4163828f03220a341be885f065a2ef42df8a69058e0a3c0608191001a0a341be885f07e6) (q (ReplayFast.packedGroup 6 0x171631385c19b1617a471b453b83da14262998db8882b35e4209c697199d0e6e1b08e3e84831f0c3ff824083f300a4670401398d6117420b8d890b8a105c284882b002502f601d80b90a29004e20b8c6b002611742e083e50c46186c29a80bd17e217a41cd40bd98d6004c29c85c11c99004e20b850918d6117428b85c50b8237045d98009077a145406e8cdd017a00ac07e89d513e6004c33f81f903ea2fc42f4841307ca334c4bd84150c4616645808dbd0f1a29341d2829505b237ac6e18db31b5a1c44329892f128a2d041a88dae882f14ec37984168a7731ac28484170b8a276c2e0833d18d611741f18509082e145429d80091b6a02f401b8e210b820cf4635845d07c6142420b8515001214ec6da80bd01fa00d466e8539001617144ea89f30d8a07e46bd4db58b820cf463584171b8a14e220bc5c10a12171420b8e4b171e334a20bc5c118d611741f1800907ca105c20a8413067a142428b83c30bd2334c28a85371c962fc46e08cdd017a03f42cc87771b6a1c3c3888e051bd5393619e8dc49c9731ac22e85c107c614246698537067a145400483e5082a104c6e080bd006e03f42cc86c31c413706635845d0b820cf42848cd30a6e37140154dbb976a30b26d9c70f13553626309861f07c914266e086f31b1217146e08b8f1c9631ac284845d0a2e0f0c2f4854701d217041f2861f05f636ca6c4ce4b1b8231ac22e85c11c9a36241f2861f1b75393663585071bc63922725cdc118d61174312862f07c937066e0800b001231ac283845d0b8a17a44ea89f31bea378c724803b0aca04340818e4b1a7200940fc81f50a8e35ec71085c107ca188c5f8839b8df60e6a6e1cbf11b8626ca6bdcd39004a2fc42f486c30d221be437d83ab07ca019c20a84170c6602540cb82931af5392e0eb802b01d22e526e0cdc118d539262ac84c09c8f089c1454e458e320e9a721c527124d390617c821f074d38fe12483aa9c7b258c26f88dc8d9f1b3c2c94c6b98d60ef45884e3b925e0d344ac4e3992a62a6c4944e379b221c3a71ac15711fd38ce4e18e3185460a9c4774e2f83ea0be2588cc551622378c01d4e2d8ee22d3a715ce2d0a16388c18081d703ba00ac072800d1c56368a64bcc971c4138b628982f50c9938ae086804c9a331a843bc8d188027186c30e80129c53121424485e683b307640c7803a9abf357c4804ba78f122e9a713c955069a24aa711c1df0601387e3f2803a962f003c58b4c6b9766387c6358e2283b3076401d4e258d262efa711cc49001938863238de30d61387e2e0833c9c3b035449f4e1b83260a2a376c90312361bb44ae4e19861a008207bc0f7120d385e4cc88fb12aa22844894e1591f2254c11c89289b6724e44bd872b12e625d46d989768ddb194c3764d939b26257a709cde512f538464d6852713212e3e3b98b8e976717045d94cfb99f62982707ca61153e1f5a706c711057223ca5a9c17716a5382e39c8db7120e2b7449a4e099b6e379c4834e0780e600ea702c2950135380e36883ac9c03250c0a789149bff012c0064dbd97e236f2616cc2d129137f64a38527127937ee4a0834b12a937e608681050a1d18fe31f86489bef25343eb8938962310e45884df588722ba26f9c91b055e25726f8c1ff068137be21c85590a1937b617780f3015137ae6d28978989b0bcc62682f09b9b1cac6e64de9927237945944de7862a24d25cbc6930ec5036e06d8b9681bf039406f4de58a4e25c2645cc8b11f12f0601d8bc1001935ee6bd8978808f011c0064bb3958e0cf45d9850c9bc7191c115864c9bc30a7415a88d0937b26f43884bb3958e0f8c19e802700522eca6efc15f0295377601a86b0816f02dc0064db5928a26744d889a51b6a26aa6edc6531951376601d807783120a2c14982d100ed375e49480d51259375606a89569ba732a44874dd1926a0d3448e4dcf824e30026e6c30d05e535b66b6864883ab07543264bb38a262ecc0038d38984b02b405b8c250055004e0098b890c793096612800c99d32d2467449bd937a27144824dcb928e0d444984dc9927e0d2c4a94d5f82ae246268cc2490db5171668c85c5077a19346bc89d505ee14540878d5e9b8f24a414e89109b8b075c3264dc39b4a1c522e2c5c51b8317045634dbf9af2075c324864d08721ac268cc5c11a3136f66ce897c9b77141c32384890d6119563958db70caa2ca26d4c009087636a26dcc537005536be4588a350e1e1d444d94dab806e36ba6d0c2310eb90e6e4dc870f1b410e661cc839b0b31369627088d6908f1dec4234d198b8a36ac2838da5021e2b1c0058d188cab19541774db7861a0c1c4844db58e5636ce2ce8c689b6324fc5308952844708c41114daf80720e126d6c70f133936ae2e28ac7067a00246d4c51501ba041c05e45c58b8217126bac2a30e2117162e2833d0c9a0bdc28945c58b8217146ba4da792520aa446e4d75867a35d46d2803b177a14326d2c2310c8d368e01d848118d530ee12d8c3a98ef003c63b89b287bf11441de83de9b4325144d9814f122d367e4a389b5029e24626cec939029e24326cdc9b50e0e269a6ccc03906fd365e499829d123501de02580769b2b0c542c34d9389ae25c24e2c9c5125e0a5c4ac49c5937a27126c8c4dd12bd363e536893c9b1b1dfc36d4d8b801e269438389b29b1300d401c85689b0f) (ReplayFast.packedGroup 6 0x35d621985330a19350e6a28734983f307c4a44d2392ee25c44af86530a8533b63ba87610eba0db46764c438eea2aea60fce1d12852c8e72689728c4b25d40dd8a9d12fa18944bd463d84b63862312c1bb0c4a25cc0dd863d164618dc49c862f12be18c46db859d182f23cc4a6890d0556096c54c4b23927206ec31786f712be1e0c31885e91646305c479892311ae0f4426f8402982f1e0c317863100360b9c09784ef01361664630810b1c052c8e2ce8631164623cc46b890d04b60c345d2c2b115312c8e167862f0c62006c09784ef0136027436780710a6e019a4dec3d1080520060a2800c8c7b1c1c0dd8a9d0c6224e400286378dee06ea2e1c6f70009100e0088351054a100a216c533085a143229ac50d1a8614520ddc1bb12f1143e130872b060e11d41a38c16846f08dc3428b22883300dc6cc441786f61d9a0ddc1bb0df206ec0d585070c6e18f43b685350832200435486ab1cba144219ec927120a2b8446841d58ede1d720ddc63d067a141c2f481bb03aa1bf45d286ab001e00ec6c183f78ef6307a19dc3fb0c8214dc28741d58d5210e40e0c58f0a1214320ddcba50a0e0cf42dd85e90c7a18b437e8a030d5600ec388841707ee223c0ea86450b86003c4de87610ef60cec10481c1037639520eac51503aa02da4dec00f06de0df44de4ba58a0e0cf42dd8a030dfa18f43b38d790a0e1d743bd800f0bd200ec62189bc94071aa45d247118a122894286450f815a143a387c12b0b2518e66f4890c8b1f10e40fd433d8a0e06ac31b833d0c7a18e400785e90b1e1aa4387871109aa37ac14a801514061d841188db11a4604bc1bf4a038ec208c450b458f867a1d7428345898872229a19ec5070c7a1dec50181ab0c72003c2f4833d0d561d5c3878deb037a25346ba8922837b00ec03981bc867b141c31e8a03035618e431b800f0bd21d9c387871109aa37ac14a80151a4616242c78c710a1a0fe419e8d189a4736c46918c609b630404085809a99bf36c439a873919be194c1838956940b10cc5024e6186de00ea72fc24b0749347607f828c9a33135468e8dea940706ac28386a90872280c66888a698771cac61d4cd188c21432501c4390a0e1aa4323463f86f22ecc00644af801e33420d2c6930cc6280c25786491ada18fc0d28d1903c1397607e803a9c4b189c71245bd8e5616f272dc76b1139319e350875e8ddf09841868c6689a72e4c59541ab835625e2133c59d0e56149c39c88b710fa0f4c458881f10b6135c1e88a290a86132c269865f0dde12dc17882ef018a04ec1334c03860e1cac4598821180611d272cc3450ec5394e15988a4867f0dd419f4e25801e17a46684b31801e2cc2637c37b0ebd2c4617183ac95d70ddc547cbc9001927be6db89ee895f22742b184ae9407009c0148e24913b1a4c3ae471788762c42341c97b1c2625345308938835706ac31ec5e9001e1a0a0d5c5070d262272028c05115d606aa283c9790bd2141c6c58deb0e1d14e60eb8c6e8a0f25e428385390c7218dc5478a030c7a0b8c00a85350f0204bc27684190ab2157463087170075046608c81aa9407280c4bc4e5183ba0bfa501ce530a72362c2f48a031ca2394c6a7c90d1a9e2532501c5e91405395e4aa82af1225395614589bc9ca71bec5474e4f89da0b74031812b17352a3e727897c8307060c5474a0392ae280c48a4e519226280c4aa4e4f92ea141c4b985391c9b25dc06a897a84cf1edc60782670f2d30860878c209c9734ac059822905f50eae1918361075530463f988051822219271fc2d702ca070a71dc305055e0e32715c25105ae1e2419783a68a5714ac32e8b408a7314e44bc43298cd20ca2710c7891491381614e890e9beb0b8c09783ae8fff10ec0fd45398bd214e431987fe989310cc6244d179766345c01d4dc581661452194c329049a075c0b282089b87105401d4aad85860a2a29cc53912f105560aa865f155937061b08dbf86c600ea6dcc0bb00192ab63d48c84949b0c8c6a945398a0e25cc47985390c7b362c2f486828a73141c31e8d8b0bd212b46dc8539052a0a9c1598a4d0aba156464087890e1e37ac491890d007604bc1b3832f075129362568db90bd21c3c64084d5149914e66c58aac83df07bc29c4db98cce004c6dc4a4d895a1e2452685990d2a1a5c6dec127007505d60ba868d190529362568789149a19a40d24a4d805604b45264db98cce10cc2998462994714e40f64c7d863a31f22d8c1f719450f4e1e9865d0b6136d63c4812f072536ce07e80d7026130263458c089b5f0d7c17c4dad89d20a326d1c4ab00550ae615c82bb119931b6298852f0f6d141e28389788b8b31b406745c180e20032283c6fd0a0e17142e0862d1b79362605885108b7b0c3412d82ee882f16f420b45078b76141a6bdc3230f5534863c583ae99c338ec4d94cdd8a4e258264bcda314191ac62b18d208a0f1be42e286b11bea141c6bc878d821e00ea283cdf51c4210ec28384331c56325a358c5c5002633743c685c30d6200323c6c0bb1766283428a8dbf1af210cc21c802b0f1a00ea66ec43b0782191c2438e208d6331240ef814b0872192411786b098d72a843a84bb38176283411f82fb0a2a142407484530a8d276e05c823f13b52936284841893b707ac17d44198b2e10642ca47ff9b1638da2e2c5c512f11e3608580e70099))) (q (q (ReplayFast.packedGroup 6 0x33ca017c269005d0cee2ae833a959f0da45674b098e162c220bac5f102e916d626f85b4949f1cb45274b15801e2cca57ec25b19592bae0078b149593003c6054aa3801e2a8a55fc6ab15d50fde2b083f6954f092c71f4a9784b63732546cda918e128f63858b52939f1cac546413d801e04f24e2c4ad19d526f60078aa69287003c6184797801e2f5238ac00f15f91c4e0078a968ddb003c38a4685801e1c4a31bc00f139d17d61758dba85bf0e1c16f45d384d227122d3c0fd18650ef61de8bf6897b081c25e41798f361edc4eb81790f2d15b612d85270e561254594450f85c6331208ac1150aed05e634281790ba511d63318b2a80a31bcc37a8050880713c468a439989de0d1a170c4ef05c21c921a3c2e90e490c661a5831885bf1b4c15088ce85b7378c5f9864c859310643b3405192f625cc49c805112e90a0e3c384ef05ce1c92028c28300a21e1c16480f705b61c944bb8d9b171e1d741b6839908fa360a16dc72b0f0e15b44bb80d50ca625f45c7875d06da360c241850d0a2e1bdc486830d0bea2b22028c973127225d402882c91b3225da028c72b05920a0c07b84eb00a20b7c4d189550ca60c1c23a88b71162201c40f834705b61dcc37b8ce71352385c12d8dfb002a0bc42018c28868f194c23a88bd0f5e13ac495850f0b4e027c47d82e9002a1c94201851085bf0a0c16482df068d100e2c28cef08490d1e028828309d60b2407b872505d20b844a1405180a225d218cc30704b6171216dc7250dee0b4c70b4051850613ac164805105b60b7e3b98c1e85b70b2414180f70e4a1bdc16986ed171e0d1466440518b3a1cac1648977129a2b0c49188d70ca60c1c15087371b0e22dc673880700a2083a164c2830f062afc14a82c9059e33cc16d82e512e633a44ba89390b3a257c486863711e50b2649c8abf05be0b2416a829519ce2a7464f8a3c85bf24e44ba897305062afc07b859d137a253418382df05c20ba45918c1712bd0b7e4918261129a0d1c1838bfb0f0603dc46b831912be137c1e885ef153a25f42e28403121a0b7c4794b238f0612b41c98591012233c218cc783095a16642c880e30a1204c401b83190cd21b7a4decbfb05062afc3c1856d09de235c4a68ac912460c1c2f78261068e2a744be89bd0b8a0b7c4864abf957e24e22dac2b10b692afe14180f70f061c9455f84ef09d600642b686f70b1625d44b98ce7061a096c2ce88d715922bce5d288f28b1709440e581cd028a35340b783af040a162a4dec4d51592248c4de88f2957f0a0c07b87830e4a13bc37b8ce7153a327c51e88d7055a253251ecdb7129a096c46b805704ea201c4be834b019d1b4e14b829b11a50a0e1418ced17ca1bdc4b886d312e91c762ce89728da71c7407b86d31272096c67346d3927225cc4a1890d1a461b4c5da471d953a0a0e14189748dd7323c3758b3c85070a0c59146d389e200546698cd708490a0e369871d193e0a0c4b843c98f96033a141c97b147a149c14182d305d20f2251ec2c905c2149c1e445c5855a17120cfc19f019d1b4e4b8897512f6327c37b871d0da603dc580897d157e1c942938e0b147a22c451a881f19ce37dc2888cd30a1a24e433f8c71013e10e412d8dcd07f2073c20d86cb0c912afe64f8a3d09e22d4449c4a3d947a24e238ec6f70e3a0b941678d3305051c7664f80f70da61bdc288850d1c261c744bd8b71013e24e45808ce70f0a170c12d830d1652094445883ad103e0d14178471d99ce1e144bd897d160224e404f800504b60c34594825111622afc40f82f116be0d144918b571bb11b4e64f89750da625c2262c25b1c1636dc67288b710fa201c2db84c504f1099e2f782668da72bcc3c281f901ee1c6c37b871d19a624e45a88785000a1b4c51e43c992720f244be46d3802a0f3c21084a30da60fe40e6800b02dd2d46486825b19752bce64f8b5115e625d253eca7d16c52bce6738af312e224e412d8a3d01b232ee4bd8bb59976253251ec97d12f628f41a5894c96a3327c37b80f716a20b941414b518dde0944579c5c312710f264bd8bb51246253453088bd11ae1ebc15083c8953316741e88624947b257c4b9894d0bde0c1c13346ef88b21bbc2a3445988c21162377c0e901c60eba22cc4590dbd18de1868a988bfb012404941bb8bfa23e207bc1bb0de603da312c5b909950a0e0028938843308f414140f781ee25d208ec2990562234207bc1bb0dea18dc08e8ce91b3e18940dd8bfb043218d407b8947133e24044988919053205dc676895b147a2d4207bc1bb0c6a03dc4cd8ced1c0503de0dd863501ee25dc3298635121a23cc3778922843325ec4b986370c4a08646cf8ced037517d657985f4823b367c0dd86370c4a310c08e8b8f0ee627bc3ae4cc992ee194c4a188ed126a365448349ef86fa0dec3e2421992ee27bc49c411d9c0225ec4b986350bd204743298cc91bfa23b449a8907043222dc5f74cc98c6a250e486825b199104764a188fd1c2224544ab815705560472700c97b1a4625ca4f7c65313de22dc43e85f512bd307e60f89769b3f18945914d9b92e6307e06a897c8ddb307c3838d9b135e1bb44a44c1f9c02367c60f8e190ddb1bb44d04e019c0226ba70cc0d5029e24426eec0371bb93856230867c96472c8c4be4e039c2a24fa6ccc95f0ca617d450488b908ea25326c1c3f70075) (ReplayFast.packedGroup 6 0x104c20a81dd068a19445c9897b12fa335c69544d398921bcc0aa853b0cd2105426943998f0618c41cc44d389a600ec64f80b9198a1c44288834503ae19a428b897b05fe19244be83030cfe321a0f6c0290a6607b2298c78709d60c141418530999333244724ac18aba33120ddcac10376258a25bc7830c6212dc1cc8018837706ec4cc4cd78606334e3938753153e2dfa643c727190d333e12981f503fe0be2666c20502dd2e96173812f1749332e0eb83fb0c9931ae3938c6a995709646554cc991be238406a88dc95e72bcc4aa4be992662fa44954cc5957e02e45d98e2300192afe01a8037157d32f61b28760997700dc6144cad9226246c48c8d0d1221320e02b8278826709241b38132990324644988259123224c44728c6785362c2a58fcb1f17d1091e1238c358312072a608c6df0daa08941294a7d8a4e29f25dac247039529f653e87b4947b135c26d88d48967108c2108457096520ee4a98929147a23e20b8c20502e11bbe11281ca8687081c1a143c9840e13120aac70d10ee0f240aa877506ca1d8461a8563176904ce1d683a701c204ca0aacce712e225f41e48c490de625ec39386b312ea1bd44b9859d193e0e1c38688771076248c12c86ef11e6055c2f88155053205dc60887ef1106230c0d38c8302ea2e2c345824098931bd44b9897d12ea1bcc7264b05960a1d4244ac01f0e7116e62dc8ae08ddf1bcc3c282510c620b945aa86ef09a607b428886690172370a41dc3c90e1a21dc1af82cf0516293401380290cce31245df85d11aba18c45aa883a84cb10e4289426390b61f2c265826504c62252632ca59111128664f4863e940b281401544c58cfa385450c43c98dee131201ec259052e00f41e44c358aca0de43b04c3384b21f2a262c6f50de6131231fc03b06f218fa4f4c9e9017625b231fc0b91c4600d42b2863f157f10ec05e49e98d56077455f843b0c9d131626289e9183f25f4595c9731c9a25d24f4c4c513d21c3443b8b2b183e00ea501c259092927a64f48a03186307e470a4c1f86ee1aac6674b2b8aca30a254dcb95047e333402646b1851a332c14945438ea61d3c1a2867f17910f263938259069a0a5c1e444c58e1a21dc3798ce70d62327c60f803918621524244897d1c2625d44b8894d12e625ec3da8727116e22c442d8a3516c62a6c3a988d712460d1416a828b17922cac0cb8651098a150c4af4c31983e1c3443b84d3887237142694c1f8d621bcc3868877186215a45ca8109021a043c5d68301047e144c1a180e5009a307a618c70d10ee1bcc614803b082a19a45c981ed175a392a614c0350172144428a8453175a151c17f80e716be307e21d81df00191ac638688771c5a1dc43588d0915392fa66eb8930974b13bc6304b6f8e561cbc4da4af39baa254a513c72f04c22fa2450c1cd039208840cc487792f212e4673458b90b613322bfc37b0ad912e606f8978868f1e2412486630d2e1b5a0d2c6ab0ef209243318c350349037e45080de860b0b945b7403d807a1f8a06fc0df12e90a1e318834681bf24e437980de823313ac14340df944e04644bd855d0ab2156c2a4830501be15fc64f8c1f097218ac4b9457f8f0e327c14184b905ca1c942bf84eb003200ec12283ad10be072a25cc14f12f9037e134830501be12e461c4531802e315a06fc787050604bc17384ef182e18c400d8c61013a026c038803b00ce09241b380de89730c3412d84b90c6218bc46b88f3174a257a25cc5a9061a096c134803b11ae12e44af8019096e2bca25cc4eb155e2f7442a865110ee23ca25bc2e50b162f72182c25b193e25f44a6897b0e5e33ec1a583050a5e14c462388c51186201c3e588b3104212e425b84c3109e0bbc13c87bb02761e7243bc29510ed2abe3c1862f095a2aba605c95308e6237208cc119114322844ba4b558f0a0b941288ba30ad2043c5c148a18b3a30e231cc6dd16aa1b5a08cc975144e152413481191142302c64f893912fa25dc39786810e9e230c459863917c9302e2b185650eea2ed601d8b1386da32f2450c7851626327c35888a0962724e413486f30f0a15246058bb5182e364c5894c1785ce13c442a4c0b84d21bcc3c2854918262ed4589c97d12e225ec709872f1bd2319400288b1091a09443188a3516261b725dac5631143159401d836d0ad9046608c8217193d15b63b88c66898b13c400a8635179a15a4086810316ed12fe261827484cf198c6bc4119944e2f9449c82670a921bd4395873304d225342b689770972384c6f4897112e62b0c45d8653098a361c43984bf023115b6395825b0ada1f244c8898d11622782133c9390a92099c3998e1312fa33ec4a642678ee21a4c3af86f5176a0d141348db71bd225c44a68973116e099c403895f114203644794bb584b62ed44b84c098496059c2874b9d89da12b45ce4a2780a225e2294c0590a52133232bc65702b2289a5fbc5f11811171618a85c486230c3c1884a3385d628ca0dec58d03791956134865497ab003c71b41758e0e05d2527c00f149d179e35187730eba156c2af875f021e217c2f3803b0452193c6bc84551a692dc63968cf686231cac188458b8f12162a0d2c47503492d7e05d8d168cab096c32a4b53801e38325a8c6fb1219020e3a5808287d31c1c1f442378bd608da1b0c3611c812cce0078c8080ef00d403b4b238f0a)) (q (ReplayFast.packedGroup 6 0x27764ee876697530b8c5d44449889211142ba4bad87de0f02598cb310bc12eae638850d0a2210cc0568b9318492a6e3028a5e94b32a6c495423b861e296411d4b77858e0a325afc5f30bf2259a5aac2950d092c86126816503992bde2468af695a317b42fc8962958326ec52f4abf849a073410286d89537292c4aa4a8f937e1a12545c3a91be20eb250dc1390d092836305896293f71d9c164841493e72f6434242098c0226720d9c24b074a06cc10449dd8eba0db43c949db91f20a9c49449ad8ef23062480cdd3127922be302860711e1223e1f7841a803f248400f890a85931ab416448518d32286a00fc259062a007a388c37b1acd1bbe15588cc8d4f21f445f401f803e2fba34ec60318d117f601d8cc10ddd176e70b89408b6f158c53745878382104c28a44938d4e124a2c1c6a50b1114e60c682d309eb1d6c5b044c18876338a17bc6a70c9d004e00982f70aca12c61bc89da83db07b448842f780260bdc2b189e900750bde0098051075612c417b803b0e3229ba258c05100260eac05d803b087214521d5c3771a610bde1d5803b05ee01421d5c01300a200341d584151a6200ea1d5c6ad07e6177a17ac5e700a1054e64789288027054c1d5855d00a20bd430c801316aa043c05c80351a1e1a44711885088ff2b4401d43ab8026014417a86190f0a054c0e085690382130434e8249158a116c2c183aa85eb1bd40a982f50026343c5ae810f01721bcc2a48b95149a08fc1818433098a315432385170cfe25ec4be83e58e4e2c843a743c99ade25ca1cbc45d07c90bd6379815300a20e5c23f861307920bd417b803a85eb01440a980130de60e5c23f8613079200ec379861307921884714848109122e7c2c781950c9e22bc262835f059e0bd4722447f838215a21cbc0510de615641cb861309610e5e2ac84150e22156423f401382a60144009861903820e5c56884f500750e5e0288153002618640e086f30dee1a440ec8bbf01660e5c2ae8538872f10541cb803a8383121424485de80271bcc02881530382004c37a84b109eb02e40878e2289630f2401d401380a21bdc0e081530962184c2c383c9007602e427a800d0876315461886470026176c447458780a212c430981c102a613041e4c7e50d4e0774327850b07923942258c4b10382054c2b484b10dee054c05c8539821e13d4006843b18aa2eb417d44f5821a043c54d44d38e72194c6c044b180a207040a9855d082a11fe26083978d4e07743278a8b08760032112c22504421782115c227045617820e0c6f300a20bdc0288153090a12245fa84810ab200e401b8b9f114e30c422f8c9713ba00320b8c99b11c223f42da896682a701440b881c102a50d0e141878709d6108c1828016843321f42db826f0f9507b65e48c0a838310e435281c082a705c402881530d2214ec0ecc1d70cd219220a9c17100a2054c0f6861f0de6086429d87190e3e352c080803b03b208143f24219998a1c420f6c15303be05c437980510e1a14ec37b802519ce1bd40f68345082a0dcc1b180b90a220bfc28b830313f6080c33f814b030e08645ae839683db33145e0820503b1054e02881530c3e184c0b886f303da14ec258834308fe283429c803b097a1f9223fc47f001a10ec45343438a76009437b86f3006a2afc560800d16be0404034871909de16620a9c1710de601440f6853b06862b041b18152868710545d98bc1001a19bc21d803b0d4e229a0a9c05102e21bcc0f686f70a7600941a18b5d03ae1c3401a8abf158200346948b5f068a042c08085390a2e01a418189fb19ce1bd433f81530bca0fd45bb8219072f321c4d7895d1206268432985868433355c4d68cb31202256c6af8259052e08620a9c6f519ce2d740b9897b190e26bc4ae89331342194c5ff815317dd0d0e1cb841517820d0c6a9439786e62b020b8c05102e2186454789f3000e002c56884d3006e1a6c06f8ab50bbe061c0c88149010e006c1c1807b0dee1e1436e839d072e0e5439282ff0bfa13d25c7c5dd0db12de60138baa93e701440b8861909a61a6c20985df0a2a0fcc6dc44d382e21bcc54780510c3227ca17bc4390d4a288a0b8c05102e21bcc37a8b9f087230c42864171951e37040288b790c26188417b86f300a21bdc269803b03b205c43f24b79951e1bcc02889f3882a0d8c269c6f718510bde547805109a60d8c17b841489a72de417bc0510c3e184c3798a8f171e02e405d82f709a631c461889f2971f014430986f3151e14542888453087630c42a38d7901ce2d7c0064b798de62a3c02884150dee32ea20ac41510be28742f04b5981ce39445af4a8f951e1bcc5d980510c322e3c01b80390d36037c2098ab50bbe0fcc23c800d030e05245bc830101662d643c2832319a21b525acc619199e2d6437b8342971f014430c8b8f15a2276c01d4b8f8de601445d98bc1172600340598a4693bb0fcc4ee4a8f971e1bd40288c49171e2a3c0284c49973e07bc6184bc9922209644944a8f941a1a946388a8e971f1bcc37a8b8f18622f225c7c6f3171d2f260288bc1998a387a5c7cbb300a23314638800d0e2311fc5e444d387ea2f0423fc6a7007510562f28cc10bbd104e241847f0bbd037e2f084870bc9014606f81550ab61dcc0288b8f0ab61d743548d7e81bf1c3467380df02aa134c2ae85590a923124379803b193e) (ReplayFast.packedGroup 6 0xcbc0b480150a1e0724122839507421d0c0398071030a00ec00683ed0b651d0e0cc8007146e1d820b4c2e301121bf43a1816904fe0cd460f41698e8605a437d8c1e8e870234171801504a218cc661850f028a0a24197816102d21db400686fb07ae307c00a863309521d0c20f476d82d20b8c00a80710df6307c31984a90e8605840b4841f08be1bec60f82510db2072c11781988ecb336428c898885131d140e583a5051206623a2c039006a09140e5885f07490c4e17180151736108c210812908ae0cbc189802a8e870b8c00a87430396143c0a286a116ae01c40c4803b07da1d02350c199007200d4350474384a21bec37e8c1e8e830034361c07b0d5705840c281c88d430fe4004807a8c7f042c1c245b780de048c5bd458396c206343ad455b88fa12242cc42f584d2339a0eac315047a27ac1c6419d862a0d343da80cf117a201c40987af04e606743f1419383aa0bd40c9442d8542238a0eac9790326156c2168cbf085a07540c9855b113a25da29dc669115a1b5a0eac42d0326156c59c853b03aa1b0c58985b68a770e1c0c9855b16721b0c0eaccc703a910b60c9877712ee064c3bd894d03261db431f877b0eee160c35085f30a76064c2ad80f715aa2a3421689c91a8e353c5a98da50dfa0f8c5ea84a116e51a8631f81930eee1dec3b689750b0700e429d80370326156c3548ad506fe160c4f48d650eca2d4a29dc4390d52064c2ad8a230a7614543ff8db88c7f064c3bb897703261dec4a686a10c7e064c2ad841713a60abc15d803b121a283446b463f8326156c31f8974882f1aac20b463f90560dec31f46a183261ddc350897703261dec361c923129a0a8c2b246a19246064c3bd876d143225ec4a686a104c224e2350c2a30326156c41583450d46003c49c8c03155620442f48aa517a107560ea803a8b6f00ec1fb894c8b1f0dd43b0456593a625d2223c8ef057a234a164c659108107e60918b1083ab15945a541a58d4231ba0c9c1d50dea075400981a50326014441586a30eba1dd42c788510b06111c164861f0bc214440fc8c31185e19222c1c63f08722e7c6688582859307540c980510d461d74009882b151a0b241fa87190bbd0b2600980510b6e1dd416446778c4214e2339c61f1569163e37981d48a1719dc36c44c58c22177a258cb55051907560ea8978862310e4510858f0d8630bc2f041d5832612c40ea86a915aa10e42c7864f1a6e001c5d941d5937206940c983110c7e07541b58743138625d20eac193034a075418844c18dfa2432188c1a5098a39844dc84c1098a064c0d286730e8626b46a087430e0a142c52f430f861e31b418846739cc220aa262c9b90ce613060d28193098218fc3a0836b0e8613123a0c193034a13040eac1d5142e1d9c4fe8760898306943a084c11cc21d0426089b903262b043a1c779172d13064dc84c08e8306940c9882b00760dbc3a04207829206520eac1d50d52064c21c8c5f0eb9075637c81d503260694103863f942e20aa0eac6f903aa1a8c0c982079cb613120eac207032607540d284b106fe1d743a18d28896306940c984b113ce18fa258c745096200ea4f3c6a90872279c28a81f9016628123a2c6a90eba10e44f38ca30e8a075c3254b318a1e05140cc4b0f92460a744864af181520bca52cc699184928361be893a93f7263c577898c93d3063410549dd93721a1249dc07316ed1d96305860d11e1050e0a189ab1782266a0a1c93b028623fa357c20913561a0e4cd860512cd0826341820912d106960d280510326004c01a86af1a621d741bd836d0e3227ea0d2c97903261aac20b81a50eca1d024dfc4d912791d064dc8c8e834b064c35581a513b915b61838af0898315b452c41a5832627a4355875d034a00d401c87411ad9069626086ab0ece1d7411481a51af1130601a84c100191a0e2ff8a0c8ce71a1437e89be8adb2bbc34289290ac70a8c4a944c593722b02103c1930ecd068e66a81a2834b19cc3a28d88832715942b1803b034a1314028820717b61aac0c987190bc113160d28051045a081c5ed87690eea15b44f484c512722534341892312ee23cc1838ca4898b0694028820717b61da44bd422d8c42124a103c0510d5615942b1822d0452105465c864f0c3e33d20d2c6ab13d2081c2628877034a05044e3c97512e22c3c4bb49ad931e27244c841ab95de25ca0d2c9e9098a21dc1038c9706da26e43558565135a1de412481ab034a116c36b80e1052a2aa24d6ca5f0d0a35044dd829d0a171bf44e344c592f226e435584c503262cc2262c207135a325c4dc86ab14be1a142f48295092608ac2f08bd7178a1924327818f0876142c00686fd00be35242624c978ede2c4a103c94d1372081c4f48877191e0dec4ba8c2914be24342fd858d11e5323e4a68c8b9496248a4e1ca5f0be625da103c9b9040e25e457686ab14be1a142f48e310bc2064c4e14207937215942b182070f262f6c20a8c878bd20d0652f8978840f25e44dc8a5f0bd2124c37d89f281c30e9c1d68323065e081c070834098d3297c624cad112ca18144cc4c29855e1a125afcb5f12ca182c4d14aa992e62aa44ba4c258ef21d7260cc18d0bc52fd66ad8a9297df0b4400a8246907720ec49f4bc18c0e23f25dfc653122922264cd898d11ba23e4645888912a529e64cf8a79134d2ece01b843919c5))))) (q (q (q (ReplayFast.packedGroup 6 0x146c6a1451d8076157c65f45078f0e1c92272c8b714a50f864a783e111e9133e40987cb0b3a20ea24fc4190ebe12243b0447d80720e0a231c3d111a9115e5838859169910863298b74883f046c272857c88231534623440b8892132a203ca870d1611c42ec44058402095a0e3c1f5038d0f5628c84b50f610e8e256863308450e76128863316d90e5612d8d70870b09643e488b115b90cde275833682df0d3414b825902dd0cde3178336868303a42a243358a4e26d2136c51d1795062669f85e4826323143aa405b8b221664071813080831e1c2758304800722cc51c8729096a294c39a84cb03e6034422587b70f4a008c3e8883d111a0cd4001805b04da06244324003800601041ea4335947212d4265844b07a21982196cbfd11910c4e18183e48513354401d427d9c8624c2107c3bb0cf5080e4be81930b7d021e1fa80870072080a102cc2d0bea3742101c69b026907e646b897115f625320fbc51f12b507861128ac4837b0c1c39d41b395fa379c42941b180ae137c26741ab82ae180c329820e833f33644c485191329062633c866082df0c540cf4167821a02220b2c1cb0392092c0b7414594e627441b48a1c811b0fbc1ec841e80f7005417185b300de0944360850f0076048c03d8025040a07dc101816703660ebc6d8810b0126019c69e808d0bba102455f408d883e1b1c5dd407b802a01bc12882e30d82143c0c3807b02462b4c2d9802b02de023440083ef07b2107c0a281f9075e042c0728092828b1b1c196408d85c601742db407b804e00a4254816f07ba19d45c7841e80df0b8c00a806f028a062431185b3087e0594015807b04a21b0428781ab0076048c049805f011a0fbc40041ab89520e5434d845f0db101ee00a81890c460b8c2d9807b00be16dc042c03b07e21a942ef407b828a0594015818905c60054311843f010a01ec1f7800c80f7062417180150c4610fc006807b002a062431184ed0dfa068c5d641658312188c0b2419992e617b44ba418980f613c426a86fd12f2060e0d58974828b01bc171806302522dea05ec2e3002a2cc40e5408d85c60054590802b002a12a420f808587ae003203dc06f05c6005455c8085028a01ec046814500de2ea4091801505c6188c2d9803a811b023462b84210966115c590802a811b18b43198635017901ee0378015157206640378ba9002a0b8c04c805f028a048c046800d07de00ec3f8807a828b051404280150c460fc4211849f005605960b2824b0a1d05161348ce700de0054171809900be2ae40d881450dfa02f20a2c2e3002a094425181cb0a1e108c0a283ed001902f64dc8742811b05840c1803a8113159c0c98568810b0b8c0318129173501c6553802a80df0b8c05e80730312018c04281e100de1284253803b06ce0232037c08900e202f437d81e10c6618b40378c1f108e0dac2af81bc83c301c40ccc6350361062603886350bd202241718189173502f603886350bd202241718015017a31840c4c12f033105a60c98506817b01c431a862d177218cc037808905c6005401b80350216048c0868b9b009e018c046802902d20f9c203840b07f20efc005818908c202f429f8847183d02f60058d39017a20d42a0418982160234014810d006a2ee45f885e90b2637e423189b90ca21bec0c489e503c2193c33f824510ae216c51588b714f222d464c41698216023431a85e902d2011c1eb841d094e06620b4c10b011a043431a862d0bd2002c0b48198848b16fc3b284cc836317a40ccc9b9068106264c9899115d626320b4c4a7083a2b1c2c9407180de022400a8071006e1bf40b4800b139905a604482e300e2048c5cd806f00e6005403dc27d114101c6037808905c6005403d8b9b06261bf40b4803b179a0fb42438741000e01c437d8199039609441d1839d0ec6307a0b4c089062601bc1718015048a143c0e5816103121a8203dc06f01120b8c00a805f00c60214361804702d210841f6803b00f6091461a4169808e0f5c197802b04960a22037c08905c6005431185b300de00ec1f883130846017c23e8a7300f501be31182e3002a10fc044806f0216048c0068b9b07de018c211842108ae02361978e5f00550226171801502d2188c21f8089006e1014208832e8113005417181690c4616cc19a8089011a13b4278803b07e20e1419785e3036209fa2f1c32f0c4616cc01d83f10dfa2b4c03d80090df60f8c1d7841f09461e2a1c2c1690c4600541c283948b67062c12281ca882301bc00683ef0b65101604481690c460b8c00a843f011a09fc3a2803b00de042c00683a507de06c60d885e4872b0fc424f841e870b02240b486fd066a188c1718015087e023427684f107ae101422f800d0b6e01c437d838504fe1d1401d80df0bbe06c434d8d20870b188c26a8321072a072c0c58385075a1e2c1988410872b09441ca433582d2188c27884d5066a143c12886fd07290cd60b4862305c6005421f85e3048a06c419a45e38c46072c0c581ad06de0434415439592e625dc5758978835b06b455a43358bc600ec0378c23001905a60b484d509e2023437e8335072a1d0e4dd8340872b1de4524433582d2064c17186fd011a13c426a8303066a0e540a68c870e8609443bc8abd19862a441b7885e8e872fc44dd8a5f195e26ac4c389b1133a22fc3d48a52872b13c426a8c8705c6) (q (ReplayFast.packedGroup 6 0xb8c0028d8e84cb1a040078751118622cc4e484d91201090634085f3001e382439b8b69116228d44e4874f0ae625420f5c651025203841d482330606171a0edc5f31b09063e056887681d314244d140b18cc625dc05880ad0b5203a437a81930162362c33580ad07f619bc4ba81930a1202ec1ed865103b6063c4bd41db8d0217cc45c88b1113228d44e486b90e9e13546f5848d0a921c3a0c7c9390ca232a426040e98972355205dcb6f1602251a058c0b1017610e432080e90076063c2dd85e081d302ec3378a24817702c4003866f015a02ec074864f185e076c01b855919c5076e0058d6a81d31a9419d803a8177076c17b40b18cde1424058800d18e2392421d82f70b7608aa058c66b03261bd43378509015a0fec32880b10a2237bc28985490aba190401d86fd0b7633fc4bd8bf1121a25f4491893906a20c3466940ad8dea064c4be80bb015a0fec059866f0a12144c5f8866b0a9209044bd40ad832602ec2a483fb0cda19440f5827d132626cc6428727116228d41938bf10a9202cc3a98345015a354c0748264864f064c4d98c770ea60d145268ce084fb07ac33586fd01760fec3368327001e064c2a4865113ba0cd46cb87270ea6230c4598b41190a381413e4335801e152405981930ca235ec0568df304ca1c9c3a9851715410c9e1fd80b3068a20bc33186fd01761524335819303d6003c3288335116222ec51a887306c2245448d890f0e4e149c26c8b17064e1d3a19acb7f0e7e0cd44b843618cc60fec05d866b03d6030c328854907b62dfc45888bb146a21cc1b043db832625f21b0c13d001e1c9c3a785b306c2264470884d9185215dc61380f118a50d864b8852709b22c5c193c6b50ae90906328864306020bfc1a28cd683d719ac4bd40ad81660dc401d8b9506e603a41808643015902ee1fd80b30cde02ec0f5885281770fec0598a470cde19ac44680bb001a12f45ac40bb911a10e428a80dd017600ac1ed800c84430f6444741ef825e13b42c9404b86be2054435832706c20e9c1d480db04aa07d40158a75193a012c00685a70ce207bc38b4201851608844f341a788c20ea41d380e3040200aa0bac5f102ee1fbc40888831186069c07c8175080e0902244c2e70eea0dac14587610ebe2d5c2448cc0853f0a7c12c81570dc109ce54282728dc3033c18a8b9886670ccc1d24415821e1052202c51b04af1b8418a8add14fe227a0d1c1cd039220b41108257080a00a43268d35034526b64d6816485bf0b7c4688905055a247a553c6e50e1228dc49441538dc61c24490892d02a624c2552c25905561c240ce4a8d8556278418a81ab116d28f651e8ae10996118c46e4a8795e6256a4c7c1011a951bbe66488e68da71b4c46986ef119d1b4e36982b1055a23ba369c909056e23a22a0c7290a810746469890903a2253a16fc2df0da624221aec8df1306263c1ae8912893f2f6c3518b39021e022424f8bbd090a20da3e7c25b0f9d06c646683d1036116d64cc85b512c9296e146828b14b6001c0cb453d8a7a0ce22dac91311f616d446f4a79896a2602481c91b134225244ae890313522fb41ca4a6392e624e4486894d11e60e544ba493792c6242c49b88f112960e544b24a37920a23ac46885b5124119ee33d890c942f055c1ea46898d1228dc0d28a16809b01340064a379742158459b4a2b8ebe043c3ae45db91a623bc2da894a80eb01d400644cf99d2201c26785da943b08bc11086d694331dd46494a0f825e1e241d74133806a04ca506c1a513cd0bf639488b310c61ce42818303013e0bf2502c6d907421b524fec9cd0ebd27b61d28e2f1197232c145470384921c0a4f3cabb07ee279a4f5c12f09da166a0c4c1890bbd044e2bb81130ae9279e2af803a865b0cb4623495192a2265c3eb893c93a3043c044406180c200322b0c55f0ac1273624480888ac3158401d49c3890a26d6086803a89eb063430e84f485230b4414849ad80162fe24d1ca2518a91afe35f873488fb00dc23e43b584c20ed45e844838c92120c32649898c92193c22a843c8f1b1d743af8b4f0f1924ce18a8c7886e30dc44f648c192ce25ac4b180d512c909be43e885b0f9628a413784d088af268c4b28457133122b64b38b4d1335041e17f82f9020e0e0a426c4671099107e24c841e913b0964633488d98e2283a42ccc751a59214e0ef82fe8d1b1a341a98a1e9083146c35f8b748bfb168c60241c794aa00d42fe415f82be071c6ef483d8ca634b241dc03b032a38a23f4c7e911c6137c4b4476588aa34d43b24835821a3182400c36305f11ffe69b82291b7d08261048a5e8fe3239c15489328fa324b43d8c2a911c11a0e46086828f532f0c341cda70d09071630e82510389082610486828edb1fa452f47658c82177a3b1c6910cce1b642278646815b02b42894755825e13b45d44743831a18740d747418a3e261a39dc78106720ea2398c039006e1a946b242858d361de459c8c95090238a41428a208d8f0fc45dd46c38e5e1cc44be86a1832625ba345c59d0bce237a33dc8d711e6257c2da897284ab07d412a45f59272098449143a389da00541d145e386f60df460c803a8bb3234c37e82b51211138e30284e314bd16de0c985b70c92191c69b80291a6916de0c9866d0cde34d469b864e8b671d3c10e87528ad31864310814e8acf0b8c53145418932) (ReplayFast.packedGroup 6 0x22da098c2410c91024630f84eb011612b460b86f50686005c30583ef084a2b1c6e7408b8c5e1e0c25683cf011600a422f8c1081170f3c04584eb0c5e1e0c39284ad026204642c88091024a04ac5e6833700760eec557867507c504c61e784eb0c5e1e0c392808b05aa0b8425686f302fa1bd4563820f0776014419b8d3b068202442cc81310072156c09a43cf8c5e1e0c25683cf03c21a4409a43cf8c5e1e0c25684eb0e4a022c1e780910b36133c37a89c50b32121416a82e10de605f40288d3b068204c669985490b7e15ac01a8b95026a240c33f8130899f00a42308c10826308142678130811712b43c1862f09d6005c19b84250776022c37a83e2875700e401a80890755178e2f184e689732d1420a84b88f9f257c4bd8b3d12e51dce3ba86c38ebe33f43ae46ab890a2d12345ca75147e1eaa2f3c519115914165468ce6853f25546bb892b1c4e0a7a20ec4810c9d0ed61868caa86ff1a44324437780c20132182c62314850be61b582cd025e0e2c1d481ff119509061158d070db108ee2b086aa82fb1bd40be41d38a461eea0bec17d15b2074c0be86c30ee61d841188a9d0f8a00dc4c741d382fa2b640e941db86060c3417c893883a705f40e987730d860c140c986f30ec20fdc5668231007612842ad8591108e04b400b854508ba10720e9c1db19ce24e43a582030dee05f40e9823112e61b0c3b981930482179c349837f17f62f9408088b51c12165428b823b01b20b7c44b825b0e96080c4b988070f9609d402b868a847738244bb84cf0ca62d0a0e9c7730ec105f637b877302fa179c0e9823b19ce2f9410b875f0eba15841b68193116a24e4186874b040625cc361877312ea16743e588b7129a248c53189e10fde25dc14388d684771dcc0bd41d38ee605f443b8ce882fb1d7c3ae83770ac105ee3ae8c6f0ac1032e385829704760ed443287cb0f9205f40bd8831104622dc401889b05de277c13a80cb03a6196428246c38bce076c49c874b040613ac27784d512be235c4ba86c310ee2fec37b890d00ae30e42ce83d1145e1f3a43bc773048121ae28f8a60854b244c4c1882511bd047608e88cf054a2412417c8e911ea2094466460380ae2362077c977127225ec4b98ce70ca6053c65488b711e621f430180ee902b188453946ab9afa1d82001c51f0005026600a86ab095a13b45ce84250776017c2e080988117009c255845d01151fde3c48251095a347a3f7c70b04b229746554797802624e23b4c777169e1cfe2b0875c8e632bb401d47178d361b1a388c6190ee21c4434c885114ae1b541be847b007505860b081c48e27356c52f470f89da3002382c789065e0ea41d3812d0dd7093c01546e18ef21a6464946b98d72041400346b99bfe041405f46b58ef62b7a346c75b05151a263488671835e14ec617466f8c3a094462586d90f1213221a7c557069e1d4a336c77b17c2279a335c12f0f12159a32bc31514a5182e256878903c20cc455a45f1831a2b8c165875a8bb30aec34245c797b60dac24f4507859e141a2ddc48113a1169e26b86ea8483090465a438b825e0b341d642718d121a4c3328a011af228ac1bf40d181a20e2c138882681ff09443bc836b1502169c54880ff16cd169e1b582cb074d15ce12884ad0c66199436f456d89ce063430e875a834b1dd4621836b0ebe343c4e641458c2e051457140039472000c5184141834a0504165836b15761a7c4da828c8a3b05045ab8b911911142612f805304ed130649485ff125912e63b4875e891b1cac2b6419d85320672203c733163d00f6385803c84730e1c11c416f8e1205ba188c69106210fee3848b0484131c3410441d585560752107c00b041d0d863848a2686771cbc3464335855a24ca199c70b140d06f639581bc816b17ac32b40af8d46191a006c0af0019019e05a800c80bb0174006405f80be0032004c00900cd02fe00480be800f001c05f432791b2294c47241f783ee253a08ac51902290b5e2708a5e85230b5c199427d807200d4044841684cb24344b7897d11ae015c42c4241998e0df428e423992ee248c4bd8975127223cc11c894c83b71dcc65a837906ee14720e3c923069a25320c7c74f118622cc39a897a815b02b437a897881bf124c04240b199ce245a056c18f032619ac33180b1015a02ec1fd80c30cde19b4328800f01be245448d8919121e241c0028c850a4e13645368c15116222ec51a8873162e2c542bc88090fee242c3e18819038e233c00a81db120a292c4f18c530d6a15f20edc29503360a040c682bf09260e1c52a41c78e2a0aa448489050e6206342498acf0075037e0c980b1031e02b406f8949127a26fc6148a6d162e1e5c49a8295053a17a447682411239037e33581930162003c386818f0cde19b40028c1503b6037c455868514be1c4c6f082af0c1606342ec88d509262b3c04240df8e1a02c44dc818f001e064c33580b1000a076c336866f182a198c3428a5f052a0a74157860b04ca247c4a58a73031a005406f81c684cb0a7414a8923048305145b041db8cda19bc3358c150162198c4c889430e0a136461488e1125a255c0a2818d01be124c148803a831f064c3358663016202b41fd866d031e25dc38681db1156272446f87131225076e4ba85f303b607ae58b899683b7076c2f9870d0f16003c05d8651048209941a281eb052a))) (q (q (ReplayFast.packedGroup 6 0x79c47180a302d21ccc13482eb11fe0384497829b056503863c482cb01c10ace0f383b511c62014186825b15b5079e0518169100a22cc395830d0e660bac39c81d303ce078e5c381e283cf1e2413482951bc2038447941e3801e1cac12d80d311660c3439c8ca9089a03044328805097d074e06988b3195207c4395830d0e721134017880503c5028e069802f100a22cc395830d014632a439c844d03e2074c0f1ce5305662e1c3d941d3801e0ed40f388cd02b20f7446c415981a622cc65481f10e560c3439c844d0692074a051c5e901a600c41da88210fe61cac186825b11c6078c4c3830f11fe18a4319861d133a25a46c589a502b205442fe859d10ca123c25d80a30ab50c3e402863c83c711041ee8e35133905a63c484a503c60c3c1da803701a600bc459872b061a32a439c8651089a07c40b489870a461ecc6ae81570db6094447f430f81a600bc1da88b30e560c340078ca90e7211340f8816903ce236429187b30f76055c1a441e78bd20ad454441698ca22e7c0b441e3894a1e244598ca90ca21a5436a40fb8126025c276801a81c3094427483ad01c2049c3fb803b0032091a069c80504b60c3413c802f11661cac6548739089a034c07d85a90f66201412d830d04f222cc395873901a632a45a38031076a20840f3884f05e603cc01f851f190602a43ee881b03c626cc1a8834b0582020e5f8808283c7201412d830d11661cac39c8821109e320c293834503c603ec0ae8b470e660acc57388f30c520a7418788db064e234c23a834701d200ea187c3451bca0c3c4a6429d856623cc14e8927123e19ac6f0430f84a208563c4838a81f7201412d830d04f222cc39587390342130c07d41a1876a2fc207dc72b04b621944598ca9100a0c3413c873901a611340ae8b47005e00c41da882104d203ec4ce89a10f660acc6e381e7109e23cc3a182f3133200fc2d285a30f3e1e8c3ef87fd14a6068207dc8b30e560c3439c80d319521134410825b02b603ec3d287bf0fbe1ff4626851f07b505764bb802f876a2fc445983b5042a00c4359830f0fea1f643958c7d13661e84186873919522084402825b005e057413c84c300a60f6c43281a105e108563d0835282bb22cc65486530e560c3439c844d0722208412d87a50f7e03043ef87eb0ffa21940ae821500860f821a9c353001e22cc65486530e560c3439c844d07222084402825b18fa0c3c3df87d90fea1fac10a83db04ea0acc0ae800107c304ec6f643db91661cac63e830d0e7232a4410825b0986014c43280a901e60f6a1a9c00f11661cac18680310e7232a422683911042201412d8269168e09e414a82b301a623cc3d287bf0f761f7c3fe84c300a621941ed83450342365c5b08b19135106861a9835503422bc21edc5bd139e0f840d0434991661cac18687390a4632a4226882104b611cc3f7403190422014459872b061a1ccc12d81930ea20f6c6548739089a1d0400787f9145a09d45c381f10f4a1efc3ef87eb0ffa07dc4238215007e0d2401880a8869300b41a4887783ca16f2423ca53130900c627e8865154600c210ac72b061a096c1788a97042a07923fcc72b061a1ce439982af03ed1fbe06088648e8322cc395830d076a1ce40c9874087ef1dec58983f68f8b1dec35184ce87b70f6c3f783f78ef6133c1fb87c48fdf0f6c3bd8b128ea322cc395830d195219441ed87771042096c3498649039e1d4472c82ee8ea30f6c3bb88b319521a4c2b0875f0ca235e2070c3a716b60382353c51f1301162e34986488a971ddc2a5447389fa12ec09d8a9687b722cc39581930e660c340cf8738818307c40608030876b0f6c1da88b3061a11cc529898a88e70f6c459873302fa162a1edc3b507b510560e08414823b09a408e88eb053623321f0c02d01510ed645983b507c22cec5f543e1876a0f844598ddb0d4e1e1445983b51bb611cc353c7331c222ca2239c47300a222cc6ed86a70d3b0bac65486718ca214e634886710c910ed61f0847300a222cc61c8ddb0d4e0a0c46b88050d3a1e1c12d830d0d4e1c9427586f504d20ed401088f30a7212dc49646a78c3225da34ec30d04b60a5417282e704ea1a9c02b8c3c87c30f844a6447387c222cc399847303ee2ca2239c8b308e61a72353c30d04b609d44528c0c88e711cc3d0880511661a9c14186f50c3226046ed89848d4f0c3412d88d9076a0084492867711e911ce23987a118a11a76399858b833e2ca2239c8b3061a11cc529898288e71cac12d87070b3a16fc43243e1904222cc5d8834b0ca216f40e7858b0d3a16a41c3880511660c3412d8b3b08e6294c1f0837f00a10f8640288b3061a1ccc1f0897f07320c9a34ec58b0d6622cc3da88210696273c0648bb1089a096c305c84f0f65162e459872b12ee278461c455b8ff231322a5c3f71aba133e589873e8923187462540318b5a00c2111c2490f1204bc50783ad097a088a238c029004a15120b6c27f0dfa05b2236c67700a1002603480090b820a3222fcb571ab91106308816887bb18740b443cf8922152c2ba41158a9e04521e5c3eb08da11c428043bb9c36381c14641c7838e1d4219bc653168222c451a88b710b61d3c3a985b30d0e03cc4eb884b066e11041e58428866f1a74268803f186d0b860cf85bf0b16231205dcd3b002602ea107c4a707ba109209ac4210d4e) (ReplayFast.packedGroup 6 0x18840cd870d17a61d3c46288c310b6036400a81231b6212cc0e2840317520fbc024804705f604dc64d897b1272030c07040d9833e16fc609833d12f609643de897281471bcc0d080e9008205640f1867716ba02ec37b8ce70dea25f431080d91826028c2ef867f03de004c5e989770e9e230c17088b30c06284c4bd8147884225ca051c62103420b9439280e901b21bcc020815903c608b4042867716ba02ec37b8ce70dea25f420781cd0cfe17740b281c902be05340a3818f0c9a109c0f380131272071c0f680a31185079e6098b5d0b7e2f4c0cf874f11860b84431820c831f19fc32886411c2a31545e9819f031d073607481a10082304c379815903c61884116808505ca1bdc37a85e1030e079c0e6824b042a194470a867d08aa315411dc26512f5085631085e1030e03a41f781a10082304c3798159045a021401b80bb19ce191c32484270ffe30bc00980670b7e2f4c0cf82fb060625ec39c88b7116225c442d8839048a0836280860283c703a40d082e50c421a4442a87851836094420486dc81d3068437b86f50c4203a434887851836094425b81a38c7211e436e40e98c42068417281a30f0e1c9426a82830032056437980bb0dee1bd411681e31c9203a20f1c97b0b7e25dc4b7851f0f9d03a64d681871aea078c352803b024e03a412583af1a9a07320f1c5df0b12323445341a38cee339c37986f502b225f431081e30cfe177c0d1854912e625ec3a68bd312ee194c00989391876027c523858707e9068e0ac897d0cee1bcc6c980bb0dea068c4bb8923175e24e400985bf033e1f3a0d1cd9302b219dc5ae86f30176339c37a88c312e6248c12c81a31272004c2df819f0f7a25ea0f1c6f319ce1bd40f181f7802607be49c81ed0346230a0f6c9e31245078e6c980bb0b7e067c3e78976838f372c5228c80838b0e840e581cd030e35320d0c6f302b202ec33b86f719ce1bd44be8621038e0b7c5ae81a1035e05cc0f1801312f616fc491894d04b20b7c18a8ca7102222cc402886516fe08340f641a196ba0b7c05d897d12ee071433f85e102e6078c00981ef0341078e5ae8939040a2d244bd83b5102232c448f85c511a107164bb8b5d017607120e3c67702b218840e385e102e6078c1cc86f312fa2d744bd894d19ce07dc4088ca7124507de67388b3076a1ed449c801319b1078e673897d12ee2d740f181ef916e204c4918ca71299078e5ae86f301761bdc67386f50342004c49c820512f60ed46ed881112a62ffc49441c78de602ec37b8ce70dea25f433f869112ee2d740e2c1c7118622cc0d080131272068e1da897a834325ec0b481f713c21a9a0b4c4d316810566310819302fa1a8c3b985e1030e05a40d082e9034625dc0e286f50dee078c0ac81e78fce333432441e38e96080c0c9817d033e364c4bd88b50f9d074e2108962838b068431086a305d2068c4bb8169045a1dcc0be81930dea1bdc361871b038a25ec6c9874b0406064c0cf896f0e521f3a0e2c015010a05646d887e716c9068e3b886c283431884351816912f6064c4b786a3102a248c31086a30ee625340be897111ae0a840be86210d461dcc11681690326057428d8c13034207e42a4882b10a20d144bb841f12be02141bc8a331271068628d886f11662b74673415d82ba25ea0b4c5df0d5612e20aec72912dd056600a81a2827714bc5f140e58ee21a6436140dd8eee1da45a7869f0475036e12882e319850036006802a81a704bc16584ed0c5a1d5400a8b9b181201cc107802b01ca039c3a2803b09422f340f740c9858a063427386230eb503060c689f4815318a4541408381b61ae2021c66306fd00c634886650c92191c36b86d50a76087c23b844f04a600ec19c802b0e9203745058688805f0b64507402d849600aa000c03112fa22cc395802d033631f4000402d805a22cc395830d00861ce4402826917b2074c0f14001805a003c4598ca90e560c3439c844d01a607c4410825b0f4a03043ef8000805b22cc1da804319521cac1868739089a034c0f8802f1042096c4ac834b0b7a273c09d80c90f7e222c04181a110ca13f4016408383e23102021c02f0086028c069882111661cac1868ca90e7207c422680a9010616f409d8c6301c322cc654872b061a1ce422680d303e21eec1da802f13560534018825b11fe03040708349005a2192041c0d3116632a4395830d0e7211340f880a3008602a43d2881d076a00bc4d5807d070e0534018880504b60d4404188ff01820b04070827509862192054c3b5005e26ac41088050e560c34399825b04d20bac061852d01922e1c4c982f1052a1e2409783451515010e051838710422014459872b061a096c39c815d008614b40648b8703a60bc4479834504a20a7410a8970808722cc654872b061a1ce422680d303e2003c410825b0f4a1f7c0b4801d03360304000c86502b200b4000813b05de0bcc1aa80a8805b034c4598ca903e21cac1868739089a1efc3fe87a50fbe208412d8c4d008602a401680f310ed05a606988b319521cac1868739089a07c43db815d001e028c410825b0f1204bc0e980c110ca23cc2b383450b7a04ec60740a3805e0ed405189ab027a2382051c16911661cac18680a30e72149c09e88da82d322cc1da80a31676264a070cc771b160b2c0c681c481470ed4402830d04b6079c4718021076a)) (q (ReplayFast.packedGroup 6 0x230c42d80d8836325c44be81b3002625bc2a68ce704d21bd431a87330176149c0d884f105d200545ae84b5037a002c2a181df1102230c1fc847d05f906f64508d4d199a1f9c0f641b39272339c4be83b5118600745d78922828f230c459814712ed06c64be8971129a29f446b41138b66044a0cdc59d0ca6215c42e885b0f92282445b88bf04d61cf2047c159011d05fe13485690c422a9a0aac1b111e10246020809082a3009c02840f7804e0012033c06705f5032e4618863118a216c29084cd018a140a056c34f0b66275a047c1930d4617842ef83f107de26241138206806705f414e82f0803b152400e8ced17a60554009893900661e1437b86190d22306c0d7890d0a7630bc0218a2112e61a7421d8439116e0fd44038c17004e23cc0028ad711ad00ce37a801d0a9233b44be8bd30026055439980f6803b1bd400e8bd3129a00cc479808f0ee225dc4b787290a0a25ca019cc39015a25d40cd801d12de1ca40478bd30ee225342ce86f712ee243432985eb13c20c5445b88b9116208dc43e88851132207c59f88bf08d205444b8854f0f8e275c3fd84bb036600cc3858c32806700cc3fe89750a92248c0bf85d50bae19fc37381e5019506ce39483b10f320fac12f85410b9e1f22065ca6b0ece24e41a282ee815b00740ac8bd2803b023c4a6873303261e444be8013127200744918b5d015a18c402886f7121a0ed44088ca702e606ba056c013127200740c98b5d0b8500764a6819312fa004c49c834b011e1ccc3c88549015a23cc06586190dee0c44348890d19fe00ec00e8bab0a2e195412b81cf008625ca065c193193e170a056c193011e1ccc3c8874302a9023e2a480cb153a2f4c3cb80cb0a922a745e9897d129a0bac1a580ad12462d7404782610cfe37dc46188b310421232056c549153a25f41a58bd30dee24341da8831036623cc00282ab193e0e3c4638971046615c412b82b3015a25ca0d9c74300a1023e4a680cb0a922a744be8bd3011e248c5ae86f7121a0a5c02882eb035e14ec0b98c2f19620dfc408865119f1032e2a480cb03662ce45e941b3819608e4399819312fa1bd407bc02701dd032e065805117a5032e4ba8977129a08e449c83070e5603dc399854903261d8413a896f033e0d1449185f5037a1bdc45b88bd121a201c40987af052e06cc61d827303d200fc27f8215019508e6009854905822f4a07bc6bd12ed023e4b88239052625dc35e897717a617a44a6854905c224e407b86210c3e23cc4af823d011d0a4e11c8bd30c32014211cc549153a25344b882df1272064c4b7851b0bd215244bb82f312be126457a82f90ca625cc149862b04710be66a281bc84731ccc11c42f38e66187c31a823984ea08e2178c7610eba0de434f822c85c3004c5e942df8a920b063b0875d06f21aa411642b78ec21d7434f8d1a8347094430e81a30bbd0a3e4ab82a31259087631984a90849072e16885c1051d06a64bd897312ee307c21086a0820b0fc4251842281fb03f4082809a830307240fe81ca813318cc04c4117856e2c34160811703520c5c3cd821d03010b0663287368567186434886d681070b3c53a835f01061eaa150c787025e32da14fc4d70aa50a761ba857f067e043408486b084eb163c54e82748527184c1498b3885371d7c2dd8646852710545ed4275998e1d7411d8760806b00e401a808882ff1f1c3f6817e84ab04946888094848b1c0c01d423b93de37741c0422382ee088a116c089007636843b0422395622c0c3f1421f86563942050caef0d05008e421883f016a054401180a10f3108561998794841b1c744ba41f7875a03a418041ef826e26620e3c1c7133105be4bd816f121907b6622810681ab23ec06a88f883cf0e6460b808a83c72434479894d12f62a9449141cd921625ac478894b154a24820cec91112522f244a988f9033a267a0e3c91311f60a7c4d341c5915e301c47c418f8d2605ea06fc62301bd05b602f816c81d3087c12a40e181d203840afc70d13b903a6070806f01d21e240b240e981c201bc0b282d9031e1bec0e284a702be03a44f5845308c213b40978a690b3200a40e38a0508361a445db800b1a71071e16c86fb038a129c4f5812f09da166422984610c8e3574362810f0759057e16c815f0df60714253812f09da16644f5845308c20c841d4836315d200ea0e2c4ed065e063c09780e100de0b640b284ad180203a42a286fd00c607120d0c83d12e5063e0d08db5031d071613f80970b622ee417f41a185b215642ae803b02be063e070806f02cb23cc551897682bf13b409784ad0446300209bc51f096a1c9c32986bf0e6a22c441c83370a05038607082a7124503a6276812f0f12300457c8223075215846d5810f0ad5038603788f2818704bc38740b796ae02ae198842a81471dec50682f8810b077c0eb8067015610c4015407985260a3416885d080d31bcc4bc404d8c66312a013c159045a188437a86f319ce1bdc33b81a101d2010404281e301461c6c061867f0bbe17841f7818701c2304c0138069009a01e401482150ca208ea03ccd35114d013600980b7009a01e429a85110866151a013c1a101d21884116808501461c6c0ac86f50de6339c37b867703c6030c33f85df07de17840c380e1004e009433e821481c3048c6888ba8818725f40fb8041006e2d7417280bb12fa) (ReplayFast.packedGroup 6 0x11bc4eb87db109600fc26883b31659031e2a68a3510721d4c2d985510a0603cc1ad40a59272004c4b784b505020e1c3c280830606294c1f288b1146a20e43a985b30a02140c079846f06b5027e64f86e300fe24e4009896f096a339c37a8049014e25c42938677013e25cc4798257129a1e140658609053d027e05386770dce01fc49c801312de339c37a897112e6235c47982b1142d01fe67380a712e2149c59d88b710b6027c57088d7014e25c42938ce7167622dc42d8733013e012435983b5118622c40528c9f0cee1bd44b988f304ae25343c28c170196364c03f40a59072339c12d86f7017625f400288090f9211b44b7854d0a02140c5b885b3077202942a885a513b1027e37b86e5096a0014236896e809301240538733013e1bd44be8c9f0cee03ba04fc0a7009224e44be87330dee1bd40028677165501264b880a7009222ec43988b1107222dc42d897d0e6602ec37b86f519ce031c140852705d6004c4b78977096a15341cf85010a062c1c21380d7013e1d4c3a785b301e619fc34388a706b60e1c5bc409f8e6602ec4b880a7009222c441c897d002625bc2a684b50a4e140c04f8501084e22ec43988b710b625dc5838ce7073e03341678a751ac60d7c6bd8301029203642e08c9f12be0f5c5d640d992de0e7c46b40cd92fa1bd4383897312de339c37b87330f22033206bc733017625f4009896f0a9a140c04f8ce70dea1bdc42287ab0e0e1e444b980cd929a1014065835d0cee2332065c2d5193e30fc4af404992fa1ccc05d897719ce2cec49c801312de153437a85270e720c6c1818b8d16821bdc0b4842105920b3c53a835f0f56020c0ed809f00921ae438d821301ae219c43183a510b621bc074839f01b22e6c46e40c78a4e230c4598863076a1ce449c8303002625bc4bb84b50a9a140c0b4809f0f550316485805711a9029e37a80c6807f00fc06280a6818f032c4b8897d0e6602ec29380cd01ee25bc25a854d028e34cc0638921125224ac0bb84d70b3a1ba42f7885710b621c41f4865d0cbe28d441c879b0ea616cc28180f313ad031e4b8897d0a9a12d41c387330176149c0a988c51186232442d88b310c621cc5a087390a02140c22180c703e603645a689650f7e167441487cb06c2096418f415392e225f42a684b50e6602ec293874f0cfe054c42b885b107206c20a9c97d12e2153439980bb0e9e19fc25a85270312054c43381b1916e140463d8b408313153422b86810bcd054e4b8852712fa153439980bb171616cc25a86b302a6258c4cc84d7079a154426589d7078a212c43a84290a0221044348661117607cc39c4153896a2d344b2859d0f960964673414792e225f407b896f0a9a12d406680cb0e6602ec29385cb028e1acc0a988b71162216c51a81770e1206c20bbc921169a24a20a9c7850c322d0432880270d2206bc36a8a1d099206540a4864a828f1bdc2e5897d0a9a12d439980bb0a4e054c0a3874f0b6605dc0c485e7125a215c0d8cb8b16e106262938739168207cc3438421059224a44888b8b171a1ee20bbc97d0a9a1ccc05d81530a4e22dc45d885b10e6179c5838963026e009c47841478a4e231446188c910b622cc43985e7160e074a07bc6f700a2009c009893916ba0012066c0cb12be03344b940d58dee242a066c9710a4e032c066896f028e22dc42d84d700fe25c406580cd12de004c49c80510dee03da066c0d512fa1ccc05d8527096a153471c818909ae2d3442b8a3910b620e443788b70a0615dc5a0873902ee03b40f98d330b6603320c4c9211562252a0bbc5cb12fa1ccc05d8527084205dc2a684b50e122e2c5588b711296215c5a640d58a4e230c459814701aa25ba0bbc6f702ed051e39980bb0e72004c37b8e0881ab1ccc05d852712fa230c4598739168207cc464887310c612d42a685010a06110c06380d501b3258c58387b281ab1ccc05d8527118622cc39c88c510b62d344a5831519cd032e0d886f5028e01444b880d901aa18bc359897d12de153469987330176149c1c386f70f0a305c0028c131272032c3a787530cfe0d1458d824f049206cc5298303031106ce2a685b3182612d445b88bb10b621cc1ae833d12e6309c2ce8b8b04c61f1a0c4cb410ca21b5425484a30056284401d40cb8a9a12d429388c51186032c42d88b3099a25cc5a08a530a56209c001c057000505de4828add123d05d651a88391089044e2ce83150636247c47782590532055c432817481ab25f4028896f0a9a34cc39980bb0a4e1bd437b8be9195a0964089807d12ee035414c81ef0d0205dc111840707ca1d3c1fd865b0cb20c74464835706b22f9c24b82ec82271ccc5f482590a9a12d469985270dde047426d805715c216e41ea8859112a215c51c85ad03e20c7451a886f0226266a0a3c6f50362187c06c897112fa1ccc05d8527003a2d740d980ef002606241f883ef028e1d3c2a1867f0bc226240ee8194828f25c44be86f501b206cc39980ef0026051c4b741898312177c2f281490cfe1a946608313100106ce5ae81b10c3e036437b8c17000a304c49c801318360fc41f782650ca21f940d78691032a05244c441b181b225c44be87330a4e1bdc0f140d9804e25f437a873303622cac5ae897112fa06cc009896f0a9a339c13486f50c6a1ccc05d852717ba09443c28c1709aa2c6c33f874f118a)))) (q (q (ReplayFast.packedGroup 6 0x96c403802111e5004667386f50046237471e88f900ae004442d8807146225bc009863d1271004637a88f919ce2374158802312c6004471e801d02fa25f445b80830f0e0204553808b14f219ea045c6f511f2339c46e82b100ae008c00e817d12fa0144009893902fe2bf4338814e81071ccc00e817d0176339c45b8c7d1066208c37a897d12a6195c3da8bb112de14bc00989391b92096c62d860a8103339c02b86f5059e020c3538051002624e41da8afd0faa19440408b9f00d636b2041cce70e6600740be80bb16521ce449c83030026020a03fc96f0a3e12d4011801d02fa25f459487b514a624e418180830bb5012645b865680672a9c63e8033146e09643e587c90f821bc4462887910ae221c40b80f902aa06ec2da8bf7161100ce5e48e3d0f66112c31240238dea0074275817d12fa008c49c804903ce1e0c317872519ce00cc04582d316ba253418c88d680931ccc00e817d00460244020c0ef12f9008e00e87330026012403f8041013e339c05280410f0e13ac283861f0045029600e817d12de147c4be8977014a22dc1e440a5900e25cc46b88f31246055c44e409f803a01fc399817d009225f4141861f165501fe399801d02fa012403f8091804e307a047c01d02fa1ccc05d805b121901fe00e817d0e66012405d897719ce016e4b988f3151a2532024c01309d6079c25687830dee00cc02485910b32016c2388db301c60404449404989d6079c3c1862f0e4a012437b801302fa15ac5ca810316f20d0408c4049895a00dc02d8ba3037e2f32019c62f095a02445918343090a14c2011c2cf06be020c146828b064a1ae47118371032d007637b801d004601240c9896f0e5212d44b887330dea00cc3598bfb124624340d4820d140500ce37a8033004600745fd8049032625bc39484b512e2149c4bb807f124625cc486820d129a09643e48c1710ae2d344af407f8dea008c00e8049032625bc39484b512e2149c5fd8923121a08341c2403399ce235c60980230092064c4b7872912e2149c1cf886110b6203445b8add129a1dd4019811d104a24e450c8cbd139a248c655830318421b3434980e880671bd44b98049032625bc46b8971073e008c293872910b622dc56e894d05ca1dd425a801d12ea2fec2ce819b0b7225dc5a48251056e28641b28b831399007604f801d0dea01240c9896f12e20394019401d8dee1bd403f801d0092064c4b784b50c3e19ea03fc15900910076024801d0c3e008c047401d803a01240c9896f12e21bd403f8033806625da03fc77114ad00ce39484b50a4e00ca00ec09f0dea01240c9896f0e5212d44b88527003a1dc40198976803b01240ac809f1b26007467386f5004601240c9896f0e5225c4293801b014a1864390871f1b6208b463086ad02220c2458e8939062a286403f40a5882a2ce204fc0230092187c04740339b261ccc3e740238092008c04f803306ea1d642e34033813e00cc16a8023014a1c640e083ba814b012401982d50195027e011803305aa012404f86ad1a4a0eea04fc023009202946928a6f009202941b58a6b004635cc4b885270ee219dc04f88bb10e601243b8897712e2008c00e8527160e0df41b58345032625bc3948673129623c40ea80d4814b1d9c024409f832625bc39486f519bd00ce17a89710a4e012401181a50066027c0c9896f14a625dc21086f51b01027e0c9896f0e521cd43288710806701240d289710a4e22ec4398c13003a07e2011c0230e3600cc39180228067012401981a5013e064c4b78729096a25c429380a706ea24e437b86f519ce382412d80b5116e029205ac85b100e1f2c66d859d1815029e06580488067008c278895f187201240c9896f12e2149c5a6885b116e10844bb8033127202941868ce6814b064c51d896e813f085c0244023814e01240d2801d032625bc39484b512e2149c37b86f519ce085c4bb809f019a029452988b1103e20e4280842700460d141ba8757127222442de40238e5212d42938a53116220e42818501116e221443e828b02e602d426b820d12ea25cc5618a7707a604d41db80230795029639483151b02255405286530b3a09ac67240b58e5212d42938a53163a22dc45888bb10fa216c442883910e6132c61585290a02140c1e78449076608344ba8973158603b405a8178819b027c02480cd0195027e37a86f70092069405382d505a6027a066c04919ce029c0d289710a4e0d141ba8d2506f624e432a81cf04ea08ec20e40cb8ec2342c4fe40a780921dc4053836b059e0504244813314b61d82053c049006624e43b886f70dea0a040c9896f0e5212d43998ce7042e029c3178725052a0b541698c13105e209415281d1072a228a053c0491c121bd43b8819312de1ca425a89710a4e25cc3d68a3d169a0a1c49b40a592ae254c09a8954813f01240c9896f12e2027c4ab895312aa242447781570269027e3698049032625bc39484b512e2149c04f88b7117222ec45e885b113221cc3d7897706ba029418a8b63111206ac46640a58a4e233c474891109b6046c2fb823d0ca604ec2be81170d75027e3948b750e722b745df8d8080ff149c4ab89530b4e252a019c7710065012602480a712e225f439980bb0a4e339c03f8939002625bc2a6809f014a25342a684b50a4e1ed418a88b711620f9442d8a35107216cc1a785010a06) (q (ReplayFast.packedGroup 6 0x24a4577892a81bb033401989b7001a1a4c5358b2704fa1b2406e897315de313a06ec375138612c206cc0cd006626dc3338089070e1a4c1d580d91afe00ec3b3810901ba29c43a1832b13e503663498033075603642ef80cd0112121453580dd936e322a06cc6930c3a1b24593875d0f1a1d7c0878481144620ea06bc00917e10226004808912f10316332876b00661a4c14d8a14811325340448033136e00340c140898ef200cc3498a59050a17340444079814a00ce34987770ebe037434987770a96031420c8079006625d203cc1931672043c2b0885f045232e417b83bf131100ce00489790d26003406287770a9600cc6bf827100f212b406b85e90bda1b5436e899f127e24a44a9865104660a8c13640d7818a152c065c0cb12450356319801509da315a065caab129901e6004807912f22b44549407992460334151894c806b002409c892f085a2562019c6931151003600687770d2600cc133873e806700343bb89fe801b1a4c33186470196064c06689b7006a00cc650800d192a035437e80d70ece0bec240816716f234d42628079151d035e4db8375151d03563498663006a00cc0668647015226dc213819312de1d2c101819f01aa15242408089172a1404181886911761ce44bd40d594d6286a01ac0350196073c34981930dfa1be449c87670eba067c1a2890d0ef219544bd4035819a1a4c33186470196064c2408035077a2fcc71285c8819b00244bc40cb8cc6162a062c777031d02ee3708ccf0db102d600489b880e701cc324405b80121d7c02d8766815b00245ed805b105502a60ae819312f61c9c4be40a78576239a052c9b714bd027e00a8633032612b427685610b32164421280e308ba151204ec2af1299024e1b580ca812305bc4a6408f8e0e08d405640338ed600ca045c3651055021e32384c90db1021636b85810db1020e16683ba81033694342407f84a202a2039c647001b07740eb8085007610bc21b800c805b1e0419c873b074e04b4016407184a2283a02dc5610f250166171805d0125015e30a86a301be082c2ef8379030e16da02ac3311a5d01460b186171a01012634886d8801300245f24041936224c43e688e480671994349829b0eb9008e15c84468043129425587891c560cbc5248101025a217c038401f80861a44120401d825e0b1c190835f07521e244f6401b86da0dbc01d87770d3e133a009c2c3095612942748704802309446fa400b88263232004c6f70046007437a801109de004c00d80090f06008400f86190e4a0b5401985e10bbe002c1138087077e193a019c0090d22007a005c5e10bbe06540058086803f007401186f50022004c00d800900421e0c35984ef19ce1ccc0be80bb12fa014464f896f003e0b5439280270066357401c84a500822e4c095809d01ce166a020c6491a0e1b6a019c0270ad600ec019812b0d2e2e4c6bc8e470c9100ce04e86cf0b3211c40738da2804f0494039809a80431e0c2778283025e0b9c04d8021004e36c408683ad0da22be2013c2e7025e1e0c1228ba4804313bc09782e701360ff43c18037094a2e9457c859b090212141cb80e70782326c2e0401f8a3e12d40dd8733038e07340ce859d07a2044c13784e48013002400889770046004c00d801d09de1bd40be87330082023c5d28787025e0b9c6d880fd03ed002600f801112ee008c009801b003a1bd40be897d0e660b54077808f1ac60d7c15083fd03220c94004401f802225dc0098ce70dea008c399801d02fa02ec31d828300b5004e00e801119ce1bd4011873302fa02ec4be8151073225bc4bb84b50a3e30e43298d2d116e009c46083d10c02340c106826e80231bd44b986f5002205444b780230e6600740be897d00260084019885909be007c01388c0803f1bd40a8896f003a05f44be885909be135428f8ce700461e0c25b863112961c9415682d3003d00ce37a815112de147c25a8ce7004600743298033116e216c403887b09a2259c2d784b7066a252a019c6f5004e194c0a8896f0a3e12d467380230e6600740be80bb0e72195c01983d1129612dc4b3403382fa25f44bb84b71296255426f87070bde167443f826b1531008600986f5002205444b7851f096a339c011801d02fa25f423184d110b622dc32b8d2d11a6194c25b88e0802700440a8896f096a339c0118733003a05f405d897d018a015c1e880131a5a22dc01082190e121c1c468867711bd00862ce802711bd004e01180c507a2339c029805700b21bd4008815112de147c25a8733003a05f405d897d0ca6197c32e802711c21edc46f84b70cf21c1c2f788d304de0122008cce70dea008c399801d02fa02ec4be8011002625bc25a851f0042219c45b8c7d02b62ca469686510ca619740b8878300fe04745538a3704b2020446687b702ae1f6402a805301ea19e42138b890065015602a82768103015c02a8b0b02ae16b42d788f109be189202ac80310161f2452085ab09a1008643e885b100e05540ab802100ae0ac4268825d04f6142402a831b093500860ab88d508c6182460e84d114520f1c04140138022339c01180131272096c1868081116e21f4403802111aa2334231860902ae307451483c704f2020e32f865d0b4227c2010c0110102008445b4081802624e40288ce7003a376c65489770ca21e0c30c85388043339c0098939061a) (ReplayFast.packedGroup 6 0x84c0f0804b0062135407c812f1b2207543a3802c809707840188781001e03e416686fb00963672016c03105961e042ca859b094e11ec274802c8427084c08b86fb02862a22109c1e100a300c426a8d9101f200540ea82e300a1011e171804683c31be408481e10df61a1414a897715d6244462c8211840208220facc591219078637d81c982861a120cfc451033d05a655b898c822b157c2b08d250b1903de104808f8392297a01fc4b50e5a003c2a68519007e0d2c208832d14be0784461844507fe218c28083b308ce10a4424849c807f14642a684b50e5a023c46288c31192216c4318873038213342658501042604542ba83b3109a00fa047c5190a9a12d4396800f02d2293c2d9874f011e0e24347846f01ed01e60a1815e8063033401880b500f10706292840a811f14642a6872d001e293c04781690fb60704437857707121a120e0c4b5147207020f0c4b5149e146457f41c190c6133401f821281130a5410040798df604d43424031819a07d403c84dd00621be437d86650efa243404e81c0806307d437c86fb03c21df43a180310c36242c4b18ac911e101e64a6808900f108366fd89411226299450f82111c7501e637c86fb00f102260fa81e10df61df43a1803117b22daa03cc685011201e20f0c0cd0df207d437d81430cca1df40f081c18d0a2fd454984d501f236442f484ad002a070436a41e183c2059e0b3897283c307d410684ad0efa186c0f0871700761bec0a186850c3612b426a80f9002a0e8c092842507de2b1c2cd420d8df6050c105cd910d09081e15189210c0a24a20fac6f903e9080e04a816483eb07d406642018c46160a0fac1f5129a25cc100897712ea274c1578b50840325dc2ff81670c6e1c54555829511ae04cc49141fd813a1a120fcc09d152507d60fa80cc83ef064c01d41f58df207ce0898bd483e31bec0a141ef931a18144b0411b82f201cc0ce409585a2046a035c06b024a02520e4c11702ba00ca0cac54d12f902f60ca80bc838707240e18633105907b64a682a3124507a60bc864c83cf00041a888c302310796337864681b301a406c41db82fa191a0ecc0011a2507563c081d50a7a27ac253833883a312ec3f0879c834f05fc0d381d083af1f94650864702fe05f40bc8dc100760c8c0334047825e13b402341d58f0237d43a4824b0a7d04fe32381d902f200aa039c0b91aba01ca03dc07b0099026e3a78af70ae9014609787810e8e026a023c01517362ea4028804707de04fa0e9c0150c5a12842768b9b179a2e120e8c1c7039f05fc05ec18f0271026e04d88350b2901ee06d863304a208bc05e869b00f50736059819c8337370417d4197832e066a0bdc76102f61a7c6924029807200dc34d86111aca13144f486d907e6094c0fe8acb0b91009601480250349071e0c0818900550706211848718ad06fe093833080ff1e2403f41bd8172064c0cd41bb894a063c2cb410783ea090c08341b9873600ea07ec4ad165d03de2808c5d0aed02fe01d847f045602fa02cc12900b102fe0cb8300800f02fc003805e81e702c407e80f7139603ca056c493015906de2c188e8836712d424a8a5280ab217c02a41b18c361a320d6c1910d1906ae09581890b2506a61618200803f184400f4073994201ca0d3c0251995069627d8544800f13ec00340bf89f602fa0cfc4fb08790676289896e833714444b741979b7225ba0cac43512dd02ce059896e817302e44b741938aba25ba0c7c55912dd062629b896e830314cc4b7417f887225ba0bec43b12dd05e6219896e82ef1ccc0548adc803f198c00f41718e521afa047c72d011d02de30d80b682d31cb41a74099858e026207fc14f01fd01ee311807a82cf2ccc066416386ce3412041c4e90105041630d810482bb188c2f1415b8c4617c20acc29718fd055e1618dac82ab12f40d341538c2a08820a8c7810ae5053e3bc8a0c829318b4604408d8c2a0232073c28f01cd03b626080ec828f00344be4143961e033203cce5700f105066ac80d8827f0f6409f4133802a13b4013813282770cc44e54133831a0054099411b802a188c08d41398a1a25ba09ac09d121904ce311811b048e0a2208ec51512dd046e0c68305030229ec5b0409f8c662fbc3bb809e82331cbc3a9404193820822004c0090081045e004814282270024357411180121fa2084c0091581040e0048d18820300245d340fd8012174a07cc0091bd503de004840081eb002427940f3801223fa077c00909ed03b6004892e81cf00244d540e580121e2a071c0090f1d036600489b0818b002427c40bb8012238a03cc009134900ce00489ba801b0024006803300f2038a057c00913721c4a044c68515de0abc4884079819a1a4c06c80af0112002c2f480788113002406c80e50fca1a4c65080af01120e1c062803303261b1c559861b177606b41f78d7f077a34d403387670ec62de422780bb1386040c0dc81b7043a13dc02f8b7a8017002c2ef40e58012036405786930c9200cc0c980e5185e00a469a8c1b177617a46b48a5f0199039600480c500660224006819312de2acc0d785e9095e264c4d8899d128a2f3c4b48a61116e216c5a640d981120e1c01981930cd20364072849f0d921d940d78c2f14410396004800d0066038e4bc89b70305037600486fe81b3033401989b70112003406c80dd1496))) (q (q (ReplayFast.packedGroup 6 0x1a40e8801700a203c40e88069002e00dc005803d81f224e404080d90162209405d403780a21e2409782cd0e0600f401b8082807b1844198803b0bc21314252819107e61b542e0867500ba03ea018c92313c624e200bc017019900a66ae8646802f082c00b800b03a201a4486897d034625d44a681db096a195c61488b701f2204c014803d124500a631384ad09da03541d1801505a2121c1078abf005604ac0e9401792fa005c10540039472000c5184017834607440348017001625d428f81db0f1201fc3fb8251073a0c8c32886750cfe02cc6354017819a25f40d18939008a002c0e88e09002e244c48481d7069601a425686270a3e294c70788bd0cfe1ebc331859f0719005e49c8045002e03ac00586851c121acc27080290002230c418803112a900a600088c304b608d428f8a53044622dc01488ba808b25f4486801703a224e40d186851b221354186825b024e1e242568dcf0b32145c07c8549021a088c0f3804f12460b3404b4017819a082c0d1890d12fa07440348627095a005c31380a080530004461833b0f8e1f4c186825b00da01140d985a50135005e034819f12722534418834b118e198c6ae859e8017033403480fd03a20194083800b002e0444342401780d2013425681bd0312071c33a80a90c220934024400b820e18441988017001606240e38675005204c401d400b802e0cc4005808480ab062c5da400b8c22063c00540178662013430884ad002e071c2858243049a333c38b8054802f12b405e8017011a02fa05ec7311aa2063c05e8187032d041e02686110272064c05c8107023a15ec60d4107824a02e40c98611095a13b40d585930cea071c11f8373020e012209cc6110662054c014803b010a06240e386750263090c36b85850db1021619886110076002c09886110cea08940424029809a1844252818f001606240e386750a1600a4083c1ff020d002e005813882a712b42768153017f1c5c05f412d87460fc4398404d825a0d8c026412d8f12184419881b9025a06ea0dcc7890c220cc40dc81bb8cea1b5436b84ab0dd506e63c48189064a06ec0dc40118f1201fc1918010817f184402a80be80cb01944be41a78f121844344804281fb03344be897503a201a407e820b034e076e54485fb11e5069e0d3808101ab12b406a40fd92fa019406640798f1218a412880790141019610581d100d212b431380fd0346243470480691272000441888c30d0a135407c894d0696311c3eb838d0a9219fc11981ab00c903f603487890c4e12b433180a101fa049c0c9824f038e165a0ebc90b0bf22a220cfc001127105462fd85f911e1028633180a081e3184434880430cc6075c323816b082617244ea819e818f08bc1c3828102a212d42a680c7043208a4436835b01e215da0e8c15f01990546331835f00e6019c180867f0c8a054410e406780e6388c3248647027e076c0ee817f064a019a0cdc073023a05fc0cd41198aae0462018c0310419026e01881d0804b00c404d4005800a009204fc005013d02b600280ac836700c40d941a5800a069202dc00500b5024600280908013001400440c78062031a0b7c00502dd078e00281e2845f00c42a8422d800a1bba115c005150d08a601885b2844f001460f4223806222520a0c005028103c601880f0844300c4592421d80621d3a10cc0310ea5039600280e481c700140714217800a24c2108c00512b5080600288e483e300144d341eb800a26520e6c00512d5068e002897a82d300144cf416380621cda0a8c549023901de1ba807712d902863c48d5d0daa1b5c25280a08277001431180df06f202b2098c00b0399037630e86510d22349a033c067007502ce1a28b8081531a44256861b02610286124803a81271a643bc81a280e702cc5c9807280f70b440ad813280d3001406e40518f12094416580790275013605c81bd047e071a018c0a9000b1be400288f300d200c44b980690c0e2a4c0344031800a31645a840058df20012016c605124100160188005005a25d2018c04d0062001437d8143005a01a403d815100a2024a03dc005009a00c437d8069136e050c01686650efe058c03d80a082c726dc049cc490dd901360028031059609443bf804d1aba0da468e83ac809b024c332803104a21dfc36d804d099215ba002c0050199047e62484ae812700c433282510efe0b2c0b180791aba00ec2528d8c80f3049c1b483ac805b00c43bf86910cca1242002c6fb0df224340028c59022e01e2002c031000a00b433680310ede0b2c0494079800a05a408f402d805a01e20b4c3f7006101e60198143152500b600280310f8a01e2002c6f9000a26bc4d085ff005a07aa002c6f90df600144cd891502d223f462c89bc82d300c40b481f1005a26dc08482cd042107c637d802d000a23844c889431229001637d8004827b13a41dd4005806205a409e82cd005a003c0f8898d042e24fc00284d90402042210bc02d02d200c410b803317be045a100c2010081085e4db8a9483e300b405a8aea827b07c446e813d122107c601681c998262baa0b4c6fb02d2050c0168ab7132105a60f881c9028605a20e4c02d039200c410ac0e1008105a6016816883e307c431b4213896a14640ba41e194be1ea434287b101d9072637d802d182607220eac17d023900b6016897c809713744b3402d8df2) (ReplayFast.packedGroup 6 0x3840f9400392fa068c009802b022e297c0018055003e0a5409e846500a60a04015812f00fa004c1c3800f09aa36444bb893909420fc402588b1146a15e401c80250f86206415f8973026e15242c98005000204f43528837091610dc217832f02d900e66c884a109aa00e40408593038e1a940bf81fa8097015400f8295027a014c6c884a1002625dc26a8039025e068404085930a2e2d04328804a80ab004c1134053802600ac018c117014900ae009802b006203e400581e08057000401580130dfa00c407c815b041100c600086fd00260082015c0010dfa004c019802b05ae08b2015c001004301bc0f9401b840e019200cc0011c9e2e4c0294013803601d400086fd0002006c00f8013178a038402440138002006c009801f052a1874128802b0f1201543f880850062006401086dd0dbe0cc403d8461024e0314185403181ba01341ce83030cfe00c40b1405580021e24128861d00de19ac038832f0956116c22c8331021e0402015c00b003e006c01580551b4e007c03484e311ae0aa449040558036004c015801f052a03d400082510c3a01745c9806302520a4404b84930c7d01464db816915360732018ca9f006100ae00080130036007c14a80e101de1a4430e802b00a20004128861d0ec60cbc0418bbb035e10340da86d904fe01845c9402b8002094430e8763065e002c360805516420414617803b00560484524808d07de19241f186cb0849023621186cb06fd021e1bb8000810b085c1548200810700040c381608037007c00d8295002613d46b0401b80021bf400987010036004c38080b7009307145ea401b809207143b640138026006c03ac1ed003d00a610882a3042d006e009801f1ac20004009801f003600a403f85ed0dfa01e200dc00100360264005807480f3237415d895280db029c4ae402991be0aec4aa401b800226dc52f86fd0331004e0d18001003e01e40428079010601e400d801300da01e44be80c30a2e002c09787890726152400f8295096a003c0148b4102e222c42138a3504320d141d48155011900a628b8789052a04bc328808708a602341d48369005102361818b3507c9021e000832f0e0a06942748063090616c413f4013800201e400f8013010b2f14070801b80362f52009c01f00f20a5403680130107002c07c8712805f23e415e88dc802700040098789025e1c0c04085970302071c197824f005d02060c781f680ff03e452f407b80020cbc7158e211b5608c46de407980f2000437e80f9030501e600086fd00de01d66248bd480db000437e80af000226dc37e89fb00021bf4036897512e6324446b406d800226dc0378c6880d723dc153892680d3249c15488da80cf1f140494065929618144a9405f98e6181466e401f803e082a02ec69103c9012e00082c3009611ac09e401f80021bf400f805992ee18dc4b9405781920002025c001058611ac2748157155a386c51f8191007601d408681d4803f0004025801f0dfa059a00fc001003e057c5c98e4f0101007e0af801f0102014e00084ad0c3613b416e8015074610fc08283ef00a6017c12a4053866227e401d405187de306a027c001031a0b140d8404b8002012c0708080809b00041ce81bf1c41012e00f80b701010126000861b058606b460d871701560fbc03a8156808f012c52f404592ae1c544704043800204bc16c877b06d606a435a403d8002038403780a2806f04543bb817a803f000437e8aa8803705444b2860f11f5002e37e8000800709a4000c0cd121a068c001809d00d2006c000800b003e17a44be868502ca364402b80ac801700f401b8003013a002c00f80431062230c491834d16fa1adc4634043807a00dc459880502ee010c00181fc8087248c2638158807b000c04e801b00021a1404082031b2100de001894c803f000c0fc401b819a000c09a801a80070334486801f0286000c62c814500d100961aa8118803f007c0008164803f02040018069003e011c105401f8002007c48a815f02860a544db800314be17a430681b6803f057c0a1800318b226dc52f85e90be1000e4ba890d0036050c62c800b0be6000c034801f01a62f5200fc0f91391006e2b2800a802f06f40e7803a801700044bb4003938e0006000800b000604d434880f28007000c005800102861c0447980b1056202ec03480010c22002c0a187010d22010c07881af0cc605ac61785c903f602dc1ef40038002002c0a1870103e9000600680cd121a00040058c59013a050c14a807900d10006066890d00160ad446b80690cc600040058143026a3164314825108be021a000c00b028604d4034897d0346327c4ba89b70d66000417580170a3e000c46180c712e1005e1af866308be019a000c66318b2036c0c2862904a2143c00a8149136e30bc49c800110de230c00b8971032a146c012401783d20b6c015817d0b820162005c00d0015004600d866a8017035c4be80cd0022007c00b800b03a2068c01b851f0d0a13544a68d9112460d340b7890d03c60884027812d002a01aa008c037007a005c0e88069002203c201ec01f001600f403e8049040a25f40d18ce9008a155c2aa894d124624e44868091019e076402988130435012603481d1034e005a022c9231272079c486401f803e00de04080cc803f007c10580cc803f00dc00b81d100d212b403d801e806f)) (q (ReplayFast.packedGroup 5 0x1c0028bd50022006c1054007800e00644be8001013200140f68a88800f001c4be800512e21acc4db8685007e2532003c003000e05a400b81eb000a004c0148ab6802707ac26c801315de07c2003c0070006005e000832900e6071c0ce801702f2087a00cc019033100560088bd48027000416e856c800f001400380131382297c00d86848027001c4e08a5f0023000416e85e90b063122003c97d002218cc00280e30002000c0398013000601cc00382ff1ca20bec5338383023a042c322817d0c86021c09f401383be214c195866703d1004605a804f0305001e000800306060cac2548003001e01cc333817902361b5408e85170cfe15241f2400580021bf400180050022004c00082d906421a845288365101e16c4074827f074a018c0918006802700040028011022e000c009801d01c2011c10484dd005618dc4b1401380020014008800301ca085400082d906420d7c1d380e91b5d00460008021000b001402480010006001407080b7003a02ba002c00100060b64190806f00e20144000800306420b64038806f095e017c0f78c49000a000425a80030642003c0a3805d02ea19444588d2c800b0004001832100de0b6403884af189217a4000832100e6066c20a89e48007000437e801f000a000c03c803500720112001c0010dfa007c0028d61003e00140f680131b2208240008011006e000a009c1a30002000c008809f02ba00cc52f80010006004404f815d00660014350894d127221ac45b887d110a25cc0008005000605744ba809f12ee007c14a800f0ca6167445f8b3f029a0f0c000801509da009c08a84170076128408183e707da175c0b981cb0386052a008c0110082004400180b5018231a2008c001000626dc01a808e800b000437e80030022007c0098bc5000a053c08b807e800b007c0088013005e000c00681c90009004e00086fd0022000c00f8013014600f401584dd006a009457589da80270004008801f0026038403581c5162d004e0008003136e03dc00187a7136e1c4c008c0010dfa007c00980111b4e00d43e8803981f22baa01ac00d0005004600086fd000201bc0f9800100de000c03380110dfa047a009c0010dfa000400980f900062b9407f8108802700040018ae500de14740218b5f0149000e00f80031ac2000437e804b003e000c01c803500260224036822b057608b201cc01f000600e40f6405594be014e07380ed0bfe158a01cc0010006004c01c86fd012a07ca025c00100261bf40f9403980021bf402a400380021bf4001402b91e20a9c4904025925a0a9c47e40038056004c08b800300fd001647082bd11f9000e00080130006) (ReplayFast.packedGroup 4 0x19a001c001821100021c5410040038016000c0068007000a00040a08bdf01f20022003c00f000203e400380230d09001e007800101f2001c5e28684801f002c009800f000a044c00680030276037c0088b950115004e005800f000a044c006800100ae03e40f0400f80160034002800101f2003c03a804f00ca1764009400f8002003407c800317be003c3428013000a00046d382a90059003e001800d17be004400080f9009a005428f84b50002000c175800f028e1a1403482130a9a215c458886d0aee07045188a5301a22d0200ac003001a1c5c5768dc1007602e400b4013800a000446e860511a9003600581990009001e001801100020064345400580fe00060058001000a059a000c005000e002c000801d00020014065400180020034005801b000a04cc00a40018016004c00f80050196001c002800300420dd403b800113ee016a010c00b000e089a00fc007001600ca00ec05300b1006e005801b000a001c4db805500b1006e005801b000e00c200dc01b000a001c00580950081006e00589b7000e0422000c93b000100661618000802f2794000401186420002006c2dd0001001e006800b0022001c0244011800e00440028e33178e2a4a008c00700060044009c0051ac22fd2008c0010c3602ac1b9893a800f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438325 : (runProg 6 (evenMask 217) (s2438325,get4 s2438325 0) p2438325).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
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
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2611 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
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
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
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
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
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
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h42 h43 h53 h58 h64 h106 h107 h122 h188
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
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
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3919 u43 43) u107 107)
  have u66 := (R (R Z3920 u43 43) u107 107)
  have u3 := (R (R Z3959 u43 43) u107 107)
  have u67 := (R (R Z3960 u43 43) u107 107)
  have u8 := (R (R Z3995 u43 43) u107 107)
  have u72 := (R (R Z3996 u43 43) u107 107)
  have u117 := (R (R (R Z4127 u43 43) u53 53) u107 107)
  have good : Claims4 f s2438325 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3546,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u70 Z1099 70),Z1824,Z2659⟩,⟨⟨Z551,Z3784,Z551,Z551⟩,Z1322,(R u71 Z1999 71),Z2811⟩,⟨⟨(R u71 Z720 71),Z4046,(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R Z1480 u89 89) u125 125),Z2297,(R u57 Z3000 57)⟩,⟨⟨(R Z924 u3 3),Z4133,(R Z924 u3 3),(R Z924 u3 3)⟩,Z1584,Z2469,Z3306⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3591,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u71 Z1142 71),Z1849,Z2682⟩,⟨⟨Z587,Z3837,Z587,Z587⟩,Z1381,Z2042,Z2841⟩,⟨⟨Z768,Z4065,Z768,Z768⟩,Z1508,(R u42 Z2336 42),(R u122 Z3093 122)⟩,⟨⟨Z965,Z4152,Z965,Z965⟩,Z1628,(R u57 Z2497 57),Z3324⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3645,(R u1 Z376 1),(R u1 Z376 1)⟩,(R Z1187 u8 8),(R u6 Z1912 6),(R u117 Z2729 117)⟩,⟨⟨(R Z630 u69 69),Z3881,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1400,(R u42 Z2121 42),(R Z2885 u64 64)⟩,⟨⟨(R u1 Z806 1),Z4084,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1532,(R Z2376 u106 106),(R u122 Z3195 122)⟩,⟨Z995,(R (R Z1687 u105 105) u113 113),(R u122 Z2581 122),Z3380⟩⟩,⟨⟨⟨Z453,Z3715,Z453,Z453⟩,(R u57 Z1229 57),(R u70 Z1951 70),(R Z2776 u53 53)⟩,⟨⟨(R u70 Z673 70),Z4028,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1417,(R u42 Z2239 42),(R u57 Z2919 57)⟩,⟨⟨Z873,Z4105,Z873,Z873⟩,Z1562,Z2418,(R (R Z3260 u123 123) u125 125)⟩,⟨(R Z1051 u69 69),(R Z1742 u66 66),(R (R Z2642 u113 113) u123 123),Z3469⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3568,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1105,Z1830,Z2663⟩,⟨⟨Z557,Z3811,Z557,Z557⟩,Z1365,(R u71 Z2004 71),Z2815⟩,⟨⟨(R u71 Z727 71),Z4050,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1486,Z2306,(R u57 Z3012 57)⟩,⟨⟨Z929,Z4138,Z929,Z929⟩,Z1593,Z2477,Z3310⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3603,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1150 71),(R (R Z1875 u5 5) u53 53),Z2686⟩,⟨⟨(R Z602 u5 5),Z3854,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1385,Z2049,(R u117 Z2846 117)⟩,⟨⟨Z777,Z4070,Z777,Z777⟩,Z1512,(R u42 Z2342 42),(R u57 Z3111 57)⟩,⟨⟨Z974,Z4157,Z974,Z974⟩,Z1636,Z2541,Z3333⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3661,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1198,(R u6 Z1923 6),(R (R u117 (R Z2748 u113 113) 117) u125 125)⟩,⟨⟨(R u6 Z642 6),Z3885,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1405,(R u42 Z2132 42),Z2896⟩,⟨⟨(R u65 Z830 65),Z4089,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1537,Z2382,(R Z3208 u125 125)⟩,⟨Z1001,(R u42 Z1698 42),(R Z2590 u113 113),Z3386⟩⟩,⟨⟨⟨(R (R Z473 u66 66) u106 106),Z3739,(R (R Z473 u66 66) u106 106),(R (R Z473 u66 66) u106 106)⟩,Z1269,(R u7 Z1967 7),(R u117 Z2783 117)⟩,⟨⟨(R u70 Z679 70),Z4032,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1421,Z2243,(R u57 Z2924 57)⟩,⟨⟨Z886,Z4110,Z886,Z886⟩,Z1566,(R Z2433 u107 107),Z3291⟩,⟨(R u6 Z1069 6),Z1752,Z2647,Z3491⟩⟩⟩,⟨⟨⟨⟨Z161,Z3574,Z161,Z161⟩,(R u7 Z1120 7),Z1836,Z2674⟩,⟨⟨Z570,Z3824,Z570,Z570⟩,(R Z1373 u123 123),Z2019,(R u117 Z2833 117)⟩,⟨⟨Z739,Z4056,Z739,Z739⟩,Z1491,(R (R Z2325 u105 105) u125 125),(R (R (R Z3074 u58 58) u64 64) u188 188)⟩,⟨⟨Z939,Z4143,Z939,Z939⟩,(R Z1612 u64 64),Z2482,Z3314⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3615,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u71 Z1156 71),(R u117 Z1884 117),Z2691⟩,⟨⟨Z613,Z3873,Z613,Z613⟩,Z1389,(R Z2060 u72 72),Z2857⟩,⟨⟨(R Z786 u72 72),Z4075,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1518,(R u42 Z2348 42),(R u57 Z3124 57)⟩,⟨⟨Z978,Z4165,Z978,Z978⟩,(R u1 Z1644 1),(R Z2562 u58 58),Z3341⟩⟩,⟨⟨⟨Z424,Z3689,Z424,Z424⟩,Z1207,(R u70 Z1938 70),Z2753⟩,⟨⟨(R u6 Z650 6),Z4017,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1409,(R (R u42 Z2142 42) u58 58),Z2904⟩,⟨⟨Z854,Z4094,Z854,Z854⟩,Z1547,Z2390,(R Z3233 u64 64)⟩,⟨Z1009,(R u42 Z1707 42),Z2615,Z3417⟩⟩,⟨⟨⟨Z503,Z3760,Z503,Z503⟩,Z1281,(R u7 Z1976 7),(R u117 Z2787 117)⟩,⟨⟨(R u7 Z695 7),Z4036,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1451,Z2269,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R Z897 u66 66),(R (R Z4124 u43 43) u107 107),(R Z897 u66 66),(R Z897 u66 66)⟩,Z1571,Z2439,Z3295⟩,⟨(R u6 Z1076 6),Z1778,Z2651,Z3510⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3581,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u7 Z1127 7),Z1842,Z2678⟩,⟨⟨Z577,Z3829,Z577,Z577⟩,Z1377,Z2028,Z2837⟩,⟨⟨Z755,Z4061,Z755,Z755⟩,Z1497,(R u42 Z2330 42),(R u122 Z3089 122)⟩,⟨⟨(R Z950 u67 67),Z4147,(R Z950 u67 67),(R Z950 u67 67)⟩,Z1619,Z2486,Z3319⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3620,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1176,(R u117 Z1892 117),Z2695⟩,⟨⟨Z622,Z3877,Z622,Z622⟩,Z1393,(R u57 (R u42 Z2074 42) 57),(R Z2880 u64 64)⟩,⟨⟨(R u1 Z795 1),(R (R Z4080 u43 43) u107 107),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1523,Z2363,(R (R Z3181 u58 58) u64 64)⟩,⟨Z983,(R u1 Z1659 1),(R Z2567 u58 58),Z3373⟩⟩,⟨⟨⟨(R u42 Z440 42),Z3708,(R u42 Z440 42),(R u42 Z440 42)⟩,(R u57 Z1220 57),(R u70 Z1946 70),Z2767⟩,⟨⟨(R u70 Z664 70),Z4023,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1413,(R u42 Z2235 42),Z2908⟩,⟨⟨Z863,Z4099,Z863,Z863⟩,Z1553,Z2410,Z3247⟩,⟨Z1041,Z1722,Z2619,Z3441⟩⟩,⟨⟨⟨(R (R Z525 u67 67) u107 107),Z3775,(R (R Z525 u67 67) u107 107),(R (R Z525 u67 67) u107 107)⟩,(R Z1294 u58 58),(R u71 Z1991 71),Z2793⟩,⟨⟨(R u7 Z704 7),Z4041,(R u7 Z704 7),(R u7 Z704 7)⟩,(R (R Z1476 u89 89) u125 125),(R (R Z2273 u106 106) u107 107),(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨Z911,(R (R Z4129 u43 43) u107 107),Z911,Z911⟩,Z1576,(R Z2459 u64 64),Z3299⟩,⟨(R u70 Z1091 70),(R (R Z1798 u67 67) u107 107),Z2655,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3563,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u70 Z1100 70),Z1825,Z2660⟩,⟨⟨Z553,Z3786,Z553,Z553⟩,Z1344,(R u71 Z2000 71),Z2812⟩,⟨⟨(R u71 Z721 71),Z4047,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1481,Z2299,(R u57 Z3001 57)⟩,⟨⟨Z925,Z4134,Z925,Z925⟩,Z1585,Z2470,Z3307⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3593,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u71 Z1144 71),Z1850,Z2683⟩,⟨⟨Z590,Z3839,Z590,Z590⟩,Z1382,Z2043,(R u117 Z2843 117)⟩,⟨⟨Z771,(R (R Z4067 u43 43) u107 107),Z771,Z771⟩,Z1509,Z2339,(R u122 Z3094 122)⟩,⟨⟨Z966,Z4154,Z966,Z966⟩,Z1633,(R u57 Z2502 57),Z3325⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3651,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1193,(R u6 Z1915 6),(R u117 Z2736 117)⟩,⟨⟨Z633,Z3882,Z633,Z633⟩,Z1402,(R u42 Z2124 42),Z2890⟩,⟨⟨(R u1 Z811 1),Z4086,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1533,(R Z2378 u106 106),(R u122 Z3196 122)⟩,⟨Z998,Z1693,(R u122 Z2582 122),Z3382⟩⟩,⟨⟨⟨Z459,Z3733,Z459,Z459⟩,(R u57 Z1231 57),Z1952,(R u117 Z2780 117)⟩,⟨⟨(R u70 Z674 70),Z4029,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1418,Z2240,(R u57 Z2920 57)⟩,⟨⟨Z875,Z4106,Z875,Z875⟩,Z1563,Z2422,(R Z3261 u125 125)⟩,⟨Z1057,(R (R Z1744 u66 66) u106 106),(R Z2643 u113 113),Z3470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3569,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1110,Z1831,Z2664⟩,⟨⟨Z558,Z3816,Z558,Z558⟩,(R (R Z1370 u89 89) u123 123),Z2005,Z2823⟩,⟨⟨(R u71 Z729 71),Z4051,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1487,Z2317,(R u57 Z3014 57)⟩,⟨⟨Z931,Z4139,Z931,Z931⟩,Z1599,Z2479,Z3311⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3610,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u71 Z1152 71),Z1879,Z2688⟩,⟨⟨Z609,Z3861,Z609,Z609⟩,Z1386,Z2051,(R u117 Z2847 117)⟩,⟨⟨Z778,Z4071,Z778,Z778⟩,Z1513,Z2343,(R u57 Z3112 57)⟩,⟨⟨Z975,Z4162,Z975,Z975⟩,Z1637,Z2547,Z3335⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3663,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1200,(R u6 Z1924 6),(R (R u117 Z2750 117) u125 125)⟩,⟨⟨(R u6 Z644 6),Z3886,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1406,(R (R u42 Z2138 42) u58 58),Z2899⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4090,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1538,Z2384,Z3211⟩,⟨Z1002,(R u42 Z1701 42),Z2594,Z3388⟩⟩,⟨⟨⟨Z474,Z3756,Z474,Z474⟩,Z1274,(R u7 Z1968 7),(R u117 Z2784 117)⟩,⟨⟨Z686,Z4033,Z686,Z686⟩,Z1428,Z2266,(R u57 Z2926 57)⟩,⟨⟨(R Z892 u66 66),Z4111,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1567,(R Z2434 u107 107),Z3292⟩,⟨(R u6 Z1071 6),(R (R Z1768 u3 3) u43 43),Z2648,Z3495⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3575,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u7 Z1122 7),Z1837,Z2675⟩,⟨⟨Z574,Z3826,Z574,Z574⟩,(R (R Z1374 u89 89) u123 123),Z2022,(R u117 Z2834 117)⟩,⟨⟨Z746,Z4057,Z746,Z746⟩,Z1492,(R (R Z2327 u105 105) u125 125),(R (R (R Z3075 u58 58) u64 64) u188 188)⟩,⟨⟨Z942,Z4144,Z942,Z942⟩,(R Z1613 u64 64),Z2483,Z3316⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3616,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,Z1163,(R u117 Z1886 117),Z2692⟩,⟨⟨Z616,Z3874,Z616,Z616⟩,Z1390,(R Z2061 u72 72),Z2859⟩,⟨⟨(R Z787 u72 72),Z4076,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1519,Z2357,Z3158⟩,⟨⟨Z979,Z4166,Z979,Z979⟩,(R u1 Z1647 1),(R Z2563 u58 58),Z3352⟩⟩,⟨⟨⟨(R u42 Z431 42),Z3690,(R u42 Z431 42),(R u42 Z431 42)⟩,(R Z1210 u72 72),(R u70 Z1940 70),Z2764⟩,⟨⟨(R u6 Z651 6),Z4019,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1410,(R (R u42 Z2143 42) u58 58),Z2905⟩,⟨⟨Z856,Z4095,Z856,Z856⟩,Z1549,Z2392,(R Z3234 u64 64)⟩,⟨(R (R Z1027 u5 5) u53 53),(R u42 Z1710 42),Z2616,Z3425⟩⟩,⟨⟨⟨Z506,Z3762,Z506,Z506⟩,(R Z1291 u58 58),(R u7 Z1977 7),(R u117 Z2788 117)⟩,⟨⟨(R u7 Z700 7),(R (R Z4038 u43 43) u107 107),(R u7 Z700 7),(R u7 Z700 7)⟩,Z1453,(R (R Z2270 u106 106) u107 107),(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z898,(R (R Z4125 u43 43) u107 107),Z898,Z898⟩,Z1572,Z2440,Z3296⟩,⟨(R u6 Z1077 6),Z1784,Z2652,Z3512⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3583,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u7 Z1129 7),Z1846,Z2679⟩,⟨⟨Z578,Z3830,Z578,Z578⟩,Z1378,(R Z2033 u8 8),Z2838⟩,⟨⟨Z758,Z4062,Z758,Z758⟩,Z1499,Z2332,(R u122 Z3090 122)⟩,⟨⟨Z951,Z4149,Z951,Z951⟩,Z1620,Z2487,Z3320⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3633,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,Z1178,(R u117 Z1895 117),Z2696⟩,⟨⟨Z625,Z3878,Z625,Z625⟩,Z1394,(R u57 Z2081 57),(R Z2881 u64 64)⟩,⟨⟨(R u1 Z798 1),Z4081,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1529,Z2365,(R Z3182 u64 64)⟩,⟨Z984,(R u65 Z1670 65),(R u122 Z2578 122),Z3375⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3710,(R Z442 u2 2),(R Z442 u2 2)⟩,(R u57 Z1223 57),(R u70 Z1947 70),Z2768⟩,⟨⟨(R u70 Z667 70),Z4024,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1414,(R u42 Z2236 42),Z2909⟩,⟨⟨(R Z866 u2 2),Z4100,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1555,Z2411,Z3257⟩,⟨(R u117 Z1043 117),Z1725,Z2626,Z3443⟩⟩,⟨⟨⟨(R (R Z526 u67 67) u107 107),Z3776,(R (R Z526 u67 67) u107 107),(R (R Z526 u67 67) u107 107)⟩,(R Z1295 u58 58),(R u71 Z1993 71),Z2794⟩,⟨⟨(R u7 Z706 7),Z4042,(R u7 Z706 7),(R u7 Z706 7)⟩,(R (R Z1477 u89 89) u125 125),Z2276,(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z913,(R (R Z4130 u43 43) u107 107),Z913,Z913⟩,Z1578,(R Z2460 u64 64),Z3300⟩,⟨(R u70 Z1093 70),Z1800,Z2656,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3564,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u70 Z1102 70),Z1827,Z2661⟩,⟨⟨Z554,Z3787,Z554,Z554⟩,Z1345,(R u71 Z2002 71),Z2813⟩,⟨⟨(R u71 Z723 71),Z4048,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1482,Z2301,(R u57 Z3003 57)⟩,⟨⟨Z926,Z4136,Z926,Z926⟩,Z1586,Z2475,Z3308⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3596,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1146 71),Z1851,Z2684⟩,⟨⟨Z599,Z3840,Z599,Z599⟩,Z1383,Z2045,(R u117 Z2844 117)⟩,⟨⟨Z772,Z4068,Z772,Z772⟩,Z1510,(R u42 Z2340 42),(R Z3103 u123 123)⟩,⟨⟨Z969,Z4155,Z969,Z969⟩,Z1634,(R u57 Z2503 57),Z3327⟩⟩,⟨⟨⟨Z391,Z3654,Z391,Z391⟩,Z1194,(R u6 Z1918 6),(R u117 Z2742 117)⟩,⟨⟨(R u6 Z638 6),Z3883,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1403,(R u42 Z2126 42),Z2892⟩,⟨⟨(R u65 Z821 65),Z4087,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1534,(R Z2380 u106 106),Z3198⟩,⟨Z999,(R u42 Z1695 42),Z2583,Z3384⟩⟩,⟨⟨⟨(R (R Z469 u66 66) u106 106),Z3735,(R (R Z469 u66 66) u106 106),(R (R Z469 u66 66) u106 106)⟩,(R u57 Z1232 57),Z1958,(R u117 Z2781 117)⟩,⟨⟨(R u70 Z676 70),Z4030,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1419,Z2241,(R u57 Z2921 57)⟩,⟨⟨Z882,Z4107,Z882,Z882⟩,Z1564,Z2424,(R Z3262 u123 123)⟩,⟨(R u6 Z1063 6),(R (R Z1745 u66 66) u106 106),(R (R Z2644 u113 113) u123 123),Z3472⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3570,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u7 Z1116 7),Z1832,Z2665⟩,⟨⟨Z560,Z3817,Z560,Z560⟩,(R (R Z1371 u89 89) u123 123),Z2011,Z2824⟩,⟨⟨(R u71 Z730 71),(R (R Z4053 u43 43) u107 107),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1488,(R (R Z2323 u105 105) u125 125),Z3052⟩,⟨⟨Z933,Z4140,Z933,Z933⟩,(R Z1609 u64 64),Z2480,Z3312⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3613,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u71 Z1153 71),Z1880,Z2689⟩,⟨⟨Z610,Z3866,Z610,Z610⟩,Z1387,Z2054,Z2849⟩,⟨⟨Z781,Z4073,Z781,Z781⟩,Z1514,Z2345,(R u57 Z3117 57)⟩,⟨⟨Z976,Z4163,Z976,Z976⟩,Z1638,Z2548,Z3337⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z3666,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1202,(R u6 Z1925 6),(R (R u117 (R Z2751 u113 113) 117) u125 125)⟩,⟨⟨(R u6 Z647 6),Z4015,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1407,(R (R u42 Z2140 42) u58 58),Z2901⟩,⟨⟨Z845,(R (R Z4092 u43 43) u107 107),Z845,Z845⟩,Z1541,Z2385,Z3231⟩,⟨Z1003,(R u42 Z1704 42),Z2607,Z3390⟩⟩,⟨⟨⟨(R (R Z496 u3 3) u43 43),Z3758,(R (R Z496 u3 3) u43 43),(R (R Z496 u3 3) u43 43)⟩,Z1275,(R u7 Z1971 7),(R u117 Z2785 117)⟩,⟨⟨(R u7 Z688 7),Z4034,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1440,Z2267,(R u57 Z2927 57)⟩,⟨⟨(R Z894 u66 66),Z4112,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1569,Z2435,Z3293⟩,⟨(R u6 Z1073 6),Z1773,Z2649,Z3501⟩⟩⟩,⟨⟨⟨⟨Z187,Z3577,Z187,Z187⟩,(R u7 Z1124 7),Z1839,Z2676⟩,⟨⟨Z575,Z3827,Z575,Z575⟩,Z1375,Z2023,(R u117 Z2835 117)⟩,⟨⟨Z749,Z4059,Z749,Z749⟩,Z1494,(R (R Z2328 u105 105) u125 125),(R (R Z3076 u58 58) u188 188)⟩,⟨⟨(R Z945 u67 67),Z4145,(R Z945 u67 67),(R Z945 u67 67)⟩,Z1615,Z2484,Z3317⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3617,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1170,Z1889,Z2693⟩,⟨⟨Z618,Z3875,Z618,Z618⟩,Z1391,(R u57 (R u42 Z2070 42) 57),Z2865⟩,⟨⟨(R Z789 u72 72),Z4077,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1520,Z2358,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z980,Z4167,Z980,Z980⟩,(R u1 Z1650 1),(R Z2565 u58 58),Z3353⟩⟩,⟨⟨⟨Z433,Z3696,Z433,Z433⟩,(R Z1212 u72 72),(R u70 Z1941 70),Z2765⟩,⟨⟨(R u6 Z653 6),Z4020,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1411,Z2223,Z2906⟩,⟨⟨Z858,Z4096,Z858,Z858⟩,Z1550,Z2396,Z3237⟩,⟨(R u117 Z1037 117),(R Z1716 u2 2),Z2617,Z3433⟩⟩,⟨⟨⟨Z512,Z3763,Z512,Z512⟩,(R Z1292 u58 58),(R u7 Z1978 7),Z2791⟩,⟨⟨(R u7 Z701 7),Z4039,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1462,(R (R Z2271 u106 106) u107 107),(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨Z905,(R (R Z4126 u43 43) u107 107),Z905,Z905⟩,Z1573,(R Z2456 u64 64),Z3297⟩,⟨(R u70 Z1086 70),(R (R Z1794 u67 67) u107 107),Z2653,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3585,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u7 Z1130 7),Z1847,Z2680⟩,⟨⟨Z579,Z3833,Z579,Z579⟩,Z1379,(R Z2034 u8 8),Z2839⟩,⟨⟨(R Z760 u8 8),Z4063,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1500,Z2333,(R u122 Z3091 122)⟩,⟨⟨Z952,Z4150,Z952,Z952⟩,Z1621,(R u57 Z2490 57),Z3321⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3641,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1181,(R Z1900 u69 69),Z2697⟩,⟨⟨(R Z627 u69 69),Z3879,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1395,(R u57 Z2083 57),(R Z2883 u64 64)⟩,⟨⟨(R u1 Z802 1),Z4082,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1530,Z2369,(R Z3183 u58 58)⟩,⟨Z986,(R u65 Z1673 65),Z2579,Z3376⟩⟩,⟨⟨⟨Z448,Z3712,Z448,Z448⟩,(R u57 Z1225 57),(R u70 Z1949 70),Z2770⟩,⟨⟨(R u70 Z668 70),Z4025,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1415,(R u42 Z2237 42),Z2910⟩,⟨⟨(R Z868 u2 2),Z4101,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1558,Z2412,(R (R Z3258 u123 123) u125 125)⟩,⟨(R u117 Z1045 117),Z1731,Z2639,Z3445⟩⟩,⟨⟨⟨Z527,Z3778,Z527,Z527⟩,(R u122 Z1315 122),(R u71 Z1994 71),Z2805⟩,⟨⟨(R u71 Z714 71),Z4044,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1478 u125 125),Z2283,(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨Z916,(R (R Z4131 u43 43) u107 107),Z916,Z916⟩,Z1579,(R Z2461 u64 64),Z3304⟩,⟨(R u70 Z1095 70),Z1804,Z2657,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3566,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1103 70),Z1828,Z2662⟩,⟨⟨Z555,Z3789,Z555,Z555⟩,Z1346,(R u71 Z2003 71),Z2814⟩,⟨⟨(R u71 Z726 71),Z4049,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1485,Z2304,(R u57 Z3010 57)⟩,⟨⟨Z928,Z4137,Z928,Z928⟩,Z1587,Z2476,Z3309⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3602,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1148 71),Z1852,Z2685⟩,⟨⟨(R Z601 u5 5),Z3841,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1384,Z2048,(R u117 Z2845 117)⟩,⟨⟨Z775,Z4069,Z775,Z775⟩,Z1511,(R u42 Z2341 42),(R u57 Z3106 57)⟩,⟨⟨Z973,Z4156,Z973,Z973⟩,Z1635,(R Z2511 u53 53),Z3328⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3656,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1196,(R u6 Z1920 6),(R (R u117 (R Z2747 u113 113) 117) u125 125)⟩,⟨⟨(R u6 Z641 6),Z3884,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1404,(R u42 Z2130 42),Z2893⟩,⟨⟨(R u65 Z824 65),Z4088,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1535,(R Z2381 u106 106),(R u122 Z3201 122)⟩,⟨Z1000,Z1696,(R u122 Z2584 122),Z3385⟩⟩,⟨⟨⟨(R (R Z472 u66 66) u106 106),Z3737,(R (R Z472 u66 66) u106 106),(R (R Z472 u66 66) u106 106)⟩,(R u57 Z1235 57),(R u7 Z1962 7),(R u117 Z2782 117)⟩,⟨⟨(R u70 Z677 70),Z4031,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1420,Z2242,(R u57 Z2922 57)⟩,⟨⟨Z884,Z4109,Z884,Z884⟩,Z1565,(R Z2430 u107 107),(R (R Z3263 u123 123) u125 125)⟩,⟨(R u6 Z1067 6),Z1746,(R (R Z2646 u113 113) u123 123),Z3488⟩⟩⟩,⟨⟨⟨⟨Z141,Z3572,Z141,Z141⟩,(R u7 Z1118 7),Z1834,Z2667⟩,⟨⟨Z562,Z3823,Z562,Z562⟩,(R (R Z1372 u89 89) u123 123),Z2016,(R Z2829 u53 53)⟩,⟨⟨(R u71 Z732 71),Z4055,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1490,(R Z2324 u105 105),(R (R (R Z3073 u58 58) u64 64) u188 188)⟩,⟨⟨Z937,Z4141,Z937,Z937⟩,(R Z1610 u64 64),Z2481,Z3313⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3614,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u71 Z1155 71),(R u117 Z1881 117),Z2690⟩,⟨⟨Z612,Z3868,Z612,Z612⟩,Z1388,(R Z2059 u72 72),Z2850⟩,⟨⟨Z784,Z4074,Z784,Z784⟩,Z1516,(R u42 Z2346 42),(R u57 Z3118 57)⟩,⟨⟨Z977,Z4164,Z977,Z977⟩,Z1639,Z2560,Z3339⟩⟩,⟨⟨⟨Z421,Z3670,Z421,Z421⟩,Z1204,(R u70 Z1935 70),(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩,⟨⟨(R u6 Z648 6),Z4016,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1408,(R (R u42 Z2141 42) u58 58),Z2902⟩,⟨⟨Z847,Z4093,Z847,Z847⟩,Z1544,Z2386,(R Z3232 u64 64)⟩,⟨Z1004,Z1705,Z2611,Z3408⟩⟩,⟨⟨⟨Z501,Z3759,Z501,Z501⟩,Z1277,(R u7 Z1974 7),(R u117 Z2786 117)⟩,⟨⟨(R u7 Z694 7),Z4035,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1450,Z2268,(R u57 Z2928 57)⟩,⟨⟨(R Z896 u66 66),(R (R Z4123 u43 43) u107 107),(R Z896 u66 66),(R Z896 u66 66)⟩,Z1570,Z2437,Z3294⟩,⟨(R u6 Z1074 6),Z1775,Z2650,Z3509⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3579,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u7 Z1126 7),Z1841,Z2677⟩,⟨⟨Z576,Z3828,Z576,Z576⟩,Z1376,Z2025,(R u117 Z2836 117)⟩,⟨⟨Z751,Z4060,Z751,Z751⟩,Z1496,Z2329,(R (R (R Z3078 u58 58) u64 64) u188 188)⟩,⟨⟨(R Z947 u67 67),Z4146,(R Z947 u67 67),(R Z947 u67 67)⟩,Z1618,Z2485,Z3318⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3619,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1172,(R u117 Z1890 117),Z2694⟩,⟨⟨Z619,Z3876,Z619,Z619⟩,Z1392,(R u57 (R u42 Z2072 42) 57),Z2866⟩,⟨⟨Z792,Z4078,Z792,Z792⟩,Z1522,Z2359,(R (R Z3180 u58 58) u64 64)⟩,⟨Z982,(R u1 Z1653 1),(R Z2566 u58 58),Z3372⟩⟩,⟨⟨⟨(R u42 Z437 42),Z3707,(R u42 Z437 42),(R u42 Z437 42)⟩,(R Z1213 u72 72),(R u70 Z1944 70),Z2766⟩,⟨⟨(R u70 Z661 70),(R (R Z4022 u43 43) u107 107),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1412,(R u42 Z2234 42),Z2907⟩,⟨⟨Z860,Z4098,Z860,Z860⟩,Z1552,Z2398,Z3246⟩,⟨(R u117 Z1039 117),Z1720,Z2618,Z3437⟩⟩,⟨⟨⟨(R (R Z522 u67 67) u107 107),Z3765,(R (R Z522 u67 67) u107 107),(R (R Z522 u67 67) u107 107)⟩,(R Z1293 u58 58),(R u71 Z1988 71),Z2792⟩,⟨⟨(R u7 Z703 7),Z4040,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1468,(R (R Z2272 u106 106) u107 107),(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z907,(R (R Z4128 u43 43) u107 107),Z907,Z907⟩,Z1575,(R Z2458 u64 64),Z3298⟩,⟨(R u70 Z1089 70),(R (R Z1797 u67 67) u107 107),Z2654,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3589,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u71 Z1139 71),Z1848,Z2681⟩,⟨⟨Z580,Z3835,Z580,Z580⟩,Z1380,Z2038,Z2840⟩,⟨⟨(R Z761 u8 8),Z4064,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1502,(R u42 Z2335 42),(R u122 Z3092 122)⟩,⟨⟨Z962,Z4151,Z962,Z962⟩,Z1627,(R u57 Z2496 57),Z3323⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3644,(R u1 Z373 1),(R u1 Z373 1)⟩,(R Z1184 u8 8),(R u6 Z1909 6),Z2699⟩,⟨⟨(R Z628 u69 69),Z3880,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1396,(R u42 Z2119 42),(R Z2884 u64 64)⟩,⟨⟨(R u1 Z804 1),Z4083,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1531,Z2371,(R (R Z3184 u58 58) u64 64)⟩,⟨Z994,(R u65 Z1679 65),Z2580,Z3378⟩⟩,⟨⟨⟨Z450,Z3713,Z450,Z450⟩,(R u57 Z1226 57),(R u70 Z1950 70),Z2771⟩,⟨⟨(R u70 Z670 70),Z4026,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1416,(R u42 Z2238 42),Z2911⟩,⟨⟨Z872,(R (R Z4103 u43 43) u107 107),Z872,Z872⟩,Z1561,Z2416,(R (R Z3259 u123 123) u125 125)⟩,⟨(R u117 Z1048 117),(R (R Z1741 u66 66) u106 106),(R (R Z2641 u113 113) u123 123),Z3446⟩⟩,⟨⟨⟨Z540,Z3780,Z540,Z540⟩,(R Z1316 u89 89),(R u71 Z1997 71),Z2806⟩,⟨⟨(R u71 Z717 71),Z4045,(R u71 Z717 71),(R u71 Z717 71)⟩,(R (R Z1479 u89 89) u125 125),Z2289,(R u122 (R Z2998 u106 106) 122)⟩,⟨⟨(R Z919 u3 3),Z4132,(R Z919 u3 3),(R Z919 u3 3)⟩,Z1581,Z2468,Z3305⟩,⟨(R u70 Z1097 70),Z1811,Z2658,Z3545⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438325 ok2438325)
