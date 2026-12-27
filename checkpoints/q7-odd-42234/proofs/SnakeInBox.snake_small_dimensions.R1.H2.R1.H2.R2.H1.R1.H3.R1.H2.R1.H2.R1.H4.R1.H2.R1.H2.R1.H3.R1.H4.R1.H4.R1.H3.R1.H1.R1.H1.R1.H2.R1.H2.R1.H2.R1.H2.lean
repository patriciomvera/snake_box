import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2465292 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1144046262788374734) (lf 286725) (lf 286725)) (node (lf 55528894308389) (lf 3408225) (lf 55528894308389) (lf 55528894308389)) (node (lf 95509714830349899919622172) (lf 139653681234026) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 52232909905947)) (node (node (lf 1695889) (lf 140754468831420) (lf 1695889) (lf 1695889)) (node (lf 96218878664867) (lf 1187973) (lf 96218878664867) (lf 96218878664867)) (lf 106115691421857) (lf 123710025162959)) (node (node (lf 13745439023113) (lf 3244301) (lf 13745439023113) (lf 13745439023113)) (node (lf 62126769446953) (lf 10200743953) (lf 62126769446953) (lf 62126769446953)) (lf 4899512329) (lf 7449944103)) (node (node (lf 1302559) (lf 3359035) (lf 1302559) (lf 1302559)) (node (lf 8120639513) (lf 128654940913716) (lf 8120639513) (lf 8120639513)) (lf 16040845519) (lf 62129722712109))) (node (node (node (lf 1089541) (lf 132507192107185) (lf 1089541) (lf 1089541)) (node (lf 8412526037914533249156) (lf 3391851) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 139100905971869) (lf 122060489179290)) (node (node (lf 1712273) (lf 17114718399) (lf 1712273) (lf 1712273)) (node (lf 4094009387) (lf 14630821978) (lf 4094009387) (lf 4094009387)) (lf 9445602263833815416992) (lf 53332690051153)) (node (node (lf 828750302635278472) (lf 3211543) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 8855234388183685070992) (lf 15033171985) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 129206509461699) (lf 7584161865)) (node (node (lf 10671579287) (lf 3522881) (lf 10671579287) (lf 10671579287)) (node (lf 136901614280873) (lf 12885491776) (lf 136901614280873) (lf 136901614280873)) (lf 132506252353741) (lf 110016824881924623227781164))) (node (node (node (lf 1368199) (lf 8892402629997261095088) (lf 1368199) (lf 1368199)) (node (lf 1384489) (lf 3473779) (lf 1384489) (lf 1384489)) (lf 4228341807) (lf 14832853149)) (node (node (lf 29138736029715) (lf 141304224686305) (lf 29138736029715) (lf 29138736029715)) (node (lf 15906218149) (lf 1187847) (lf 15906218149) (lf 15906218149)) (lf 42336097181763) (lf 1013431976714698912)) (node (node (lf 120407060603027) (lf 3457315) (lf 120407060603027) (lf 120407060603027)) (node (lf 11363464596172608782356) (lf 102264782405656) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 100344827939109294114947140) (lf 136905372803301)) (node (node (lf 106113677910169) (lf 3260747) (lf 106113677910169) (lf 106113677910169)) (node (lf 34638576115739) (lf 16643981384) (lf 34638576115739) (lf 34638576115739)) (lf 14765555860) (lf 139104127590573))) (node (node (node (lf 1679505) (lf 17249018041) (lf 1679505) (lf 1679505)) (node (lf 128104984289417) (lf 3441021) (lf 128104984289417) (lf 128104984289417)) (lf 1144019871287689390) (lf 53332690001999)) (node (node (lf 1677910035) (lf 3219847) (lf 1677910035) (lf 1677910035)) (node (lf 12819243183) (lf 14362402902) (lf 12819243183) (lf 12819243183)) (lf 5839118407) (lf 59930430971941)) (node (node (lf 4093911069) (lf 3211569) (lf 4093911069) (lf 4093911069)) (node (lf 4228177943) (lf 117659019165736) (lf 4228177943) (lf 4228177943)) (lf 7449747535) (lf 13355938164705535475754)) (node (node (lf 2886000675) (lf 3408215) (lf 2886000675) (lf 2886000675)) (node (lf 1548349) (lf 138553095848026) (lf 1548349) (lf 1548349)) (lf 8120885321) (lf 69826572574767)))) (node (node (node (node (lf 548871) (lf 1144045712696787118) (lf 548871) (lf 548871)) (node (lf 95119098552483) (lf 3391845) (lf 95119098552483) (lf 95119098552483)) (node (lf 139101174472891) (lf 138555109113976) (lf 139101174472891) (lf 139101174472891)) (lf 12765570287955624935450)) (node (node (lf 1433759) (lf 2089087) (lf 1433759) (lf 1433759)) (node (lf 129204227498147) (lf 11275378728) (lf 129204227498147) (lf 129204227498147)) (lf 141300197744825) (lf 140202833862815)) (node (node (lf 18143619751945) (lf 3162383) (lf 18143619751945) (lf 18143619751945)) (node (lf 91882494649641645356941328) (lf 12080021521) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 50032947060803) (lf 7449665575)) (node (node (lf 6375612447) (lf 3178813) (lf 6375612447) (lf 6375612447)) (node (lf 31339638497305) (lf 139650057355316) (lf 31339638497305) (lf 31339638497305)) (lf 53331750412361) (lf 68726792478797))) (node (node (node (lf 565253) (lf 141303419363537) (lf 565253) (lf 565253)) (node (lf 2751782947) (lf 3342701) (lf 2751782947) (lf 2751782947)) (lf 9298023808194401632412) (lf 53332555816989)) (node (node (lf 3422724115) (lf 141304359002361) (lf 3422724115) (lf 3422724115)) (node (lf 7315267629) (lf 15301910628) (lf 7315267629) (lf 7315267629)) (lf 5570601027) (lf 6510321745)) (node (node (lf 50029859676187) (lf 3195163) (lf 50029859676187) (lf 50029859676187)) (node (lf 3557187619) (lf 15704342545) (lf 3557187619) (lf 3557187619)) (lf 1053955576194228418) (lf 7047028777)) (node (node (lf 14966579351) (lf 3195205) (lf 14966579351) (lf 14966579351)) (node (lf 136902151184537) (lf 125357211287616) (lf 136902151184537) (lf 136902151184537)) (lf 6107619411) (lf 132507057873069))) (node (node (node (lf 79790579942186610048679940) (lf 811091) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 57727649128485) (lf 3375481) (lf 57727649128485) (lf 57727649128485)) (lf 69823216705567) (lf 16980386013)) (node (node (lf 86321931657363) (lf 141303956250817) (lf 86321931657363) (lf 86321931657363)) (node (lf 3288719403) (lf 10201653272) (lf 3288719403) (lf 3288719403)) (lf 11953832472922519257092) (lf 1153045214430625952)) (node (node (lf 120409073901723) (lf 3309861) (lf 120409073901723) (lf 120409073901723)) (node (lf 103916265447573) (lf 119856968712216) (lf 103916265447573) (lf 103916265447573)) (lf 15906480331) (lf 136355549880548)) (node (node (lf 123705863938201) (lf 3359055) (lf 123705863938201) (lf 123705863938201)) (node (lf 11584834534455804051482) (lf 123159664394326) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 6376054807) (lf 9298240007368015970476))) (node (node (node (lf 918828892453732484) (lf 2072701) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560081976655523119240) (lf 3359103) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1144019321196232862) (lf 52232909938767)) (node (node (lf 5838659603) (lf 3326211) (lf 5838659603) (lf 5838659603)) (node (lf 16040452267) (lf 15301640199) (lf 16040452267) (lf 16040452267)) (lf 117661100425350) (lf 13134568224772871192612)) (node (node (lf 6241624093) (lf 3326257) (lf 6241624093) (lf 6241624093)) (node (lf 1396149973103722518) (lf 128654135607336) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 7449731143) (lf 131407546245323)) (node (node (lf 87650737709102135901454371) (lf 3539287) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 33539064504349) (lf 131956428636256) (lf 33539064504349) (lf 33539064504349)) (lf 6510157849) (lf 69826438324303)))) (node (node (node (node (lf 9518817198302440767492) (lf 13577312605488510992464) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125905692565667) (lf 3359079) (lf 125905692565667) (lf 125905692565667)) (lf 139100906021037) (lf 122610379350171)) (node (node (lf 1187857) (lf 210015244501054) (lf 1187857) (lf 1187857)) (node (lf 129205167055019) (lf 12483338298) (lf 129205167055019) (lf 129205167055019)) (lf 106115557105825) (lf 140202699612367)) (node (node (lf 84122774184073) (lf 3293455) (lf 84122774184073) (lf 84122774184073)) (node (lf 106114751783081) (lf 12885426193) (lf 106114751783081) (lf 106114751783081)) (lf 12175256455500821782594) (lf 1612349146718060582)) (node (node (lf 4228112407) (lf 3244351) (lf 4228112407) (lf 4228112407)) (node (lf 66524816023593) (lf 119859250413626) (lf 66524816023593) (lf 66524816023593)) (lf 62127843418185) (lf 62129722662957))) (node (node (node (lf 1613957) (lf 141303419347153) (lf 1613957) (lf 1613957)) (node (lf 335911) (lf 3408241) (lf 335911) (lf 335911)) (lf 4362592315) (lf 68725987057693)) (node (node (lf 3422773267) (lf 141304358969569) (lf 3422773267) (lf 3422773267)) (node (lf 11879686315) (lf 16107217008) (lf 11879686315) (lf 11879686315)) (lf 5570650179) (lf 141302345490653)) (node (node (lf 50031738740763) (lf 3178785) (lf 50031738740763) (lf 50031738740763)) (node (lf 417811) (lf 16643981329) (lf 417811) (lf 417811)) (lf 6241755211) (lf 66527500738633)) (node (node (lf 35736342749209) (lf 3211591) (lf 35736342749209) (lf 35736342749209)) (node (lf 1116998273120764056) (lf 138551351017536) (lf 1116998273120764056) (lf 1116998273120764056)) (lf 6107586579) (lf 139104127639757))) (node (node (node (lf 237585) (lf 2089209) (lf 237585) (lf 237585)) (node (lf 89464347826477860678582280) (lf 3473785) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 106115691405487) (lf 16980353229)) (node (node (lf 10537312403) (lf 9482770506747171700928) (lf 10537312403) (lf 10537312403)) (node (lf 3154468903) (lf 12080701492) (lf 3154468903) (lf 3154468903)) (lf 15369609413) (lf 6778806307)) (node (node (lf 981886983952629915) (lf 3457321) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 101167217803412) (lf 131951596797976) (lf 101167217803412) (lf 101167217803412)) (lf 14832738501) (lf 1925227)) (node (node (lf 8264866511433774596240) (lf 3244369) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 105016045559963) (lf 136353804124246) (lf 105016045559963) (lf 105016045559963)) (lf 47834326425623) (lf 7584211051))) (node (node (node (lf 253959) (lf 208915598639164) (lf 253959) (lf 253959)) (node (lf 1400875) (lf 3473791) (lf 1400875) (lf 1400875)) (lf 96716463925156082222497824) (lf 69825364451359)) (node (node (lf 118207768879251) (lf 3482023) (lf 118207768879251) (lf 118207768879251)) (node (lf 8781505959783715651750) (lf 16107044871) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 40136939708425) (lf 128108474179749)) (node (node (lf 14832345243) (lf 3473717) (lf 14832345243) (lf 14832345243)) (node (lf 3825639465) (lf 139649252048936) (lf 3825639465) (lf 3825639465)) (lf 14027448519) (lf 130857723322538)) (node (node (lf 93469629776035) (lf 3391835) (lf 93469629776035) (lf 93469629776035)) (node (lf 35738221977645) (lf 128658162139236) (lf 35738221977645) (lf 35738221977645)) (lf 1794139) (lf 110621361578709332567638062)))) (node (node (node (node (lf 1335443) (lf 13577312604388730732592) (lf 1335443) (lf 1335443)) (node (lf 125906229469349) (lf 3506535) (lf 125906229469349) (lf 125906229469349)) (lf 139101174472885) (lf 999920078253801626)) (node (node (lf 663569) (lf 17249067231) (lf 663569) (lf 663569)) (node (lf 1053944579064422562) (lf 1089608) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 9445602264933595545776) (lf 9371954918370892693662)) (node (node (lf 6789122479188201341064) (lf 3195157) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 132503030833321) (lf 14362001425) (lf 132503030833321) (lf 132503030833321)) (lf 120410282221763) (lf 8121032805)) (node (node (lf 10805829787) (lf 3375425) (lf 10805829787) (lf 10805829787)) (node (lf 106115288703145) (lf 131953878499386) (lf 106115288703145) (lf 106115288703145)) (lf 101553901283135817486237712) (lf 68726792429613))) (node (node (node (lf 319495) (lf 141303419314353) (lf 319495) (lf 319495)) (node (lf 96218610196643) (lf 3539313) (lf 96218610196643) (lf 96218610196643)) (lf 4362592287) (lf 139103322218715)) (node (node (lf 10403094675) (lf 141304358772929) (lf 10403094675) (lf 10403094675)) (node (lf 11879686309) (lf 16912523388) (lf 11879686309) (lf 11879686309)) (lf 13624713411) (lf 141302345490593)) (node (node (lf 87421711769747) (lf 3293473) (lf 87421711769747) (lf 87421711769747)) (node (lf 33538661834773) (lf 17046683665) (lf 33538661834773) (lf 33538661834773)) (lf 7315529805) (lf 66528037642281)) (node (node (lf 53330676293661) (lf 3424585) (lf 53330676293661) (lf 53330676293661)) (node (lf 34638710399019) (lf 15033172040) (lf 34638710399019) (lf 34638710399019)) (lf 14765555860) (lf 132507057823917))) (node (node (node (lf 630813) (lf 2039929) (lf 630813) (lf 630813)) (node (lf 128104984289445) (lf 3219847) (lf 128104984289445) (lf 128104984289445)) (lf 140200686117023) (lf 53332690034775)) (node (node (lf 12147957909) (lf 9482761497348356702400) (lf 12147957909) (lf 12147957909)) (node (lf 7449468967) (lf 12886007872) (lf 7449468967) (lf 7449468967)) (lf 4899528771) (lf 7181459523)) (node (node (lf 1946378261) (lf 3244331) (lf 1946378261) (lf 1946378261)) (node (lf 4228325415) (lf 98967321215016) (lf 4228325415) (lf 4228325415)) (lf 1695823) (lf 59930564976683)) (node (node (lf 2617548835) (lf 3227987) (lf 2617548835) (lf 2617548835)) (node (lf 104466222637210) (lf 125358956118106) (lf 104466222637210) (lf 104466222637210)) (lf 122060220711062) (lf 8523751535))) (node (node (node (lf 647215) (lf 141304224653533) (lf 647215) (lf 647215)) (node (lf 58827831861283) (lf 1105925) (lf 58827831861283) (lf 58827831861283)) (lf 11806208975238511067168) (lf 123710025195735)) (node (node (lf 963857191877664902) (lf 3227913) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 62126769446959) (lf 16912449543) (lf 62126769446959) (lf 62126769446959)) (lf 4899528713) (lf 1062977070777794724)) (node (node (lf 12684861589) (lf 3424567) (lf 12684861589) (lf 12684861589)) (node (lf 4362543129) (lf 117659824472116) (lf 4362543129) (lf 4362543129)) (lf 14966972619) (lf 1941613)) (node (node (lf 55528088969251) (lf 3342685) (lf 55528088969251) (lf 55528088969251)) (node (lf 68723839311901) (lf 139653278580836) (lf 68723839311901) (lf 68723839311901)) (lf 51133398278219) (lf 140203907735759))))) (node (node (node (node (node (lf 548869) (lf 1144046262788374702) (lf 548869) (lf 548869)) (node (lf 55528894341157) (lf 3490145) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115557187765) (lf 136355548954736) (lf 106115557187765) (lf 106115557187765)) (lf 50033349713947)) (node (node (lf 1302663) (lf 140754468700348) (lf 1302663) (lf 1302663)) (node (lf 102816082665643) (lf 10200743941) (lf 102816082665643) (lf 102816082665643)) (lf 141300197744829) (lf 140202833862871)) (node (node (lf 1677910037) (lf 3260685) (lf 1677910037) (lf 1677910037)) (node (lf 91880723694654925561987088) (lf 10201735192) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 7047094345) (lf 7449894983)) (node (node (lf 2214846491) (lf 3391803) (lf 2214846491) (lf 2214846491)) (node (lf 35737953542185) (lf 131953475846196) (lf 35737953542185) (lf 35737953542185)) (lf 8781650092566125297862) (lf 68726792478821))) (node (node (node (lf 73733) (lf 141303419363561) (lf 73733) (lf 73733)) (node (lf 8412526040113556504708) (lf 3441003) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 7084401006900703232156) (lf 1810525)) (node (node (lf 1204243) (lf 17114587327) (lf 1204243) (lf 1204243)) (node (lf 7315234859) (lf 15033171973) (lf 7315234859) (lf 7315234859)) (lf 1597507) (lf 53332690051105)) (node (node (lf 828750302635262088) (lf 3227927) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 8855301943827497320592) (lf 15033573472) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 129207314800843) (lf 7584161833)) (node (node (lf 12819095707) (lf 3547567) (lf 12819095707) (lf 12819095707)) (node (lf 136901614280857) (lf 117660629778496) (lf 136901614280857) (lf 136901614280857)) (lf 1008921229322190992) (lf 132507057873125))) (node (node (node (lf 1630343) (lf 9445818464107209818288) (lf 1630343) (lf 1630343)) (node (lf 26940786663461) (lf 3506547) (lf 26940786663461) (lf 26940786663461)) (lf 4228341791) (lf 139103053766861)) (node (node (lf 29139004465171) (lf 141304224686273) (lf 29139004465171) (lf 29139004465171)) (node (lf 15906349229) (lf 1105937) (lf 15906349229) (lf 15906349229)) (lf 55530236715075) (lf 1153045214564941984)) (node (node (lf 120409073885339) (lf 3178789) (lf 120409073885339) (lf 120409073885339)) (node (lf 11363446580124630417428) (lf 105563317338136) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 14027432139) (lf 132506789388457)) (node (node (lf 123705863954585) (lf 3293515) (lf 123705863954585) (lf 123705863954585)) (node (lf 32439015923739) (lf 16912449608) (lf 32439015923739) (lf 32439015923739)) (lf 1761367) (lf 9298240007368016167116))) (node (node (node (lf 1417373) (lf 16712016057) (lf 1417373) (lf 1417373)) (node (lf 128105521160329) (lf 3473789) (lf 128105521160329) (lf 128105521160329)) (lf 1144019871287689374) (lf 69825498701911)) (node (node (lf 2080579607) (lf 3227907) (lf 2080579607) (lf 2080579607)) (node (lf 16040468655) (lf 14630469639) (lf 16040468655) (lf 16040468655)) (lf 98530627489893313900199942) (lf 13134568226422340206660)) (node (node (lf 6241394717) (lf 3244337) (lf 6241394717) (lf 6241394717)) (node (lf 1396149973103820838) (lf 119858042454056) (lf 1396149973103820838) (lf 1396149973103820838)) (lf 5302214727) (lf 13355938164705535279146)) (node (node (lf 3422871587) (lf 3424599) (lf 3422871587) (lf 3422871587)) (node (lf 35738222026805) (lf 139652607492186) (lf 35738222026805) (lf 35738222026805)) (lf 5839069209) (lf 8523735147)))) (node (node (node (node (lf 286739) (lf 1974385) (lf 286739) (lf 286739)) (node (lf 99517145063587) (lf 3424613) (lf 99517145063587) (lf 99517145063587)) (node (lf 103916399665325) (lf 139654620758136) (lf 103916399665325) (lf 103916399665325)) (lf 12765561280206010400794)) (node (node (lf 1695903) (lf 69826438225983) (lf 1695903) (lf 1695903)) (node (lf 129205167038635) (lf 12080021509) (lf 129205167038635) (lf 129205167038635)) (lf 106115691323553) (lf 122610245099727)) (node (node (lf 2214797333) (lf 3211535) (lf 2214797333) (lf 2214797333)) (node (lf 97318524526761) (lf 12080783412) (lf 97318524526761) (lf 97318524526761)) (lf 58829979623499) (lf 1612349146718289990)) (node (node (lf 2080595991) (lf 3277117) (lf 2080595991) (lf 2080595991)) (node (lf 66524279119913) (lf 105565599039546) (lf 66524279119913) (lf 66524279119913)) (lf 62127843434569) (lf 68726792478765))) (node (node (node (lf 1122437) (lf 132507191877809) (lf 1122437) (lf 1122437)) (node (lf 2751782947) (lf 3285391) (lf 2751782947) (lf 2751782947)) (lf 9298010295745849426076) (lf 68725718605901)) (node (node (lf 5570207763) (lf 141304359002353) (lf 5570207763) (lf 5570207763)) (node (lf 4094009381) (lf 15704342533) (lf 4094009381) (lf 4094009381)) (lf 6644342851) (lf 6510321697)) (node (node (lf 50031738724379) (lf 3244315) (lf 50031738724379) (lf 50031738724379)) (node (lf 3557187603) (lf 15704662122) (lf 3557187603) (lf 3557187603)) (lf 1679437) (lf 66528037642341)) (node (node (lf 14966841503) (lf 3227973) (lf 14966841503) (lf 14966841503)) (node (lf 136901614182553) (lf 128655746220096) (lf 136901614182553) (lf 136901614182553)) (lf 5839151171) (lf 139104127639781))) (node (node (node (lf 79791760533807327459983364) (lf 811059) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 89462576903014139050622984) (lf 3408249) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 8523341871) (lf 15101304989)) (node (node (lf 99516071190675) (lf 141303956119745) (lf 99516071190675) (lf 99516071190675)) (node (lf 3288719399) (lf 11274616839) (lf 3288719399) (lf 3288719399)) (lf 13758931139) (lf 827491)) (node (node (lf 120409073868947) (lf 3375401) (lf 120409073868947) (lf 120409073868947)) (node (lf 103915996881045) (lf 123155503644696) (lf 103915996881045) (lf 103915996881045)) (lf 14027432133) (lf 131957033566376)) (node (node (lf 123708011454621) (lf 3490127) (lf 123708011454621) (lf 123708011454621)) (node (lf 11584834534455803985946) (lf 125358687682646) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 5839052823) (lf 9298226494919463764140))) (node (node (node (lf 253969) (lf 68726792364093) (lf 253969) (lf 253969)) (node (lf 8560118005452542083208) (lf 3383707) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1581121) (lf 69825364451415)) (node (node (lf 5838725143) (lf 3350935) (lf 5838725143) (lf 5838725143)) (node (lf 12819226791) (lf 15301927012) (lf 12819226791) (lf 12819226791)) (lf 117661570228358) (lf 13134568226422339960868)) (node (node (lf 10805813403) (lf 3375413) (lf 10805813403) (lf 10805813403)) (node (lf 1396149972701069334) (lf 131952670539816) (lf 1396149972701069334) (lf 1396149972701069334)) (lf 7449862223) (lf 130307900137643)) (node (node (lf 11208532131) (lf 3178841) (lf 11208532131) (lf 11208532131)) (node (lf 68723570860085) (lf 136354475212896) (lf 68723570860085) (lf 68723570860085)) (lf 8120967193) (lf 69826438324271)))) (node (node (node (node (lf 1204359) (lf 13577312605488510992432) (lf 1204359) (lf 1204359)) (node (lf 125906229436579) (lf 3408231) (lf 125906229436579) (lf 125906229436579)) (lf 139100906021021) (lf 121510733373595)) (node (node (lf 139273) (lf 1720444884026638398) (lf 139273) (lf 139273)) (node (lf 129205167022243) (lf 12885426181) (lf 129205167022243) (lf 129205167022243)) (lf 141300197728433) (lf 140202699612319)) (node (node (lf 101715094462613) (lf 3326223) (lf 101715094462613) (lf 101715094462613)) (node (lf 132503030849705) (lf 12886089792) (lf 132503030849705) (lf 132503030849705)) (lf 12175328513094859710530) (lf 1612349146315407398)) (node (node (lf 6375596055) (lf 3277119) (lf 6375596055) (lf 6375596055)) (node (lf 66524816023577) (lf 123157785346106) (lf 66524816023577) (lf 66524816023577)) (lf 62128917192781) (lf 68727060930637))) (node (node (node (lf 1105927) (lf 141303419347121) (lf 1105927) (lf 1105927)) (node (lf 3154436131) (lf 3441009) (lf 3154436131) (lf 3154436131)) (lf 35738356244511) (lf 12839366271999406604316)) (node (node (lf 5570256915) (lf 141304358969537) (lf 5570256915) (lf 5570256915)) (node (lf 11611234469) (lf 16643981317) (lf 11611234469) (lf 11611234469)) (lf 6644392003) (lf 123710025212065)) (node (node (lf 50031738707987) (lf 3211553) (lf 50031738707987) (lf 50031738707987)) (node (lf 3959840803) (lf 16644186232) (lf 3959840803) (lf 3959840803)) (lf 7315497035) (lf 66527500738601)) (node (node (lf 53330676293663) (lf 3227975) (lf 53330676293663) (lf 53330676293663)) (node (lf 1116994424494424216) (lf 139650862661696) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 12470404365078690807826) (lf 139104127639725))) (node (node (node (lf 368657) (lf 2040023) (lf 368657) (lf 368657)) (node (lf 89464347826477860678565896) (lf 3506553) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 106115691405471) (lf 16980353181)) (node (node (lf 12147925139) (lf 9482770506747171569856) (lf 12147925139) (lf 12147925139)) (node (lf 4228243499) (lf 12482723847) (lf 4228243499) (lf 4228243499)) (lf 1026932878448541828) (lf 876643)) (node (node (lf 981886983818403986) (lf 3522857) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 103366241058964) (lf 136349643374616) (lf 103366241058964) (lf 103366241058964)) (lf 15906480325) (lf 61030211084363)) (node (node (lf 8265006124671624773776) (lf 3342673) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 103916399583387) (lf 138552827412566) (lf 103916399583387) (lf 103916399583387)) (lf 12617996332616565440534) (lf 69826572574827))) (node (node (node (lf 647175) (lf 1711436585126035516) (lf 647175) (lf 647175)) (node (lf 58827831877675) (lf 3506559) (lf 58827831877675) (lf 58827831877675)) (lf 11806208975238779568176) (lf 69825364418639)) (node (node (lf 118208171548823) (lf 3547567) (lf 118208171548823) (lf 118208171548823)) (node (lf 1450033) (lf 16107233392) (lf 1450033) (lf 1450033)) (lf 5436416071) (lf 130307497435301)) (node (node (lf 10805813397) (lf 3522869) (lf 10805813397) (lf 10805813397)) (node (lf 3825639449) (lf 102266661453876) (lf 3825639449) (lf 3825639449)) (lf 14966989007) (lf 1071986469458493610)) (node (node (lf 1351717) (lf 3440987) (lf 1351717) (lf 1351717)) (node (lf 35738221977629) (lf 131956697071716) (lf 35738221977629) (lf 35738221977629)) (lf 52233044189267) (lf 140203907735787)))) (node (node (node (node (lf 1597587) (lf 132507192107241) (lf 1597587) (lf 1597587)) (node (lf 125906229502117) (lf 3539303) (lf 125906229502117) (lf 125906229502117)) (lf 139101174472877) (lf 122060556427418)) (node (node (lf 1187977) (lf 17249067199) (lf 1187977) (lf 1187977)) (node (lf 1417261) (lf 14362001413) (lf 1417261) (lf 1417261)) (lf 9445602264933595545760) (lf 9371950412022486253726)) (node (node (lf 720660063086346376) (lf 3227925) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 132504104607917) (lf 14362484822) (lf 132504104607917) (lf 132504104607917)) (lf 129206375243971) (lf 7047258185)) (node (node (lf 10805829783) (lf 3408193) (lf 10805829783) (lf 10805829783)) (node (lf 106115288703129) (lf 136351925076026) (lf 106115288703129) (lf 106115288703129)) (lf 123709085573325) (lf 110016382146554406048989228))) (node (node (node (lf 581639) (lf 132506789224625) (lf 581639) (lf 581639)) (node (lf 92370185240710) (lf 3359091) (lf 92370185240710) (lf 92370185240710)) (lf 8523358271) (lf 123709890977949)) (node (node (lf 10403111059) (lf 141304224751857) (lf 10403111059) (lf 10403111059)) (node (lf 12685025453) (lf 17046683653) (lf 12685025453) (lf 12685025453)) (lf 13624729795) (lf 141302345474257)) (node (node (lf 102815008792731) (lf 3359011) (lf 102815008792731) (lf 102815008792731)) (node (lf 33538930286629) (lf 17046839422) (lf 33538930286629) (lf 33538930286629)) (lf 6241755205) (lf 62129453998121)) (node (node (lf 53330676293657) (lf 3457353) (lf 53330676293657) (lf 53330676293657)) (node (lf 34638710399003) (lf 15301640264) (lf 34638710399003) (lf 34638710399003)) (lf 1802388) (lf 139104396091597))) (node (node (node (lf 9887797121271134814212) (lf 8121032761) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128105521160357) (lf 3375485) (lf 128105521160357) (lf 128105521160357)) (lf 140200551866543) (lf 53332690034767)) (node (node (lf 12147990677) (lf 3162371) (lf 12147990677) (lf 12147990677)) (node (lf 7449600047) (lf 589831) (lf 7449600047) (lf 7449600047)) (lf 5302198343) (lf 7181459491)) (node (node (lf 4093878299) (lf 3260715) (lf 4093878299) (lf 4093878299)) (node (lf 4228325399) (lf 102265856147496) (lf 4228325399) (lf 4228325399)) (lf 5436465227) (lf 61030076801099)) (node (node (lf 2885984291) (lf 3277139) (lf 2885984291) (lf 2885984291)) (node (lf 855787295844155546) (lf 128657491050586) (lf 855787295844155546) (lf 855787295844155546)) (lf 6510272585) (lf 7584211023))) (node (node (node (lf 9961593105864873607174) (lf 141304224653501) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 10994520702001000833058) (lf 1089543) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 11806208974138999439392) (lf 123710025195727)) (node (node (lf 963857191810515078) (lf 3293449) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 35737416605737) (lf 16912539772) (lf 35737416605737) (lf 35737416605737)) (lf 5436416069) (lf 127558718357668)) (node (node (lf 14832345237) (lf 3473719) (lf 14832345237) (lf 14832345237)) (node (lf 8120705081) (lf 119858847760436) (lf 8120705081) (lf 8120705081)) (lf 16040714443) (lf 62129722712165)) (node (node (lf 55528894275619) (lf 3318163) (lf 55528894275619) (lf 55528894275619)) (node (lf 68723570810925) (lf 131957099724906) (lf 68723570810925) (lf 68723570810925)) (lf 51133398278171) (lf 140203907735727))))) (node (node (node (node (node (lf 155655) (lf 1080995317913600174) (lf 155655) (lf 155655)) (node (lf 88253503491431971867082756) (lf 3514795) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 106115557187757) (lf 138554572243056) (lf 106115557187757) (lf 106115557187757)) (lf 12765570287955625001034)) (node (node (lf 1433735) (lf 139104060407996) (lf 1433735) (lf 1433735)) (node (lf 129204361732267) (lf 10201636888) (lf 129204361732267) (lf 129204361732267)) (lf 106115691389105) (lf 123710025162911)) (node (node (lf 1677910025) (lf 3293453) (lf 1677910025) (lf 1677910025)) (node (lf 91882494582086001678942224) (lf 11274616849) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 99135754491495030974873608) (lf 7449894951)) (node (node (lf 2214846487) (lf 3440955) (lf 2214846487) (lf 2214846487)) (node (lf 35737953542169) (lf 136351522422836) (lf 35737953542169) (lf 35737953542169)) (lf 1712209) (lf 59930565189709))) (node (node (node (lf 172037) (lf 132507192074449) (lf 172037) (lf 172037)) (node (lf 8412526040113757855876) (lf 3457387) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 9298023808194401697964) (lf 53332555817037)) (node (node (lf 1543675923) (lf 140203773386943) (lf 1543675923) (lf 1543675923)) (node (lf 3288703013) (lf 15033475168) (lf 3288703013) (lf 3288703013)) (lf 4765294659) (lf 6510338129)) (node (node (lf 1269787) (lf 3277079) (lf 1269787) (lf 1269787)) (node (lf 434227) (lf 15301640209) (lf 434227) (lf 434227)) (lf 129207314768067) (lf 8121032777)) (node (node (lf 14966579355) (lf 3424579) (lf 14966579355) (lf 14966579355)) (node (lf 106115288604825) (lf 119859653066816) (lf 106115288604825) (lf 106115288604825)) (lf 1080978823360118928) (lf 139104396091627))) (node (node (node (lf 1122313) (lf 9445818464106941382832) (lf 1122313) (lf 1122313)) (node (lf 31339370061863) (lf 3539315) (lf 31339370061863) (lf 31339370061863)) (lf 8523341883) (lf 139103053766813)) (node (node (lf 29139004497941) (lf 141304224555201) (lf 29139004497941) (lf 29139004497941)) (node (lf 8707709976289488486564) (lf 1187975) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 55530505150531) (lf 9445746397716005126304)) (node (node (lf 102815008776339) (lf 3195173) (lf 102815008776339) (lf 102815008776339)) (node (lf 11363464594523139899412) (lf 10201137176) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 13758980293) (lf 136904835899561)) (node (node (lf 123708011454623) (lf 3342667) (lf 123708011454623) (lf 123708011454623)) (node (lf 94902964506261946789871642) (lf 17046683720) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 5839151127) (lf 9298240007368016167084))) (node (node (node (lf 1679517) (lf 141303956185273) (lf 1679517) (lf 1679517)) (node (lf 6789194545579406164104) (lf 3506557) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 9371810785588751483038) (lf 69825498701903)) (node (node (lf 47830836387863) (lf 3260675) (lf 47830836387863) (lf 47830836387863)) (node (lf 11745452199) (lf 15033171975) (lf 11745452199) (lf 11745452199)) (lf 118211393151171) (lf 13134568226422340206628)) (node (node (lf 4093878293) (lf 3260721) (lf 4093878293) (lf 4093878293)) (node (lf 1396149973103820822) (lf 123156577386536) (lf 1396149973103820822) (lf 1396149973103820822)) (lf 6375989323) (lf 13355929156955920744490)) (node (node (lf 3422904355) (lf 3473751) (lf 3422904355) (lf 3422904355)) (node (lf 68723839311931) (lf 125359358771296) (lf 68723839311931) (lf 68723839311931)) (lf 8120885273) (lf 7449960527)))) (node (node (node (node (lf 548883) (lf 62129856946225) (lf 548883) (lf 548883)) (node (lf 125905424130211) (lf 3457381) (lf 125905424130211) (lf 125905424130211)) (node (lf 103916399665309) (lf 139654889193596) (lf 103916399665309) (lf 103916399665309)) (lf 12765570287405265141786)) (node (node (lf 1695919) (lf 210015244632158) (lf 1695919) (lf 1695919)) (node (lf 102816082649251) (lf 12080685108) (lf 102816082649251) (lf 102816082649251)) (lf 141300197744817) (lf 140202699612375)) (node (node (lf 3825410069) (lf 3244303) (lf 3825410069) (lf 3825410069)) (node (lf 106114751783085) (lf 12482723857) (lf 106114751783085) (lf 106114751783085)) (lf 58829979639883) (lf 1612349146718289958)) (node (node (lf 4228112411) (lf 3309885) (lf 4228112411) (lf 4228112411)) (node (lf 66524279119897) (lf 12482838586) (lf 66524279119897) (lf 66524279119897)) (lf 62128917192783) (lf 68727060930661))) (node (node (node (lf 1220741) (lf 141303419347177) (lf 1220741) (lf 1220741)) (node (lf 3154452519) (lf 3309935) (lf 3154452519) (lf 3154452519)) (lf 9298023808193998979228) (lf 68725718605853)) (node (node (lf 1812127763) (lf 141304359002337) (lf 1812127763) (lf 1812127763)) (node (lf 7315234853) (lf 15704563818) (lf 7315234853) (lf 7315234853)) (lf 5033746499) (lf 12986944728738600452128)) (node (node (lf 32437673615379) (lf 3277083) (lf 32437673615379) (lf 32437673615379)) (node (lf 483379) (lf 16107044881) (lf 483379) (lf 483379)) (lf 5436448843) (lf 62129454227529)) (node (node (lf 8191210140627843104918) (lf 3342661) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 864792845361676440) (lf 131954281152576) (lf 864792845361676440) (lf 864792845361676440)) (lf 5839151123) (lf 130307900350669))) (node (node (node (lf 684626317392527492) (lf 679987) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 89464347826477860678582308) (lf 3424633) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 8523341855) (lf 139103322218701)) (node (node (lf 10268876947) (lf 141303419248833) (lf 10268876947) (lf 10268876947)) (node (lf 4228259887) (lf 11275395112) (lf 4228259887) (lf 4228259887)) (lf 125907840311491) (lf 7181475939)) (node (node (lf 837756402579759250) (lf 3408169) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 103366442524836) (lf 125354526933016) (lf 103366442524836) (lf 103366442524836)) (lf 14832771277) (lf 136355080077480)) (node (node (lf 123708011454617) (lf 3178833) (lf 123708011454617) (lf 123708011454617)) (node (lf 11584825526706189451290) (lf 128657222615126) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 52232641470535) (lf 9298240007367613317292))) (node (node (node (lf 385041) (lf 208915598770268) (lf 385041) (lf 385041)) (node (lf 8560118009301034123400) (lf 3408255) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 35738356260913) (lf 52232909938719)) (node (node (lf 84023517438318590189256710) (lf 3416479) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16040452263) (lf 15704342535) (lf 16040452263) (lf 16040452263)) (lf 44535120453701) (lf 130307766132933)) (node (node (lf 10537361557) (lf 3391797) (lf 10537361557) (lf 10537361557)) (node (lf 1515577) (lf 136350717116456) (lf 1515577) (lf 1515577)) (lf 100949364644900102929465414) (lf 131407411765419)) (node (node (lf 11476967587) (lf 3227993) (lf 11476967587) (lf 11476967587)) (node (lf 68723570860077) (lf 138553498501216) (lf 68723570860077) (lf 68723570860077)) (lf 8120770585) (lf 8523735119)))) (node (node (node (node (lf 1335431) (lf 13577312605488510795824) (lf 1335431) (lf 1335431)) (node (lf 99517413531813) (lf 3424615) (lf 99517413531813) (lf 99517413531813)) (lf 106115557138605) (lf 122610245001371)) (node (node (lf 270353) (lf 1720444884026638398) (lf 270353) (lf 270353)) (node (lf 837765199746654370) (lf 12885991488) (lf 837765199746654370) (lf 837765199746654370)) (lf 141300197728417) (lf 8265145767599913156766)) (node (node (lf 88520954929289) (lf 3473683) (lf 88520954929289) (lf 88520954929289)) (node (lf 132504104607919) (lf 589841) (lf 132504104607919) (lf 132504104607919)) (lf 120410416455883) (lf 1908841)) (node (node (lf 6375858207) (lf 3309887) (lf 6375858207) (lf 6375858207)) (node (lf 66524279021593) (lf 125356808634426) (lf 66524279021593) (lf 66524279021593)) (lf 62128917192777) (lf 68727060930605))) (node (node (node (lf 73735) (lf 132507057660081) (lf 73735) (lf 73735)) (node (lf 319523) (lf 3457393) (lf 319523) (lf 319523)) (lf 69823350956091) (lf 15101305051)) (node (node (lf 82814444134824463330082835) (lf 141304358904033) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12684992683) (lf 16644087928) (lf 12684992683) (lf 12684992683)) (lf 97322144410151951708749891) (lf 141302345490641)) (node (node (lf 10404224882845128286226) (lf 3244321) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1482805) (lf 16912449553) (lf 1482805) (lf 1482805)) (lf 5436448837) (lf 57731139051561)) (node (node (lf 35736342732825) (lf 3342663) (lf 35736342732825) (lf 35736342732825)) (node (lf 1116998273120665752) (lf 14362001480) (lf 1116998273120665752) (lf 1116998273120665752)) (lf 14832672917) (lf 139104396091621))) (node (node (node (lf 630801) (lf 2089175) (lf 630801) (lf 630801)) (node (lf 128104447402149) (lf 3539321) (lf 128104447402149) (lf 128104447402149)) (lf 140200686117051) (lf 9298167940976811278492)) (node (node (lf 99516339658901) (lf 9482770506746634698944) (lf 99516339658901) (lf 99516339658901)) (node (lf 7449468971) (lf 12483354682) (lf 7449468971) (lf 7449468971)) (lf 1630279) (lf 811075)) (node (node (lf 1286173) (lf 3162411) (lf 1286173) (lf 1286173)) (node (lf 846777897163456660) (lf 138548666662936) (lf 846777897163456660) (lf 846777897163456660)) (lf 15906611405) (lf 61030211084331)) (node (node (lf 8265006124671624741008) (lf 3162451) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 105015911211163) (lf 139652339056726) (lf 105015911211163) (lf 105015911211163)) (lf 14967038151) (lf 62129856929871))) (node (node (node (lf 385055) (lf 1711436585126035516) (lf 385055) (lf 385055)) (node (lf 58827026554915) (lf 3539327) (lf 58827026554915) (lf 58827026554915)) (lf 11806208975238779568160) (lf 69825364418591)) (node (node (lf 118208171532435) (lf 3383707) (lf 118208171532435) (lf 118208171532435)) (node (lf 35737416622121) (lf 16643981319) (lf 35737416622121) (lf 35737416622121)) (lf 44535120453641) (lf 129757943210180)) (node (node (lf 12684894365) (lf 3359031) (lf 12684894365) (lf 12684894365)) (node (lf 8120639541) (lf 105565196386356) (lf 8120639541) (lf 8120639541)) (lf 16040730831) (lf 129758144315562)) (node (node (lf 24741763391523) (lf 3490139) (lf 24741763391523) (lf 24741763391523)) (node (lf 68723839311925) (lf 136354743648356) (lf 68723839311925) (lf 68723839311925)) (lf 52233044189259) (lf 132507192090831)))) (node (node (node (node (lf 1597603) (lf 141303419363565) (lf 1597603) (lf 1597603)) (node (lf 6641602578041397330052) (lf 3228009) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 139101174472861) (lf 999920078253801626)) (node (node (lf 1319057) (lf 141304358887647) (lf 1319057) (lf 1319057)) (node (lf 3288703019) (lf 14362386518) (lf 3288703019) (lf 3288703019)) (lf 9445602264933595480224) (lf 1843297)) (node (node (lf 828750302635278484) (lf 3277077) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 132504104607913) (lf 14630469649) (lf 132504104607913) (lf 132504104607913)) (lf 129207314784459) (lf 7047258153)) (node (node (lf 12819112095) (lf 3440961) (lf 12819112095) (lf 12819112095)) (node (lf 136902151184565) (lf 138550948364346) (lf 136902151184565) (lf 136902151184565)) (lf 132505178595533) (lf 110016824881924623630434348))) (node (node (node (lf 1122439) (lf 9445818464107210014928) (lf 1122439) (lf 1122439)) (node (lf 95668787273862) (lf 3391859) (lf 95668787273862) (lf 95668787273862)) (lf 69823350956079) (lf 14832853197)) (node (node (lf 84672462880915) (lf 141304224751841) (lf 84672462880915) (lf 84672462880915)) (node (lf 15906250925) (lf 17046741118) (lf 15906250925) (lf 15906250925)) (lf 111063963566275) (lf 123709890896033)) (node (node (lf 120407194837147) (lf 3391779) (lf 120407194837147) (lf 120407194837147)) (node (lf 33538930286613) (lf 92369177608216) (lf 33538930286613) (lf 33538930286613)) (lf 7315497029) (lf 66527500509225)) (node (node (lf 87045020344130017658339344) (lf 3162443) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 33539064487979) (lf 15704342600) (lf 33539064487979) (lf 33539064487979)) (lf 1605780) (lf 139104396091565))) (node (node (node (lf 1286289) (lf 206716307046456) (lf 1286289) (lf 1286289)) (node (lf 128104447385737) (lf 3391869) (lf 128104447385737) (lf 128104447385737)) (lf 140200551866527) (lf 69825498701915)) (node (node (lf 6641530511650192507012) (lf 3187075) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11879702699) (lf 1105992) (lf 11879702699) (lf 11879702699)) (lf 5839069255) (lf 1876069)) (node (node (lf 6241361947) (lf 3309867) (lf 6241361947) (lf 6241361947)) (node (lf 3825524759) (lf 105564391079976) (lf 3825524759) (lf 3825524759)) (lf 5436465223) (lf 61030076801067)) (node (node (lf 3422855203) (lf 3342675) (lf 3422855203) (lf 3422855203)) (node (lf 103366643761306) (lf 131956025983066) (lf 103366643761306) (lf 103366643761306)) (lf 8120967255) (lf 7584210991))) (node (node (node (lf 1302673) (lf 141304224522429) (lf 1302673) (lf 1302673)) (node (lf 10994736874783114616866) (lf 1187845) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 106115691421881) (lf 140202833862875)) (node (node (lf 1253401) (lf 3178765) (lf 1253401) (lf 1253401)) (node (lf 62125695672361) (lf 17046683655) (lf 62125695672361) (lf 62125695672361)) (lf 44535120437257) (lf 129757741613220)) (node (node (lf 14832607389) (lf 3522871) (lf 14832607389) (lf 14832607389)) (node (lf 3825541145) (lf 123157382692916) (lf 3825541145) (lf 3825541145)) (lf 14966972615) (lf 68727060930667)) (node (node (lf 29140078370853) (lf 3342687) (lf 29140078370853) (lf 29140078370853)) (node (lf 68723570810909) (lf 136355146301546) (lf 68723570810909) (lf 68723570810909)) (lf 51133398212635) (lf 140203773485263))))) (node (node (node (node (node (lf 286727) (lf 1144046262788145326) (lf 286727) (lf 286727)) (node (lf 88255274378863047984037892) (lf 3375461) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115557187741) (lf 139654083887216) (lf 106115557187741) (lf 106115557187741)) (lf 12765570287955625000986)) (node (node (lf 1695879) (lf 1153060608667254972) (lf 1695879) (lf 1695879)) (node (lf 102815948431523) (lf 11274616837) (lf 102815948431523) (lf 102815948431523)) (lf 106115691389089) (lf 140202833862863)) (node (node (lf 3825410071) (lf 3326221) (lf 3825410071) (lf 3825410071)) (node (lf 91882494649641645491191824) (lf 11275477032) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 1663051) (lf 6644359207)) (node (node (lf 4228128799) (lf 3522875) (lf 4228128799) (lf 4228128799)) (node (lf 66524816023605) (lf 138550545711156) (lf 66524816023605) (lf 66524816023605)) (lf 62127843434573) (lf 59930565189677))) (node (node (node (lf 303109) (lf 132507192074417) (lf 303109) (lf 303109)) (node (lf 1368103) (lf 3309933) (lf 1368103) (lf 1368103)) (lf 9298023808194401697948) (lf 68725987057755)) (node (node (lf 1812111379) (lf 1153061708313116862) (lf 1812111379) (lf 1812111379)) (node (lf 4094042157) (lf 15301640197) (lf 4094042157) (lf 4094042157)) (lf 5033730115) (lf 6510338081)) (node (node (lf 32437673631771) (lf 3162395) (lf 32437673631771) (lf 32437673631771)) (node (lf 3959857203) (lf 15302008932) (lf 3959857203) (lf 3959857203)) (lf 981897982156300482) (lf 8121032745)) (node (node (lf 12819095703) (lf 3178821) (lf 12819095703) (lf 12819095703)) (node (lf 136902151184553) (lf 123158187999296) (lf 136902151184553) (lf 136902151184553)) (lf 1080987069898653840) (lf 132507057873101))) (node (node (node (lf 40134926082057) (lf 9445818463007429755056) (lf 40134926082057) (lf 40134926082057)) (node (lf 31339370061861) (lf 3252619) (lf 31339370061861) (lf 31339370061861)) (lf 69823216705583) (lf 15101305037)) (node (node (lf 10182728842672787832836) (lf 141303956250849) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1433647) (lf 10200743943) (lf 1433647) (lf 1433647)) (lf 55530505183301) (lf 1153045214564843680)) (node (node (lf 120407194820755) (lf 3227941) (lf 120407194820755) (lf 120407194820755)) (node (lf 11363464596172608667668) (lf 117657945423896) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 14832738507) (lf 136905372803241)) (node (node (lf 106113677893785) (lf 3457357) (lf 106113677893785) (lf 106113677893785)) (node (lf 11584834534455804051498) (lf 119861129461846) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 6376054855) (lf 8855504637150434525356))) (node (node (node (lf 1679533) (lf 140754200363192) (lf 1679533) (lf 1679533)) (node (lf 8560118009301034123428) (lf 3539325) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1144019871287591070) (lf 69825498701855)) (node (node (lf 5838675991) (lf 3293443) (lf 5838675991) (lf 5838675991)) (node (lf 12819226795) (lf 15033491552) (lf 12819226795) (lf 12819226795)) (lf 113263053914246) (lf 13134550210374361710628)) (node (node (lf 6241361941) (lf 3309873) (lf 6241361941) (lf 6241361941)) (node (lf 1396146674166186006) (lf 125355600674856) (lf 1396146674166186006) (lf 1396146674166186006)) (lf 6375989319) (lf 13355938164155175485482)) (node (node (lf 6644129827) (lf 3490135) (lf 6644129827) (lf 6644129827)) (node (lf 33539064504365) (lf 128657893703776) (lf 33539064504365) (lf 33539064504365)) (lf 8120967241) (lf 7449960495)))) (node (node (node (node (lf 548899) (lf 62129454063665) (lf 548899) (lf 548899)) (node (lf 99517413499043) (lf 3539301) (lf 99517413499043) (lf 99517413499043)) (lf 139100906021045) (lf 122610379350219)) (node (node (lf 927837191354318982) (lf 210015244632126) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129204361715875) (lf 12482723845) (lf 129204361715875) (lf 129204361715875)) (lf 141300197744801) (lf 122610245099679)) (node (node (lf 88520954929301) (lf 3260687) (lf 88520954929301) (lf 88520954929301)) (node (lf 132503030849709) (lf 12483436602) (lf 132503030849709) (lf 132503030849709)) (lf 58829979607107) (lf 1612345847780524070)) (node (node (lf 6375596059) (lf 3211583) (lf 6375596059) (lf 6375596059)) (node (lf 35737953443865) (lf 117660227125306) (lf 35737953443865) (lf 35737953443865)) (lf 53331750395977) (lf 62129722662989))) (node (node (node (lf 1351813) (lf 132507057856689) (lf 1351813) (lf 1351813)) (node (lf 3154452519) (lf 3375473) (lf 3154452519) (lf 3154452519)) (lf 1564735) (lf 68725987057741)) (node (node (lf 5570224147) (lf 141304359002305) (lf 5570224147) (lf 5570224147)) (node (lf 7315365933) (lf 16107044869) (lf 7315365933) (lf 7315365933)) (lf 5570617411) (lf 123710025212113)) (node (node (lf 50029859659795) (lf 3522847) (lf 50029859659795) (lf 50029859659795)) (node (lf 417827) (lf 16107315312) (lf 417827) (lf 417827)) (lf 5167996997) (lf 62129454227497)) (node (node (lf 1318945) (lf 3162439) (lf 1318945) (lf 1318945)) (node (lf 1116998273120764072) (lf 136352327729216) (lf 1116998273120764072) (lf 1116998273120764072)) (lf 6107586627) (lf 130307900350637))) (node (node (node (lf 756683911430455428) (lf 203416228479026) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 89464347826474012186542088) (lf 3449251) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 96114251527134608856825886) (lf 139103322218653)) (node (node (lf 99516339626131) (lf 9482770506747171700960) (lf 99516339626131) (lf 99516339626131)) (node (lf 7449485359) (lf 12080021511) (lf 7449485359) (lf 7449485359)) (lf 15369543875) (lf 6778806339)) (node (node (lf 981871590655615122) (lf 3424553) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 103366442524820) (lf 128653061865496) (lf 103366442524820) (lf 103366442524820)) (lf 15906513101) (lf 136355549880488)) (node (node (lf 7084274890716363292816) (lf 3211601) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 11584834533905444192282) (lf 131955757547606) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 52232641470487) (lf 1957999))) (node (node (node (lf 647185) (lf 208915598770236) (lf 647185) (lf 647185)) (node (lf 8560118009301034107016) (lf 3441023) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 35738222010417) (lf 69825364451407)) (node (node (lf 87421443301523) (lf 3449251) (lf 87421443301523) (lf 87421443301523)) (node (lf 16040583343) (lf 15704580202) (lf 16040583343) (lf 16040583343)) (lf 4899528773) (lf 130307766132901)) (node (node (lf 12684861595) (lf 3424565) (lf 12684861595) (lf 12684861595)) (node (lf 4362543157) (lf 138549740404776) (lf 4362543157) (lf 4362543157)) (lf 14027448523) (lf 130857723322570)) (node (node (lf 11476983971) (lf 3359067) (lf 11476983971) (lf 11476983971)) (node (lf 68723570860061) (lf 139653010145376) (lf 68723570860061) (lf 68723570860061)) (lf 1549304248285069336) (lf 8523735087)))) (node (node (node (node (lf 1597575) (lf 13577312605488242360368) (lf 1597575) (lf 1597575)) (node (lf 125905692598437) (lf 3457383) (lf 125905692598437) (lf 125905692598437)) (lf 106115557138589) (lf 122060556427466)) (node (node (lf 401425) (lf 17249067247) (lf 401425) (lf 401425)) (node (lf 1053937981860438178) (lf 589829) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 7121298999747529801888) (lf 9371954918371161129118)) (node (node (lf 101715631349909) (lf 3178773) (lf 101715631349909) (lf 101715631349909)) (node (lf 106114751766697) (lf 1187912) (lf 106114751766697) (lf 106114751766697)) (lf 129206509478091) (lf 7584161893)) (node (node (lf 86441664369572614550798358) (lf 3350935) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 94300641436780481642561560) (lf 128655343566906) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (lf 101553310987325458780586000) (lf 68726792429645))) (node (node (node (lf 188423) (lf 141303419314385) (lf 188423) (lf 188423)) (node (lf 385063) (lf 3482023) (lf 385063) (lf 385063)) (lf 4362592303) (lf 123709890977997)) (node (node (lf 10134659219) (lf 141304358904001) (lf 10134659219) (lf 10134659219)) (node (lf 15906218155) (lf 16912449541) (lf 15906218155) (lf 15906218155)) (lf 13356277955) (lf 123710025113761)) (node (node (lf 10404368998033204142098) (lf 3277089) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 33538661834789) (lf 16912621692) (lf 33538661834789) (lf 33538661834789)) (lf 6241787981) (lf 66528037642313)) (node (node (lf 53328528777241) (lf 3375433) (lf 53328528777241) (lf 53328528777241)) (node (lf 1531963) (lf 14630469704) (lf 1531963) (lf 1531963)) (lf 1802436) (lf 132507057823949))) (node (node (node (lf 368669) (lf 17047683286) (lf 368669) (lf 368669)) (node (lf 128104984289447) (lf 3187075) (lf 128104984289447) (lf 128104984289447)) (lf 140200686117039) (lf 1826911)) (node (node (lf 10537345173) (lf 9482770504547611443392) (lf 10537345173) (lf 10537345173)) (node (lf 4228243495) (lf 12885426183) (lf 4228243495) (lf 4228243495)) (lf 43435608825923) (lf 811043)) (node (node (lf 2214830107) (lf 3195179) (lf 2214830107) (lf 2214830107)) (node (lf 3825623063) (lf 139648178307096) (lf 3825623063) (lf 3825623063)) (lf 8707854109071898132676) (lf 59930565173291)) (node (node (lf 1335331) (lf 3195219) (lf 1335331) (lf 1335331)) (node (lf 104466222637226) (lf 123159932829786) (lf 104466222637226) (lf 104466222637226)) (lf 14967038103) (lf 62129856929839))) (node (node (node (lf 647199) (lf 1711436585126035516) (lf 647199) (lf 647199)) (node (lf 58827831894059) (lf 57349) (lf 58827831894059) (lf 58827831894059)) (lf 11806208975238779502624) (lf 105784551419033653416149022)) (node (node (lf 711652314142883974) (lf 3178761) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 62125695688745) (lf 16644104312) (lf 62125695688745) (lf 62125695688745)) (lf 7047028807) (lf 129757943210148)) (node (node (lf 14832378013) (lf 3408183) (lf 14832378013) (lf 14832378013)) (node (lf 4362543145) (lf 12080185396) (lf 4362543145) (lf 4362543145)) (lf 13893198023) (lf 130857655943338)) (node (node (lf 29139809902627) (lf 3277149) (lf 29139809902627) (lf 29139809902627)) (node (lf 68723839311917) (lf 138553766936676) (lf 68723839311917) (lf 68723839311917)) (lf 52233044189211) (lf 132507192090799)))) (node (node (node (node (lf 873787397950718084) (lf 132507192107217) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8412490009117514285188) (lf 3359083) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 139100905971885) (lf 120960977551514)) (node (node (lf 1450129) (lf 17114718431) (lf 1450129) (lf 1450129)) (node (lf 3020251173) (lf 14630469637) (lf 3020251173) (lf 3020251173)) (lf 9445602264933327044768) (lf 6510338141)) (node (node (lf 828746454143238280) (lf 3293461) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 7084346957107568115856) (lf 14630920282) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 120410416439491) (lf 8121098345)) (node (node (lf 14966595743) (lf 3473729) (lf 14966595743) (lf 14966595743)) (node (lf 101716973658265) (lf 139650460008506) (lf 101716973658265) (lf 101716973658265)) (lf 132506252353743) (lf 110016824868412175078228012))) (node (node (node (lf 1237127) (lf 9445818464107210014896) (lf 1237127) (lf 1237127)) (node (lf 95668720124038) (lf 3424627) (lf 95668720124038) (lf 95668720124038)) (lf 69823350956063) (lf 16980353243)) (node (node (lf 1220629) (lf 141304224751809) (lf 1220629) (lf 1220629)) (node (lf 12684992677) (lf 139271) (lf 12684992677) (lf 12684992677)) (lf 1613893) (lf 1153045214564942032)) (node (node (lf 102814874558611) (lf 3424547) (lf 102814874558611) (lf 102814874558611)) (node (lf 11363464596172608782372) (lf 98966247473176) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 7315628109) (lf 108807751488355205353373736)) (node (node (lf 87046200935750735069642768) (lf 3195211) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 33539064422427) (lf 16107044936) (lf 33539064422427) (lf 33539064422427)) (lf 14765555860) (lf 139104127590605))) (node (node (node (lf 1417361) (lf 17249018089) (lf 1417361) (lf 1417361)) (node (lf 128105521225897) (lf 3416479) (lf 128105521225897) (lf 128105521225897)) (lf 864796144299262110) (lf 53332690034719)) (node (node (lf 1237015) (lf 3195139) (lf 1237015) (lf 1237015)) (node (lf 11879702695) (lf 14362001415) (lf 11879702695) (lf 11879702695)) (lf 5839052867) (lf 59930162520101)) (node (node (lf 2214830101) (lf 3178801) (lf 2214830101) (lf 2214830101)) (node (lf 3422871575) (lf 11274879016) (lf 3422871575) (lf 3422871575)) (lf 6376005711) (lf 13355938164705535475786)) (node (node (lf 6644080675) (lf 3359063) (lf 6644080675) (lf 6644080675)) (node (lf 104466155389082) (lf 136354072559706) (lf 104466155389082) (lf 104466155389082)) (lf 6510272537) (lf 69826572574799))) (node (node (node (lf 1433745) (lf 140754468831452) (lf 1433745) (lf 1433745)) (node (lf 10994736881380318609451) (lf 1089553) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 106115691421873) (lf 123710025195679)) (node (node (lf 18143619768341) (lf 3195149) (lf 18143619768341) (lf 18143619768341)) (node (lf 62126769446957) (lf 17046757502) (lf 62126769446957) (lf 62126769446957)) (lf 7047028805) (lf 7047241767)) (node (node (lf 8117414157133615939732) (lf 3211577) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 8120639529) (lf 125356405981236) (lf 8120639529) (lf 8120639529)) (lf 16040714439) (lf 62129722712141)) (node (node (lf 55528357437477) (lf 3375457) (lf 55528357437477) (lf 55528357437477)) (node (lf 95507501207548606221221916) (lf 138554169589866) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 52232909905995) (lf 140203773485231))))))
set_option maxRecDepth 524288 in
private def p2465292 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x4ac099850f0a163132213ca57137910962138063084933be4618d97199a1eec6774d97910622043298d3c9b2b21c452d8d9391ea29a461b4d3f8b4234fa666c41d199936462a7854b0de9362e6c58d8f8c9a1efc43f4d8b99ea362a6c6c1cb0c9e1b0a6c5c87f1102193c6664d899906149a39ac7351b122d7c3978bba9b131cec3968b669b0b1c5c5e547358e6a2fca6c0cd810f7e1f046c24d879b021ef43dd8d8598c601a46c1c41d1105360643f88810836318a39acbbf0e6a2daa6bfc71b0e3a2d7a6bec19b034e1272631c64518c5287e43a8a5b11ea287c51d875f0bfe213a6bac419069d35ce32b88909ab71a0435f4cd7839a335a4b9c9731ab62172692c1770aaa3492685c23904d526ee51b89ba99e711146994ca395561e0c5534a0d857e01a24b6c43b111d23c655988f1141a0db4685871510a62a6c1ae8ca315160dc4543874512da2a9a651ccf319462a0a685c36d10cd28364788ab3141a214c54d836f1526232c55185db152d33f64368ce39986296a506c8f106da33cc5418ca3151525b654b86cb09ba32dc6b7870e91e32acc67e8d73151633cc5418027004a338c192834312da25c447688f1129a28344338715196e2a9c3a28a971aee2a1a671c3a907562a4c5438851157608c421d8ce299fb2acc6b98a8b19fa35d455188cb117a231c4588a93156e2abc55d843b1a1535d66b98a8b1aea2a4c45988c915762abc3318027004a0c943ec834319ce22326bacd731516009c0128325068625ac47a8a691aea35ee3318d79887622426bbc027004608c4394824e93c7293c4f149df94d6277a6bac851157535ce6798a830746328e53e802101b2328c1a782bf06a135c618082529adf32945034d6d996e2a9a4c9c90f1456264a6b5c2190e861bda6b4c7bd083e22026b3c4dd0e15359631f88849ac708643a187a30ded15862af85609ac316d41a94d5f8732343a6aec39919ad356e4798a549ab3100c1a64d5787320c7424b491393fa23ae03d88eb122535561f583c89aa7350c4464d518b5219643034d4f896e139a6a6c7ed111933ce0738cf29a97103c4424cf399e62acc2f68a969a9310244414d478f6e01a24a9c8f312a535163d18840929f293c4a74d439986281a6a0cd3b10e132de0148027196d34fe3db88469a7b1eec6924d3b985625ba69cc7d91a6f1b2c3854d358d961c3a699c663112134c6504894c99cb009c0128ce49a5f223466189fe9a5b0bac0474d2b9a52266a2b0c561111926264c484009a53297c4b64d279986223a504ca5f141134963de80689a47311c4a54d218fc61c4a4bac97514d62662477c8ef1499347e4af892794ae249a68eca4d149e267268dc8910ad6223a68cc07b026e242c494ca591251345e66288909a2b10644414d138fbe2232688c8f514d22242687c31d093d34361a586fc9a17009c01283f5068e25ac4b6896f11ea23b44778a69133629844478473101a21ba684c59f1085341e5288a170e19341626880689a070f944384d0191e2254267fc84f12d629ac51d4cfd99e62aca67dc68b0a46188267cc6790c3533de26585b699eb1f040344cf390a62a6a678c92914b22482677c65110fd33b64388ceb949633a652f8a5c99cf330c4b54ce5864e0d0a671c027004a0c941a1836319c3311c4b54cdf88aa30e266eca090e1a336e4768a1299b319744484cd7863a128266ac3990699334e1f183c699a318d430d4ccf91e625ca666c41b00d1332e5258a5f12da0d0a664cc6d12e1331e4478cc59492330e5358a68998332945244cbf902e32f65268a4f146532ee31388709973136c3854cb78d961b9a65ac3c7130323d44c04cb3915e21fa658c7ab110126ce52389b2995f230443f4c7f98fe25b2656c92d12b728ac4ad4cab864e0fac19f4ca9864a0dc411883430e1e329e4b58ca594d62842651c5bb0b7a0d3c0be855100d1328636586e4993f10540344c838a8e320a64ec32514d229bc47a88ef12d626644bc834108ea03fc1b24c9b859209ea64cc9bd14ae269a64bc6fb0dee154c3dc8068992b0a4c3bb4c938d9a1dec3b04c918d9a1e0c3af4c8f8d9a1e0c619875f191b296c645ca6b143d32262a482b700d1321e1268a11190b29ac4a54c838a9221fa640ca0918ff297c5254c7d81d603a463b4c7b86c61c3463cc97b142f28dc50b4c77846a08dc618cc31002131d609d83d898e707cc37e4c7187b206ac30d4c6f8296186a636c8f1141931ae073836498d308c41b14c6791da25b41a04c658dfa1bd43a2821c98c7190c0344c6188b60f7a62fc413187d31763b88777058615240344c5b85d607c262cc7ff0ee1315e4858c5580b6238647088fe98a71f443864c5191b60042627c5250ee93136008805b11b6295c47e4c4b86c631265248c4794d625d2622c72b0dc9310e4de8a571399310615b83d6987f1ecc3d88068987b148c61dc6910c2d30e620183d8986f11144474c358f1a30ce1fa886e986301ec46f8a59121530be485807a985b21b4615c8ef14c130a625c876e984f1c7c42e4c258e562172611c0d30b7930861058350983f03642de4c1d8e3e1c945df4c1b8e3e2e0a60acc13182a0dfc1bd821916b9306660b8bc90bce2ed260bc5dd0bc22ee260ac36d069a304e1ba837b16e930466088bf50e2e300a608c7190e3e2fca607c02d017205b40a6807d00d1) (ReplayFast.packedGroup 6 0x2c9a048ce250142027402e80610caa1b1c58f8b3702262c9c311809116361d6c599885d1b36292c5978a5f116a297459d886d10e21de41f083c08eb716a459b8b2700be018446388b1165e1f3459d878d0cd621b452d8a6b13de29a4302888d1bde141c6fd40919c0e389402e80610caa044c5938b370c46028404e86c7163e2b040488a7d10ba366c5258a4d165e297c52788cd116a29745378b13167621b443887990f2e0fe402d88fd14ae10ec484888f112215ac33887ef00f5044e71280a1013a017403086230eb62cdc32a86c7022622ca540cd0312a333ac42e41138eb601740308655166e38f471280a1013a1b1c04f807f15020204311888910a62ccc7388951161638dc42e8a4b149a297c5278a5d14de3664436887116261de41f088cd165e201c3ec8c15111e2cac217876f092e149c00d84b9097616f42ec811301b9254659986231ce22cdc71b885d1496294452f8a3714ba254443688710ef20f8458b8e25158a39b42da80d90dfa2c0c0f98219160e08c4023824e9cdb16f43788352958b2a045628e6d0dea1bdc2ec84cf03e608641098b07003e08c4078824f008e2c0a738c725162d39be3e7888e9cdb2b140408d4f0de938f671280a1013a0174030875b0caa1b1c59b86231c7a22ce59d88b1116a22e44598b33165e2c4c5878e491cd7340c5308e5f949e2934725c37b10b938f658d8e250142027402e80610eb619543638e3d1626232c7254e3d96362c7c33588890b521d6c59b86231af229b452f89f10c0e04942358e3c9bf3331442e43c18cd616a45258a4d1492297c5278a6b13e229bc1e0475b962e397c735864916450f063ad86071122049421783c11bf139ae2f38b329cd31f4c7228dee9bc7028404f8de29cc7179c5914e61902e28d651b8a349cbf39847318b2b1cbe2cbc58f885110a62cec58d87d30da619ac6f78a6f149e285458b87211acd399e5918e658bb62c5a731c07f00be2a0404080610f561dc43b78527003a12e414a86f518ca103c42f88809cc301fc0408e611cc62ccc428880689fb13f41294e638c9238e2730ce250142027472f8b331c7223043634e5f8f6a028404f88bb0e82211a72ec435111d396e3bd8e598d9a1b92486c90d00f538c63e788429bc71ed44214a03940a280a459c89b116530563be886c91b3006c0a58de29167214459988b3116a396459148b3966622cc3118b2f112e0f5c1ec82710e3e305446c8b2b0fa21b4c718863f166d38c63be886d191b32343b048d990aa22cc1ec8b33112e0f5c597871f182a184c58d876f1666236445c8e3091b321e431a88d8982b188c040807f00fa018402f805d029e006400d82970a4e1dbc3bc8879166e19543e688b9182a38a2459c87d00be017472d8b0b085a22dc4598b2f166621f459b83e10c460dd472e4e5b90fa2cdc1f0862308062c4c72d88b1116a2ccc597837b1cbb33b46134e5b90a22c8c5998e5990aa395e2ee8b1a9c6b027404d83a31c6939563bc86f69ca70fac4384e519c762c6a476c8ed14ba21b2727c23106cd38c62ee8b229c4b389458d8e311c972ccc71dc5e1162d38c64288e30990b213c1278c85147538c6712808100fa1a6431a869a9c4b381c71d88551c4a2cdc59d86570c4638dc7188b2f1c9623d647a8a691c9b1f644464e318142027c718871510ba292452588f511da29a452e888d10da1f3c3bc88429c63028404f8e309b3730943c68d9a9c97028404f8a4914b6217443687150ef2211c5978e498e6e2c5a6dbc6cb1b6d391e6528a5a9c7738ec7034e459022390e5348e4194d628ba71fc8070edd38f659d807f00fa2c4c2338d7914d223d452d887107c20f946fc4e3b8d6238e659185e7162d38de04e809b06da0dd41c08b0b160638d606c81229c67338c4384e31908e21143bc87cf1c5f21b4716cce3111938ae3988b169c53366c42e4e2799d22802712c08100fa18fc32486969c471f44710c6d30e15387e24e8b129c3b0c9419f4e1b824a181a70cc779110137ce26a8df29c2f02fc7084e1581a60d4a709c3af01b20ed2708c4bf0b79383e1008ca09c1b090c4094e0b8ef21b8a704c2310e19381e4298b3299b708c4427870d19b628f2702c43b1af2380e1b18e0194de25e652789789bff29bc6feca4f14291d6e4f78a3b14d21814427888d0a0e1d6c6fdc7cf0ede2caa6fcc3d9161d37de18088129beb1f3c4204df38f9e1c2a6f8cce106c937be3e9888c9bdb18fc30b4d538d9a1dec3e98d530dc937ae6a186e49bd30f844424de799021b926f2c6391105378e29486209bc310d466c4ddf915621fa6eec8531635268653a847511e723cc4d04ddb8fc61c2a6ecc6631119375e0738dd5865a0d92615cc2b1415374e2ca88109ba3165440c4dcf885e111424e8409161d37363f1870c9b97188c2df4dc981b20d4a6e3c4c70dc537162d588dc9b871e0c43a4dc181ce36fe21883649b7b23044434dbb8ef222126dcc78310dd36de118870e9b6b22ec43f4db390de0f841a64db18d9a1dec39586e291bf296446f4c5798ae01ea6d7c32506c936b63b387610a6614424b6c7e312d936ae06283409b53215458d4da787c611d26d2c387064e0f8c19f4da38cae186a6d0c8fd00b5367e32b88949b3b2cec3e98b2e9b3730b45264c51885e0f5a46ec8dd18a136661fa8870937b09cc13c86070c0a)) (q (ReplayFast.packedGroup 6 0x27542d9493b93ba16ca497c9d90b6515b64e5856c922b27242b64541938e150225ac9a5096907a64a081e8922324f40f4490f927e07a2483c93b03d1065e4978196816b245405a407b922201ea481c90f00f5016e483805a9203240402d48e99206016a008c8e90021239e473801091cb239400848e391c600424dcc717137132761b98c9c93271f644c94d6f8d9635ba63ec03718f931de01c8c769b0f230c6c348db804e236a747c6cb1d1d34863698d209c1f1c5c7584d8d8e3a383a2cbc8c51b1903b601b80ec860f025c1834305812e0c12184c097061106f604a81bc837f02540df40c7804a031a181c097060508160138204840f009c10344e38076138a264c0290991012e04c85968047008c0254049804601222ccc0990b313b5e1598ed69e5b0e746ac4323813e0c8a75cc3991d71353e0218d4e89d3010c27444eb808613aa273c04309cd013e01e804e8b4f02842d345a38142168a2d2c0a10b49037601680dc8643027c190431f813e0c7a0e7c09d039d075604e81d4809b00f40264c9b853a326a0e8c09d03a103de01f80f681f300fc07c423d808208f207dc03f01f50896017822483a702740e9423b808208ea11fc041047d134e01884d2844700bc111421f805e087a110c02f04410876017821c9d7f027475f4e778a8a39da46dc6cb0daa1b5c008820711b6295c4a1432385620c8a795c7ad0ded3ca60dd838508e934964618d249e4b1f647924f278a46185a792ccc7184d3c8e464874710cd34962048d2509413c863a288669e3f07343644f1d9c86223a78dc6810d8d3c660e384a09e2f16042b988449e2b20fc2ba884689db13b44084f1386e631aa512ca3714493c4632b86c09e1f050c30d4f0d8ed6187a77ac33f12df293c4b74a2194be2882485c16b093523fe77c87e900f6242c52c88ff1dea1e2c3c4805a9e170a0c1784f098f5a1dbc2a286f49e0f06941ec4f058b421b12692c8811a4a220a781c7a70f5201a2780cc3f11013bfe14583d69213242403d4efd8a2e1dba77dc2b7052d388626e8e209df318c477bc3fd10e13bd6437886d07fa0fec317805a9de70b6c16c83629de31134777c66711213bb606283fd06813bae0b38340920b016c4fd89049dd31de437e4ee78efa21ba75aceb510213b966f78ce318293b8e257870a9dc3072c24e48df91be004276fc6230c2d2386181805b11c225824d5ca4713553b7616682cb06c53b6e14883d69db302fc1a049a994b226a276bc1ed04453b560f783d69da7390c4094ed18c4e21b2767cce310dd3b3615983d69d9708d436b870c93271f6c3ee807b1326113a764c7e311193b1e14983d69d8b195c4464ec387c207cc19f4ec18806126a75fc19902d6074275ec623182939064088a119c82284275dc52109793ae610c8d589d6f204c75ac86f1d6733a45184d4787be0f5c0b78c5c8f8b1ee46a347c38f86019c3e249af94ae26ba758c6cb0fb21c3250aca4f142a1c32757c72f1bed3ab6196844507913aae03280630f8d3aa631f888308c7186c30b82c302de320c034446188c602242304ea7889a3a9633a88909d47391461b4ea18e223a7e50a8a4f14de223a74ecb6517d22fbc5c98301086a11ca74dc2e9052d3a6663f833e9d2f194c32880689d2b193432780689d27019403384229d2316543e887210efa2042747c71910ba33043874e8d972e0f945d54e8b80621bea744c3771d0f0cb42188362947b28f44274e85846231ee3698c7a9d07083437b4e818462399c3854d2d808234b273fc02d006216f273cc2011cf2383a73ec85110aa2f4273dcd31049d242652b89089cf3332419f4e77897214a26b7c70b1ade1b8a73ac02d02f234f2739c02d006216fa736c327067d399e63c83629ccb1e0c4364e5786022062616c113012218d47334a0b8dc630b45054e478e2e1b8a71ccc2b0dc938ae5278a0a82272c6c0898e069c3f38ac5384a5d840232a2526c43b064a36641b78e3c93731e3469c8e4710d922ce52789b882272c6c089885516762cdc4598b2f0c4638e471b8a4d1ce22172526c0a1013e02745258a4d14be293c52e8a6f10da21c43bc83e110861f3c447842f0876387a724c6d30fc638226a2cd45164d38e64598b2f1c92233471c4e4990aa2164048863511a538f6530897906c925f64d1897c9c57285c3854dfb84321bf26eec7cf0ee12b161d2849691db284c3c688ec9167044c59b8e49101601fc04088551676201c3ec88b31c6e2172459c0910c46292c5268a5f149e29745378c1510da21c44478c3716561de41f0842f161e1dbc30983d8822718fc048c0910c922c8c4598b330226395a534c5b50235044e0488b1f0c922c8c4598b3302262cbc5348855167529a632e87d9111a29bc5278a4d1c6e309a089c8b31666044c5938719012219245918b1f158a177458d8855167638dc5344dcf998a2232562c8b31666044c5938719012219245918b1f1156230c59d8b130cba2b0621d837b14fb37e44484a698cba21745268a4f14de22446bc8b1311fb027c04e8dce916702443248b2310a6399458d475b9bfe2232048c113163e3894050809d00ba018431186550d8e0244599875b1bb9024671b8090878323344638b1306f62cca048ce250142027402e80610caa1b1c089809111660f0459948b3964e231c597872d162d0f0604881131c56) (ReplayFast.packedGroup 6 0x2efc5af8fd386020e0c2394fd1864e3cd4537897916ba11147e54fcf9f463f027e6c3a910cd3ed67da8ba29f970dc46344fc986820f24794847502ae029c0c18fc7826e031c48d892a9f8b11141b24fa38da63e8a7e1ca6d11193f065de8a99162e3e5a7dfc7d917f62eb45978ab11f2d3ef63da8fbb8e821bda7dcc3011ba1305e60b8c1917a1305e7dc8c1717d53ee62ee85db17813ede06b85c09f67133c25e4f8b9ef63e2c5fb8b6716fe2fe45e58bd9064e16a479a8a6f14ea25bc4bc89c711e63ecc5d48fb5886a0e0c1f18e6d08e6090c1b14fb395522c9c7cb8fb18da62fc27d7c891111a1fa43c2878707d23eb6224844718ad3eae6778c029f4b2ad45998f9717f93e2e7bd8f8b153a2f545e98b6115362c6c56f8bc716f23e0c100832717463e5c5e686cd1e6a29bc4b78979138e16c42d7844506e20d8c1b28e6d068608a41f488dd122e040c0634f8b9f162f8c54f8ae315422d8c58f8b7b17c23e0c1008327174a3e5c5ed86cd1e6a29bc4b78979138e16ac2d6844506e20d8c1b28e6d068608a407383e9018e239448e4f8b8b523e945c38f8b18193e962d48fa50d962e247d3cf35065a3e227d2c5a91f4a176c7d34fa994da3cd27d3cbc51f170c9c7c54fa5864e2fbc5528b2316ca3e0c5d38f9717ce1b347d1c9d914da3b227d0c13318993e7e6f78b6a9f3b246c4804f9b957a2cec6008f9717653e662188bb29f2f3e3c32986511f2b30fc66688809f270c0452c4f91864e27627c0cf8102693e3e43f8883083a30fa7c6c92312193e2e3658f351f1327645364f87837a23a449b4f858d9627627c1c43514f6339e67388909f0324a46174f7f9efe0e441c38b589eff2d741c58b749efb0dfc1ba8b5894f70f8c53d4f7b9ef63df45eb866b17913df632e8663178d3dee5f78bd50cb22f8a7bcc32d06c53dde14287729eeb2fac3138bde9ee710c41f284729ee30a4c6a34f6f8b26163462b4f6d81b6105c1a74f6b87020dfc59e4f698b6a12e430f4f6796ca179c5af4f65834a053a7b1cf3517193d865f7862717c53d7e5fc873316e13d760cf81d09eb71f1403484d10df93d6617482ed03e13d5e5cd8f3518153d561498f030ee13d4e781876e9ea302342bc877714d60a522bec57d0af212f27a7c1a901f13d3679a8b409e9706ec3564dcd8da637327a4cbe70c4e2f6a79ccf351e713cfe79f8f4798021e0c5fc4f459802301c7a1c7d10ebd3d060d2814c9e7f300479b8bf89e7b020403e86989e771b2c3c186e29e7335e45c54f378d9a1b8a69ccd3917f61e0c5f94e8b805e3a2a79ac445112136de5fc8db716e13cce2c088071e63022434c4f2f810e020c34c4ed7904620b43b74aeb95d63ac675885e70bda2d2a758cbb90bd62d12575cbeb16a617a45e04add95d62b7273cc72f0e722fd2027c09b009d362e1bb8379167934e63be878d17e12bfe55a8b3300d12bee06b85ba95ef2f942f58b4c95df039c5a44aeb95d62f242f28b4a948f291c577886c95e716f40bd85b69573389431e8ab895df21bc1f58b7d0c4e2dea575c5dd0bd62d1a573ca2b0bba28f256ac4b909962b52548c01915212b86729886d0f1a2dfa56ecbeb17a2177c5a94ad993b21c3c2e8836695ab1dbc53587cc95a31dc4566c6fd14bf07b452f4ac98e722172561c20119552ae6307864114d601a2548c0d3150b0d441a782bf043d29fe292851d0c1e134c2db4a47948e21b253dc3270706080419f4a798a4a12f2535c76f056e1dda52fc2b304392966196843106ee08c41b18a5792ea11ca527cc2909a2149c3b74a479726189c5c84a4583fe3282521c71d1cf129064628d8a947f1c5c69c401f9562007a51eca9d148128ee54a8a3e946f2ae451e4a2b954a28ea50ecab5146d281655e8a2a93f72ab450e49f5953228124f8ca8d13f527be54289f493db2aa44f849e7951227ba4cbca9113d900f653f89e6805700ac01e403394f600ca010c021132d0c8e0178ed6811f0b74191404f8056013a026c02b0099008e04980228093024c0244023806a008a024c0350091005e00b808e802b005404740138026023a00fcaf3003d2906570801e947f2b6400f4a3d95f6007a51dcae7003d28de57b801e94572bfc00f4a1d95de007a502cadd003d27ee568801e93eb2b2400f49f195d6007a4f7cacd003d27b656a801e93cf2b0c00f4085810a007a041c083003d010e021801e8083010400f403d807a007a019c033003d265e53c801e810f021c00f403f807e007a02dc99700b500464cb801092d3265c4b4407b93f601ea473c9fb11cd270e4fd89c2927327ec49c48fb93f623ea48fc9fb123d240e515890291d328ac47448e5945623924e0ca2b138125965158964925f291c49748e3948e238a4eeca471439276e52389ec928f291c4a34923948e248a48dca47123523e652388f8927f296449f49bf94b226fa4abca5912ad251652c89449233296448c493d94ae24f24aaca5712a9271e52789c6896b293c25a490f949e243a4ecca5f1479244652f891093af297c4f8498394be260a4d2ca6b134924565358914920f29ac48349a394d627ba0cbc9a3032d261e4d189868adb28142b649d5940a27d24e5ca0513cd150651b854083d328dc0f4484f948a213a4e4ca43109d271e51f884e934b28ec42749419482213a2d9c9db0b6524fe4eb85b2927b))) (q (q (ReplayFast.packedGroup 6 0x2c9c3d58e76a0473e7c31f888307c221fc73983b7204640944b990271b021eac3da8b2b1bde2cba813c63f1ce62c9c7cb8d8717e237bc5f9497384021ccc4b98e6ca04b18fc7398b331f4a361c6f78c02a04718fc441887f0586108c810c1790b75407e10086eaa03b18fc44183e1064e406e80c8a6e9f3f18fc44183e110fe39cc19383b7160e2db42318f9f14de40647bf8f9b883a333464185530c3e3e6c2df4f9f8c7e39cc58384630cae224421a8b5d1f2e361c7cf8b68a03325bc80bc3411f6b02fc2dd405d877601746068fb50cc6403e4298bd2a0171f646024fc994ea23cc536898314de25bc193843507c63f2202ec3b700ba2cec7f74ff985aa3462231c88308c621fa7e3c0a71f8d3e567c786430c8a3e5202ec327076e3fbc429805c9e7b05bc0bc861f0b7e23f62bc8e7680bb18fc441887f05860f841db805d16363cf4211861b11fa04946998e1107913fbe31f888310fe0b0c7398ea91f1605e40348c830c3e3e6e05c8f409f1718fc2dd4f838dae30c27abc7d3186d38464c38a749bc71f645f44aa587160f9e19383e6951b1f6461b43bb9f16378c1dd8bed154a2c8c5b28be516fa0804193885317d60e2c399885d149634a453d8ba71f2e2f9c3668e168777378c7c58e1107762d645bf8a8d16162e1c5bd865d1eae2e047cb8b7510a62e143998a7c9eaf19745ac8853170a1ccc7ff873314fa2dd45858a8d1492330c6f78cef170538662d888e294fb10d41c88a7c877738446f18f8b064e3d5c7cd8f8307160eec5fb8b2715522f645f8865d1f2e2ea421a83e3112229bc53a896f11de23cc19f8ff910b90eee1c5873310ba292c6948a7b077619745508b1f17c22f6c7cb8ba4877708041c583270e6621745258d29067e29246618891077638645f08d29068602fc4eb85bb1c2e188c42486069c3308041c58d29067e0f843998d29068602fc50485bd097e38643754faf8f3a016c5144f83a016403c7d78f8310a63fba7cdcf571c22378c7c58b6f16ce2c1c5448b6316d219747cb8b5d086a224453788ef10a62db47bf871910b93d5e7088de31f163e6c5b38b631eae214c38c8b6c9eaf3d5c80ac85316d939a63bd85951cd1404e7be901190ba3eae6628f349eaf19747ab4f9b9c22378c7c58f9b17c22fdc32e8fab0e663eba7d5cab7166a2be47d58faf90a630227d5c2010d9a0e2c42e8a4b149228246948cc30dca3ebc7364f9b9f363eac807c65d10a62f7a806c5950fa620427d5cf9b201a214c5fa8e791f063eaa806cf9b201608046a98f8310a63eae55a8b331f562eba805c85317e93e6e19385c307163e6c32e8bd9153e2c7436682010e6621745258a091a52276437286e7067e0d0c05587850f0e12a41f4893d1b413e6e393838b064e21745258a49198622446f784351f361b347f3c2011c2d3e6e73f8b2717e633bc5d44e119bc63e2c5c48c0d1c22214c6054e17941234a43738e17068538461938bf916e208047af838b10ba292c5048d2914f60d0c7cd80bf0d9a38443734de39fce378c8068bef15ca2fb45518b21154a2c8c5b28bd717d62df46c4838b0cde19c48058be69fe31bdc7f88ba6a01b378c7f3900d0cba2a845b18b1f16f62f845ef838b1b122f6c39387e310ba364e6c98a48a01b378c7f38abd18162aec57e8b3916762dc46068be3171236241c5865b0cbe3004805c72710ba292c0f48a50a0131b64803c5af13b107a650b83270da627642d885af200a1c343f3890d11c609e40fb81e8a00b08bc1158c309bc73f9c6f19003981640065f78ffd8bce2f127f8c1f31b49378e7f38de317da2a945918b6517d62df46c4838b17ce1c9c7f6c7e31b9f373c42e4de39fce378c5c38fb59fba2dba6f1cde316b22a345858b851b122e043938f578fc62234745ca6f11de3ffa6f1cf571bc629bc4778fc11ece1c9c7f84de3912222347da84350f9e1f8c3da8de3107a20fc7fe831b1d163fb27abcf5714de23bc7e087151fff3df442e4fc19fba2db27abc3b71122223421a87e31eae179c7e04ffd952a36245d54ffb83e61bda7fcc24908e53fde37d86f5058208727f6ce971b223fb27facb6d1fa6300a7f9c30108e53f067e08ba09fe321741c58f669fdf3e945d74fed999a221a7f5c5b7110e134466643e787ce3fa60fe833e9fcf214c7c54d898f56362474b887e9fcb16c42d7813118613f8e5fd8595177936263e08881057e0ad437e87710eea133c2bd8d889fc3109c6d04fbf804a009c1a14fb59122223421a87e31f7d3e2e7c58f7b182e3ed45c38b6f1fba30327efc8f314e93f7679a844506e208c47e74fdb92f23de27dacfb51fb32fbc5ea85db17893f5e05f85bc9f7b1eac37b887f11020afc74b4fb59ef63ed45ac8b7d16f63ef45bc4fcf9c023de27dec5a91f7a2dd421a8d3314de25e4118832d06ee0d8a7decb0b151a3e5c5c0832d1f453ed67bd83b7064e3ed45b28bd7179216a47e78ba7086a0f8c1c1889114de29d44b788f31cda3a740f98fbc9f9f2c8c5528f971f462f9a7dac3271ef63f3c5b08f3514de29d44b789791bfa23cc7da8b1b153a3e5c5e68fd110ce0db47eac44518d13f4638a8e489f9f176c2ef8bb7064e16a47e78fd1086a0f8c6998a6f14da29d44b789c7130623cc1e383c903ce04ac0998fd510ce0db4239834105920a74063891d12b61b4c13e4fd58e82) (ReplayFast.packedGroup 6 0x544f8405d80ba24bc8578b7106e22dc41f58f611ca6296c4c083271c9e2f8c1e4812b0266268c530897912de2fbc73683e7068207dc7fe8c0b2156142408183648a132ce457e8abb018e214c48b891d17aa237447485a90a121812727cb7106e23d847298a6112f225bc5f7832707d60d0405f8ffd1c9e302a857c92f00ba42dc1b8892f00ba42bc85bcb6516c642d622290a8a15f24bc193805d07d642bc5eb8445216a25ac66789811986299c1e488910bee394a85ac445202a0c9c1f58341017e427c52d8cc321672244855c8531ef540565eb832707d62fac8558e5320ee25ac4c09014a157298484ac8ef1d5141be5258a491306405666183c90bee22427fccbeb202a2fac7fc83eb1cda07dc0f9832706820f9c5f5897317ca2f5c223844916422a8c57283b7148e394c3bc853f0c5a31544828c2f12ba289c33790ab212a41bc804879b0e721f7c6e750ab949642ac42e509593064252857c92f00ba11148548a9f163a41fc7548bdf215242bc52d8cc31a6642c64298bc6a15f42a484550ad8bce3d8a855c7150ded42a6313865d1ca6429e6718890957f144c4e2805b157e0042852c18b015a04da851c341214302fc84fce53213b188c2dd492f925e426e84e8bee9c9f393c84d8b569c9f2dc4027843117660ea408f80df1c9d42767fe90991815426e2f48bc4a1332f1442985db17a9425e365871d0dcd41a60c69068a12b029c05583cd13b20b4c83c492f8be201744978b65088a0dc468ccb2115462b9419383eb196a298452d896f1302330c1a083c9111e224468d8159014e1fbc0c78d18a12724a409b5019868225bc4c24cb5864e0fac729886f0c4614fc65a9019212226140ae83c8a12318cc47489f69ed33da47fcca6111de3fe27b4c3eb16422a8c1938e5310de3da40b38341202b333c52a8ff990ba1cf45dc4f698a7e18cc4fc805b07ce333c52a8ea8925f17c4193805d07d611144978ff9202a22445378a6d12de33a44c18e5307920f1c311812504e23df45b68f69211f0dcc59e4f698b7616dc4298f69017e033430d861f13ce423c1a25087802a279a80ac66316c23df480a4ff9950e2c1419383eb20523fe44488a6f14da25bc67489831cda0d0472983c9078e0a7c0ed80a70c5e240448288e9128e25744968207026e36e403a827c9ff340a45658b05064e0fac3338665210e298452d896f1302330c1a083c9078e223c0538ff8a0970c9c5258a491a52260c6618e6d078e223c156904a925f0dc4497508f8af207cc34c81f1011208f2846c015143924be2f8832707d640a4839908b14c2296c4b7898119863efc73683e706820f241e38d33111e22440fb80a705aa199c09b892b125a246c4ad80c704fa1d744e3892f00124224841508b864e0fac72986232102406c448508190b20c9c3318df1211242026f8c8f11be23efa840c66707d621bc65a8e530c5e40a4193908111d2001401b892d06ca04dc4bb8983079142264298b18a0530c9c1f59028a0e717c419383eb211217c419383eb1ca618bc8399087112229bc536896f12f2260c7df83c920d2062c1b2508994c2296c4b7898119863efc73683e706820f241e38d33111e22440fb80a705aa199c09b892b125a246c4ad80c704fa1d744e3892f0012420c2f58b30a10f1a7c72950299df2298452d896f130240a2842cef91a763bb2841c6650cce0c9c1f5908114c2296c4b7898119860d041e483c7111e03047fc50818cca199c19383eb1ca621bc3178cb518aa24146178a272102223c5378a6d12de260c83483c8a1030c9c1f587eb05aa1f841e3879b130a25bc5614cb5864e32d27cecf9d018d41fe19383eb149629246748d291306330c7298ef907922244317866720d141f605f8344a0f73ed41a250798eae09f283bce530c4641d61f58327202d41ce59890718bce2c52837ce6d07ce41b60fb8c4ca0d7133c2db5069864e0f9c1a088e9014e24b409b50678016003c2d94cb587ce0a8c65a896aa0cb1d7413e506390a62b7a830ca1712810eee13e83cc80bb0edc1dd805d16163fbc5c34f9b8c7e21fc4418f9b08c5417e3ec8b82a0bb220c44087c118c5416e4298b78a0b31b4436788de80bb0eec1db805d17da2c8c7f750578fc62f9a82acbe90fa62f9a7e7c7d904623f3c447500f9a66403a829c85317a941464d28a070dc9413e049809704a5413616782d90499412e16a8c56895712ac4ec504991de2612823c6a708e93e361b28ef31f1a03b2822c3e11105410e4298bcca083049430d4a95952a34f461f903a995b04dc656827ca07f214c5e7503d97e61f4c5f8503b97561f4c5d64a9d90a62a7281cc85317953dbe409881105ee3dba81bc6d9138d40d6331903390a62d82818cd2b068140be61f8f9f85121dc2030c3e3036611d202ec3bb00ba01847cf502d833e1272815c01700260102814c34102b20f22813c04704a140963b085330ecd3e7e7cf8c08a04724a44ab827d079a407605381369f3f179c5e14f3d8f5e1bf2754c72710b901861db8061157a2cec5b88c0b0c7e0e2c441887f08c60f84161897317f236043d58f3d084539e63c785931021018631f8e731f3e01841c5838316662ebc7d284631b02361c32b8bf51806080473c8d5280c33e7c31f888310fe0b0c1f08e73076e407481186571d52186c30b806101022ccc60789730b7e)) (q (ReplayFast.packedGroup 6 0x41a61f58b2115462b94193889114de29b467489831ca621bc86383c9078e1e4c0ae90911b4204cc2fd89c703ce1b5446e4e1f920a25741f583271c3d40563c988109d3b2d945908ae5064e0edc45f88bb174e2fa421a83e307063a744ce899b133225bc4c18cc307ce39b41e483c7112236ae68d888f03ee063c16a895b985e1f4c868405f92b6017c7b4805d088a42a480a8b6b20d223246d58b5ca02b42a480a90699a6640ca814cce912ed40565438b0507d60c9c5378a6d12de33a44c18e531df221bc1e483c7218e188c317877d0f1a24044748905128e24b44ae9015026e002c05382070689405603a827d0b76076c83e4fc99a76394a7e3cd3b068139ce26d87109c3f32ac8348e7292b7017c1f58f69064e256c70f865d0cce11147e483712052422c5308a5b12de26041a08fc707913f2632e838921160c9c1c490850cba0fac5308a6712de23cc81a892f16222b5c8414e1f888a42a44488a6d19d24052678c7ed09b6387c6a6495b9ed2017c02e8fc90cc6199c32e83eb064e256c2228371210240a45308a5b12de25e44c0834106ca0f2405380ed19e24292825c2fd0f2a204a81ac025004e0d124adc6670cba23241f583270712421481a84452102298452d896f13020d0465583e707920f1c06081f7026e24b44ad8cc3111e1f843e9827ca06b198c81f502f93c6174a7e4c05f07d63cd45378a6d12de33a472986231f9140561b8908aa01f09c43e787e104fa2574482877116513f2619385bb017e0dc41a04e73879a07dc13e4e0594de29b44b78ce9214536ee05f909c80bf3da402f903500be01747b48b6f117e2d7421a8acb150e22445378a6d14ea25bc479910b1ce62d8c19383e3086a260c1e4813302560f1c1b78e051cda0d0416881e1053e36ea739c5f11b570dbc7e44a958b2a1f6440842f59362138a02fc05f05ea39cc5f042f59ed2017445f88bb152a36ac5378a6d14ea25bc47982f5201e10d47e9c3e31fa5403e45f8ba51ce719747ee42f593060c9c5ee8af1155e2eb421a83e3070611d423983411cda0f241e383e703720bd405381f71b77031c48b895511ba402413e4dab9ed236ac21a90b29b5701747b488bf076e2e9432e8f38981f10d44484a9580ba3da445f8a9514ea23cc88585e917412a561c488bb117e11141938891111e346c32e866715c62c745d28bdd07c6442c87687e1133a240c4b7892d1b560d04060813680bf3da4193844500be403c53789791f95017e22285f11ed20c9c02e88bf117618fc02f888f14de29c4880896f12f228d45d690150b7602fc1b8836306860d0412183e11b76204a02fc63f00ba3da445f85f1064e0edc3e7904b00be29bc880896f16262d0c1b885bb017e035c1a08a951bd1017e31f8e731122195c30b861b0b7616dc2a284b921de035c0668c0f029a017c0458083205e39da825c05d1ed222ec45f904b20e71f645d6504b8c7e17c488090ed112204946d150158e762e827fcd0f50c2d3fc63d186f49fb7246c0634fc1856a1dc27b4cf6916da3f041b88beb16da41cc85a8bde9ed33f047ed8b6507163da47fc90149ed30e2c2f88f689fb73df47b38fdb212a29ba7edcfc11fe22b2c5438b05088a223c4488d1b0cce412c42e869f1ca629843808fdaa09740a41f58a4b19d2394c437862f209541fe6758e529fe33f047f8865d20e611147548a9f163a41fa839c445205211148394ff1876e42b27e0c05d21c229bc4b788ef1f822fb45b28beb0716217438a87330e722f945f487b511863fc286fca5f0ded3f0619383b71f8243ac8708a6f11de440c8708a6f1f82197432b896f064e0edc8828f7d21be2d8a7e0d0e31f81443e4aa827ca1f718a487d510d97fa1b345fa510b886a44261f18f28a1c7438453788ef21c6440e8818b6ea1c7438487185eb00ba44145b191090e3e404a884ca7511e629b44c18a6f12de0c9c5b588c316ba3dfc21a83e31b4a0f241e3847306820a94095813305920c140639107923e259a882d0e114de23bc88150e3a1c229bc47790e316de3024881c38b1d51438e870805d21c63f02880c3831f91439e2228c6aa1c73d9c53788ef0be20e2c7e4885d0bce1ce487350e1a1c62d948708beaa1ff16443bf8810a1fb43bc2dd50fb8256181a87cc6070a62183287bc5130c19438e8718f34a1eb069430f50f3837a43c64818936a1df05b405c80dca1c70c9c1db90e321d72db4604844521d543b619383e31e520f244c1899aa1d719745ef865706e2437c874c96b188e31a2873cba111862efa871d0e321c22dba872c727046221746248f78a1c7197432b8327076e43845b18f7d21be25ac6678c4714aa111461b83630e022172870c38b1d520c9c5248c471fa9437e31f8e730b6e16ec30d8617017e05b405c814d097215141a0808b00fa0f842948c3f1109435e19390d6a1bb111486dc2311ef143663d58884a1af0fa477550d58a7e3152869cc2f21a3255c13e50cf84fa0f3a6d5c32707d236aa866d0b9078d432e5288a170e2143261e690b984e21dc202ec05d16fa430c85c50c787da21bc15183c6a18b11242238c2ea187214c5bc90c18bb62dda85fc79914893f161968fc4a17b10d449750bb8bd62cfa85cc05d17122e145ac8f7d216f0cb4857c44518971c9c1188c4b10b9393e2a185a2925f0f94284c1bb08e9040e5858013002e) (ReplayFast.packedGroup 6 0x195c45e83b715122ac45b1866b20652a2632b88bd15122c1c1938a7d16d21f4c222888f14de25e46d5836506e62cf442981cd16c21b0c335863916c536ae45e90330cae19ac0738b63167a18e44cfc1cd0d8524e649c8b5d06de24e45ae83e3086a0c9c4488a6f12de44d41a04939864e0edc81988bd15122c1c53e8b691f4616a47f78b62806300b4193908b1fba24e44cf8af9166a30145d8843507c60e0c018499f9b5622f432b83b715620dc46f28657117a192435f858510a62e8c21a830122261c8c3ec8e61133d379619386750ce619ac5d28ae3163a10d41f18383222626744cd899912de260c6618e6d06820f9c1e48fab111e07dc0ac8c2f0fa6408a6d5c8bd0cae0edc5588bdd0cd640fa558c6390d8621fc4418175153b0b0c211493992722a746024aa9896e134a550c6350b752a7622283711f9d24e65588371119624e442c8aa1155229bc7158a9d20722ab63978ab49553232c42c8939154230dc3e98a9d919638948218a9d14f9244e48986769543389419386750ce619ac2228df1155a29bc4b7897906ca3de401b85cf01d208b411489c715421b3436c8b2518612a865548aa104020f847364aad888a19ac3398675064e3eac61b87d3155208043978aa107c239b44b8896b1a02311c827913706ca30bc2e780e920b22692550caa11bca2f6a550ca7d110618e45504aa9955229f45f8493986e224e4537897921b924e649c88cb1c4a2ab43358f5720852ab67ab8aac9563232c5588b2f14fa2fec19383b7088a36ac5f986cd10a62f3c3f190cf1f12223a6d5c657224130b63278882964f1b0c36485730b492ad61008e5a9273232c017c02f0f5630b443f402d864e422c34e802d16de2c145658b6d16d62ad45ae8f7f086a0f8c49c88911f56223c68d87cf0fa62da45938b670f561dc45af82710e6e0f1c824885c964f0f8c1938c25149634a44c18da5078e0f240fd8203031e434a49cc3e3064e29bc5368a7512de23bc4c188f31b4a0d0461283c7079211d40ed829f02b2060c0858207037e24e44a44ab5805a2a245838b6f2116231455a8657164d2ad65b68b6b16be1cdc8094a7d9f1e193c89541e99b62350c6f7402d805a44541938a7c806336ac889402d9fea422c0f4802d181242b41c58a49188e4372016d08b0062195c0168ab516662c9a67acc6d12812c9e3248cf50b2e1b0c35f91330b6e073406e854b0036134a54cca35102100b61c58ac91492330c54c8f57005a2c9a89bc03500722ba4898c201049d2c9e1c58649164d445e04c8097102d00b6016865719ea027405081130d893eae2238d538fc2223a67acd530b2e2bfe3df8cf495332a6432b866b15fe178433583b71f362eda54cc5e115312c7e2f08bb695ff02740508b1f0c721b12556c02f17b62ab46c04031a1163eac5e0873b00621cec5998ab5222e2ff43e98def14e228d45998ab50c9244cc6a987790f7e1f044088aff0b0a3fae0b986c89aa719247f5403197ea08046a98fab1f4900be88b87ab005e00c437e4fab87163eac56451298bda2d3a712ce25225100b601680310c921702712c09d0142389436441e9980630145df838b0e7a21745258d29226207a45f9838b064e08041a19135817e44ce32485ba83d30e2c5df873d10ba292c5288ab1165e2cb45578af1222e36045fd8bdd0cde19c40f4513198060e2c5df873d202144be2f68b50a25b28c4408512b9f1e3c0420d8e94a253027405086c6a24f19244415125921223de47b8022a247094c12782cb060d44862cb8ab1165e290288fc6d313b1445e658841d148141163bd86e2964f2c9c8228972964f2fc45548b271f2d433e5588b2f0b523e6c5ee4ff5864e422c867911514fb29f488b911f15ea2cc45d784351fe9447e5648a4919862a3288ec7d9111d446e2f68ba0a22f44541938c0315e22abc5968bad177e10d41f1873d10ba292c5248d291306330c1f38da506820f241e38d1b111e07dc0c780a702b20b5403d8903185e237c4ae892d04fa402409b4a7da22a0edc53e9117175e2b24524911999863ce288bc43522263f7c4484a7d98062eb45df873d14f9433e19388c515f22cd46048c05215a2f0c1c58a4b149234a44c18c4719860f9c88b85ed223211141b28f79186e08a468d819305b21f4c03d8f8d12ba02b486751198bc22f0a88bcfab215944561c58383175d3fd67fa83e31b5726744cd899912de260c66183e71cda0f246d583c6a2270f8c7f9511194f62f62861c81707c20bcc24b4ff5975e0f8c7fa50ad981230141c58ac8a117422c85690c316f944161c790bca2070fb48808da10c5e1e4c43651018c620fbc43843ed87da43d63ca886e9c1b383c3c68e0d194143c6156886ea1db0fb443750eb84a2093c1528306a1c71b5c115870ca1bf437c3b850e18b6e434625c90b38a8a134a856d08b170a42a65be90998bce2dda84ac5eb16f9142621a8508a117017484d4e279c4e1ab2842c85f0ded420e84c8beea10306ec063506998e60d0a7b4c0bf0b7d3a7605280ec9a330b34128405f8bd62fba02ec05d1ed2017c5b28e9d17da41a44648d19174d381687881be9a330e0c21a8d19070610d41f583271c0a2242834c05f00ba3da474e8bed16ca2fa42229068a0f3079c83c506986e241a468ccd190be242aa80cc3270c4617dc2dd83c9017e406283ec96f0681)))) (q (q (q (ReplayFast.packedGroup 6 0xf8419f8a4312d62fe46238aff06c610747cc515f96e2457419288810dea0f845fc833f0e3a25c450b915f1b6d2ad64308b3b157a2ad4440887f08223a5a55acc6716e20c941b68b3b157a1de455a83e10826290c57f8bf8956b319c431833510c22cec55e888322ce2fe45798d9722d23c046038ab51801319e4298bd510c20db41d383ab18ce2eca8b3c6fb15fe297c0b883dca2bb07cc100916698cf0c9419a8b3b157a2d5c0738fd718ce2e7c8b5897706ca10bc8ae516b9fae0cd459d8abd1a520d041f08881110645a62de8e9721de0adc1ee4c67864a10c41f1836518ce25da8b3c6fb17f145865ab8fd710a62f540738325066a0db4606916112d6311c1b383650b7a2bcc118842f21de2dc41d3916322cb2ecc2188b9ea2c70f641ef82b508594586192886306da0d0c1a081f307ea1bec5d98bf9074e08045b8515f89ba2f128aec5bd0b6e43bc74b915b87b20ad41ef51598c4616da8abc3250e2e1b2c6c68a430462281c1fa8ca5188e1c341b3915586c606444c9515387ca3e4a65ec811197a217255ac7d10e2e1b341d183ab17122dc455a8cdd846233728a8c1990d81453e16881e104f53bee1ec83dd05ce3bea8a6c2190ded452e1808739102d45261fa83830402450a71ec43b064a38f46195147941228c267ac6cd19ea2ad28a2c36521a610e448451439c5625bc372914190960cfa89dcaa10c6a43bc30d8a7f0c3d44e60cf81cea26f14bc2644e0d99ea1b8a4dcc2190f5e1eb41a6835102f201a24c6cb23002a004c51545c78da20ca44e3453587f61e6443744ed8da20ca44ec44a58f1a1b2c38b87d91c1a223c89b84a50e1635bc4dc8a131bfa00a429d8a0919d228cc650886f222e204c0b482ab120a11b44b3898d0606363422283fe894b1f64706888d0e2e1b2c3c684ed0ace14d45198a311c5633a4371886d094a44e44d885c709c544e629d89a90991383e01d91388a6b1f64706888d0ace13b401d888f226e065438b86cb0f1a445c408890911d627344da85350dc631b4531886d0d4314dc350804a8a6b159c252853509c6198c0254e0d8fb21c5c365878d14de29b45388e2b1bfa33a451a8ca10dc632dc7078e0d10da21bc88b88130556076429d82cb02d23154482896112920c0c619820489db1f6438b86cb0f1a44ec4468a6f14e238ac51a84ed0dc544ee3ec87170d961e3489d9117146638ac27786e2a27f214c598513b8fb21c5c3c6913b227b13cc408513b80761f6438b86cb0f1a28cc5188a2f1c5633a46618ca10dc632dc436886f111e0aac2638169226e44e662a9120a26f1f6438b878d05ae0b347078a11102544ae0d080f6a243159c889c195185d434e1b282d706cd433e060832b068134162dd85bd02fa341264fcf6d193d43266008c538da6314a856c6ef0de2155a84fc73310b941de00a8017007d413e3378d4c92e70e2c4b9504999d234a483b50438e7a21726adc59f1ab540e62f685e317a140de2f28bb4a06b12fc2db50338cde2232811c66b179540664d2896b0685404e2d086c8a01f02dc06e4ff5949621727eec31b1085079e0e6849a805b422c01683bb16d611140f34fcf9be20f1a544cc7f0681079e5658a87160a1a740f38a8914da44726f8c1db053e09f20f3ca87160a0fac193889114de29b44b78ce91306394c43783ed078e0f240ae87930f1a424447489050bf624744a489c703ce081c6558345021a2ac2693c1df040d0f9e2f08b60877700b484583bb1fba3f3c22283e6996b349c52d43e786e20f9a544c3eb064e33a44c18e5310de0fb47fa83c90f26057484843e7996a2a241f34cb590b20c9c6f84a898e461f6478e911687cf0fac193869d196a2a245308a5b12de25e44c08cc319560f9c1e383c91f56223c0fb818f0fa609f44ae807b006e0d9265ac66f1a36338c65a4fcf9fba11147e74dab930a29bc6d54fcf86e22cb45578af107d60c9c34e8fcf14c2296c4b78981198632ac1a083e7078e0f244478d1b03ee02fc053818f05aa243403d88e3154225745ee827d0c0240da7e7cb2d155e2a261f58e53203232d24adc6d5138d24e615d8320877700b4845893906e2111454483bb16622bd455983eb064e3f3c33786711fea298452d896f1302330c65583e7078e3eac44781f712b53fd6338866f07d60c9c72983ed0bee18ac31683c918aa261c6178a751f553f3e54483bb07d60c9c5ef8fcf14c225bc1a080bf15413f3e54483bb16622acc34e8cb49f1f1e344084e1f95422f7a1ddc3eb064e0e2c39c8ac9149629445248ce91a52260c51a8cc31ca621bc1f69035067e3eac86b87790f261df40fb83bb078e403c44743bba1ae0c9c1f590351116445c6d08e1f12aa17dc1dd4dab878e1d544474a8998060e2c5968aaf07d60c9c34e8445151225ac667898114ce0f2472985f719692a26601838b07d60c9c5444939805a24e41b88daa9bcb18ac3168fac9b5737946d54e6194b6268c3024e5b930e299a6f2c3eb064e25ac66789811986299c52a8891111a37bc729886f07da2b243e787df17fa1de43c98ab315ea2cc47d6815d219136ae1f58327068202fc222889114da2c1e674909e956304cc09580c69273300c1c583eb064e24e4544c341017e16ec3118e53177e298439e803092730e2c6678a5510ba1cf45df403191de2172016d08b005a00c45b78b6b1272) (ReplayFast.packedGroup 6 0x316c6a34c598522316291bc29107ae0bbc3b84d53859a354a91ac86d10e21e4c1f78da0a4670f641ef817d056a01a2918c68f028e186a917c55502fa01a270cc5af1c3148b6914864f1d2a34f4915c41111013e063068605031a05747c05229910621fc2098d3ca44f30fc2108882a44b16fc3798352a4471e5c6e35221863a211a823d0470d3e21c2823ca6711e6411a90fc88f1a3606241678c2ea43b00a401386eaa437016c514879aa4331b7c8a04db1984a32046d8521781a6036c0a7516da2da186a4f7cb03002a005c00989eea42b0c941b78362a4272d645c18b751f262dca908d0db171d39fe17f8c5698cf39fc6334f2b9cfe3caa64fce7f193d2ad673f8ab4a0ef39fc83b4aff9cfe2bfa8b4ce7f22d13c0673f8f009f2f39fc7cb49b99cfe26e2506ce7f1419341673f8d0488c739fc231505d9cfe41727cace7f1f2940ae73f902a9f3739fc7cd4f5b9cfe3d6a6c4ce7f1b113d5673f8f549ee339fc7b840859cfe0212797ce7f1e5d3d4e73f8f52957339fc55c40839cfe020a01fce7f007d021e73f8086808339fc02040439cfe010a692ce7f1a493a5e73f8e968f8b39fc3e24e959cfe3a526a3ce7f1a8d3c0e73f8f029b2f39fc6cb4d3d9cfe34f2677ce7f19dd360673f8d80948339fc5204ccd9cfe33326c3ce7f1b0d318e73f8c62991339fc6444c979cfe325a632ce7f18c901a673f806898bb39fc62e4c3f9cfe30fa62fce7f18bd455e1b89156a41f154c269520d8cd62232905c5450a4d48263248caea40f1e34650520585660a52901c173093948060bb81d0a3ff05c40a751fd86ea0c9474cce9910b9444e2af9112a3f705ec8fcc34f06a60e8410f4a7d9cfe29f28fbc8ad10fd21de1fa8876a09b08bc826870c94fb231453e41ff83fe07e462651f583f60ca41a14fc99f9232aa8f9c81f0d8947c61f88203068d47be0988433032d47b63388890a3d70ff40628346a3d3129400f51e7838a127a8f2c49b092e20e446751e38fc6223a367c4c30d9e1b9a8f0c66b1121477e30b91dd8b021dba0c4c187031222428edc30107ea3ada8eccce91335475e311886ca3a70b5c8e951d583c6076419f51d3859611ca8e8c0a51899473e2078352a39b165440b4fe987e23fa28e5c3f1067e47261528472a38f251c10351c58ace1c2a8e1c99b19d236628e0c2ef08cd31861488c60a37f0fd421d832506de29bc53a91bd92de25e4479833f06c6090c8ddc3f508e546e6192836f087203ac1b2506d83fa41b26d3c36f0862369a8dbc7d3111d46d60cd80faa367224468d8912a36321c41f091a2a35f3f1c43751ad8fd224220c9c44d06ca064c44851ab8f2e407c8d4c53b10d9469e0538134a1eb0fec87a51a5889a038c1b251a38cba2244303842f024a0f628d0c40111d2262a8cfc35108fa0d4a8cec4a70a21466e4be836687ff23a44c583fea3331a4c30b51978292186a67ac72f19e9465642e9193934a2922683c23106fe341c5645191902213cc385518f88060f5a66dc7d10da6336a030c43300c146362248eeea3173b7440b518988f205842395187918a220a8c2c20307e20cfa8c1c44b1de6223a8c0c2910ee145fe21d83629bcf1ccc1008de710b945f60d581a507b545ee4a18204a2f3022c27351778fb23ada8bac4dd1c4545ce4d28a5aa2db15e430f4e59840639628b4c7af0f5a01a28b0c2310daa0d9c07488e29f7b0e8c7ccc0d9069d2af626f84e118612ad620f842100d101164298bd510c621841b68ab5008a45845ab83ab15792836440887f0dee05f45064abd96e208c425f832516762af46338be30b523e645fc8fbd18022f1436984dd0e522764509870ea2c3214c8b08bd49e5710442098f2aa1bf10c489283649e573a5c034855310fd319e7f7863f110621fc20884130aa601a2022c85317aa459c8b48bf910c601143bc86f703e63034192833506da0eac1d48b7114be2ecc11883f5067e25ac6238363085e10c45cf83df07ae296615f8c66808b45a45fc8c0d064a214c5ea886306da2cec59c8afd157a2aec86f8c0722da25344bb899b142628c48b883ab07522dc45d982310e460fd4180836706c6432452c824d1026094423d80df01d203ac2178437173e07cc0fb87cf0fb601140d78d470dee3cac7b88c2f02360adc46f806909460324502517190a645be8b38bd4a2db3034192836d22de2ecc8b68bc4a2d7050c30f50dfa2d22fe46068325066a214c5ea886306da2f1426e916d176645ac1d58b7104621ca486f916f1425437e388870f0f9e1b4c60087a321bd45be1fa8ce91a5245768ae9016a2db214c5ea83a922d7178c5ab516986da214c5ea8ab5097e3e641d5916796ae45862f18bc4a2bf2f8c2d489c6a2bb188c43a512593b225da7ccc6cb0dba0c9459c8afd16e208c4100871d212e281c5078ca5188e254c6db870d06ce093c26e84e11de603ac0739124956b0c9419a886310c20db455a8c0d22c20eac1d48b71176608c48ae83f5067e25c44b58d01142e311c1b1842f08622e7c7cc8bf90d96290c38e87790f1a09343868c0705e61f3c41f4f998df63fdc1088a5f07ae0f7c633c16f08592ad6192885317aa218c430836d18ce2dc4118915d156a2e7c8af87791f32220c8b38bf9148636341f18a071766311c1d4836701ce2d5a8b3cb3b157a1f0474b4f998ef208c41928b3b157a)) (q (ReplayFast.packedGroup 6 0x16dc43f88830aa6333297ec8cb1bb22df297dc3a70d962dfc3a288671196176c5be52f984621ca43874f23874e3c8a2bbc5770976149a97bc01d0a420a5a97ac07d0a3a01a431d813d0c354abe0d092ae90631b0c41886c0a5e705cc0e752f18efa2e02977c1ab0346186a976c14307b94bae1458770a5d31f8c5c052e799864782972c1cd0d8d443e52a88f31492311c525898319d20f941968d0324ee0fb47bc83c9078e14fc0ae877d1b42474c0f0910ea34f182c302818f234d4b8e1138b32a5c306ac36252df80fa20fc41e831b0b423a54666888681eb03d404152dd834e02f2727c56f1c9d4b6e5368c36a5b31114196836a81df03bc04152d790da338c6bc52d5894a2e0a969c07d0d6e072c7818842a5a302c409a52cf84e21d82966ce5d19c649da965c4452593276453688949c5b38b473252c78cea22440c885d2a58b1f8c6b74c5b80fa149428e8143029601a462d8084a58749dc960cce3181d4afe3f18b0ea57b13743c18d6ea577137438d8d6ea5730cb45b952b78a8e14a26dfc36f1b7d4ad68b9886ca5672e541008b5aa4272dd45b983e524254ac65cc878d17294abe05d814c925f0de4218892ea0ef01f400990769c8f1b2c72352ada0c2388a955c07d002a005c0098a36a5530bb4815c07d2055455e3c6915699b71c8c66d43bb84820eea016c8890059017619a805c98d70de463552078e2e481a72cc7871cb1200e03e816d00d12006400808d10050eee44483baa48b1e3475b41ff804e07fa683c7271a0d2af601d8abc805b0cd4016405d91120172802c039200938f61b78e3c9bcf0e2c6f350f3812a43ca8bac6cd24893fa61c18fe8948b1c745224f518b023d426edc6d31bb542fe38e90bea26f1c848ba51138132444a890c03b224141e62539136808b214402242a3854641e204ec577013948160f69204a25702ec89552a780fa0054009801714754a9606680bc9a5b01f4696502b802a40aa58bc4451ef101f603e8b16a5470fd470ec36f1c394a8606083428123354c0484e079cee185a591ca5f07ad2c6e3318dee80fb381c58d807d0bb62c8a731c01901b9381e7318e06a01b1cec80647038e06376294fc3eb235d4a763328d4ca537036494cc39f06a14a5e1f5886e9cc701f4731529588764852949c2ab054e09328cdd19b14354a464648fcca51f33a46194cc9999239b2946c1ed043d49e606c85bea49b0a4c3b8514987ea4524808ca6110dd37562188dd49e2721544288adc9db311d423d82cd060939c681a86e29ca30c941b34e3b8da207643724e378fde223c16b8b329c6b0e6c7cc4d2386ce348c1274e25864a3c4a6d4c4d31b3b006c06e4d459c66223a639cd29068d2cee15482af08f52cde153830496671b2c3864b2b8f061b346dc86e507c207cc1a64b138722427a3c8c7911b412c3e21d86cb0e3a08c474f870c96071f4c78e8eae822708c450a40a18c4e33f404fc65d1af1027625d84e681371e9443f40918fc2205a03ec07d162d02063bc8c7280ff058c23a407d9c4a01f4599885310c2026c58d85e3160501f66d48b3b00fa2c3c589924d014202741bd86c10cae39c4808407d9c4a01f459d88b11c6e044a03ecb1316562ccc03e836d06f2026c581407d96562ccc04f8b1300fa01fc2f18b1a80ff2cac703407d813a493405086c10cae22340488b37010201fc03e8b031c6a040c1fa8a6f12de020403f807d160638d4081924d165f16ec1928ed89657024459b809f16264934050809d00fe01f4040837b0d82195c4468a6f12de17b458185bb017e03640818b0b87ea0f061928340813f389404f8b2b07822ccc45888c71b390f0604f8b2b1c76044c3f18b3a813f389459783c10f9e2cbc71288c71666027c0488b37116a2c4c235924d00fe01f442e8a4b19d235143bc8c3310de2c2c1f085bb08ce394490b83d89a8b1f3c6a2876f216649342db4d459c4a2cbc4638b330f9e493404087a31ca2293c2db409f8142027c38a87311a892cbe5978b3b1b5349e46d4528b82ce424293cce25116238de2f08b32965f1f645974b139c4a4934050809d1626232c4668b33165e1cdc2f086c11636195c71b927910b94a26316862b18a92b562678ad4a50f23cc23d409b90a6026a942c37b06d139fe17c8e7e85ff1e5417f88128227028404e8b1b02261a0c36052838fc24a06225888ea4ff1fbc4474d718e76011c1c78d70a4fb29bc446527b83e6093a93cca49198621547268b3aa4ef0f94437526f8abe15ac4084091814202740488e25117a23044568b331e2249ba635c43b18d549d62928616a4e710d468b52718a0e185a937c8c516262cec21d926e9ca3028404e8e510d81024631c8090a4df2cec4628b13165e224453788ef06f649ba728c6791ca149be58b926d8e6e2172935c2a908e549a64568882a4cf06c423a526582960f72931c7830dc949864e7859894171e34505525f942e29c46ec525da3b211d292dc7211ba549660a5861ea4af27644bb8c6aa4ab16a47c491e08137027404d807d24a7048c09080b701f5494606c85baa49f1b9c4258342a49b18d4048524b863a20fa924c41d187d491e20783d6a48b1dec3af50b3985242ca921cb9f1c922e5a920c2930ee948e61a8834d02f248e291fc34d247b102c2068068a4770d441a686f70df605e42a99239858601a262dc7690582) (ReplayFast.packedGroup 6 0x11b6192846ca80f30345e9866317d94fa625293e9179550166038bcf0cc62fa2a01c711177a13745e6540197a64ffe2ed8beca7fb301c9af8bfaa7f72f0c5e985e316a94fe626e8bbea7ef187c1ea93f49f631b2c7d853f5847a07c29f9c51509a54fc65e8866317d54fbe44893ed9a861b8a9f5c88510fe102446b53e98cc62f920f4cc05181a30245ff81e917ed4f9e4288256a7cb4d3444242578e921bc48b684d107aa0f440a1874f03e201a412b82c4a7c717845bb53e1864a312a9efcb8517062e045bf8c131b614f762f08a3ca7b7050c0bc83dca7b331dc1b153d78286214c30d86790d1e004c4c6908d0b76035c2f589eea3d347a44f653d580d214747a952eda47a4bb20d0c1a703420f7a07dc2eb08cd02ee0d080bb01f54f4e032806708554f461008383049d4f3e46692e4a79b1c645998cc110b94f2e2208443185d4f2610c839906a94f1e3b08c2d9442284a520c8c5185a29029e2c22f0fcf1f9c38653c38d0a1a049c9c0152725404e4669012a783152c2a886c8a55b1b4c95653bfa2da39dc30f53bd8c7e417443f87ab15fe05bc0bc93bba2da187c73b85bea7731fd43fb9076a76f210c41e82dd05621d0c18f50b39ea63c0c85953b587c221c29bbc06926e64dda9d9c55126e54ec660f80d90b76154474b8ab5275f08541aa4fa182563e829d6c3911fe54eae4559032a3b71df48ed53a987d64a5c9d3ce5b07914e9665993a39106107457f53a187d63b9a9cfc04d04c94e762de8af301b91ac635885b6a73714943b7539987ea11d29cbc5a50d914e561708842a727004c00b8a04a723251c480538f802e004c00a8a3ca083340c1e4862320814e362aa8068a7174bcc363538980d24e1e26885b6a70b01940b985a50d814e0e5dd8bc31b722ef29c0cce91da14dfe98685baa6fb086c91c86fca5eb19fc97a537b8fee0c4c4205379874a073408e4d2f9a5e1ab28d6c7eb23594dde06a834ea6eb20e441682c4a6e7105c20a8068a6e316ec2db817926df154c034536d8c36185c0a1851d00d1474621d87050daa474286ac3f5133a298453791bb08ea30cc6cc82a9243e058c86a536b88e634ac19f536988223bfa934c64924d14d9e1c0837b168544e636491390d7d40ce6cb903326cb220443f8651156947461fa836f064a223c5378a6d14ea25bc4bc8ce911e60d8c1b28d991866472c1a091d502ce14fc8e853638e7232f29b0c419069a220468a82c10aaa1f1a9afc7e30eb637329aec8bf1f2d4a26105834ca46b220c43f90338f762ad267fca7b0d9633fa6f2ca4b149233a46618fab251237943ef90329bcb11241f68de5121248d2944ca4919863eac5258ce907da224468d8671121230bc9449234a21f10c4887535b851e00529acc64923ed464e3699192a6af2bfc4425355906e1b0a9a9c3dd0346053a9a8c1cf0d814d3e203840500d14d36209934b882201a29a4c88310fe104c57f53478a16315a9a2c4111d2d4d0e4559228a6830d347098352a45b23049164c8d8d9a36e43c18c8ca4d70abc93551c98556472299fca6d13063ab299ec14f00d2068c208933b850e0f5a99cc7f50fee004a99bc76f0eea0ba43fa8f06a66b03342dd53338e321c9c5b3524997ee1ccc5b7407d80fa4922917c07d245d48ce03e9232a47301f491c523f80fa48fa916c07d245948a603e9228a47701f491d4a7d80fa29f2633c07d18cd3cae03e8f2a993f01f464f4ab580fa2ad257fc07d15fd45a603e91689e0301f47804f9780fa3e5a4dcc07d1371283603e8a0c9a0b01f4682446380fa118a82ec07d20b93fbe03e8fee9f3701f47cd4f5b80fa3d6a6c4c07d1b113d5603e8f549ee301f47b84f5380fa3d4a00ac07d0029004e03e8012802f01f400b4d2580fa349274bc07d1d2d1f1603e87c49d2b01f474a4d4780fa351a781c07d1e0539d603e8e749b2f01f46cb4d3d80fa34f2677c07d19dd360603e8d80948301f45204ccd80fa33326c3c07d1b0d318e03e8c62991301f46444c9780fa325a026c07d009901a603e806898bb01f462e4c3f80fa30fa62fc07d18bd4cc615783fea3ff0f741eb81a323fd4cbe38c820319420abc19f532d8d961c64371532b8f4a1dca994c07d0c8218f4034532782ea3e62992c387184d4c8e19383872327464c613531381b24c4a093c901024e2432931c6cd24c54c8615f8222a63f01f455a8881263b0b041a9508d80fa005c846531b80fa08648a686fb0aa648e298ccc0708762eb298bcca5188e4be44258366a21f0dec88753158d861b1c2a685a4a21f443c42e523d80fa48f2989c07d1f320d4464f9311857e05f4214530f85860b041aa51f3a17a476493b508781aa0e6c1a74933923224ca826c07d187e1dc240ec81d23e53c1e03e8017210d03de7598810816f02dc07b4e7b83563c1a4c4ce7b212d11b61b882310e3a1b2c10086e7140e283c6528c4712a6333c599870f06c60d9c826824d067e0d0c2b48191054e11b40b2890913114c3603e86470c9601a2985c893261337fc59953078c7a187a982c43b11254c0e3ba876f05d20a52980c07d002a004c00b8996a5ff246449052fd85ce0a52913c07d244e21fa7cac07d117e3e5297dc85316f22ddc4288b891e462e0c26e87d90e424bec385807d074e21445c48f2317061f6450b8a7125fa219c3a28b7f094a2e1c2ed8b7d0c92))) (q (q (ReplayFast.packedGroup 6 0x3c9e7938012aa1b004c573550ba95a186aa6ed07d14dd527e5fa8c0b293e3022a2ad4dd14de2244a2a54dd9c5623bc373885d295f0e045a6545597f2530ca2a86e6a8a70bbc3b753ef84ae4fbc37894af29ba514c2178715099e4efca7d814b13ea228ca8487410e8a541aa84c087143a17842f3938f0cf22632a83ca0513f6007c4f39505a952540e6ff91e2a9bb023417382e11cee496430f808507a2050c26694dcaa03004c2bc9258a9ff2874a7eca3d0bc227d2a7dcc6f2992185a9d0cb9b17fa302460193a117094cd699a8eb0a9f3302ca61885ca9ef4dcc70a4c9f993e0d32a7ac755078d53ce5ff8e4916dd3a061b88e80a9e30c9c9d454ef949629246748cc31122539e5cf94e7181953b62f38beea487490c5ad545f9736302ca2f8b6ca9d72e746068b6f07762e1aa74ca4b149233a4661888f173e539e6008c0727422e22908d21116c153965f48be729522d92a71d37306a553867bf885ca9bf2e6c5c28327079153761628068a9b72e3c0168b78a9b3033c05e54d798162ff45e08bd123c61374a6acdff1bb5534e5cb877d17315346600877d180d53365d18ba1226e2eb2a29c08b1cee514aa3cc32707c60f22a17c6d31f12478a672cce5151d50968f18baaa7df095c21784bf0e2a4bbca5793bf02960f440a188852992185c32b942508a21154a15942f27de505e32b84bf0e2a1a6479785810ae6132c034885f1fba505aa17c657097e305c9f7c67b27dd50ae32b868b27df4e4c00b93eea84b52bc12b93bf0296532430b865707a222140a183d5076e4bbc21784bf28f2119c8e0808d05c202142658069058a5334a17942b0e960854a12542b83e61c543a3942b0441533e3f18894a85f07cc32b8715285e515aa66c6792962214ca65c8d310861d22a64ce770972021aa63cbd5178a1784605540d981a503460352b3a5662dcaa62cbff170e2f4c5aa87e31c4a380444a54c386ea2e229f7d2ab13da27ec366878327dd53065fc8c0d17aa2f147a384dd1add52fe2f38be4a97b16eca2793bea977513c5505481a902303aa5cc7e317fd52de5dd8bcb0bc62d32a5acb97172a2e6c6d88b98a9670e7c1a754b18a96168aa57d3bf034652b6a2785baa957004c00f54a98462314aa53cc1306de2ebaa10d45528f6224453788ef10ba5082a52c8c31085528e0b792aea89f02e4a274d559aaa261c427504597ee2ffc8228c04a94334e4437549f894a300aa3dcf3f1819345e2a5884284af095c977801528f6525ca318d16a92f1bc4a3b4d17a8f6095c977801508b64efc1e888851cee185c32b83b708a20b84177842f097e345ca4b94259f621c54a128747293e2fdc6068bff180a22443bd93eca93f34e4a4d889114de29b47158ce90dc621bca4ecba907ea2dfaa4dcbf91712301c5d98f3f185630d2a12d40929322244a348a6f1c565092a4ccbf917122dc45d98f47064a0dc41fa8a42a92f007442f9493282a1d2aa49c8430a96134a68bd47b277e0f4444282571cee185c32b92ef002a116c22882e105de007421784bf0e2a515c68b92510e921c54a49549586f637e2a49c4bf28ae195c269854b1086234c33c947f112229bc47794919826217268bd4911a2e3032a48d36728de51545248d111e7d345e68b946ea8f7095c977947b0029523e5e08bd1291b178c5a9548b978652262f08bd2a8f7518ca3d548786022ea2a42cbef290717ac5ab54819fbe4412a17cfb128fe2244a178a6ea8ff2f14a3ec5e117a951ee04480190b76513c9df54719a7251c45fb54799146185aa3bc2eb28eb0a340f8547388b6117400a547197fe1dec602546fa6ce2172a36cc0b28d72fe46008bb3180e0dec6d8546996ce2fc4a33d1e31bfe3922a32c891111e1f64a02546385de51861738770a8bf0eec5c2545d96e2302c5c4838b16e2312c605545b93063552a2cc8cd1085515ea0f8c0aa8ab281c6368cc314a2224442e8c0aa8a706ac0d18618a8a3422c5ce544f82da0532a26c7452897422ca24cb8d288f2e3c2ed8b92a88b2de4a21d0c116f951065e08bd10bb62faaa1fc20b03e150f6606935f17fd095e12b808b003245b40a6816d0b7550ee1938d54a8732de45c0913716ed50de369870ca86b1b4c683543384622d92a18d08b171a2e3c9fbc5e316814f9e66688848c3b1a4430e4257811a095c8b683d527ce1bc43a193f4a7cf45b41e8888504ae007421784bf0e2a4f9c3a384d300ce15149208c3b0c2e195c34593f703e60894a15cfbd285a50ac7d8942f9c5637f43739426a85b2f145b88c01181a2fe45ea8b5709ba3cec11880e706fa4c5c50353f78e8e02349fb542b94de2242a14ce2b1bfa509ca12cfb12849509e5f88bcb177613746ed54258dce3cec5c0820116d1508e5ea940b8bb62fba9f3d40b27ce1a2c42b542197fa2fd479d8c08890b12242428842a83f2ff45fa8c0923c6350c79d541d8fc62ff29f9c7e317e14f9e00e93f31875095e046825722da0f549f386f128331d149fa53e7a2da0f4444293e7097e502c32b868b0af219ec9209418a83708c49af54198e2a505ea099400a82b0e849445401a8022f0aa09cfb11a724b14a068e4d14de38ac6fe86e317e250465e591371775503e1d0834ca81b2fbc5e28c011e7e451c74852c59a72301c5fd8bf3179e4fe4962540b803a4fcc30b540997ee2be459a8b6f170e) (ReplayFast.packedGroup 6 0x45e686884d30e9a01942a58551260e30ec8cc8617029a004c3fd83131132210a2ebc48f10e2399474642578bae133c12b4e81977e2f3c2f18b5084bb1f643f18bfa84af09742eb949722f2095c31184bf0c6a18fc740885128e210bc38a92ef254b214ca004e8184ba45e42eb8257265216d431a94972a1200743a388511d02119c20292a50442505e1ce834ea54b095c994825d22f2175ca4b9509097212dc42886351d02119c429863f0c82007400d941725493a0642f95528baf45e412e82570aa250ac2eb932910a254122ebc2570aa245e4a15825d085e1c54a8a86f10e8a18d42da93292a12544442885d708ce1014aa688530c2651141ee8e81050e5194a838a6f017a25e46fe80df29ca0c941b2837116c2176c5af554d8e2a10bc3a2863f10c6217c9948467080a18d42d386232aa2214ca0094452a9a195c30883dd050e0ac4a8384a1017a06bc06f8e8128ca34445378a5b13fe25e46fe94e5064a1ab41b58fe3046230545b54e81978a301c5ea8c0116e21b4c26e87d1064a3a02aa6c8010b06236400a95068baf09748bc82570aa2545442885b50c6a175caa6555190a613a2a15c74109a545e68bc84cf28554a9631083d507a20b1441d92a4aa371a2c60b542ba8561d22a4bc4b90eea518c61483d50c4206aca8d542ba2f212e412e82572652519c8bc8257265216d431a84b70972007400d825d0aa212fc38a95092a561d3418c949710ae4ca42028451085e18fc31a94571f625544a15862107aa0b140f990012ab629bc44793f325d21b9c6368a5106ea2172aadce2b11de1b9c42e954b86ea2dfaa4bc2570c6a18fca84952b11a6554c233546785161dd2952d375058a4e5441392018b06005a8bcc25d04ae154431a85b50c7e4ca4aa594672ab2233ca8a86f12a0a305c2eb917908a6101418b82c507aa0a1c11f9201074a2baa900c4a104ca480408a92a50055175e12e82570aa20234a4b8085029602f42eb88d8aab31d0c2695467a8ce1d3aaabcbcd0cc62f9aa84c1ab2a1155360468089292e1a6446c8084a8cf095caa593290b6a09742a8842f0e2a545437895112a9a101418d82c505165174aab8bfd28ce2db2aabcf7d1ffe2924661888f25d2478caaad3e116d151765c4832528b9175604e85d50c41553612b863f0c6a552c4699553182e45e6aa6917908cd554e04694b12729554699484052a2238d415983dd0c2244ae89585d8aa9f1dd43b885230f9e223c9c9554d88ce069c0d585d8aa97095caa4c6352a5555165e98b871c4a2d52a9cc7f30ee15416a31828b0ee21dd48cfc523100d3c9e0d3907688cb302c5fe8b6d2a0a300a230cc630822417212ec25704ba1bc423294632a723c9caa287450c6a16d42308853233e512a793c01d1e4e3d440d58016aa8b095ca9c846528c618d4aa29547835611a2a6dd4db17a95516a9c846528c64fbc23481a709ce176460b55359bb22e3a909d213170d54865cd8e531709545e1bf8c4a9e4f006c2928f26a9df422c5cf54a58c7601a2232d5170356095c31a952108ca214ca52446584ae18d460b952104ae18d431f93290b6a0974a8b81ab0cae1bc42a88623085e1c5434594b108ca1d3c23084692a5a0c5c173953529de0b14a7c83e1112229b467488712a872f0ca9fc5e717d911960d5842f0e8611948cf953eaa43228ca8b54d3aa86534c436551784ae545ca9055439ca62e0c60a8b80aa834ba461b553b89021b1aa8ec17b2a39548612e86f104ae18d432085b52a7254ec23093ef233e139ca90944caa7718d432093ef09ce54ea9f7c08b27dd54fe8458b9717362d6c5cf8b73171a1f8c1c5888f2a7b3314821553baa42305aa9cc85510a2095ca9bc635182d54d65fe8c0917d62f0460193a12a673acc7485531971e039c5a05439a8722e0aa97cbff17862f4c89b8c04aa5b4dcc9e4552b90aa305aa94c48709121b1aa93c1f1010954760be8352aa3322bc6c052e591724b92a29c32d19b5097612b825d2a3206ac30794532a2a30a4a8dc581002d51561f1951aa1cb0fac1f28b74a1b72e7460490e516dd123e5ca8d031751120e4bc88ef10ba2e6c86d8b6c84bb095c31a951d2a3206aca5288532a32195ca8e82570c7e18d4311842f097e1c54241825d182d120ea3881e910da298452d8e2b19862244a3d425d8e2a12fc217951d04ae18fca8c86570c6a15440d5868b28420db4a2b8fb12962119499485b509a61d3400b82ef05ce3f74241848f26ea07cc10a825d02465152232c46511a64e561779394aa4b4dcc1a7552391923f72a90d51f0bb239dc0d393eeaa3f17649578620aa3b228ca8c551b973a2ec46028f9316dd543600a950caa33095ca8a9517803612e4793551584ae543e2a884d2aa13022c0d18e770c41529634c93ef811a11a29ebc31b29493c9e7938620a5df3ec44368a6114b638ac661947b0dc64fcc4474f2782e2068c0a6425784ae4fbc79395090de2518c26792ef09a2543ca8a9501010e27d497e87410b4a201c3b8828b00d2217c9eb86991fd616eaa8ad50f28c631bc9b6861b010e0a2c1e88771058a209c403550f9146543aa89c5450ee9544691e8352aa133c9c9f790d12a11543e9b6828b11421dc2a84c77507aa187a793d2ef27de518c7938468a5fb004ca844f27a5de4fbc12b88a328c6186c793814d00c64bf43b888a108d1)) (q (ReplayFast.packedGroup 6 0x1762aced59d2922292c5248ce91986559c5ce8c0d180a2ec4ae2c7d91cb95676afd835325320ad4a3788ef2b8a29845378771276a1f3cace560f8716373a746ce8d2a55582e67495209d1308c4744556790e243945b98d991715528e87295cd16e53a3631a82949c0f21c44368e8d0efa2e646818bac852b381cab38294a75b292452a8cc311e630dc5ad8b99171610ec9d64e079e82381c14a960b0e861344a51560d971a17845c754a390fe221466688d723be528ab05c87f110a1bc43a788230ee20ad47ad81791f155826a798dff2ac156c684595b11ffd581e5cd8bfd16da1f8cb02ce491bfe30da857cb97215e2da2aa6cb932a9a2e9ab01cb9717fe2f9c5d58b69220a2d3ab00c83b093d40e632b86c2a06f4cd481c9036abff058c23d55fd86da373aa7ec01329f9545644887e32a29571612e8a51149228d46619561111e11145cb8b8d2b8a2e4aafdd5e7181557e633c8616abef1df440955f3a6e6335285bcf35216e2e5aaf3cb3915762e7c60395e718194ce65cd844508c94bce97986c2852b0a5499c94bcabcb2e640168b82a5e34bc45c155b19982490a99cc29526714fc69f88c0aab572e7c6068bb329a249daa9ecb9b088a535aa9ad5ab11194ce60458e771ff142de6f78b98852b381c7a086f104ae0a543a184d123be5794a9a93390ee2543ca9e861b2b6252c48ef9339216d56c646695b0a6731fdc99c801526024e4c78390af143954d6af28f411c0e0a543a186f12a6957967a084d11c0e0a543a186f12bca55b4af955e5a3ca022411e8ff90eda579430d95f58d1e305aaf9d5790c3557960a381f1010556c6ad88fdd056a0c6cae4c6b7093954d68ef95350ee2543ca9e861b0b7655ccadec0132aef4bf44fa553dab7a3d6c14294e4aa6b1f3c3fb9339254e005498093931e0e42344fa8e5d072254f2a5dd5771cba54d45c951e58cfe186cab681991046209436250478876411a14ace07052a3d0437882570e2a1d3c26891df2b925794a5d88cf04be52b430d85bb02e601a47ae8317074a126212fd1e504be1272a5dd5e52976578c30d55c9abca572400985bb2b660344ab980690eda0b8c16255c9a6b65722af8c0d726fd5796af28856a3bf148c8ef55ef850a57b618682c4a15f0cb41bf90aea6b74d6ca9351dd8a464772af5cb89070e2ecaacdd59b289d57a6845956328bd55be15d842a852b381c7a086f109a257a4ab78c1715d616ecaf2868b019a0a52af4d5dd2947139c42b86792945579e8878bb2ab930214ae454a38c36528c2ec55e58116566c347861aabc719e442b55e1abba19fcacd861aabbf00b44f855dd8a4619ec30b4295aa4e4d6c15a8294aa4f1dc49549527100d576e30d861f0d2239daaecc3c72baf063409b55d59ace2ee2ae9c04d07620992154c81705522042943c301250e2952ae7c3cd07920b4c13e5199827a01a2703d5cf0d265744703808b2332186c2a281992ada215444b85a50d8a305a703c6930116381aae8c6930116466430d85451cee1fccab655cfaa5619f4a5d861aab2f004c0a0959700d157361fa8b8aab971fcc45355c9a11a005498092ab254e007c010803d221d571e7df8a8a921705bc48555c59d222e62ae1c4dd14a2285c97c4119875e0462ae0c4dd25f156fe5c78ba308624842901c179240556f60318141052b021414a55bb97362db46019153175d56e624c849d074a3afaac2ce772b0a1a4445355b7a7220812a43d48716cd2a26544885cab6b0ed45425573ab661474a878771050a55caad9c76f05d21dd2ad8d5730b7556be31a950aab5b30dc5ca4f419e821d22ad5c7d91e6a2e628f4c013255600548f49392ab530a14042823903e15696ad28b7eab4f2e0cad2c3750681568e00992ab002a27b400f878d265956865f685eb16a9567e10481f0ab3b2e7461b8c0cab370224403956caadf185c29185bb2a1655bcaccc089100d565e3ff9595850a1dc2ac9c147010556463c69296ab1f08541a6558d8bc22f12ac5c4a51759562694b8b7cab0f4bbc9df94570b7556162bd8e76ab0710ec5c54483986e11142418a6eab030acc3b8557fa1a23fe2abec3eb079942de3b885bb2ae2148ca879573050a0ac40099393260251644f38a1d211649447b590b6aa1f4d6c3b84f41aa1e3d02abdc1a9017945e614487749e8345e43a6955900ca019c2a28f412aa555b609e81472ada01a2abcc68f10ad55de5d98ba31bb22e9aabacc81212d55ce034829501a20212ab8c61728ae187a7a0c61f1e820064981556f8c36542c40180b92adb3e7c04152b9864a4ae2ab5cbcd17ce54546995179a2f255a631f9567a5de55969df8f8b28af0694a27530786da00c28bcd55322f218d498354219bfe225299acb470bc22d126a1cb9b17ea2ff460487831e6a350c79b51b5a8422174aae8a4b141246d2983c67b1cee19fca5d861ea2f3554c8bc84bf0e2a4344269900300ca15449838f41266a515aab1cb8d0bce2e4aaaec445173946d6222955c9523048c54891b5023d51ee5fc8c01181a51ec6158e64aac32e745ff955f8fc630daaaecb951e762e5aaa9d0d109a6154430b5551973a10d45d8554d8fc63972a8acb97086a2eaaa2bcb9b088a515aa84c201170d541e18a8842a9cb004c0a654978cfa22d431a86bea1b72e746048b6f17620dfc21890daa5df185ca85808b1ced) (ReplayFast.packedGroup 6 0x1a2c00a823905e21f3c411888d14de556c0f99628aca3593460b964f919a51643e78dcf06da127c0e69036ac9b2fe4600962b1819592e5979552ac7751a4a04962b2c75592612e888cabb758bc597811504ae576c0a495e32c8e434461d80150ff60a3411c831305e1591e597874caa0f1fec45b9506abc72cbc3a455d197fa3024b158bf4965f04543788b2f2ba2221420884131eb55746378962f165e1d0cae8811504ae578c47e861f1ff2591c14383d7080a215cafc868b2962234cb14564782863d6ab22cbcd0bc22ef2ae8c1152ba2578c348867d1132590ea589628abc7185cb1a8e77050e4fd604693f4965f0454b178ec104ae2cbcb2193eb110a1044af19634ac871bc43a790c92c6a23f47fc96432c7a51d2b21c23910ae1a2c81556358c2e186c2a2956b828601a2864c715050e58dc1eb822707c21014ab58c132c6a21749fe8a511492285c6618e4d219158d6609885d1496294452488ef19d2285c661963504ba223ca1b964188762eaab1acb3915762bf45c48c01181a58d4a1b4b2f822a58bc3788ec104ae576c0a48b2f0c2e1a44a3a801504721d3a597d5db0286215437887150a8a01a4143963707ae089c1f08411080a55ac609885d149629446948a17165e50e2ab5cbfd180655ac604562f822a3b0438a94fb0cae23f492c8a1d13e227ec1ba962f143a1a3433e8ae6ac730454b1c936cac7f1344034563d8d1619ec60b563b97fa2fc45c08b69040247f2769cdef0fa63b4ab1cc411110958de14381f099b7301c5b8832519b5095612a82f0aa1354245b75635ac6a301c7ae8bb2ac6b1f4c44590d5175957be46686bea9ff25b45d0549394421d827aec3f51dcd3cbe14983de9d83045412b8ec10aa216d49948ecda47a3b34a884ec18b76034caf7811529fe58d4aa9885110a63cbca7f84bf022a352cb1a95ef24a2095c2dd95530cae434442892412c6e036c7ae84d300ce3fe434c808d0b023b02a34cba9087651a2760c74710be218ca498ec1063d58de7d88715281a51c412e8853111a4fb4a5b55efa9fe2a8406980db04ae214492881152c6a352c86884d32aa63fe4033854b0cf657bc8f48747118e087c7969138abdf005414683d7080657bab1ac6f109a2218c91f5633880638d2b18cba90f062eaaa7fd25115d6045412b85bb2c62034c928963321a21d3402695531ff257e433d94ff0693082c00a828d04720c4c1eb834904c958ce3a4963181a6036c38a86f109a248fc91e806906da0f5c1458287143a27eca7d86570cfa58be7f68a04ac5b08e4a3a562b9e7630ac6dc5629802a51d47ac82df1085543650e8085010e020c8f488552a19589e71b8c56a57f2d845d192bf1799507e5d7843b283d589653796239bfa3732a96cbab177a2f3426e952cac4330346038b7117663004a6887d106023adaa3ad4750029587e50b8e48ac3b2ebc21d94d6ac371fcc9ea5619a482021cb0bc76f2b66201aab5cee714c2504e6fe8c5288db2b4c5868b9508da2d6a798c08d1e61097e12f94bb0fc655aa08ac11521a2134c2a89614a7d35034a0092c527d2504ab0ad5710b7547a60428087010647a2b09d603265158465fb8c0516de2ec43ec8b0eac07218c64f82bf069d57ee2528b9484bf58245378a751c5637f447992432c063cec12f5153a2a63032af7c85f2271097e2229468822b045412f885f27793d0642f887e84bf04543a286f11e82097c2da8635193e5786429944aabbf4ae45ce8c0516de2e1caae82310fb230dc1b88e02ab3b00b45c18b59167e08c43ec837d2b3711147018c36aae71f64388552d88763a828b3d40122a60974a5d8a6d19d2381a64fc86306a1097e26881150e8a1d043788f41193e097cac385bb10a6459aa5ece0916b1459ea2591df2b36186c32b80bf0b4a232caf086c90396073403480dd002655ccaf787cf07c24ae4a6d9167111a29bc4b791db005a0d041b88b5aa3b72ddc2f18b3e84bf327c26881150e8a1d043788f410e2a097c8ed96091819476e8a991db005a43945c18b591f262dd2a2ad571277e39dc909c08b289d476e5ad8b9f17322dcc5c58b970fb2476a12fc85323be16ec2d2885f28aa484ca24825f005a454aa2ad1df2bc21b240b981cf019a4d6c50295df132d327e26881150de251541ce8c9ea8ab04543a08f4128aa38fc7fc94bc9c7f56cc8ef8e3ea8ab04547a086f10e821344a2a8e77011652f28a9cb9f180e2dc48a98bb2a8ab148c2d2885310be218c2dd9251069a036cacd84292272186c15a8f330ee13d0642881149d1b2efc14acbe90bb62f3a12fd4551761045614a863f1d1a0a542a886231e821bc438a81150e8616d431a825f17362db4604908b29c62ebc6818a61258325e474445d5a582340a12fc63504be538c845956284bf188c12f908b29222e745258ce92acd097e311835306a20f841b6885d149633a443890da822b3a3414a8257022a19049948635182e233c3a78c0b18061f646048b9b0c4617545d7831704be0f846ca45d59a06338c72e41159d1a0a542a886231e821bc412b87150e9e19042da93290c6a233c60b959d062e54b412f83e12a861d3c18b871510e2298452d897911de330c4c0885d15d60db424f94f92ac6045432b9534822b04542ec85d5024a3ab208ac0df022a099411392d884bf097c24c83a503a23d740458d7d09ce))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3034a16925129314ff644483b70e8e1d0432b87150d32530491e885f27f95306a04942914de508644687e326b53c2e03488c9269e0c6c4318498861f07a4463887f044a0c3c785527d97fe2f0c5e995510fc650847104f0b89725852187c2250cfe19ec00b81e90972187c0a1825710a256cc3a086790e8e195c38a8f0b0d6e0edc46384bf099601a4187828310861f3c41c81cf24a25024a60942924f93c2e25c861f028619fc33d8017118e1d1c00e84cb0d9201a411d883b104a3c2a0f4c225097207a430b561b9a520cfa9aad3550d8157b629f886e83d308940f4951589722cbcac3549b973e3034b2683e517654fd6a8a888c83d3089425c861f028607a49a5c88509964d2a41cd34f07ad07a6346822509722cbc30f8ff91072133c26584bf0cae07a4a38871527ea0f8491e934f10de526c52d8cc32bb722449ad8def263132a614195ec9073089425c8b2f1ff2187c41c8ca8a7eb050c12b83d709964fd2abac43b175d546e6bc8ba8a7eb01a4141963d002d20e60a18839099e546c38a84bf07c24fd4265934ea7eb195c9fa554f97764dd62f08bca907320e4411825726ea58f400b8255099601a212ac28304aa0b129bac74d0de21334b1e8069002e0a0c9ba4d1786f60dfc5ae4ca9844a12e430f8ff9099e050c65482570e9a58f400b83131a2e0f5ca8dc4cb24794ff6a0c82b107ad32a69fe82250972187c7fc8b2f099e195c38a8ca909960f8425f934f27e932a638a84bf099e400c3a681430cae095ca8d80690a9658f400b831310861f3cadc8ca8aa370c64a0c80172a1b0a0c1eb54198ae6160442153fd844a12e47fc84cf0cae19ec33c8017044a12e4597861f0286095c25f87150e9a0c4c68b83d707c25744b2693f52c9e152c9a753f5ac9a5744609885d1b9e29243f18cc326b735e45d54d1785060ba468b80689953507c6098dce965f3fe48ef95b3002d2276188955a844b227408a8b2f1952089430b861b29f658d473b83d3057e0234a0c9552844b22747a08224a6772f2c5dd85db17c9458e5de8bcd0bb62f9a112c89d10a2045444e8ca9165e23f430f83e122c60f4c32b84bf0e2a089499d90459f62593412e888d14de29b47158ce92942411299dc65707c21c54378874503e2214c11392bd266f13449a752bda7fa588412e8e4d2c4a54b2112cb2f022a3b0444e8ca922c623f430f83d302863fe43a087472856019c2a5842d044a4fd44649628a2c7214447e8657266e458a654cb2f113a04547608257110a32a4a7d933b2c6932a642888fd0c3e050c7fc84bf0e2a32a48b183d7050e0a3400a868b0cf658fc9f4516391fa496432b89fb23d2496450287150e8a458a654c8fd1ff2195c1db84bf0e2a1d043a3933707ae0a3400a868b0cf650242dd80bf19522dfc5c48b7717022de497492bc99533f64a148ca914de3b245b44ca99f6250a4537888d27e61f8c1008bbd179a137465453378e8e496438a89fb140a458ea0d89e6965f227408a8b2f22c631bc30b861b26da05241e982bf10a21514a15852326b61514a158523010a201c3b85163913a3d0459781152a4e095c08a8ec10a8a18549a785bb190305e48b14b2f822a095c5978eff26d92cbe44e8851165e095c08a95751c7d2cbe12b81151d8e22743a0811521a249644f6874713ce12fc76089f10402425c5038cc3010e0214aa986571ff250ac03380652bb5227659781151d82095c38a8c812a9e4cdc44e95270a8a4d34b0d957b0cfa546ca86489daa9e4cdc12b8115165e3204b0d91df2c5e4964b0b876f0cfa2274443950cac5f095c08a957519014cde08a8b2f266e58bcaac85452a4d58beaa7874cac37490430a8f2ea66f320432b8b2f022a3b0412b87151d8e4cdcaac806500ce151492c8ff9143a27c4042808706ea21745248cc32bb7586c9ea93930f9e223299bcc81165e045476082570e2a4cdaaa7cc81165e3b0408a82570e2a477caa787432bb6549c2a2868d2af7549c30a8f2f0cae0f7c145829100d205e4b17957b2a0158be50e89f1003e28141ba95e38fb2373aaedc68d2b45553e3788c81165e045476082570e2a553c3a7933705263b540f853378d1a195caba92591ff21dbc99b8a1d13e228143e7960e8d1b1a3433e8c16ab47585cabac61507b1553e6408b2f022a095ca9385452a4e18541ef828b204201a2a93c61f07a61dd2a8dc69302963184a804c81965e04547608257097e185c30d936d2c721514291828b2a36553caac83d7051605246378405057e549c0a48c59002a423400f8c132b463204613554faa363b04597811526da0a2c30d81490c2e148c12b84bf0e2a0f5c6378405057e553c7b88f590029553e50e89f113da279ca7082012ae9546e59781150de2546c3a186170a46186c0a4936d05161dc49548c6f2b52567ca93908d13ea21549ee551b822a2cbc9b6828b04ae0f5c59781150c2e148c30d814926da0a2c3b892a90de23b046378715080a58dc51d8a1d29c2292466180850ee21d3c3f98a050876553a597d5e32c5e045412b964b11fa187c7fc8b2f2c8e221479583d3245a208c41c955b2a360052aadc23905e12cbe08a964b11fa3fe4b178257165e0f5c146963d00292cbeaf196472ab2152c0338b2f2bb63b0408a964b11fa187c0a18ff90cae58bc7d88257097e1c541f083d3085a0c74b2695d12ca2) (ReplayFast.packedGroup 6 0x4e4c0a4953f1e5e561aa9fc42f28b90686a3d91812a2a0684a9f95792a59561e37e8db594be36d410e553f834251ec3a181150e2a54fc37e82132af24604a8a80172b7954fe8c09515159a313c3b887750f9e1854a9f81ab07bd54fe32b80150026040cb0789e6834351ec8c095150e8604540d0952d029254fc37e821b2a934ca430d5523834e548aa9fd515230254b40a4861b0c42147437e8a5f2a7e01a40be83dcaa7f0afc1ee552d802642320d0d47b022a068437e821b2a534ca49b6552382f602f20d0d47b022a0684a7054fd802a005ca7e53b9a94a4db20d0c743022a2b34a8a8c4f0ee2139c2ec81a1277146063fb9180a94b18dca52551f885e0f6aa8ac5230fea1dba93ec45124f95386a0f8c18a9830fec438547ba852400ca14947b182d52ee3f78908a963086ca88549b84361bf2a3dd429022a51eca48cc1f15d551ee2e194290e861c54a3d8af516622db45e08bfd170a2fac3698371064a08c4724935f1426286c332866713b225f47288363015e112c48689230bd203b2a3dd4290e861c547ff8a51142e3d9c7249536a863456c994542d9212257c183542b857e4ca2a14c115283f18d42db54138a3e021aa04c51f002d3a6e74d93b6a62b3dfca708a4911de330c98a53e987b20f741738296a7c307349aa5315a84a223c97491e316522bb455590d517fd4b165b78c0917622e1c1c893e0a57b2db45fe8baf170a46fc8f15201857e10b28dac59f2a5143264f88a1d13ce3b061bf93e09b6b0afc1ed4d439bb62ff2654c01702921882554c7fb114d209e5d783f51709200642f93148c2711148b245a7972e2e7c4b68b8a8233013c08c458396c22f34274c231286d097e41286c684af1af424e4221893a12640e683b2822b2aa44288114833f08541a841159552067c0f4825f10a618d4110863f0c82188c25f871504ae045400d84b90c42053404596171f6250049628a0b2675095e55481e904be214c31a82210c7e095c25f87151b6a4fa212fcaa903d218d4110863f265219040cf85510c46095c38a86f10e8a133c2d381151a8620048ad814b0c26052442984e92802097c2c1808519520a0ca3a83d7044e0f84b1092bd10e20974a028a61282654b212fc80109d2160c00a898d271e176c4fa42219552067c0f485510e82214ca15801b0e8e013c86886350c7e4ca42da86410c46095c25f87150c42088441392af029a022c04481992962202408d952304be526a413c04f076e052405d882703a6046c766942d28d24afca049429298229843318e6517cd209e464831b269e127424c83a91d7d0886554874121a2067c31081e90aa2214c3a3942b0c6a18fc99485b50c46095c6148c4f2b66519c3e787f5104e0ad41598017033208841a98ec09e171b2c6b34ec1a8a253bcab38ce329752aa6554954903d12aa65548749155207a431a863f2652067c12b86f1099e04547608d432192456c0a58f41182d2aa60f486350c7e4ca42da8641033e15443118257097e1c54a8a8f0b155246d425c86212a3e519c3a681492402507c10a9510a83f51eca0f9491149629246748cc3286221b4a9b8783297e53faa9bcbbd0bce2f9aa18cbb112da2ffaa06c7831751480618c934f2b720f5c41b8823050648028dad515033e07a42a88f0b0c7e4ca43118257097e1c5408a8ec12ab20edc919814b0c263d04a33828728f60f5c1f0934f2c753c2ea8a81e90c6a18fc994819f0aa2095c3788743099e04547858621029605247a0828703e2089411e88d3011a590a7a0c043007e1762785c613246536d69948d4385164ca43ba861322b5089618d934f0589067e1128853033d327e5b88c0117662e7ca548c791d11175e9a783da833f089442881e90c7e067a110c49d10ca125a0cfc22103d24ca42eb819f0cae188c25f87151e66327ca00940d22c60974716933a993f07a43078c290ee60a2c08a45d783d2184412b84cf2652456c08a42218c6a07a20cfc22510a2214c0f482250e82154431a863f265216d4a15801d0e8e184432b8257097e1c54798819f24660a64b018f0b0442422c18d82c528a20f846da419f83d208942a88635265216d43a3804f2856313c8ee828b05661a640d4819f0236327ca184255971a2d7c7448ba0844b3d040f486350c7e4ca42da8225099e095432b85510c4612fca8a88552a6e1c548018d43236a0db42eb538386fe3d9a2ebc74d042a0d541f0937327ea29b467485d72a7e4e0aa9bc657097e1c548018d43236a552caa1837525d238b45c05515aa6e07a2a66cb8518122e6c1f595d09e8307a4308855104ae48ca12ac22503d2183cad9904527fa305a112c1e90c22154412b9233022907a611284b903d23d0430b82552a2a0892185cfb1061552661ce834ca7fb1a2c3478016a08b19ec33f801684ab07a44288254861f53345d5425584aa089425c8ff9061e2cbc0f4904509723fe400b868b097e1c5426793e8a08b0234429869884ab089425c8ff90cf6005c597825703d2214430f8143061e195c12a430b9c5637f4371942684ab12fc38a84cf099601a43a5830b100209541f0904499534d3c6548068a4fb0c5424e430f844a12e4597830f2b0d3c2ea4d927d285229bc9fa4db5972e58ac5ca430f83d236d411284b90c3e050c265806903d23fe44288b2f061e1d1c3a08257097e1c544298f0b27fa)) (q (ReplayFast.packedGroup 6 0x29246238a51142e2b4c5868b5b16e608c46258367089607d4183c7cf15a107d66e7870d21c61c4489086d511be029483441e987a61d0c405871503d22e7c60086d3178a2dc46058afd15762ce4a6385c3065a0dfc1188c4b10ba110c220843114962944524911f1a02285c623943725f20d9c3f284d9015e4f2c03d890d11be259c4918279120e07d40768307204d07a60f483d30e86399c38a85d6a11b14ac034507f937e43122ebd6070bae21747f6cc1f1ed527f631a92508baf29445248a171986490c4fe85d69d37188c92849fd9c9242ba33bc8eb13fa179c33b4e678dda04522ebd55f16d107a63a183d30e2a175c73386ed03d1399e38a83d30e86175c2db4a998bda2d5a2ebc6230bad20de95c8bfd16da2e145cd83711c9208c42228e668baf175c5cf8c0d171241fca7c45d7ac12175c7ff8bfd170a2e6c3f1882f87d636522ebca4b14a229246748a17198621c49218c3707d64ba21e9c1a10dde20bc3d6916907a6050c91e951d18750f4e0d0882f22d21ebc3d683d30dda050c3bc8715106e300c6058c0917822e143ec8a991d364d3c9b6861f0ed6148c2eb917d08a254b274dcc0b175e15c465a8c329533188ca52886d17d6298c2ca8a98906f050c38a8837269e4ca461dc61f0ed60f7241bc779182620dc2db4877912222343ec9318906f21745258ce90c46529441b8c0d176621dc5c4483790ba292c674886d178630145f687d9106d20be41783d303421bbc376874f18761f24620c5550b6d30ee75c806726fa102c15b9511073e0f5c1ee814908ce02342d28c3b0c2216da61dc8d127162baa591c25d111d28f62028c4091370dd46e7482f87a60684376882f180630245fe8bc10b6e188c31a8c152a662faa44cca210ebd20be0d083d30dda1de438a85b70c6a400c12e882f17862e1c6028bed06ea20de2ca8cbc905f0974311863510da298452d8dfd11de330c42e888f2a6e0d646e6451994de29b46fe8ce92a5e0c3c619943887a7068437787a30e861ee43db87c5105a20bc1e985190d6a4d3c0a1883703561144994861f22da005c2944837893212740e383b287a71c5428c83d30d6b036ca8843d38cae1de41e9461d82f216fa1e9c3d30ae23dfc42e8fed149630345d9928f171115c6aba8c0a8a33050caa443d3a8ba4b1498a92bc83d715c43a181a1022a1c5437e81eb04260f4c22d845508ba1464a808c6e8a3330ec35a43d3822a1bf40f58213043615c40d0861d247a100c44d88370aae0f4c44c861a87a748f428a84030426052c0a483d30a31226e0d0889b07be3a6c2a1861e9137052c0a483d3187614663a1871504761ad43fd808505e2146441d90ac8d6b005c8468f07254e27ec4fa86d310aa392cae18a3c8c3b4fa41eb814b02860a5c61d8069010a146425e885509d507ae08a86fd0ae21d0c0d08a5f2826087435a81eb116e48040a1889b07bd0f461928b772b822d620f5c21d0032297c0f5845b08aa0f44760831f0c3a1fe42b7884283d707ac1ef81430292480486480150d222c8a864c7fb062a0bc235ad0c90d69504e3a18a5f03420afc108926518760f5c760c42f08b611747604c3ba82630ea760d08d1e0e3b040814571834215c445a952aa3bb2f0c26e8bd2a193226c1eb4fb38ff2210a591c7f9114d15c608a86fd0ae2086c99445718ae24ca235ac3dd07ae050c22d845528e601a418f87f90b3a210a2b8c74314be068415c82bf04224994591842f08b6117486480170ff2147c42185711f6511963a1882314be1dc2230c46110fd06860d08465022a1bf4a8291dd041a085c631887f27d6221420980690d6a555c50e550588ca045437e950503e6068438a91dd041a085c631887f27d622141f0841300d21ad4aaa95578d6231baaaad1fd13e11ad6abc85190d6a42b28eec1a10e9d3fb67bf8fed2c824772a91c2311c920c9463c917e9a23330c68891e32aad54166a5821b18c54776aaa8b808c1f087415f8b2288cb045438a81a108ca548c307950523ba585c28e86152aee55ec91e83d8aaef518c0d5952caa47490414995bd0a3a148c3b8821100d2201c0a194631e5d5416afa95051439183e0d081152ba211940d087152a464774b0b860f0a4a55eca3181ab2a020054abb557ba3ba585c292860f0a3a55ecad155238342119408a95f52a0a586429186fd2a460844a945523810602147a094fcaa0b052ca188c6f0c425414a31851d0a4601a4a918012abeb149425e876f0afe585aaded241052607c4291877105da201a232c1a108ca30341db8c0b2b7a2e2408a95d18dfa08643a755bd9802301c3e886d329a22aec59c87152b7233a45108c151dce3d7487a8f450ec205a4298890512ba259c8a78c53142e37f45288a3310ba204c1c582c9060556e638a8a1314621c2c40884f3178933f667e888e88cb119408a86fd043604547455587a65216fa232c465022a16dc37e8217265155e630d861702861464034553f842e1bf2938c62324e150c60a5943118dd1196a3d8715022a06842328e8ba65216da232ca5f04ba0afc745846507ad3a2e74583d6a8f7045437e4ed5880a3b54b1b4465885e119224ac6bf092a1b02745c42f1d16223a0d0c1150e8651eca8a918103424e4ca9f867f2be954fea8a918127260524a9f86fd0436084c30d86210a3a149403492332a462812a9fd5152302) (ReplayFast.packedGroup 6 0x18dc2ab407f94aa23cc5258ce907f201fc43851a999d228243cb91a926594a3601d80390e1d382e38a84bf1c160452921c2b32519480626a80df0bb144f62b2919c9fc322345368a2119d229bc7158e2d24c63cec6dc8c910a760aac0b485631fc24672857ca4b14a229245048ce9142e330c9318f3b1cca36e46ed8e3723c60aac29d81691c1d3fb65048ce916553f8e2b385cd095e138a6fdc32513b1364e4168d81822a16da63fd14f0ecd18765108ce91cca49c464841f587ea36e20f4c06726f906861c883931679062e3f18b96825b04b40f4818b1b022314801418b825a302c0f48e67176607d4603818b0f56068437e8b9f03e60f4c5c4932518fe36920c5c1e91cce18740c582191fda1bf2657c0d30b7d062e0968bc518021b4c0fa8c070fa22ecc6058afd15762ce438a8b892bd64c94a3f8a4b14a2292452a8d291306285c62388f31c46314c26c84db195e2e7c6d29323064e0f8c0ec8a8923a602ac46f8c2f0886062a657c12d181607a438a81a10ef22bfc65e86450286165430d867917dd18763a781f5825a302c0fa81e887a7364c6fd41f5978a07d4a76412d9cce07a409687ab0dfa32bc1e9820d042e4c0c631851d21b218740344dfb8436318c86c4d93857e1eac1098ab50a3a4c0a6c3c63f0b6d169e5fd8be71fc620421e9c3d30e9d04b61e9825d195e07a473387150b4e300c5cd933917fa111412086d3186e2f04a6b8a6f14da29c44bc8dfd1306288451a8d430e1a3b2c87f84d909b604b46fd877915fe3a8c3af86450b2a141cafc8bea825b08dc5cd8b3115ea2acc5c2818b175e36044628beb0b2a205c154830312be258448488dd18aa04b41f494de83170cb4a3c8dbf031602b463b45a787a632bc0f48e670e2a361c6c982191bf62bfc3df84210b4e0e6491c4d939b0e0f4c65781e91cce1c546c98fed95fe1f048564db39bfe38222d3c25d0b4e29bc477885d28de0db49474d9384ba364c44283e108324eb468b885c9b27526c6314d8787a632bc0f48e670e2a364c57f87c10c8a361c85b86570b7e05b4aa44da3986e2e626c9c1e907a632bc6c98e671b46399c2db45a7986e169a6d1d53f18c5364e12e87151ffe364c6d94caf83d2399c0d08aff0f8242b46574cf98cfe186a657c1e903422bfc209864502860f4c3d587791cce1c5482e825d195e300c5e08bfd0da633e45208beb0b2a20445188a2f1442330c3b0888f04e2547a67cc8d719f25872657ccaf1b0f29bc477917c995f368cb244483944a29c21e9c1e91cce1ed40d083d309061bf410d821318c64c0c86c851d1569120e24181e90f6a06846c3874317362db45d78bfd086a478c41bd2c114dd120e0f487b503420f4c6c387431cce1c5441b90af0fc63fb42414837a48637fc2d343d383d207d43da81a10e86399c38a83d30f6a1bf4232887f20ba0afc63143d3ab6220da0fac7b50c7232ba0f4c1e903ea30341e98b9f1816399c38a95e7262a44f44dc8c0b1712530ca7c8081149544f65e287152bce30346038c0129a21f44369920104320e649bb875f0a0e4e2c5308a631bfa28d489e538b9dce30541f086232ae20d529bbc7d1144628846fe8a31227b44f4711520198021b4c60387d1181a5344a738ce92b713af629295f524ea18840b8916883eb07d40f48c030fb20f4c5cd8c091cce1c542228c3714de29b46fe8ce913063b2c900937704323af437e877924ee2ebc4dcc39913713af65e08b9b0fb230dc5388a3514da28846748c0917fa54f474886d30efa2fac3af85071d7a57e29bbcb9b1812300c5988ab327422e14a9083ed0ea24a5ca1d8c4b0a7e1de40ae82710ee21dd4482852312ba201c163827ca40307d40f48c030fb21c541e98b9b186e29bc4bc844518124ce45b6802d2b7608c45c28f7906da0df45a98e67240126e610c89b90df94c560f4874ea4034804377c6ef0f5a48e2900c6fd2402086c109852326054a3e06a8354a4031bf4b0b821b0a3a4dda834c6d50e153ba69378567146637f46ed4db397322d6ca1a8b9683eb07d41e981e91cce1c543a782191b663cf437e90ad22d136ce774906904ba36cc5ff8bc3180a55847518a6f1bfa13cc6ed4db3a0d20974900885d06da30dc5368ce91b6541a65c685ed183e2d02805c1710c4102066948ce9010107d60f481f507a6399c38a928f257245f42228a491986223c82f900b149633a447783eb252e1de4834528f87a64ae40f4871507a62dcc1ba885d149634a45cc87d91b9e195c3a781f51cce4a3c37e8f3d0f5a4ca4aa492bd900616fa947c1f3042e0d0c9948f6883eb0f4c0f487151cce07d2040d297010232aa0fac5f103ea45f4900c25d1b2545f642e8e990bce16dc31a916d86ea2df274cc37516ed07d612e8ad3161a2e745c68b99172e2dcc2f0877d06ea309c65e8dcf29d216542c5844d0896244a0f4c3d31cce07a43d181f522da30345cf87430f46399c5c4832707d61bf46058b7117120e2c38a81f31d3107d60f487a307a6399c0fa916d8dfa086c109930322c3147403490ad81b6561a0fac3d30e86399c0fa8b9b283e422a834c98514de0f1c4478d1984e237720fac3d303d21e8c3a18e670e2a07d21f3c3e716bd312e1f58327078d2b465bb85e116f1175e36b9160860f08bc68c41f59ffe292466181f5060e30da0fad2b91efa3ffc5258d292b8e))) (q (q (ReplayFast.packedGroup 6 0x1a41ea90ad187604526a1c32707d6292c5248ce91a52260c8d48cc31ca643b444890c51f5a255c0b3815d068a19de0fd95ce869343b4a2e428f863a0e64466937309310376096953d0e2a17c406e8af516622fd45e08c090d960a3c5fe87830fc60d245c286771736533494b84c7098629845318a5b1bfa28946618d430ebe223c2b3907f0a2119de5fe8d190fc61b2c5e08b3115ea2acc1db959f142629b46a18dcd111e159c16b819500f624244ae86769a33396461585348cef1e0c8a78c8d0ec20ff45118da11c56488a1a4c7e318121e0c1a48b9b259a2ebc1cc8fed25b50d263f18c090cae567c536888f085e50c433b93292a9255e4b1a86170b7e052450e8c1f1006013428a83488cef019c10a95f30ae10a3e06e8c090cae54f48b08b8523ca2e6c19386772652552493a8617024a14742918069027a0504a968a1d0fee0c4c147955b276a10bc3bc93a88cef2e6c5c2865705361ea47cf8beb0cee1a7c52d898107d611146ca8d19189519de3328b8517360c9c5988af51566195ca9086230c5e186ca2e8677024a516c53651e5970a30245988af51566195ca9487a906320454ad8825b07c210141928baf0ae2529c86a896f1fae0d028b0c657025a479499492750c2e554c8b051e5aa7a195ca4887a923c952ee317879710d9524676f9528a55f4abc04e85d89dbf1ea4abd46778cca199c880945d1b4252ec447425b851649941048a1c81bb195c09687150be2096c7d880dd164a2ba49f98bbb17e219dc42e85e70bda2f94a488b4c8cef29445248a17198637346ed8d6723c60b5c2b381950ced037612d812d1f62195c38a85f101ba2cd45ff8bc329723b7c42e85e70bda2fb45aa94918c6a4f844fe8c129dbf292c5288a491412288450b8cc31b9a376c8f182d70ace448426c8957137e36b4222914f0f0e0a7c37240dd84b604b4a9e80dd025a3ec432b9491022a382c868877918da298c76f886ca9231c54894917ca4e3070ca275129a83e5242857c40b2b1d03767d886570e2a292c5048ce91c1642bc3bc886d0c4603743e585490c2d03765258ce90ef221bc50486e503e644a4acf80dd17020fac5cb512980ce292ca82951101b2567c89450af94962824705871524e2292cacf8a4b19d22e5c85790ed8f3243b2857c715215d541614d8a4b2b3e42be5248cc314a2285c5258ce916522bb45558b97235238dca0f90af0cca199c8808c56a4e329246618a51142e292c67486570be2567c5948aed15562ef48d48e3724e24ca4aa48617028601a42a195a3170214d4a828aab15da2ca45258ce90cae1a74ade95ef1755568e2df80d9225149c6525959f063249c406e559f8cae1f8c30e40dd853629246618a51142e292c6748b2915da2aac5de8b81235238dc06e9505a15e1994333950481bb2e045558aed16520c64031829b0cae17c434e86352b7a31bc5d58405119a28ec06e85b8a4e3019c5258a2119d2195c20582152a220b1406c827122521e0c73292710ec944a68948bbca15f2f9c5518b21215d096e12d8f030f52195c09693292a92185cac3c16d295b43442df425b84b6045432b92bda652552430b851d25794ed6a8a80150fee543a4a8c8cd1ab9096e12d8657025a25445dd8f9f297d254612d86571f3e2544aa1536d8a4a12f46f98f5292a304542db865704b63e7c14d87150c46479496e8a4b14a229246748a17198621c4436879726da199433389511ca60fbc5848a8b159e589a4a8ca8f12a14db65c98e5316f925465b98ad3161a254296ec85d251f3a648b6c5e722d947967cf811529213e7e033863519a249d48f294ac808308549da8209010a0102104c20905120b1251dc3a5039a12824f6c0cb253101064cb8083010e00ac0208d0304ca0e64953425b8cae096c3d4952884b7195c096825b177652fca9480672b6218d48f28c6f2bba561c4f649f18a3a490212dd53d04b6195ca94957b0516019c4f882091f3e567c11295a293e3195ca94957b06320a2c03395b113e2052ca1892650c42101415f852311a6168c9ca92dd019a08fcae949f19456179c4fa49519df2589a12dc6572b621c542f8869d0c6a3344aee8c6f26da050c0a4829b2af6561c019802113e227d401e8a3704b628ec1c389512b79096e31a957b06320a2c08a928f119a1014112825b0942073406e85baab7b1b2c61983871b321e5c42e909114a201fc50b888b032a10f43858d670ace244aadcc42f07bd4b76a1892dd002556c62929515230232a2976d2ed00d14b8e7cf959f0f9e4b8aad1c7cf044e304c9e65587a3020052947c5a1251d55ee2058319051608541625577830e1ab261dd23d187555564e79554aaeb2ff43f18b3115663f844468dff1a854e6e7b8939b143955860a5943119f60f7c34782910025557e3f684e10e15555e22884532a595556617859903661ab2a9fd0bf18564df2a9ec12d0e9954ce31f87a51b0154be994951f81b616eaa82cef918ad53a6a748ba6aa035524a7cc8030b7553b62f58b40a9d317ac5a154e7812a025c23c4f0780263c1aa6bc55d0e15531e55a8884a8bb44047d65435939a166276dd34f1db5504e3fb831508a24b4c24e53ada47a4e2e1ec83d702864b029bec79907ee21ba9bbc6650cce30bc62a863107f221c299cc22f0fde2cca991c53f0dc54c561eb92c1851601a2947c7a70a3a) (ReplayFast.packedGroup 6 0x3164ad887712a5a0a4ca184465905a0104230951529c903c6020868d0082579ca7080410cfa399c2328bfd0da62e6c5e0874316da3024b05960f10aa2f4426e8ec125f22ebc5098d292c3254b4078881b0dfa07ccb048b8506e232aab0cc7fb08ae229ab05d4e11812010433e8e6708ca2ff43698bc10e862db4045885521922f44311864109ba1f1497c86fd14265824b05560f8082538433e8e6708ca2ff43698b9b17821d0c5b688b7175e21545e884dd1d833a2463c92f888cb1fcc3d195f30dfa229cb04846488c31ed423048d983d61edc3e2881b11b2050c4538ec128e648f477d54e5905a07aaa18c45d2862020a230c8ab08c105ae0cc816b29c9513e0cc944eac13086c7455607a4220dfc5b0530182060fac98055f38fe61e8caf954e18082215433e8e6729c157d630d85bf0346513aaf9d4632bdf1dc490286fcaba7154c2db500b8a46574c8058c3ca907148ca4155e7915644a2ae9cf032a29574619689d8ab8b17845dd4ad99492311c5288a1714960dfc118832d15b1570e21788a6ab7b0e2c56155a381d62af233ec0412a5619f46a1c6351a850d7e387835f1349117e045808d0ff2117c453559f96ce3a245d4557b8cfa18ecabac1cb0d8955c61d2849eaa5754ac020556588b63dc404250e5a1ca21ba864d0c90c35347e09b8d1f06094326a2785be965f149459750ad80c642b2096c457219103c622c8693114d00fe078803e808304b40208748aac3285c51a87dd16660b2c409555b9b6212fc6c35557830a06fa7cdc6391a923e6aa9ed5710b7d54ce537897918d554164e18966934326848f154f78b7616dca6ad0ef277d533646b887ea17742ec5be526585164992172c2e503de08fa7e1cf911f85532e321887ea97f035c550549181ae05fa976cc3f11093c360a18f0d25d9520e5359528a8eb563c034545d894a2fa29d9cc1f24a24ecc71a545b8c4629c43608a350b0a20429fec5850d814f861ba8daea7770a4c0f853b5980a2ec4ae28b9ca75b05cc0ba834ea7532f3c2528bd2a73739d443f53758156031a6e5cdcb1b314db69289482808301040968c0b178a400c83f947ca5fb2d5c971cc0b25bb17b45e2502d835640b2918c2e707b1479619389a4a32f01a48b6c2b518b945ae18a87f725a545863fb8770a25318fc6cb809b10fe34f473a816f27753e7e6458a0698e731cc525498d802e26327bbcf030fee3dda6c9d34f08a2127267dc399042a0992020c04119f618fc7cf8d931fc355942db4f9f808218fc096861721a2361a7b1c955229d364e31f8d9324513d367648bbc9a87438430b4cfbaa66010264ac3e3070e11ca1eacb93064e2df212dcbb50cc62ee206ec6e70a7a1e72020c12d0e2a17c406e804104b62fd4aba8c0884b717c438a80dd008204b412d948b07aa4fcc3ad942687ab28ac2f083d49877058c76c43d5979a2a6c58c83d494572a5c58a8bbd07ab1f8c4468fe129a9096e02080dd025a41fc12d8349a97e2eea12dc715025a41fcaa18fb10be2096c5378e2b1bfa23bc7cf8cb722c254dc2f387e31bb62c847f0425b911a1f8ca9b40419876305c515825b173630ec5f587152a7a2f0406e8c09025a2fd43658cf116622bd455987510be2170c0208f3514de29b47158dfd19d2260c1a48e0b244643b4880890511d225741ea8b850b7e32bc06d957126da14740348f03143a0a2497143d5925a0c9ca1d8c4b138e02cc09b85b300ea003c13e4349941233a4911834880832e6c38a8623265218f432085d50f520c645d781151e6a29bc5368dfd19d24db4a90821529ee010212dcc3b182e1c54515812d17ea1b2c6a18a6f1bfa38ac70591e504b6558450e93a91e99096ea9e812d145630246a18a6d19d21c545fa86cb14de37f47158e0b23ca096c1ea87f50fee54b40d5919687ab54f40968a2b1812350c5368ce90e2a2fd43658a6f1bfa38ac70591e504b630ec5e08c95143a052c637923124b233ec97e851d0b46555c18983d5175e532c5c287791865096e311932910e21ea418c83e104b5350e51580dd025a223444887cf085e3d340a5915b1a853d367b8939b143a1ea47818525265245aa61dca2b01ba04b45fa86cb1ec62e6c79a8a6f1c563602515c12d14562eeca5f8bbb20fe4dd2515c715145629bc71588ef18761b2c7cf92dc987718d43659128945730ec51580dd1e6a558a61dca2b01ba30ec31a8f4ca0ff18d4afc90d1283d3d362f085ed1e9a3cd45c74f4d8cf23d349f08f38945730ec38a8f6320fe28ac53788ef22da21729d4cf2f103605249da4c95852632547aa87710a46018c3bc952919421a3c0f98d2d28e94796292936d0286190430f4a2b9ec630ec06e888d11221f3c2178f710bce305cab08a2b0a4a1ddc535829127fa54a283fd53d025a3b7c6a1d3291a853d8e09686351a8716dc08a90d122d63c0a1eacedf07a930ee06e8715178630ec83f8f631a8629bc47792dc9a872ddc5c68b1515b62a5c3a88d4d1a864b727b1c6cb0c6a3d8c5378e2b2253382c2db507f971a1b2c7cf8a6f1e693e7e7158e0b225130eea9e8bc301ba1c5461d8b771f3e2ee48b08a4b149233a48d48cc30a6a3be483f51619d32217283fca97162a368456d8d4d111a22443f7844d12113e7e36587151d3221745258a091b03382ca0f4c3b9dbe4ca41ea87a71b010f5699493ad25da)) (q (ReplayFast.packedGroup 6 0x4b7e46692dea53f0c9c94f4dbf864a36faabdc8b92af5591e3208afa9eef018c7bb55658ffe559267dc31719f54f5e3de93d6aafb0c9cabe537185864dc2309c3b70c25565e2359596ac3322dcb0c513d8a5e44f2a53c335294d40de42c9036a7871a0c9e152f7811a4bda8cec52f233900be462802ea41712e4905522f858648bab21c095012e11eab1ec7ab0ded08ce3ee82330e1958ee3ed8c2eac7310f43f78892ac5f198c7645629814e573a708c4351cba3844a3c4c9f993e1c8c5b856278a921f1ab12c21b0ded58864238f150b4525d688489751c4958761a091e512d5476663c8710a17b340c8ec90bcac27584c394872116d5584e5df872316bd583e46588669b8b16b46e2523b842648eab05c70706d556a61d18866ab330eac4335597a8ba0de459f557f992e1f1415c88469473254c51c529984324a62a85d5b3240a1dd20eac17f033a07527e6c8cb1f99370619683791b81532e42388450f522022a55c8c710cd51761b783731685512e19691251d11508e5f68be528ba2fba99dc9c721a941f683e90d4a61f0afc03451e98b3201e4182519f8e3a498a8b3c38916ad442e1ce88669fbf1ca45b3414d829a18fc2dd861b0b6e05b408a8c3f28a9295e7ef910a87a70c049b5414d87a621440a64a3f94ae48520a6d59707a628fc3a28e67029a507ca2550618da636068308d66947f0f4c42994cb2846459c6028bf7178630345e986cb09ba28fc50985db141236045f65167a846459c99d8e8d094a3f628b3c635283e55fca854e8b8bb62fa2515cc050fb23032377cbf30fb22fe212dc08b2b31067e2aa87cc829b0f4c42883d3029a399ca0f87452846214c377819f073a45648b3419f829a399c0f48e8a829b0f4c42883d329560e84a118715029a1f0c08a941f10a63ec42f8933b22c650040cf825d04b628ac9d4419f980e2f145ea95ef145505361e983a1284605348689553022a185c26587cd0b6a4c3a0a6c3d310a60e84a1190ad029a067c8f4820b282a16dc31e932926e648e4ad49179233e10a20cfccaf01a6067c994414d94f2053427555fbab5a2fe2af7c25d0fa23002a55d4230e954eb600a94aaa6071afc75ec56f0a861692377c3d30e8a013c73388631d7a07a437786fd04264c0c291851d2bde01a40448085275a033c0a0925301f202f2af7c8072bdd57d615c82bb06a556c628e86370c2d03de07b886ca88f511c5cf544f90a22e7aa23d5fb1731508e1e98851288e2f14a27885328452a4606c83a31521511e1e98853289e21443a38741288e2e545f28bcb211657d42ef8b4ca88f0f4c429944f10a21d1ca238b5f17722e345da908b2bea2d14222823101ce0df46798e0106d1511ea27944707a6513c4288747211657d4ad88bc92c1317a45a355b1ab6258062f18b3cab631b2c2f184dd2b622d2aafac0d92c264942af3c8c70e8e013c1d481cd02421b1c92981a72c0156c66798dff25f1565e42983d29457359c7f68a1284b7096c515544f8c6a33449aa944f0b7556065ea87e3179954ae9748b88aa4b2ef43f18bc4aa334fcc5fc54cb90a20f4a95ec2b9057e1272958c7bf2995402ea9288a68cfb0dc45c2451fa0c24be21e9c0410e2a03c428f83d318062ff433e8bc110aa30243be87d10da62f447108a131bfa2884519875f1d22141c5f586350c2d3e4e0738a1d86fa0d9a44ec217058919f602084632a550f4e33e8e670a3e2e6c0788c03008222743d595190dfa2ebc1e98b8507c628747c98b6c943b1eac37e94e5041a318c981851d20152276078874f00824ac430b851d0c3630f493a95970a3e19f4733889d0ffe54b409e94e500d1227628e958122d21dac09e81412a5a287422b889ca563565c28f867d1cce010495892bd173630243fe87ff2a5a11645b6862326523cf40f982bf0572086c5c28fc906da0e2424b81c116a54af633e8e6725794ac633e8e672561565e33e8e67257a147c60480f12b755606ab694e12a59541622b84592a594e9e19683e524ee10c49d3524585f21f7492254d38af614a2686cd0d11094c1e5d68e8916d54bbe5e58bcf22ea225e3e88bce8a3f225ca6992ef0b6d0536045801b0a3e0534310500ba1b2186c15f863982de01a2231c639115a118a44bc041260e402ca69889708c5534e31f900a995b11cc23a82c9030632b2991c53b264550fe3658b7e847308e4a1f5307a60e402aa44cbad07c62e0a983c63f0c36542c93a8617027a147461f956ca01703c4805874e900b022c0448804a0170104805917d97862154a44500b8cfa54148058e6701e2010438a88552c1a45f410c93070dfa185c2a49239073e40da8bed17d1496294450b943906ea0202983c623294a534c0f4930714c1549631a95f4aa2b529497a8616aa0b19f473380f10e9e4af695e94e5842e3cf2a69c86d0ef21bf410c94d2a9c3543cacb80849e871b4c7a152b18c824ca48b495811e79402e02088d990aa3062416c3e3151110a662e82b50851206e5538b2517e62e548878ba8891f123c436887125621e341f28bac88cb54141814461873254920f5c317092d03c6020868d008219f4078846129c21d0c23281eb11b21fcc3d1881a83d719f4a708bc1008203c442a8bd109ba1184604874316da402c5fe81eb0da61de43e292f90286284c30d8ce923ad11960208461105a208c23294e51037) (ReplayFast.packedGroup 6 0x41faa1ccb8d172a3c2c5c7507f8d1a570431a907f219205aa83fd5c120fe05ac31a8c3d18c253f2a04d2750c2e186c28e813d1e0655b2864d2752aa643229eed2050ded4a2eb5d9528a29b086c79e512f915e3e5a616d5d707992aa642683c88a2b5bd439287270f4645345af442d82f25bc2146d12f177d05ae42a95c10d1a05ac28a88b90c6a185c22a95850b6d05ae34695c10c6a185c2838cd108c621441468bc117fa30245e88aa9180622d4a4b842d02d52aa636987d10efa30b489b416b8b3e39dc80587fb02d61b0a146d5c1051a145631a8aa128aa16da146c68d2b8210b414689fd206d10b666881490c6a185c45a94970b42167c294940908b62aa2146d6452dfa0a345df8ba116ee4c946758f5c851b1a34ae0863519a2185c0a496fd08c6050c0a5869d0be20a3414d8c130e4a21745258a5114aa33a46948a1711e60c3ca1c8c331b320fd47ae83250f12590cad38aaf25150a36abc842d00d2145414693dcadfb1a34ae0846329155bee18c821504dd3b561088ed4adf35b845c356f784221bdab7ac7190e4a2eeab79d3731c695bc657f8069110a0afc37b55c190aa5702b77c0d906a957064288c16a8e72f345de95c116d10a3600a828d28e60f5a346c8510d194c6e1cf931aaadf126cab7849e953b3aac54e4f2b9e56220ab76d34f07b15bae5fb8b871bce2dba95bc147256d5ba639b8bbaadcf1cb45fa56e5980a1cac5fb56e39efe2a22ac4d58917255b865ce947917610c36202830d092d2b160e08ac4adbf2ff45fa8783181156965fb949d2b495b761fa8a88adb706e423a56d9aa22102c15983dca4a75b5492956d787062cf2b45c3f52d15520e71592068d231a443fe9482adab074c0b981770b755b4e3e88eb4ada3552499490fcad9f03342de4975973a2ec45f68b55170e25d45e956cda1a21ddab65c3a1215d5b265a18ba31742466c5ae56c798ce361a896ca090b2a44b28cdc4dd04620df4073919b25f15b164bc8dae9c6738cc44656c3a4860f72b60c43b17615afe6038bf90e5a2f12b5ec8710f1a5272757cc0716e23abc5fc56bb85161ea43b8503da07a2fe28dfd1bf111d5ae614383dc9fe72ecc7f98b70ad6f1f4c3bd86cd2d6b1d7c241888ead670c945bf5055a0aa2fbab58c43b1c055abe4639652ab17562ca4e56adad262d52b55c6d30ec137de3918df6947f301c5d98b8916e20fd41808231147d5aa66068bb1170e2dbc515966f064a5a9e1188e029f130c947c44fdf84621f647014d7f9afe3f7c5dd56a584e20bc2b51cee10f895a860e586c89d9f3b3c448569f8522351aa06d64108765032b4ec1031e0e4a9c00b938513f5088e1608222aaf35294abc4045808a2e22b4dcb95173e2e642528b9cad330ea40e69252ad2f0a2c8b48774985b30b43af4cdb9802336c5c4569596ee2cfc2f18b78ad272d442528b4cad234c6421d84a517515a3e0c48474ad1b1bec16086f4ad170c941b78fc691db301c5fc88ed1b6d5a26603878d17f14b565c48b8725aa2dfab43c06500c61f32a1ecb6f046250f2b42caab15da2ca462b5683954e2ba45928c56ad0315543e4567f84622d72b3ecb93174e3a245b2567b973a2ec47448b6ea46348c41ee5679908e20f4171831eacef1ca472456758f062e02b39c7c50de94c1e9838b98ace32e2c5ad8b0f17294ade31092b70c35540ea818ddaacdf0dbc1bb8b589b5f0dbc6d7541b96ba506c5d5566d899a1bd2701ce03111d3f1e7e38870a4cb0cc44714c63881e318c9329369010a020c2334f0d90c20d32631cc631a961ec47864a118fa22842b35c06500c61f22b34c2132775599e91e806902864fa2b32d259140959565d98c0d180e30045b894d1246a284639193b1142237daab2c6fd022a1bda8e6c721239941a626f9068a8631d047f8533b864a0dbcb2a933aa5630c944e3505da0ba4ac49a6473f8bb61cfa3cfc9051b42289c46e879f06563e8a720c32508760dbc9ec4ca98fa2165489b87211c810be617c88128d2711743494c61aaca052c630469382923cbc04486932862149465455658ffe0a44ab285250eed598e6fe8979064a46e44e385ab0b5a2af4471870b0fb62432b30c891111a10bc3e78f70a6770c9421d836f26754ea69d48bcaacbf0e843a2931aacbb562c5d442df87324c6a135c26f04d60b7c11f565b94264be2b2cc5db1785595e5fc87ab180159568e8917eaca71d1cacc43ad875a219ab28c30b14dd593e0228866a40b48143b855ef94f6338474449f58026005c00a89f4abcf1e8ca3155db944a2502a54c1c30d85157e2b5855f10295196219947891ff1fac47f508791125192581c77b1605054e00c81529fc318fc7f04417882e421a785c71b1e154ec639194a8a6e30e7c9d85235901657ba6c7d22f26e136269de8d889ad323046b48e95246929064628a411b1e33329ecc36501d603a49ec4f6fa22e3dba56cc72715b13c367868068a67b2224aed51d18072474290fc097243d28fe1b78a3e87a3212c1e84153a67a054a4c4c71d1311491638b9244aac31c5cab05523abce3f32a16c09728594e161c19522a5a705ec9c24c5b8ed6316a35cc6b925a54c7e033931ea62f08c498b564d8e3238da1ddc335077508ce36b8232a2d71ae48b5564b9156117a99cc71d2671089603382249d9b019c76654558b6a51529e2c6d32789)))) (q (q (q (ReplayFast.packedGroup 6 0x5b0e0b896c2ab070f741eb81a32381459621783d70c2745943099582aa633de4a9883689e8f3d1c606572997b22f843c18bdaae4f2bbc5e3572588762e92a6cc6131ef10c7e046831e90e70f94439413982725362818c32507c640c2b91c23109b61f6c38855cda53e57348d74f658cf23d92998c86d10e214cc0ad9330ad8b35e421d96c514dd5c865d98b8916163032818d0311b4d5c7e9a683d8ae3b30dcac1888eae372df45d3843b1b5d1e463c78790ae33220c3d98e94a81711ac4348dfd07ea25bc70e81f306de0c941a080bf2816414e5ab85e320a5502e3a2885317aa593c2dd86f72816301c46a9137261a1ebc600540b90a62f54b57940aa2ab1c8c1188371064a2ce457e886d01ee29844bc91552e295c5eb7b8068ae2b08c4728571389b2136c6184101864a281c5078c4712a6333c728824f02020d0ab88d03526594db69b68beeae1f2fa47268beeae1b220443f84111d295c2e36d89d8a0fb0fd483e57099f3249449b2d22f26c95c1e0d48694adcb146c3b7469981b2047a34ac69501e21a62ab6cc0318a62ff267dccfb00d1118606c85bd24a21544230404181e20102aadd373275e01a29d4d3a917a94a861c6832b2541550e504926303f6396467486cd1cca36e4991833707fa27644808e192121525643f854f0d9151b62ba85810d8d4ef6b2f93bca7930e747b653bda2e2013c993c0db07464c9c09153058bc62f52643c3770462321c70451c3917a220443f91bd8c9a2ad281ec3a100893f861a7923f01b60b040344ce39e72338cab34f9b87ea0c048e184729e9b0fd421d8d9921aa46f45334c6b870a10ec6358e5f92f24352663cb91252e2dea560cb9b253e2e1244dc17915fd119621d8cc71c95091e560824708ca3024520863f01e2361c7c58fe1277e4fac0b68afe88cb11945608247180a29042c6ce5f17d11196560858d0cf21194a454185830e06141b2458daa86091c560858d0cae1c7c31f80f11136179c7a6885d0bd62d149288e989e9b29246618f4c913741546e7837507020dfc5be8b4b16ca106406c93c88b1b03c480042479582091c604846517ea2ff40788c0b1806195c2f8955317d61f4c6f78a6d144245d45388a350ef620442c6859502d64fb2123cac108d6195c07885f1113630345ff8c0517ee5b94123489b95823e6c608865701e218fc44d8c0704ba4ef46e74e5f8bce2efa44dc63f1822195c078889b1cbe494457b489ba07a09746088fb108d6195c2f882471a0e2da444d833507324c1244dc89b17013e6e5608465918a3e6a123c7d31bde4fb4366877b1b9e29bc5368a711da638ac5108a350dca45d46498811048e0a942ad919d059211929dec38106ea2d449288b828ecb467413d8764a60b18fc32b80f11b0e3e2c7f084bf277e4fac2a98803058235645bf93ed170140f631f80f118022fe4aad94c3070249445ab4ac195824c1481e8c04a60b195c0789305181a30245d8933d14de23bc1bd885d0e6e2f0a982cac1207b03c49de863f11ae1ac47f084d1277e399c0a196f09cbf2fd45fc903d2a96373a560c65701e22b047f0949518092b0632b80f11582301c6018bad17e635e453788ef2ada392a560d7090cae03c4a4a86352e0e195c07886b1097e554ca368ac1260a37bc9f68a6f17ea397c5d4530597fa2eac7258cc526094fb6366877b27da37ba560d46d20761f4c5608bfcae1303c446b970b2e123012b85c65701e25c2ca4acc0d18122ffc5d88def2dca5252b85c0f111ae5c2631f97079e56361ab82c37916a55c0e15e82c309394eb600b93acae0304dcae74e058306055c70256ff8e4a2e82b7ec7890f1624024fdc017002600544fd56e996ba0e545a156e784261bdab52c04b060625a44e95571838255c2aebc7b910810f1619383e30789572e09b81db07992cce3ee8b32ab6322dcae555af84620942ad2c37516f156161ba8b82aaf70acc14b4b33846e2ccaabcc1f32ac955b63988bbeaaa7554cb738bc0a0830f9482055538e565ba2a8ac71f17d1538664b821700d151ee3d5947b2c7905d624c849f269e4dcc16181750855525e1fb9682a8131c945dc53dd85e65a9254ec883153a21fa98ec34116b149d624e811709314666999885ca2a35accad250c9a8de292c504932d10362fda83fd1992a91402e917931c99a334dc5fb4c81a94e304c5c24c6186ea0e0459f4c3d97fe3d0c6024693842e099a348c6fd0e2a07cc665885c8d1b32041ec44638b1a05ae83c8c992339053616187c6828f2ffc3668bf681e305340b584630fe6051c078868d10a218d466895b1116a30f493a9409201654b4aa987a329c1118e346814d02d656c431a8c3d0b4a33448a8814d02d61a340a395b10c6a30f42d2885101e2118c6048cd1024a49d45cd952d0ffe1a44a70877922d24e9cabd8bae8d232144078816b029a18d434684631812334409292751806051c5cd8bf52aa61e3480593a711722eba0a6c85101e22f045f588550bb62f420a3c0f102d6214463086910d2654b2078c68d02d62144ae0863519a230f493a86170a3a051c3f980f128124a2c86487a329c24f720a3d07f02d61a34ae0863524ea3344a4b814d2ada54540a387af2dee020aab6c68d292e56bcae054978d1a57040b58635187a3344630814910aa53f283fc16b2b8218d461e868d0c2e14742d28cd122a2) (ReplayFast.packedGroup 6 0x5c669c485bb20d65a760688082a7f312949fc8d34ab170fd4ac5560f97662dc47448b9eac070a4c1ee44478fde111c44755e38c4e398476855759e6a2e4aa9ec8cd2ae9401e36a9006aa5b116422b8012a9fb2d442f28bce9847134c6118082a99740dca4754758bc62f029c4d30d2711066e0cd86c0a7d31bdc37a821b2c7d4f0e06d93ad8c9616ea9cbc51700254e4e160821e9b47368c60352aba5562f629c7cbb90cba2f129a9d21d154d4c7e22983d6a603114c00952e187022d42955c72b17b94a9e46281c525c2126a92cc7d3180531062a98c40a3ff0e647b6937328e947ee2a985bea3f3150c3b751f58a8e15142db51bf87c239ea8dec7a70b4220f28d0d29b16ad444606d85bea1bb4d3c229849ca0ef19ac5f0502b96b23df41188e8e9fd72314666849a9fc330247198c0a86430ac41904f9d865a2e3a7b2c0db00d13d0633493ca9e1b3fac89c4f0781b244ca63cce4918f21aca0b2c1fb001647d419f81651f393bee994953c9c2b00dc01c8e5085b7223416d88909a1f0e946874e1392ae237c09995ce9bef165431380f699ff16a46c04cb1ae1a2bfc3278413110532be1ce960e993f56a492880d92c064c32458c8891162593a637c7ab141b21fc37a8551141931ae406847a98c7220c3278f0095cf2e948888b6293cf327c6034087881e021c00c801b13ce034c8fc806709a616f2534c08d08cd279e043840f01a6385410d8e970b750216043801b0032021445488bf0c7e31bc92c8caf18c623f2043c0871a96279c57f80db239e1bcc2e049e793ce021c0428d4b117629a4ae987c694d3547c61f4a378b6e16ec2a9880293cf021c6a58085081e019c4308fe0810f0214207863f23fe3a5c1598f0c810b103c44180870c7e0212043c40f1102220c2aa89e70032021c78080691df602e498f408780c647ea042c40f1102220c8ff82b71d2d020e04380850106004a4fac40f26a6491a4f7ccc31346468a4f3c40f1102220c6588aff0f8205c4a8e821327d1265e3c68ed0931b1e2c1fd886e91ef0d0c19f8165055e4682359c37f21b9159e6a687ed0ace1c4208fc84d10921c9c704888b2a2d045e3e88df6822722b48fb91bd1101040e5248c4704620dfc5288a170e4e1c34425836706c6064436a871121c634042f080e701d22af446e88f7060d023e0fd8e1913b10086010970c807b182c299886c80670e1c86a402b8f9e1dca010cc5f2e31007e118888f1c0629bc4258112802f0c9c67f4015864a31aa009c01f0026008442893928027045c4f78013002a005c00f8853271e00acb4c80328043007c429938f004200ce4c685db13e9008600f811f022e27bc1d18103064a0eac783836d254e10ec0098015002e023c9d6974b007a008401988c72d3a08c41b1897921aa28dc0e9c6490135047e953811713de023c9d6801f2e96005c00a8013005641dc090811f01b21acc0b98a3703a6230432496af01365a7208bc01f10a64e3c2f189f4811f007c429938f13ea045c04785db0bc626344f78851117a232c9c992ab254e1ace00b8015002600f40158021006641dc08f80d9017e040c34cc43b06de0c9483e408f822e27d4405801f2e96005c00a8013005641dc815886710a2214c9c98807271e13743ec85db0bc626344f78121023e5a6406c81af017e4a9c233810308760dbc7509503046227ec81889e7132e1d140478d46822f27d4405801f002e0054009802b0d3221444299393271e1f642ed85e3131a27bcb4c83a30756045c95381031e0e4aac21d91be822f192489985b7022e1ac69e093968d33218400f41c981ae072408d4043a78216da00fd52d0d32005400980170086007cba586b11e82195c42a95e327251ac6a7e952c8d330db400a8017002600ac83b838106ea27bc34c810280871ac4a968017002a004c020804315ce3d0442a869680875d2c00a80170026010c4fa94fd0bda3d044f786572786307c2db85bd02064c3432480bf064a0dd49558a891b9e4c043e787e32d7627ea021c04313de17b44fa404394d2005400b8013008600ac83b86b30bb253f2534d20b29fa4944081974b002a005c0098f410cae4f0c2dd837501ae373c3e787e31ea627ea358d52d2e96005400b8013005641dc4fa94fd0bce17b47a0898d13de1a0c358974d09a21acc2dd9251017e035c08196f100d23d9464b8375064a4aac15982bf15120f7498046b38d6629a2358c5b70b7a1ac4359930d0d5e0484a6583190636384aba6c017002a004c4fa85e7131a53f47a093c30cf217b44f786572e96482c269920f0c8e494408183751b9e1f3c3f1876f13f55d2eba6974b2a595d3600a801700265d3400f872113e95d364fa8017002a004c39489e710a64e3c2ed85e3131a5abc4f7574b8e4a27d2885cfcd1196442c877574980c60a2c82652eb8f5e4baaba3c5ab0db22762ba2c4d50bb13e0e5e985df16a931f60748c7d0e221c3c3ee8f828647152c2a886c4811f0c8c0478264ae8734f406d9132aa47036c912480190a63f340e695232d32022c40057418a1a1f943af4ced99da2172b9fc399215d59965979664ae7b2c740788b38ae77154c66657399cce507ab9bc1a90241497e92f8d66ae6b154432a5011a2864042b99c277078d5cc65d38b4b1b822e4a7b0cf6118195cbe5e48bd30c4e2f1ab96ccc3013d5cae53789791f89)) (q (ReplayFast.packedGroup 6 0x3ec41878c0d17fe2fdc60294b90e2e342c96a93ed1ade17341928e0c9a1730f4042885313fa4fea187c0850f8630f4a0f8115154218d4a2a93bf029202e418789fd07420d2c857923d2c6a132c33d804d0106342c009430f987a02143e1941f022a2a8431a80f128e20f8405f93bf2216214c96a886f064a29848d78dfd06de0c3a61ec3e101e20214a3885f1284630f44378a5b1986214ca7b446390de298c5128a3514c238ac7d880f10be230046038f4517f21f4438b8e911c8e118c75a54f7a8e23ec49d4956929ee2fe2ab4c86f14c2298c52d8e2b1bfa28d45128cc329ee30046038f45226e391ca6b816aa9ef198cb244c3d810a03c4a1194711f622fdc04280f1181a17c461e8853280d30f6602871729722ffc72693ed14de29b45388dfd144228d4a6b8c3d102216540b554c986e62d2a7c1cf8317d94e765ba843b17114ade95b862129924e7295bc01b01164ada7dccbb317de2dc47dc8bc4a823019475594c698430e846104ca999522f128b1c179057e0d2c2114085810a55a46c3408590a60214b6388bd22c502164299411002e02145f980f1180e5b1c45e8bcf280a592412e8a6f1bfa3c2c5df40858c7e02142db8f8b01ae5e72042c0850c7e53daa08d79f0c7e005c2db84bf277e050cbce885321a2185c32b964914de38ac6fe94110ef6391abcfd6c701e222f4841579d89a22bfc9f2522ba6923a5c3e0922a996322f465842eb85d608f2b58c7d92d61007e5ba8b591712417c21d801eadaf0c947a6c3831e99451e8a386e4ad9359745d856adad5a2d5aacbd59716865b5c59f5597ab2e0e241c28b5cab2f2dd41c78b58a8bb1ff43ff8012a68f2f945f3877b17d148a6acb945d16e9466e32e8ec89ceb04ec73d83d9034e1762573c50d268d28365a085e91725005e6778e750e8e28340278ae7002d22ee5b1866b16e1005e00b88bb2065005e9148e7510a61d1c00b8ec196be58045b0401790a65e7436592b91d8208c400b8bb516ee2d140738371224a0d9a00bc8532f3a1b2c95c8017167e32168cd8b78802f39d4429979d0d964ae476087470e2a08041b88c851682005c67796c8990b08c40238c84af3b28345dd8b4d10a6178c5e5579b8c9a3332af7c4312ecd44a69af8bcc9d8339d43a3804f141a33bc7608ae790a62a445734ec199de48a48948e750e8e1c5450688bb27a2214c5d18bcb176a2d845c78e891d8240cc5bc53d1909a21242d48bb716c6466c5a4531d97aa16a45f151359f622762573c85315cd3b064bd8a171a0225dc50486cb04624be410093d109e2425a573d1291cea1d1c506922925722b9c5dd8bb5176e09542d486cb22492b9e9148e750e8e283445d8ae716ce2e545e58ba909ba3b047d885db013619245f24ae7a45239d43a38ae7171e2de45d195ef16c12b9e5068e750e8e44a49148ae709ba1b2c95c92f916c62d6c5ae8b590b5210c4b3783e3134a213c2ed896b12fa2d9489a931c95cf284c694979b0b522dec5738b90af37285c36592b912814e6e6cb8649273644ca914c8bb2452365abccc08b01122022bc7cba5086a2e4273ad78f11765e644418e750b7502f605e8082af335e3cbcbc7bd1d2d5e5622c849caf272e7c1938b88a99f1114a67578f917621fc328978eaf23542c1a8578f917621fc440817d00d20aec324978ea047408c5ec578f9176588298ed2b918d24c72894c8bb225128363da874111762832bc6c40f239e0f7405c816d13e9270e2b2827b12ba270c03d867122795e2e0e688cd09411f2e2aa82c11e061f143e55789857a3a52bc3c31508ae127abc2cb690f062d9abc1c4cf0df95d362aa922f2e99078e36b89d903c61c3a6dec6491b795e063e98ea29ac3358437e577f918a221abbec57b24155dee9138c63245e470aaccc8bd2b315de60d58694aeef22f48e1977308422bfabbac851180d35866b08884aee7220444187c11d29033e0678082940b1a1c50257718cd62252b8bce431bdd54cea99888eacaf1e8c7dd540ba69a43628b3ce43111928163448012885b231cb2740d1978a2e7c19386dd0ea2593c0688b71085a1de4b2b87a322d21ebc60683eb252e29844b78a050b764c345f788d52eb617a45ab4a05817e035c8b38340885b034419a86f509a22814606976f0c7e3e2c21690d8940b1bdc0f980d116e22e7ca058b572eb62ecc1c18fc90c4616ec06b80cd1409502e5cf83eb0dee07cc0688b712c9e2f14193833507120cfc4b88d012116231c4658c071ae22eca068d40b0dea1bdc26884cf042e0834034808301a25c5c2dd540b978a2e7c36e87510ef2595c606929714c230344298bd528162ecc2f1975b16ad5dbe37a86f72a16297c905857b0ee145562ca91549fe72ecc1fa87790f4645a46038c3314ce23cc7f9842f1d8e05bc797576d8fea1fdc00952f5a5ea3fe2730ce6110d9535e38b87db29ae2042534c08b14d15dae5778e3d17495da646f84c518a95d9e19691251ef14db69b68c0aaecb1dc42bd87749f133e246bc57638356004abb0d0ef07b15d7e2a885bcaebb035c0be85baa4534d3445d865124515d6e7e69082ae2f192c8414a058b6e41ac26891692e2e2812baccc3f1c7e1514b7890d0aeaf0c945c15755977e2f0c2528bbaaea70f741eb81a308cd5d463ec920c88b7117422d8012ae9f1974717574d87b228f4ba5c17100d1) (ReplayFast.packedGroup 6 0x1f6421d9635174e45a432587af1b1e3b1cb8c52bbad5228fc95d907316ea2d7497ac32506e25a9a95dca3f25762abc5788b2d061e2e0c5b595970462397a95dca3f2cde007c908cc3314b6330c88e5111ad823032830c64b2e31362e6c58b4306fa2d7209cc8510271283610981f08d6b19ac233c43b174504e63d68a0d247a45a409c921107b104e650690610f5a48f4888885322d229a495d82910ed6119c0d3813901061ad437984eb09794aee3d68a0d247a45a41ee921182e2548a888c29304263b1ca3b9752a0c34f248b4502f96ca19745b14a0da2d22834a8e86f315e528368b487ad141a48e43799110941b597c429916906da0e749e18a0c9d6359ec70093b4941b1eac3d191530c26421c5378979242259f42ed825493eb27d43d7952f22d127d6817916913ea591c75849f581e21eac3d1902f13ea1de45068c05180e300c5cc8b83252e296c4298cc3280a54d2506d1692c8e03c43d587a3205e27d43d78779265216dcb688e670cae2bac4298ad52a6a29bc4bc8a0d20c248eeaae9544941b28345c651bf888a53c2830c7d9186e29b45388ce9146a4a5cac4925b16ed40be8b48803205e52fca65503fa94a4bd20a0c1410105033e91d80cf069d15762ae8710a05f1ebca5287ad0cf25402401d169100640bc06d8aa090071ebc3d68803154140be3d794a522d2186c32b8679297e2a848b48173017e1ebca5295dd13ea03c43d687ab0f461de4b9c85a50d92232c56a902f170e2dd49618b72a05f54d41928613245229bcae689792a892b560688b8893eb45a40a187af2652187c3b583dd27b634120bdc17b1d2e18fc06982b313e922c62aa849b093205dc15e8068861f2cb45788aaf13da2e0c14a8ad5175a0dbc4588bdd01e2591c6039319205e04547338bf3061e1b2c7058c3f1c564354602502f93da2e0c56a8bad11622f7481780f12632301c1b78b2d15e22abc81f8c0511aa397c433823107562daa81fc8b117ba591c0788295010a18fcbac502f81e2301c5968af1155e2a8405f8699180a308645e96c6916327b45c18ad5175a0dbc1928b2d15e22abc610902f17d222c46038853179e16a4335887729ee29bc5b589792b324cec602502fa05e2efa610cc212ee940be2ed903e9d1713742d486d3223e596a611c6c30d921a1c2d24c2195aa27b45d6843b11122e0c1b7832510a62f3c2d4866b23c253dc5368b6b0e8a3e145f94ad5977e214c5e78ad51f9a3a2a56ac853179e308414a84bf177e308c5ee81151cce1de45f987c315aa319e3e792ba9847214c5e789ed170630844288c07052a0c945df85a918461b2c5f98745009e3a2c1b0c85307520d82611c715177e214c5e784dd1b0227643e7825d14264d8497c874516d530864288c0707520a544f68b83064a2efc45f88531f2e319c4338bcf17f609745ee87150b52418214acbbf052a30144298bcf184616da400c3e125d90a567eb885105290d860e696992e6e200214acaf113da2e0c5578b2d180e1a645d685b70c46214c1b08b6b06e2013c1928bbf2bca0a547e39699237e20021b0cbbf0b6e2bcc2de8623017e3084429902f06c23012817cbcf184719247454c218e8a5a349c686f486c327b45c183612d162eb24f6c0d90b7a2a444f680d907464a6c7cc8c21042a020c265975d00d127b600c801b2d9e27b492882190aa2308a548c0d90746013c9938c1f10a62a442688f99261e0d42358d02f14dd0d861d486b127f21d2c1b080d7038e16ec091817d04c2217c25053f9977e3f344298294a6c34344aea46b190a2301c1d48bf30d962efc38d88bf10a63e5cb638bcf04ba4d845ee975719fd0d863a583a906c20364aad975f24a10d866028851180e2fcc3658bbf0e362e0c192885310be2f3c26e966717d207343588bdd0cd616a492a89d913c2284c2e9836127f11ac61878635283e577435856678bb62efa56ac11515aa483ab1ac6272e9d575656a920f0edd568e19286cb06e21c747f3558f8e3a08c44a68977142629b412681932672159ca16513184620dc438e9130ab1704c462b4e5f9cbe4852ab4c6cb23c24954537832f066225e46fe83692b4634d2857c377064a42baa7bcc07263221dca6ace0118d1317e780841118be3a5c43f4f019106194c780542b810a18fc7c580d725d942be1008ef4a0af0c9410090509a83350419f4ef5a1aa0fd477a4f458bbe2f3a64dc9a7135a255448488dd00b6326c32f85b121f50c3e187874a9c7b03c44298e3d2b0135be1878747118e219c1d583a11add3a4682b8bee9c7b03c42ed9524987b0e8406c9251296650ac1a8446395462c845728bc92baa2df4aa18a12861f02143e1830f0e2a04540788085283e508c23188532751118ea388fb1187a097492f9754861f0c3c1d583a108c635be550941f0c6a5352231c08501e20c3c1d092d507565ab41d394712846214c46a8f832752039c23196c92c9d0c3e187885301e202149d4942328e230f4654c5db2ea930f66008ca9180d118e1fa8e3d08c50c3e1878aa1283e18d44339455277e02e461e958f282a599c2658082987b214ca0f8635010a03c446593a9097e51c496a8325187a434430b86571a1630046038bf9178a1f4495d4d0bad22562c7674c3da8e23ec46068bff17ee3014a5c871727da35bc2e68e0c861f03c40428c3d283e214c9d484bf28e2))) (q (q (ReplayFast.packedGroup 6 0x2a44b6f525fa4be2f2aa52d67516fd5126a24978506fa513e5a78783169951265b7837d16a9511e50288a6833f1f340cf95d2a8730714bca5405a79e541c50247919b421e4410186eaa7f302ac84051c59a9a1fb48e241d39182074a9fbcb7319c62e6c95c837515114f9e1ba832503254e363f68cb89dd70c941ba83fd1dd633b29b2c43b00654c9e338843f11214c3e3658a0919d22764903833710dd4bce0e688cd1a1d170698685c09caf1bdc9f4821b04264182689c73b1cad19ce3398d12a4231c8c84ecc6910963822790c2fd2edd338e790909d1e422d6c6718b9916e621445cf922717164bcc5a08b8d0bc64842979cf21264e4e345c952278fb24c3a671c85119c62dcc790909d90a62e3c5c68a9127ed338e00b8b9d19c61d047908b5b046242744298b8f25224f9a84ecb9f151e2c345698b8b0c26397a790d2111e420e8495c8b7307562d041d38b8b213a2e644288b9f0c261f64a99509d96822e2c5478b0d15a6005c5ce8015289d3c864298b8f1e422e349798b93119642749fb4f219e42338e4288ce29e033c049b29226a7cf2d042f18b8ca7933c8c9c6c04f06c14dbe72892b3ab4625da671c853171e338c00b8b9d173e2a3c5868ad3264e2e4c46392b30e8e3c8cb57886717162d041d0801516e54ace5ca8b5b0e3a214c5c786cb171a13742f192f91682284c50d8a911412254c5b992b3226214043734ce3973e2e64a238b9d26de2e443ec8fef117a2e4c069967119c6214c5a085df171d4dbea238b9d173e2e643ec8b950e2e4dbc5c9865d271a223445f8f9714e22e5c51a877b1ba62e329c6cb9f288e2e749b78b9317321f644299671171e4e342ef8b40a6df192445e91330b6e220c43f817905864dba9dac8bd0c9216dc441973b10fd4e3684e8b93264f214c5c792f38bb62e3284ecce317225abc5cc8851173e1f6484e8b9d2b325c74429874514de37f4a1c509d90d25abc5ce8b9917162a3c5868ad310a22e7ca2387d92e3a214cb2f8a6f171e2dcc4bc85a92675338e5478b0d15a603c461e8b9f16e64bcc5c58115173a338c55080bf0d31338e5b98b9d173e2e2c5478b0d15a62e4c4298b8f0d32198c05f909d19c50456b238085285618fc6c38f8b2c2a30fc8b181152c7a4342979c0f101a63c8c5ce94470e8a214c7e694488e0f212c38383668ae71694045857325e54c3e1c1832508765a9a04dc7f30136193c74a916d18c54bee0bc8c3e9d8751ec76190d8a5eb18fc9f394cca57715ac1678908a423214c5c75177a05a12741778012a2cf21545cf51559026205439b804a98af46a4b268c569d4b10fc75250e78fc242c621e888ea157416437286e303f65da2843d16927d140c60c7819529bd40be94b8ff39cb6312a7efc7d12d553f2e19688e311be24349e597329f7344cc32480d720d62bfc9c496f701993e6e2dd906b019931f60758c7c9cbf0dbc72f410186fa04027cac88910ed175e42585d69f071b2ca6b4e8d81e2599271fc3352dc5368e0788e3e98f30e0c7cd4b3386de40c256ac32d21cd291e3938c7891ab1b4cba045158a2a30720a7c7171665034e7ca80848107034c041413f827e020a0a2c145010503260648082819b033404140cb8196020a0a5c14b010502e605c80828147028c041401b8036053a00cc019029d09be613885d0e4e2daa09cce431ba5011642982fd0e8a27d43d791690f561e8c02280d7075621442dd937f10ce3dec46a94010c461de4bad886d14b6330ca9a9087085e5d32022c2fd0e8a04e44fa87af22d21eb43d587a30ef20114746864b20c216ec51b885102f2580c9fd8da315a903465db85db178d011617e804d0e8a04e44fa91690f561e8c3bc8af30de601141d392fb10a2219c135826f1ef6124c24693fb1d8e0344a9a8a6d19d2291a022c0451edf2ee45a585e3179101163d187ab13ea04e417e87450ef221447c188d51ef6219c022887714da33a44368ed11ede5cba6d1cda316f22f3c5d1843b2421368e6d1866b1edf5dac5bd4da390ee29b46748da30bc62ddc6198ba09b472cfc6198b429b1f0c3c5a84a959fbe2d8a17ecd8f22d21eb43d18e8d05fa21443d581390f462a546068b8716de28ac97a4a9590a21eac3d1961305fa363c23589f502721de48458da31ede22445378a6d14e225e46748a35152a2df45b283251f952a567688bdd152a2eda7b7c9f52155368e7dc8c0c85fb363c42887ab13ea04e48b481550f5a1e8c3bc96131d1a0bf4a7795df148e298c52d8a35198654d40ca888b205e11146d1904b151e2b4c7b78b9285fb1e8c3d691691b1e3a342358851027227d40aa87ab0ef20bf2746c8cb0c962c9e0e58b2685fb584c17e8c05181a2f845158bc31d1a2fb217ec3b72c263ee417e8b8316f6417c5bb8b7d1d1b19748b38dd285fb584c17e8b6516d63fcc5af42fdac260bf44298e8c85fb42c45eb8ae515462c845dc87d9089611348aa862b05fa3154617904f1bfe5c8a17ec2fd07f645da8aac44b10da03dc7178a630b22444c51a904b18a942c67f98bb70fb258d27f9cff30c4e176c8584ff38b2a1f6407b4fb9980e2e245b88bc51ec245545f74d8f8f56214409c87af22d21e8c3bc961325764c64309939d2222363c5b88bb3070630cc7f98a63146a41847dc4d8f8f5621443bc87a313ea04e4b0992bb2222184c98c842f2e4a) (ReplayFast.packedGroup 6 0x301cb33908313ce2fe43668cdb181a1f0c79588530e2e3abc5b8872f1c1232bc509942914124c74931945303e63cb46714eafa1063cac4298eaf1196327c8b74eafa1063cac9e189e719b630346008c0717f21decad5886d1dce5b2c31183e100d216dc2dd94150996020a397ccdb181a2ecc60389e718023b9c1fb8bf90ef621b40b486cd21061a7459c8abb15fa599c5b88eaf0e5e28cc5188e2b1442498c9918c9103f23684848850f0bf2237419889c69e57279c66d87c321062e246068c0718023d745d988cb2c9e50a438a832517f21b34b33885317aa4c746c08bc499b7279c8418cdb153b192445e93b50b6e3cac54e4cdba10632c632488bd0b6e449c8e185531569279e8418cdb2eee420c66d88bd1712593c3a28cb1276a279a66dd0831802301c606949917123d745d988cb2c9e5ce43a28cdb10a64c72a4cd3bd2106597c9c49655082a086ca4c567d87ba338a260c4c10a81295e52b8de0a3df2f743e98bda9e8b363c7a28be881cb03948f75667acce214491a567b8fa22ef2b33c25d2ee9008645e8020ac772fbc82a8c36993332642894c7198e248c430d861f0af2004a638c14918e158b6046962cac631f4c8ba50f187f643c48a056298bc22efa682c351043634141a742cf9022206415282cf11c157be063800b2c5157962898604abbf1f7c3378dceab9b4944609552389ba2e82686cd0d244b3a5c20f95229a1b343457f80db08424892686d5df2b9a3432aefc5bf2b9b1344a6355239d2e086c1a98e970436194c57f85b50df9358691595231d2e21e410d8d60aa47352ca918afea983189ca60509596b2416c5c28727167e2dd4b37946f170a57345248cc316ea2e14aef8657212a35e45c455df970a294450b8a49188e579406f87270462577c1b1884b2e8a1c3aaf2c23106d2577e42a939ca12b1a0c84a55cd8bca2de282dcb3f16ee178c82d559794de23bca37401f96b222245c18723003d562638e8231267255a200fcb752cde007aa66d1112d5152fe43b8a6f12f20d9c1b2843b2cfd4f1e3168900912f2f345b086d3112e1df49e393b08fbb1f74b1d54a580d24c3435f854b0b6d4a361f083eb07ae338a793c2ef1e4d07fe1f284310d960cb41188c69251a25dc4bd93d11412260c6808bc7176a2c6456f8b4724460f242d785b1008e04ac0ff53078f1a49da6ebc3e514c2299c4bc88f3260e11cc1808dd7167932165bb8b3f190a2d62a34c1c50025513e5f8913717e550361b8837d167d4a3611895eea4bf00b45ba4ff39fe6394a721ce43241945665308a6f1de223fa777cfb12a322eec5fc925f17c938f643684bf22b134e64d39078994711ec17988428f071e0ca664c7f887e3bba4fecc7f1a4120261fc863119d91e0e404963110d234e4b6f96f51c9621a469c96df0bda513c2f394bf281a3d1c4049631194629244778783198601ac038843f00662244a52867113f91e0e404963110d234e4b6f940d1e8e292466190b12dea3ec45288a17271a4a345258ce91c7a170caef878300a20fe4438862d0c62244ca10540d90d234e4af296de85b31c3c16c870aa4bb10fcb4750b18fde42c271ec8691a72599cb6f4d43a4ba21c20ffc1ff049d34e6acb88091f6221a426e8d392e5203c47a3940d1a8629bc6fe92f92f0a35bca5f85df1c7a513c78594689a872024b18886901e23d1c6bd8891297e195c6a14d3990d213747d88d392f0a4be450b8a712b1134e62ed94bf1a725abcae65589ab122024a0691e0901321a440496df2b2e21a440496df1a723c8cbc294cd2cf652947d884dd0bc64be4a278a132b4651a2b3dd4cd1a7221a440496df10a6535ca2495cd8bc6513aa24d2910e8e2a42910c3250402568cac7480990125734a5f4ef78f163b248f18e0f1bb52026a6688090bda513a452c62d1ded202669c88cd039a2024b3a899f00ce0c6c31196f52442512451d83e126e622946765449adea216469c877910d251243a68ced107e56641f082ef093948864348d39119a20244cf96f5279e167c311967506360734b0c801308b250e468783e1289233b2404c1cd1a72233442c87791012281418a84571a1e59c2404c7791a7223340e688090cae21644348f47244251246e787cf2cf61b247ee930cacf723342d0859f0e9a013c41f831b062a01a400981a9039148864348f470ef234e446681cd1012195c18e8d0f283228ec21781ab1122004c537939511de168442e9373114b0dd4a5248098e2a4ccc9108d0f249615d417788a5101159d6986899eabcb1784af256718ff61d3441f56678bc2535ab32c59f1f65579642a94d693fb27f4b94482b8d8e0714466882b0b424372aefc7970f122fc2aeac1c3024157362f394cc9f6722dc7d95599907e3c54404559790a6535a910c71524424ccaaa2c853204551a642c9545075651a2aa2d78510d25b7caa2823107520e8ca52958917522c945538ae9281a397aac4c8511e8d551643496df28d334e443488511e8e551446396af2792219c38a9468aa8b214ca6b94bf0bb65332a99c31b261954be197970aaa0315342d154f784ea36b2a5fd4f717c91e0e3c18bf10f325a123c1c78b0f065a0aa24d4bf2f0a51241bf96dea9ef1e0c5f354d7979a1e0c5e55449a9ae2a44a2454d7a97e5e141b894a4a99b2ef43c18bbaa97f2dbca5f8371170d52fe5b7944906fe)) (q (ReplayFast.packedGroup 6 0x3ccc1a08cab1f7e2c1c4c18ce9167a2b2c5b18ead088a03048038c4b053e076c7d088dd0c56250c43a8797040d3cce19a940d211d27e61c18d2907d627e47998ba71ede2f9483d8e6d06e22d943a39291299141ee1008f2316c93dbe4fc83831e662e9c3a0929110a63dba799c9f919d24a5c3bc8f330e823fec83acce907d621c43118d29064e41ea799cce907d621c494b853f1df227e44058b0713060c9c3c187511e662a9c90d8445218d3cce67492970f061d441f588710a7e3be465d89f907062c1c29a8f33153e2e9448288e912ba247483a82011e462d8a83ac9831a520fac1938e6d068a0dccaf74f3399d24a5c3c183eb10e2188c694832720f633a494b83eb10e2188c29a87510a7e3be465d8b0713060c9c01381fb0dbe2414474895d125a573c092861b0cae11147d38c4b01663cca820c3732e563cd24fccb07130634a467483eb252e21c429f89f92b2214d46dc8be91b1e2abc65d8631120a23a44ae892d1d5a11141b98c4b1956433c799cdf100ea04da4fccce907d621c431192970ef234a419389f917ca01743a28a7f8dee07cc83d49f999d20fac44488710c464a5c3bc8d29064e0edc65d89f900ba1d1442980d120ea16fc26884cf14fe35c437b8f331e62481253fcce907d621c43118cbb10a603441938d29252e1de483a85bf13063ab409293be93f333a41f5888910e218c465d8b0713062a9c5f986ef1dce43d4881892712aa0fac1db95ad1d5a111453790a5189625e496c8235046e09f21c1c435130633a461989f90dba1e0c1c18327208250ec0928d990c46187c36e8a7e870733a46cc8c330ef2260c21a8c4b04e20e0c4fc86dd0f06188c3b887750fea2cce90585b693f333a4619838310160c9c4c18435218e366429f8b0728760574694836f1f7e2414513879b1956312c3ab894903b6081c120805b13f218ce6748d99130610d4a1d815d186614fc193805d13b21a742fd8632870733a46198d990a7e260c21a943b02ba0c9c8638b0707d634a46258dbb06820d141c18385004e076c6c78905186a4212583cb07162202546748d990c4616ec05f8b32ad172c642f18b00960f5a2c05f8b06ad17394c5988d2919d20fac1938341068a07ccb458b2d06e22c144288b39094a2c9494b87451ca95a2e4288b392d163c8c02e568ba7920dcc580567f92b2573aabcc5bb20eb02fcabc83449ca7394c31183751a5241d2729cce91ca559564288b389a4f1b7c69344ab895212aab27c53d0a7621d2ad5c62d19d9549e18a88cd039a5e2c24f922f272953560788635210552663a38c3d009a5beaa41d03d0af5364e6c98012a8a7052c1ee54158af62dc41c58c0aa77b0dfc5b8534ba9f623f430f53399e1e2bfa982c1fb0dcd45c61f495cea2df21343035153807e02f26b8cd712ac91a567fc86950c2d42164a48206a0a7179c2644f619ec221c460650238a3a1ec432195269def2d8c5bd83bb17213a7e00e8eb09b7f1e2477b4db5857e05e40344d71841a085c03481412a9131e644686b5111d319699c87ef087a3a7a52cd3a9204619ac2528be0926b2d445d68dc1179d1ad635a972491db265ca418a6091cf16ec2db80d7187e4d2a2bdc8530af63f62432c0d91a0915ee5e2857b1522414a2bdcbc516e200846038729002e30340278b89085a1d045fc820110a62f5426e930516ae0d846db8bb3142634a495143c5a46e201a010c80b0e5e00845fc83c511ce232c476886505fa24d452f915324821dc42bd880705de48dc52c8f2e926b00845fc908511cd23b643288e700422fe449a821321092196473802117f223b449a93bd1cae4e24432821b1a0a29ee37e84cf010524d6405872f00420bf45fc48ed90161cbc0108bf905fa00845fc917111da29ec405872f00422fe41e288e716e2232c5d9830117120e0c8b8893510a630340278c65017e5a2a632c3f507060c0463c8d99085e299c479847b035e048c08d8865017636d437b4935981a232c5d98b8907ea5e4c49a908494f7188c2678a3f819a16ea49ac1f30c264daa476c02117f2239c42f8ff691cf2f140108bf910a62f5426e880b0e5e0bf41e28c0d16e21cec027869d16722aec57e8231260a2d5c5488b892c9e0c94b9c8be3263a147c36a86d706c22ecc8a98301147e10bc21c843711ce5c8c3888c2f0f9e237c3b787711ee2028c14584b918c9239e1fa83711426286c674897d11e636642eb847b0c5a24d40df43c5917a3622010c80b0e5e1d445e28b710e76013c34e8abb15fa23b460688bd004229f4631977b19c62ecc1f08b89060208041c18a7b12e225ac6948c6d1a02311c4c0899b0d9e35c41268b5710a6184c5ea8dbf045208b423880df01d206bc08d88dd11ce05e4498895d0846555c14d815704fa0f12476c80b0f1a21a44298bd511da319e25f86dd0e5e2f14633936091db202c36e885317aa2f145b8873b0b6e188c26e88ec9ebb071486e4f59897e1b745e2829118ce5b32795c01700421cba758c7710eea15ec2934e439eb2201a6ebce43102d316e3bc87c30f9a4ea403182c1056e0b0c1a991651bae0f5cac1975307ba51dc53580890172316c00d4dd799c6454c75896c91bae49da757c0670aaa59e266dc88916f22dec9ce8b5929aa478265ac43b196a3d724f3c32513491cbe3978a611bfa3004603885317aa44dc5e2472f9802) (q (ReplayFast.packedGroup 6 0x20443892970a7e43d45838d29066a1ffc0be802703be09041c5908b21ae27ee34e909083bf1ffc0be8ce9252e1e341f5887121ea3b9c4c181de8fff33a41c192970ef21e341f588710c4634a41938bdf2af22fd20efc1df02ba55f452781db238e25620efc02719d24a5c3c683eb10e214fc87a8ee7160e260c19388e9120a10b4496894912ba27641038a4f0166076caec417d99d20fac43892970a7e43d47738b07130634a41938e6d068a0e34012816711d2241448e895d2bdd042e67483eb10e218b494b853f160e260c193908f03bd023e6f88c4a810334a41938ce9214627ec0be80810ffe3efc1f5887121ae2c1c94b853f19560ab402d8a2912021a74848810b15e22eb436d808f0f35042e67483eb02fa21c469490a301021ffc86b8b07064e3efc94b853f19560ab434e9091120a25744a488e9123a0d044c18ee72bde293c2fd89d90bda042c6938ba1250e2b22527c3eb064e0f24abe82d31be11ffe1f588710c460e1c1c695cd16851ff65d185e1174102061c1817d175e10c404041df885a2762040cce913f621a41c1817d01e24a5c601878d17ea0cd41db93a10ef2260c62582710ee21dd43fe920b294e02020bec3831ca6428c45c898319d20fac4348327076e077c42a920517fa0dcc5a9817d08ae541450287fd207a1de443a8623133d05f61b688b9066a073424f849b057610ac0be87ff140a1b0a3ffc31106e22db20efc855064e0e0c72980f1226a34a465580f10706394c5ef8bd10b520c9c4ec81df17fa27ec6018ab315ea2c1c4eb898319d20fac80387ff10ea0ab43c98e131f420f247a086068fff394c1c180f117be2f442d4832713b21b2c5fa8d2907d60d0405f90a311722f04599808d08ae1ffc527948c96670e0c8518623117228144cf94ca949f07349bf85bd2e06293a36dcb0719d20fac94b88710c5a1b6cb7e49fba14633a494b8779166627ec3a887831ec2412445a833506da3df418e87432cca20fc3fd801308b2479a36dc53f160e260c1f583270db6423c4ec4f6199d22ccc1f588710c46428c1c18d29064e405c45a836d06e62d4c0e6899f2f0e2812599cce9252e03c41c18b331ec23dbc5fe878b07062c1c4c183eb064e10c4625943b04f23f2a7b7cb3319d24a5c3bc87f31edd3d8659994c919d20fac43892970a7e202c5838d29064e0e1c4ec8fbf21ae43c490c911f24352ccea648ce907d621c494b853f0ef2428c45a80f1160e260c1938a9315ae2e944ec94d50db62eac3b882711666570c1e34b33864e0fac8518ce9252e1de4a6494d5160e21c429f8a9315ae03c45d289d90db62eac3b786230d0e2cca36dc6db0f163d82a6ac7f3223e2eaaa64c0f129922e942d488551745532642a90a30d3a03c41c194c919d20fac43892970a7e2c1c4c18d29064e0e1c6d28fbf21ae0ab484889010b522b7c84754c997be16a45e853ad8d962f2a12fc7fb140a1fe412f801298632bd45598c309f9728844c18af515662f7c804813102663e847e5878911a94e4645a88a7272254b2902c0f1226b2f7c5e885a9223d3dbe4c184311edd27ee0788383160e260c6948ce907d60c9c4fd92050f062f6c5768aab17e24eb443a8cab0c5618b41018901211e44d2902d0a3116a0e0c4c187f3207a2154a239205062a59c4a06c3a5299548163f988b52b62511c8b5978693f7428c45a83831a520fac19a89fb03e639b490293ad86ea2ff24fdd0a3116a27ec22c8457002628149c8d6650b3e497e24586c693f7428c45a925f2c3256c445387f913f6097e37b88b5038a097a92fd0a30d061a1c50287fb0dfa03c41c1920b0ede59145fe52058fe61dc452f91d98e86492a881c38315662bd45838983189650ec13b812b2b15428e0788ce907d621c48518bd707063dd485cc5e7176d428e078838319d20fac4388f7506ea0fac6748cbb15462b94438862d252e14fc58389831a520c9c6558341055a2414480895d1236423c4ec81df17723d842f695ee9ec3260c80487571ec1423e2fd8e1903b655f281ec42f1edf42e46254f619f420f32047cd2907d60c9c1c38da52432023a1c1c851070510b615693911a4d0e0e7b78a3f070633a41f5886917f215ec94b8f610f1a301c3a3842c9f771d1c81e88669edf28fc1c194d5076e16dc868961495c31344b104a7f98d208c48ec4a3f870634a467483eb064e21442bd8745252e21c43bc862314fd0e0e6948ce907d60c9c1c190a293f3363c2f18bbe870727e41c188cb1ede260c67483eb066a0db44338a3f088a0dcc6258d8f04e22b8494b94a10c461de43ba87710b6e50a4bbe4a3f91960db44338745009e0d8479943839ede0e0c6948ce907d60cd45d6929710e21e343bc8623175241ac7dd802d0e8a1bdc914820d147d3eee19a8cab03e61bdc3a2925e9edf27e41c18d2907d60c9c4638f6f1f762ea43a0886706da32ac1a081f3017e42127ddc9f907063dbc69483eb064e1b2c4ec8fbb16ba0dc45614fbb866a5abc429922917460d042d480bf15422e927b7c9f9160e260c69483eb064e3c8c9e48f3319560d040f980bf15423dbc561908517b2401c5748ead088a3eec62550858e824eb464b4fbb9a523c8c9e48f330682029c0ac81f7017e07cc7df8ce920da238c315895910ea1de43c48df105a20b541b1897914de22547dd8aa12a893dbe69483eb064e) (ReplayFast.packedGroup 6 0x33a41f5832717de32ec94b8871055a14fc474842d125a27641c4808f0016076c6164633810201c41c18c0b066a530c040810d00e2301c83a81f31a520fac1938341017e18cc5fc85bb0e861b7e3258c968c67020403883eb20ea07cc1c1810d180e34a419383410dbe029c05f88cd063a05f4583820303f618cc3cd8b57039a0e9497981df04ce34b40d3811c8f370e0c040807125c51b7e1f58327010204340388c070706260c1e4842f0dbd1d5e96e8b568c67090457e802714121c54020874317c62fe43198bc48dbf4bcc97e463391b6401c9118c4c82fb02040388383181634a467483eb066a21c4a6190d680e318cc0be8071066a3dfc824463399d20fac1c1807110e234a41208633294e435a319cce900e24a5c1f588710a7e41d41568027160e260c19388e9085a24b44ec8389089210d456b89b7011e002cae5438999d20fac43890751306312ca1d81db0bf6023a0becce9070601c494b83eb10e214fc83a82ad004e04345838983064e2ebc21a8c4b2876076c0ae890511d2289c4fb817d13b217ec04782410c6505f615686df0eae1e6a085c685002501c61c1810d00e22bd41c49075004e2c1c4c18ce907d64a5c43882ad0a7e05f42228c4b03b6042c12082010db7486c83a802719d24a5c1f588710a7e0ab45838081066a1b6c4fd908a821733a494b83eb10e214fc83a82ad004e2c1c480838315ea0c9c216810b011e27620bec383021a300c4c18d2907d621a41938335076e0554318815d21ae2fac1e4836d119a0734217956e80e334a467483eb10e201c41ba90d680e333a494b83eb10e214fc83a82ad004e2c1c4c1832711d22404482892d128e25740be805d048210b44ec8071136e023c00581db078e0f342248136811f41d46749297055a0fac438853f160e009c482895d1202251c474892d13060c9c1038db92b9e02cc09b8075031a023a038c00500e2001c5728207197636e4b80417da0ea009c674929707d621c429f82ad160e20741c48983064e0cd434e88cd039a05f4216904913b23df4687842f0ffe50ea40ec10d15e20eec4db881d021a0cd4674929707d621c429f9075055a009c5838d29064e42440b395a6903b04341dd8af1136e0e0c19a8ce9252e0fac438853f20ea0ab41c480fd004e2c1c4c18d29064e3be44748905123a257440e8db92bde569a40ecbdd0ef207cc5f980410ded0e2608683830712300c5788b51077626dc48a438999d20fac1c4881d00ba09045278b3319762b944db4b33969217ac5eb4a4f870633a494b877920ea07cc02086f719d24a5c3c187510be220741f588710a7e41d41568027160e260c694832706ea0d0486b88e9120a24744ae95ef122b33a494b83eb10e214fc83a82ad004e2c1c6948327071a3bb42f59090903b33a41c18389252e0fac438853f20ea009c0408b07064e2d4c7ba8beb0be23be440e842d13b241d40138ce9252e0fac438853f055a2c1c474892d0706260c19a83b71d5a02cc09b90a52062410240ec3350482422a1c4c383122a394c5a9881d07060fac674907503e608045fa8d29064e0e241a080bf219e3bb45838a4f15422f7c3158e5510e9293e57a802720da401c70f481d8706394c5a9837319d20fac1938b07070641d440e89151ca634a45a98eed219e0d044c18ead088a312c0ed829f149e36ec43a4a4f96da0c7457a88cd03e61de4925804d04d24aa40c08a4f0f2e1bdc5fa4a4f804e23a4480842d125a238c4ec85af026d05f683a8ce9252e0ab41f588710a7e009c0868b07130634a4ade8445071650ec86b921b0ffe05f248ac69d20ea009c0868b071a5233a41f583270e2a245494b88710a7e0ab452795bd088a0e2c86b885d243623bc6d54a4f8706293c56389b700822d224dbd07519d24a5c15683eb10e214fc0138b0702164f1a48ac715103a41d40138383160e260c6748a0907d60c9c57a8b5300822f7c48a8b6d0e862fd45e0820303f6401c36589d9244638647d089591202573c3168dc2922b0e0c83a804117be1c545838d2919d20fac19383891dda433c5998bc12c9e18ac02388750a7214cc70984db0cde1fb448a89b70a09384e1c19075008234a419383eb04022fd46748bdf160e0e2477690cf166618ac43a877903e61e245fe86fd241607f40138af503ee401c47189591306573c09888df1782011c38a88cd218a40146188c4b058e0b243f78271002609443b981c51296209466188951957195c3634b3395ea009c803906c903b23342cf881d0d3a2ccc1c18af50ab2022c83a8027021a2c1c67483eb252e21c43bc853f055a01045ef862d1f5a440c5fe921b2eda0804421831d16d92cce83a8027021a0e0c5838ce907d64a5c438853f055a01045278ac716921b6c316921b120208040854a4fa0ea33a494b82ad07d621c429f8715004e2c1c6948327071a3bb442e9091088a41ba40ec59f119a33a41f5929710e21de4311883d0b021afa0efc1cd03be5e2a3ffc5fb2121077e2cf8f15108a3c5c917881c82fb33a494b8983064e276422287571895043658389831a5233a41f58327252e21c477390f50a7e05f431681df1cda0d1401288e9120a24744ae810d2bdd077e0be898319d20fac040880b1dce43d443892970a7e2c1c3168027120a257452785fb1292188c694832713b2349c12083bb282a405a0becce907d6))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x174c428866b15f9034e069811581322bd2069c0f115fa0084069863513e22bc408a8021007249447e68acf15ae0dbc19296b093e32a8405f8635002e52ac57c836d022a49447e68acf15ae38546708b0a822b2b1c2f18ada81a7034c5724021807200ec38a802115d21b2c69a8a1314122b6c4f88ae31c16507c08a49f181322bd401d80390e2a00845748d351432272c01b85a90ba618ce3358851033d008656d8021022b176c572402181322bd43a08af10e8a1c5401c80370076214401087d90e2228644e5973915c616a433585d281a7176c56d40998bc22b6a04bc32f24c902560a080bc81271f8ca8184ad2d69023e149828b028a04ec28d806880df0224ba9406d91863e5a035cce3186e29bc5368979070648ea02ad07717a5014eb5e886c80a32c540288eed0bc62c62028cb01160e2cc4b2a8051160e2cc40498b05011e014c04c8b2d1e46231c5888633012a2c22029c051160e2cc40498b050756219cb298715012e2cb2028cb071662024c58283ab011e2cd4035806d00a601bc02880552e7a034c43396530e8a3472069cb0716623bb458c80d311962c842ed8b1481a72c1c5988093160a2c7461e8b092e7a2c4404ac08f166a0fd404a836f0876034c6dd8d4281a7023c59a83f506de590c6958b0a811f2c1c5988b25163a034c042863f011e2ce4580942b022a4d3443d8f8b11ce27c40664b399dda2c645838b31164a2c74042808f117a3caa592cb071662005c5968d0f1672026604b87211629025e7768b19012e02645924f2b8bbe2c82776cb07227d3476b4184a51659343e5838851166132f638f87d1197933e640f86c8997f1ed46668dbc98cf1a4cb3a4c4d8c8e404a594d2250b7e134455a8352961b1cac3bd8cbc960f319c5868b150e4a178458c8855167211145838d1d16212c1e5838b09088a3bb459687251a1e024c582839923fe3db442e8a49198630dc8f187cf16523d4c2a28c4d0b790b7e3a182de960f11147768b2d0e4a343c68e885d1622292c5838cf898cf319c2178cbf16222c543928d1d9a1e347265fcc6710b21144229845500262ce442b8eed165a41c459086810b3e4f3c58085ed1629319e65f8c669ddb343c04b80991dd9319e58a8c670bce2c8278bc4091a925d344404c67962a343c63385ed16021c9478b8b111a3b392c68e94e69e2f343c0498b0525e63c945964cbf9a1e024c58280970132319c21d8b11162a179c2f68b2116024bcc5968c1d0fb232fa776c7d90e3e32fe65f8c2698cf2ce442a8c669d1b04fc0344e13a6fe035c9c441e7874a079a6e1c8c508125c34ba688829a1f384c68783751611343e6e18d0f164138c631185551c62351272ac5a1119a5e1c22c8a0500261b142aa8fb29c3f1df4b694dd781b2375a6e1cdc31c270dec5884dd7a53608549bf4dc386da024c5828b150bda2c041ba8b09189a49449e186472ab533e66778b348127024c598872719f20dfc42e4cf981262cc41bf8a511a02024c59887271b85092e32e96488127214c58c824b165a1c8c58a8cf909ba025c049809910a22ce43ec91171bae28cc58e88b3283e12fc2824cf999f22c52592c7d91bad092e1258b1104822c540278cf910a60d84b45424b86ee092ca73843b2ca9092e04b8093133a26644a78cc31c261c7459288511672387c0f982310495387e035806d00a601bc02880552cae25b4b424e13929e370e04b80932b5d36ae7eb8342989b17b46264d0f8bd64ecc5804cf99642176c8444c679632178458a4c4d81b22c02616cae3241a2b7a599cd530605293e60694b919a1289eac98cf893ef01c41c58ff4936f020c2dd481d838a1af4bb694588fff0e646ac472f8e5e18b431589048e5f21c443683f90f2e241236dc31700d115ee0a18c70833f420c2bd86db0ffe301c0cf872f117a3034429885f17aa24545fc89b70f1a20745c449158dea1bdc268820d042e4184034472f8db6420c3ff872f033e301c5e2857b10a6520c5ea931d10ce1c843a28bf90d9626dc5c489e7064a296c6c087cf0ede1dc42f190d116ae16dc324930d181a0ad41588914936f2fe436587ff180e2f14390885317aa1b6c98e9083033e15ec8e18c0d0f1a27dc633832d0b6e2e7cb65930c8fff420c2bd88c71f75067e5e286db180e1ffc36e96bf10a62f5498e89b7033e2e224fdca0714b61b9443781f307c2503a0cfc7ff0d961b743bc90830af627dc1968b9f1e565b2c0cf49f7934a281c37285e303e646824dbc7ff0d961de4841857b103a279c1928a5b1c1a12fc2db85e30c924c349178b57181a0af448acc3514762eca40ec6cb210622f44658c0d176630cc530832522bd1ffe5fc87ff008a1cba3ffc57b0e8a207484146dba10615ec36d8bf90e8a1ffc401872f103b520ca5547ff8af6420c31a95650f37083410b97188db7420ca0f86350af61b746b790d12bba58547fc95f900262f547ac877924823a32167c2a5059e0c0c4af84271212144c094865f0c1118ce1d580d91f32494461e83898b7a5d74b9a417d9e46005c61e9647019a1094781806906320822047cc5f1fdd02063e287b92be101c61c1808100e2302c0478d2907d60c9ca0a834120ea2dc455295bd15fa009c0868b0719d24a5c438853f02ce1b6a047c081070601c46058335011e18ccaf59048811f05f4120808100e241d40138b071306) (ReplayFast.packedGroup 6 0x21bc67186230c6218bc1f0949d0b6e12fc86886e90d2a07cc01382ab011a3684ba982e504ce0c6414b81d72b6e37146fd4ae98bb62b962ef8b4495c737f42f18f0b16992b7e3c18851033e198c56d885315be3c8ca108a6f14da0c2c6748e3c95bf21444298eef0f063ec456f8ce315c6188c4368a6114b6330c5764ae38f0621440cf866310a62b94571942095cb1e0c428819f0cc63ec44298ae5112222342178aed14c221bc1f083d724863cb4a958af1140e32945744af180a200143c186e526a608048ac8b6895db067c6fe8ae9ac5e51ca572c78310a621440cf8ae394de40d41854adf90a2214c7778783033e198c7d88cf321164b0c5378a6d283638ac6fe8ce9073a2caca394adb95a62144a118853275232a40cf4ad78bc6363a569c017010a18fc6c390d11b46187c3d98a36959f00749074abf9ae2085c10697070c2a01a4b4e80bc83871bd426884cf144e1bdc463885110a65e6455f930d271216ec9ed817303852afe42882bf0572560c1eb84512b31289e75887710c6a5db451396f7207d06960d2976c94ff42ccb5d930d0b6d29de3a087c527d10e0e041945510a25d4ca3b83d684ab1ca46b341c3a8da1a6c3614177918e1d041d681a510a621440bb946d0d36070a0bbc6bd02ee3abcabf80688387231c3a083ad034a219c00b946d0d8e004c40f82e90dea1bdc428819f0c462b1c1b6804f10a61f3c98685b5057e046cac1916501be4ae467181c316de47743948a7e83870db466d838312ee0d920d2c04f06c2231c429801710a21f3c045979903862afc53b836d10c6069436386c3103e18d412a96570dea297c905877484ab005c428819f118e1b0c3118a5d10a62b2c56387cf04a92b2e028800515362de45b08ba32dae2f4a563c051000a2ddc5e18a9716be5b5c5d04a5d80a200145bf96b3154e2ea45b38f4d17ed09567858a1714e231e20d4c6cb16ea29745ae41a590ae013c1b081c3033e195c33f81ab0352069408d868d0c26338c44a8a6f12f237f4adf82551e423c2cacf4a778386231c0908a7710cd2afe0e188c7074656a40908a77904a06a436349f188064c7a4ddcbf50d9626ea4f2cf650b7526ee5cd8baf28962db2358c32d17350c866058b9b17ea1b2c7d342dd9822300c5fa8b6d18161f641188445261504562228f24821722dcbc340d3838203cc08e4073807e047201dc051000a260c1968c371e6a11147e29183032615ac7c6807b015e02b44ae89d91d5a0f3c150906480730b741904037878e0f3c0ad90a4806b106471a40098ef2141c3b940078d02042a002c00515be214c57a800515be2b8c01c8037000e2bc44f880d314360dd41bd838112fa2b3c56b8ac725b258cc5694007800e2b1c2f68ada800f001c3588ae4800f01cc0038009007200dc01a897b14a24b64569885d06da0dd41bd837f159e2b5c565840319ad00d60048039006a00ec6808a171a4234d43888aed15d21f3c3d18843107a0bcc3a18acb06fe0942039c009007200d401d85850b422b6c39281151a0226ec50b80730a0a348469a84bf15da2ba43d18c1f261a1bf456794e503e60dd41278aca822b00e401b897b14a24b645698e4b10ba2b5c1ba837f039a4d3c5678d5d159501ce3928035007626ec81a8504801300e401b800915ea01cc5678a7713ca2be45748abf11722bf44f88115143625f41bf8acb1d724b645694abf95ca29dc0398acf00122afc57a4af994ee01cc567800915ea2c044f28a77118a22e457c84a515f927964f28a7696032b9455fc5eb27662b1a53bc00915ea2b5c0028adf007200dc55f8a771492311c942843b15c7215457e4abf95ae0dec57a4a7780122bd4003885c80e701cc57e800510aa2b7a039c00915ea0dd403949f1807200ec38f957280e701cc56b811513cb2bc44668ae500122bd4358c5e715b504560048af501a700e401d871f0fb2432c613407380e62b9401d803900122bd41c38e8f15d238544bb897b12fa34a450b8a551a42392c9928aed0e2a2bc43d188c10dee2be404cc1f3254501ce01d803900122bd41c38e8f15d211ac444869d11a63854192897712f625e46948a1714de348404f8aed15c618fc761402198ba0a4c2144009a0c600160028afd10a20452002c099000a2bd4003c72515b5001601d803901a62b8c2d480370cd6174c4f28a171a42278c53789e113ae33a40398009000e001453b802115ca3934578801715f2189c30286070d623b4443887990f2e056c55f46b181a62b8c2d48037007619ac2e989e314de279450b802115ca3934578801715f200e469089e113ae33a453b82ae804300ec0698ae30b5200dc33585d313c629bc2e18c2d007600e40698ae30b5200dc33585d313ca285c6908aed013200843e787d915e218cc574871b15b518ce4638045286220f42cf920b0edd02660698ae30b52008401c8035006e29dc01d809915ea1ac457c86330ba627844f28ce913ae26ec50b8d350e1e1c4457486d30f9e2bb402286f5097e214457e87d915e20abc57288c7107a16142828ada855f01443138ed110e2181430382af0a66056c90d46b181322bd40698ae30b5200dc01d801715e21ac45808aed13e2388a358c01715e2034c57185a90b8600dc01d88bd11522bf47bd86b12ea12c0604c8af501a62b8c2d48021007200dc01d8c6f15d234d44f8ca191396)) (q (ReplayFast.packedGroup 6 0x1e42598c00500a246ca597c0512b112cb600292208fbb001402887dc965700140289158964b00140288c9a95cf01440028ae69643014400290aa963b014400292ba96330014ac74b1580a2001462b4b1180a200148574b09800a014472f4b0780a2001477a4b0580a255a24e1c00500a2270a0b2c05102c92c0600280512e25040e0028051020500ce028800500652bf6028800518f91a6600280510d312be6002805120f92bd6028933095e30144002954291ef014447b401580a2001400a4aed800a01447024adf80a256da56dc0512df92b4e02893d8959f00146e248e180a2238255fc0511f5d1e7e02880050f3d2af60288e4095730014028966295430014028933a94f300140288e7e87ff01441ff4a6b800a50b2513c00500a25552489c051000a244a4fdc051000a4dda4fac05123a126f602880052795264e00280511f4125d6028800521a92436002805123592426028910e920b01440028de4824f01440028126920700140288f809203001470c48ff800a487a475c0052225175e00285d691d30144002914491cb014489048e380a22af246fc00500a2455a46ec0511c1d236e002905890bf001402890c4900f01440028fac9007014484847cd800a43ca3b4c00500a23e32008c00500211a5600288e48cc7001446f461d800a01447f245d1800a238a2d3c00511b913ae0028051185d119e00280511219118e028800512110eae002805111d50e0e0028051120501ee002805100f50c2e02888e8856f0144482405b80a2016a14bc05112010a560288c5483e301446d041a580a240120b6c00511b503ee0028051132503be028800511fd02e60028051137902560288c7680d7214c428806b0c6a2a84a0f8095277e51540a480ef0ef228dc16182c1056e0f5c0b6973920d6442c05c80fb03e105b6a0f84bf033e35bc1759637029653ec82286571afe1144b28942081df214c035941f0c6a02549df84bf15423084428819f2852442c0778d6f21a235fc30b8657284250f45378783061503be0b6906b27125bdc05c409580d6507c31a809501de06948688da2834b03bc03580950c6a5774a0f8c2110a2154c3e682c3034a201c3b482ef271658520d2c06b012a30840779361283d03e642888530aa601a416182c1069a0db41ce8c5a81df01ac04a86352bba507c5508851033e200cb9c84d1122a559472b804f14be36d43b88807246e338c95c802d2b3a0d8400f4095a83e18d404a88032e7241ac2689657122a395c52f8a26812b0254b57874729560e8489d4095a83e0254b2381a521650256a0f8635227643449e18ff92eda3d4a042cb67094a2daa035c85300d60254042829701de1de43dc82c3056e0b04a0080f9069a0d4c431839d2d1a133c1c140f9acce21440cf8853288a03e41ee8ce3186e28fc53640f990a62144a22819f024a03e48df8ce281f3214c42894452cce067c1eb842f19fa188c87e8851033e214c6888b2314de37f44bc966719fa188c5178325061e16ec83580b92c6e089c1b580f918a650bc69087210ba22ed207cc5a70e422ef2077c297012a0214035885310a2067cab281f3042e086c15982bf0756188c07786f50e82599ca269445280216f41ee83d7064a02fc877842f052a344467e896b0efa0d0c1b88b6881df0eac14b806b2aca085c02782bf04220acc15c821b00ce02544298851033e399c26785b508c60f7405e8ce308ce588443080ef1e9e4adc07c40ef90a603bc948925288cf00b4a22446380d6133c14b9565042e084410d8851029657821d5c29700d6559410880950b6e4efc26780b90b750a5e04a806b265216dc9df84d129f105f626886f324710256035885313ea55940be9329165e477c34a851d00d20a5c06d8213012a0504b839548852f214c03589f502fa4ca48ef86950a3a2cbcab28abf00d2214410e95e12a52050cbbc8f2e82fb01ac4fa956510a2085c10d82b304220afc62794532bc101ae429885115b60a5c1d587f509d601ac03387a90b4605f434a94670eea45e4671950b05ca0ad4158846321160d4c2da8a790105118e3a3884710c2099a0becadb052e0eacbb687cf15a621440cf88530eda05f40a483df07ba10bc0d583e10c36188c6a28bd3280e2fdc5e1888d041f37fc785417d852e0eac3b690d10a4a2b6c03580670fee1f3c569885310a2067c6718445186e29b467485b70b7a188c107908b1e4605f4ab38974841f020c10781f1047a0e84a4c406b95b60a5c1d5976d0f9e2b4c4298851033e4ca47fc851d21a21db42dd806920fe42b406b93db0cae338c0358f3516f22ddc5718a6e87570a5c56d88530756118c99484670d2a185c3b78efb159e3d42233c29715b6118c9ea90d115e5118e3d48a6b0ee2393c158884310be21021d5d28b2d762ae49ea8143204231c214bcad310a621440cf8fb107560a5c5f68bb917ca3a445f384dd0e363c2ca818463142610ec7f6839d174d0eae56d8ad310a621440cf8bcd17962f4c5da95810e360eac32b861d142629b42c1888f1e46119a1d5c85317962ed438d8ad317a6535c4289581179a3ec456d819f22523b241188a6d19862d846748a210c3a3c8c4fd8db92d563cc41f094a304e25d4a14bcad32cb201440028851033e198c7d88adb10a61e0c56f87151afe0904791942114de29b47158ce915d230f41d590e510da) (ReplayFast.packedGroup 6 0x7c428806b033e214c04b826116ea2d0c33585a9064a495c4e3842f0c2627cc70d915a812f005c82d843b064a025c92a9726812f10ec52680f880ab005c428819f10a62f2c5e98b79168e0dcc02a8ba3087605f452683f501fe350a02ac37310a62144405819f08d63c8c5968b608053007c428806b033e214c2db85bb097e02fc014805517962e8c5bc93c91e462d1c5b0823104021c74080909680ab214c428819f00d6007c2dd80bf00520154b5793c9175235fc04b8ba080ab214c428819f00d6007c2dd80bf005209842d490ef00aa2dd45d4922916860c9436580e706ba213a02ac5bb21de214c428819f00d6007c2db80bf0052098446380551e46476c2d48f33064a0da40738b3d169a0804365901886d30c941ae89e9109e174c36584dd17750d761928851033e333c4be834106ca3f141f0842f07b2338a130c01f00d6214c5ec8ba516f64f247918f332e4e2d8c118936e80ab195c33586c30d7e2e940e681cb0b4236a2014c01702fa00a402a866b153e1a645bd417d95362f4c34c8b78805310ec01488912d8a29bc5bd89e30b52174c26e8b7681f32fdc5f08b870d9616a419291251b5d00a6073885911e210ec00b889114de37f4014869916f650fc59f92552d5e0f42014cbf717c22e1c36585a92561007e0358851033e214c42c8261003e05f49d4835d2d9221dc21d8a6d19d200a496a8369064a5b141b7862311e216ec05f8af901f100a6428817d033e214c00f93a900524944b5685e32ea900a628c802904c221440be819f10a601ac00f835d10ee29b46748a6f12f25b249d48623261a16d437d96ad1b82338c35a96cb2c211bee6eb8a908d6b01ac428819f091e4b5c766878314d2482ca33451980520984428817d033e214c035801f06ba21dc5368ce914de25e4b6493a90b6e16f4311930d06d20364b568dc119c65b2c205961125ae1e0c255c28b074f48dcba9436988764b541928d9901f32fdc5f086cb24a900a6130885102fa067c429806b003e0d7443b8a71146a29bc6fe897914da5b2421d93a90ef25a1c1b082c1058603e431183a725aa0da41928e251a1600a42558d8f17ee3e0c55e43a7833e5b24a0792d72c2103e600f817d2d0e0d8416182c10ef2214c428819f00d60d749d482610b6e12fc1b49251281e03e21b4c19f10ee29bc4bc8e2b2d9210ec96a8e251a16363c7238bf686c34c34187d5d300d105f600f9133117a32c4324887f11064bec54e401f803e44cc45e86492ee6226c43f401f84c201ac428819f10a6007c3a2965f122a1de402296670a3231e200fc26110a201ac0cf88532c26007c5e78ba316c21f6421d8377046231e47018a6f1096285200fd61304c22144035819f10a60d840be801f299a07a418787d918f229bc4bc8dfd1d960da411b823116ba2a1c4fa8ab886d34a54a91871083d3584c428806b033e214c7608a1d0eb505f6130885100d6067c9e18a911a0a4e246c5806703d2086c267817d247e0d340418ce30c260ad4506832d1d62089cb338e0286c3584c130885100d6067c429886110c60d849e195a9210e3b04b338a1d0e5d0d86431886106da584c428806b033e214c00f83ad299a0c9418787d918f229bc4b789791bfa3efc834836108761ad45d08b5d297e1374b918afc86c31f641928a9518d2380c92a89f516b909869da826106da218c1ce83a707520d844298851033e0da43ec89f9179d0da64298851033e01ac76082312c264fec3978a1d176a2d1ca6d8b79008e0c94701842f06d207cc52f824f251a586c4a643698df61bdc2688045147a1f221b0c261074e4ed4428819f06c22d9c5b584a516dd0d8613093b5073a214496a836d10a64ea41d496ad01ce0c940358851033e08c41b3897712f2568c5378bd92ea22fca130c361276a232c433885100d6214c0cf835d0e96090413043619196219c4298745009e0d84760885310a201ac9da88cb10ce1c543a2819f06d2013c1b093fb0eb6296450e966b0dda2f3c44b93890b7a09c40f482c321de0f74a6d436986d2090446588670e960da412088cb008a013c1b08a5990ce1c540358851033e214c118875b143a2a6c5e38bcf176a2d1c33887d906fa011c56b8a590e1a3b2c4258e03085e112c2228b0119c603843838d2312f607cc68086fd04a21344618c2f3269e126252cc851033e286c50b895312fa29c41278251162e223c0f982f319c610bc52c4ad7846221440cf87111d42286c217844512a6338c127825103e60bcc52cc6fd266e126250ec66b176e178c5a4475b90a2067c429872f0fb23a02397c231111a29bc4bc8dfd0e1a3b2c388884b0e5e2a6c5da8b4706fa380c8d2870708960384580472f846213745a285cb14390da6429836916c2013c5af85e306c22cf21b4c8cb10ce214403593b5033e214c3a2826106bb4ea43358a5917b90986428819f11964ed443387452eaa214c9d482610fb22b5a130c851033e232c9da88670e8a5d5442993a909ba01ac38a8369111a29bc536896f13c637f45718ce91ace1c446eb830f039a0d84424943f04c2174c87a84a101d20d741f0816d22810da602a8a2b23ba1d6c66841a981ce0df41b4409789ba06a2002c005012d0146028872e859f001402882ce985f0144618442d80a210b2616c051243530860288f86967300140289364966b01446df479180a2))) (q (q (ReplayFast.packedGroup 6 0x214c0358f7b064a067c2d48fa3177213742e989e113c633a469489d713b229bc436887121e21814ba8853307fa30b2022c1e9020203442d4832510a201ac00b80150c463d2431385bb0b6e2d2c06b84bf049e2f94022906b09a23ac4066828900d1093e36e86cb28462694791907b140e425c5b241e9802a093a068c06b002a2f5c42980d08203021c00a8017073a04045f685df03862d52080c015020207a4127c5df0bc62ee20f4c01710a20e740cf81c32d26597c0f441c3a4a258cc06c975f262505b62e88466820300540808bb90bc651245a541018bb6177ca248b44810f0054a214017802e0cb46718087064a214c00a9444802f005c080885110a601ac00a8f7b033e3e54537897902da021c0e1824f2e622f22127ca6f0352005c4bc808719c6214c0e1893514ea23cc5388a3510a2067c3ec824f0e42374c17e85db0ef22d1c442837907c2142217eca6f244a2b8cb04424f95ca2ed20e1c3a324a23ef443e97088353214c1278ba282db005c080885110a601ac00a8f7b033e3e5453a88f314e228d453689d714de25e44b788690352271c0b68a9b17922f1c5d18bcf16f2401c36b86cb0fb210ec94a836f0dfe472c0be8bb51ba61e7c29986250c0905b64288015033e05b421d824f174d05b6428885300d600547bd819f1f2a29bc0d489c714ea23cc4bc896f1e8a070c5518b7d174e5c6c15c8e2506de489c0748917239605b470e834307e6031a0e1c851002a214c0358f7b033e216486081c311e25b1454941c3938e25e44b78851002a214c0358f7b03860ae64f189790dae1b542d380e904c3582c2e941c383860dbc12741c39c4a0d9407481c3049f176c5d041c3922e472c0be80c7068631a40b641a99f2a29d44798a73140629bc4bc896f14da07fc0d485a9174a5c942e28dae83532a6c5e48bc717462f3c80385b108764a546d7836f0fb208d48e585a70d2a24940be81f10b2618946978f4b036603b20bec3f32db5040600b885110a601ac00a8f7b033e22fc0d4817d26ba0404b33889514de29b45388e2b1bfa288451a8f4503862a6c5e48bc7179636145e690070b623b2c9f6877b25de169c6e98d3883873d14b338849038616a45eb8bdb0bb61c5c3bd8f3722ea557c0b541ff96f216a45bd41c3a89e2eea0bec1a9002e05f49ae9666835322fc428819f085e111478b8ce282fb2144429806b002a3dec0cf92c902fa4d747d8417d917e040608081778ca23a5c66687c1110104069d1887e81f33294623909c81cf27cc5308a6f0c0e181479a8af4812f0dbc4ba8979154100a62d381f0803f118c0f8401580d6007c46380150e8200a404b80e72d5e020470986f50dee5bdc26782b9019a20fc0bb85ba81cf025c014801f002a1d04a55836d118e005c0358851033e214c02683ad122a01143e2864b0b761e6c0bc81730d9220c42cf88350cae1a6c1348e7b044e338c3099531298a25dc51f9694812f00a400f885327925a54429885100d6005400f93c91e46005c9fd80e71d821d04a55836d033e0c94634897712f625e451f8a1714de338c04b80f9176a2edca92977081cf214c428819f00d600a400f93c91e46111467180970202039c50d80f9176a2ef49e886d3109d03e607c8b612cee2f32080c3252d29039e00f8f2310a2067c2228ce3012e4f24014885301ce2e043698c8481cf25f44a9801f1e464f2400a874129560db44298101176a2d145af80e72e29040600f8f2310a2067c2228ce3012e10bc46393c9002a1d04a55836d00d6214c07c8b4716c2011c1188729049e09440f982f3210a480c64b40f9a7a21374b0085e30a3e1b4c5a740978052007c00a874100d618cc17e965714be070a014c015003e4f0c53b4015803e005404b88c7193e01ac4298029195e0e7438a80f9046205f4a0b834d03e6490c0808bb517762d149e886cb06fa06a412682f309321284217819d2ece485cb3e41a990a62ed44a6894b2ba2311c6718c510351040600f8015012e00a41ce817d069a490c0f980f9046232bc38a88c7193e4f0c00b885302022f2c5e98b470d96011c1be824f131225344a584bf141232942db92630e1a1f2c6ee8bcc82fb4f0c00f88c700d621444299373082a3134a528361038a1244a0c869a820308c41ce885100d6067c9e884dd0bc62d245a6866b0d9634d428f8a131432286c1968a091396254c67185d31ab20d5c0f990970a02093a07cc01f002a025c4638c9f10a63b0204bc747074252aa014c01f118e005464f88531d82007c4638015193e214ca5b8231003e35fc4638015193e362c428806b033e03e404b8ba1176e2a5c01440f9803e35fc4638015193e362c9e1801700d621440cf885317a62e8c58792bf0f9e29fc0ff8ce2812f1b2c1188d8b09ba4be45098a09196e178c5a18b49005310ec6328b04802b2144035801f002e067c42980290c460054b5793c914ba2b2c6bf8ac7012e2dec545939d16ea2d64b378c6504622c1204bc4dd0d9601ac428819f00aa2d745b188bb0b523e2202ac6cb2b46596a00ac029261a0a6c311801f00aa00542358f2304c216a48ed83251e66025c5a28b4d167a1374365851e812f0c9407380970d96213c4be83670bc608c45af40978bc62eea00ac01f0052188c986829b00aa005c428819f012e1b2ca1f8aa717ee2ea400a8b4c812f48a4014930d0c46) (ReplayFast.packedGroup 6 0x204c5929078900b5a7ca23437184020c941b8833f148634a43cc8b188f9751642cf85a11eba004a3cfc62f0c62007a39dc7df09d51556984888e897712ec2aa46a1852a23aa2aac4e52c2d074639d877b225a2ab205cc855115e220c4408779225e074493484550d622e6c5fe8c030fa21b4c0788bdf0c462acc0808bd10b5225044e38a2513e602e20e8d269115e22c45f581d1170a0e6c3508b5283a322bc458855503a22fd43298afe83a32ff460187d10da61de436e87171d561f1c15e97030f3e07441d28b6d19ba36323cfc805205a229a3cdcb5328ea39f23add43728051d2e4dc84d123fd1d1e1be8c688e8b3334bbf4741ae8636f2397c27704e62b9a384c2790b4d1c0e4d984668dff022c04484e7003a08fa37dc42703e11be63bd8ba8817302e4b5546b58272466a354cd3d11091a862ef8e7c8cfb036474b887d073d0e8e32483a28cb308c4280439f873e4eba319c87915f630fa2b1c885058a3a5a2adc0d9296514ee5f586570cba37b45ef452d81b24a6218fd6792c420c7c2d1439d89a20e7228fcf4b0a5a156c2f48295144d146603d89670609140604f8e0122fd133600a8c0888df2bb423a43f380ce4e221e9c0db293601a21e8c06700ca4e221d6d1630df90ea64578cb31102194466643a3918a3452122c01d043d000e38f83a10da61f6412283a31bde000c5118a211bfa28c48c843a38e3e29bc5388dfd146a46421d0c6d30fb23ba44468a6f14da37f4510870b0ac63d0a122c71f0fb209141d08def000628945108a63146221b4350881080071c7c06883a3032a0eac4e284eb0fb23d0cb55800314c237f44778dcd06b22172001c86f10da05a415085310bea0a54001851087431c7c5368a7119d2288451a886d1e86204429886a9009509161d1871f01a21f644e689d30742118c4b4888d1b9e4d7c769843f14da09146748a21060621bc15096aa87471c7c06886d30fb2223c67e95031e4a5ad45378a6d14e214c42b18dfd19d2288451a8dcd10de5aac40988110d520a84237824509e65a921d0c6d3135e118c0ca86752a06024c27140d18da61f641d08a71236e354c16980d12bed0e863ec8a35142e204c1658dcc8423599c108439d8f6e1be21c4c1fd07f647f21bfcabb0fc62aaa1bcc20b0ffd0da691e923086bb14ec17e435785560bf60b4880285732ff41ba8b8084c34ccc714424f8f0621b2123cc0b279a2fe2108d25917f908366048db917e901061db820d0082417443d887d269a408c37a934b099a052a106cb9b081e2e14127820d16da2e6c82e886904225594a3d8aff0f6a091a127d05d10f65592108c325066a090402a80f11736302c0f9821104c20f849a68409049e0cfc5d78571180625ac9b5804119860bcc6c88df5111d098619a8b9b04823594108ca5f20ba1efc3e0887b04220872123c879048e3c3a108c2112ad60f72127c325066a090402a83e108122ebc2b883d283d31ac44d240f581ea02f20d4c78b0f1207c2080cbeb17a24fc432c80f117bd0346a498a30810f183430489010c520a5a035c9c507de016a02acf7d0cfa2db2022c8af08aa3c5a00bc84b1492311c1bf81030bae3bcc2334015802e011400a92a4808b0154022801500d621440cf808715462f5c5d385a90876034404b8b7c810f01140d4805510a2067c6bd8a6d19d2034408086271b32021a080c0d110a201ac0cf8a9f16f636646dd869881a327b4068801500aa2ba45a540d183d2015602a8853002e2f4c428806b008a2e8c00a972f1ef6067c6bc8a6d19d236645bc8fbd01b20e24928404590a201ac00b819f10a601145e9801517923dec06880fd049e363c3ec888d14e6280c5388a3514de25e40808ce907525cbc5e38a9b08d6070c5da8b790e4216548e683251df243d46fb86ad0f26308403a818506e22382127c0d110a60114a248b7902020344429804525223c8c3a08b612b462f2a080c0d1075203f4429804510a2067c00a806b1ef629b479a88911d922234671842f179a1f3c3ec8d8f119204049a7840723ea3d4a080cd4705165a7c1ec849b121607047a9939700d10156429805481a3214c0228055802a2f245a385e91769011600a8017008a4ffc5e1404582022144429806b002a3dec192819f01a216a47d181e910b2011412788f101d603a42e5826105b65d446a6846711f201546c78f230bb6008c15c874125222d1215ccb5f177644c4ad1894c80ab2144429806b002a3dec5a5970f1e464a445b28bb90e8201545f2426194de29b44e38ce913ae401c36b886d10e218142e883fd07f614cc14b424f82022144429806b002a3dec192819f01a216a47d18045049e0dc41308b651e465c3c5378bb913c613742e942618b520c94428819f216a338c13089d91392271c53689d514c246c2130c5a910a2214c03580151ef6067c13089e114da1c0c2e942618b5221440358853002a3dec0cf8ce913ae21c430383e1024a468c1ec8a6f085e25e44f18260849f0404428885300d600547bd8325033e03442d48fa3008a0cd412790b519c60bf46748d2913ae276477c8ed110e25304ae386070c0a14cc1f081f1024a468c1ec8a6f085e0ae217ec97713c229b41b385d30e123762127c10110a2214c03580151ef60c940cf80d10b523e8c0228017049e1b74365942313b23c8c4bb943306cd093e00a8aa310a2)) (q (ReplayFast.packedGroup 6 0x33a454f8bdb049e36e41ab92628fab1f545ee801517be2c142c34c3d8e322f622e7c0150b9e2f7a5ebc31d073212625a3c79705292cb693789128fab00545ef8ad717c62cb40e18c271492330c54687d517212b5e42a8ad7178d2cb61d18be0952b2e446238cc3002a2f7c54a832d23051a5634a8b4895fb191c03383612a2616da2c3c58716912b662f28bc6838721a400a8bdf06da2bd45738afd174a2b645b1839503862d2256ccaf515ce00545ef838115b12c7e67b89b696130d2c2dd4b05839a3134b794afd802a2f7c1c883931692375c5b14afb8d96471458a4af595ea2dea573cae717ad2bd600a837517bd2bb63728ae9867621ba565c31d2f15259658f8bc6887310e4275492b9c760cbc1b147d58d2a58cc5a44695802a2f7c2c3c5ed176d060e5718bc6826f2154b9340ff88620f8c00a8bdf070e1a5452a88f308ea0c9c5258d290682057c07f8fd308e6472c6d28983153e0f1ca3c81db0306029c1648cad026e24ac496894706160e0c10385870faa2c3234ac0ff002a2f7c1c3867590ba198639b8bb68b9f1cf45db424987c60c9c1c38a6f14da29d44b788ef130623cc6d2834110ba0f1ca3c8475239611cc124815f0592060c0538d1e8a332b2c5e340ff97ba0f8c19383b7002a2f7c1c385cf086219845258a4914aa14640c28d29188e23cc6d283411d0e37548e5847323a6090c05280ff12c9198600a8bdf070e19822e7c01517be0e1c2e7866190ba1c945db45cf94aa23cc6d345199722292c52a88f31492311c69483e3002a2f7c1c3832710161a5433a85cf17ae10c40c2880d2a2e19848e5851908e524de4af83048ceb00545ef838717220c9c1f18a4b1a520d0452a88f31492330c4c1846b17c65e3c33a847308ea51e40af88ff014e424a2e7cb91149601c45f088c11492311c00a8bdf070e026c5ed8dd50da6173c8f246959722292c0388be1002a2f7c1c3832707c634a41a08da514aa23cc5248c4719862a7c5738c0f17ae2f8c460809b17b65d1c7438dd51b4e37040ec80e902be555c34a893695cf005485c8bde92cb03b4182896512492b9636b85d095c721545f14ad99bae2d2200bcad902061f6c00b4ad781e22b2e00a8b1f17bd2b1e5ec80f117f100f6315803c93ab13449a78ec69393130c37148d58b7616dc06b84d12de121467a188d50a1e2142004c84f1392271c4c389d514c20f1c302887504e200224f9ce4f0edd0aee81989f317363a4c32997971d2e0aec15a8ac717fa1b4c56594192c952b2e8198b85064e03c45ef8acb0f9e2f04b10871515ab33fc73e4acb8b46210a563c7f320992b162d48e7c93e74d149a141a183425ba201ec9f314c200f2406c237086e0d8a0c2ca5511e629246238439030a11d20c3c80d0fba11cc0c3847a957b0a5c0ec91c695734f9c231419d8b3e1684466828f26e635740ce81cb1a5a33ea555c3910e4e08c442e8c4925092a861fc95fe953b0e548134905949604344828b7a952b2d245c8838115aa111419691a516612a461bd8325149634a41a08a5511e6292462391cb27c23ca414b80a51fb529fe1bd843b14ee1a7c6bc4a7794ea23cc355847494bb22d418a8821288d296618d90dc949b0c948694a4380f6259a51fc3a51e31289e9eb8e94943b0c7451d42299492311c6618a4b162e08a401d4833892e20cc24d4a19919a1d0c18e96a324952856195813493f318bc3c4886c93db06c421f89a093d30fd45308a6f1b3221bc4e5862d0351278e7da869893a710ec58449cba64e413c23149b9814a0d92340c2912b710bae009859f0d024f3a11ec23b047a0bac1768f70935f1a5448e49898efa37da494c92909d525a66ce920e8ae73c342a58572929705141ec48f191e206fa49cc7e1045a380a48ac56108c650d2478c383126d232e025805b13a51c5e19292b318d10bd638b8a13146234dc7658f830cc60bd2463c939093512e625c86f4917f3acc438469792ae13aa319c77d144629847a185f510d915ee93b93a714c218044e3457794c23052290c4592ae112ee1cd96ee85bb0b745cd43c5878a29f420c8e3526ba2baa249c419225e29f47cb935d19de124c25d93eb1d2e0a2c9b4978d091205ec6ba44bb9f2e1eac61f87b11eda036c8ff8489239e490c92344938c7e15ec97643c594fa4d746778aeb02a2305a0f7d387199905467cb912f14fa4d7431981ef1d2e194431f887d078a0544af443c58516519cba48eb10a420f120f7cf970c6644bc53e935d110a16ec9f583e1017e22fc0a8908b27ed05461d28f9726ba054444285b70b76124c66684cb09a2151406687752a1607bc3a4826682a30e94463912f14fa3e5c9ae86531d2e194444b887d062e05442da80cd119212ec009869728c656cc0f58577021e176225dc0f3158a06ac25d85d89193139475d4151862e0e942de80d302a2454c26784b90eea542c3a482e504cd231e31f96472c2a4bb428e8ccc917f4d7438a8c11225e29f49ae87ab2c7a1bd426884cf199a4bd475890d9117b0acc74b430f8c9205e4161830e91772fe46008db1180d226e639885c82a7194474b863f269a054cb5c48978ca23a5c31f82891d3d21ee1c582011996427a43bc23f05ca4582433c2b712cd218e14b88619202276242cc3f5068e450405f86e7097e372a381c70309c5214e00889ac90a31f447a196ab1cf2) (ReplayFast.packedGroup 6 0x2dec15885a1269e2e440388a4b091a157e0e1801510ba2f7a246c14d17ba2edc086801517be1cf45b18459a5e617b45a442b187c205345ee88cd05621de4917845917b25a843e24459829a2f74086801517be11645b192f30b0d11661108be1038600545ef87d516f61ccc100901085630f840a68bdd04422f840e188cd002a2f7c41e88430e2a124467686230d910886086814d17ba08844668459091a0ac435b88350939123622c814d17ba2334513848d110d11660a68bdd119a333432685a10f76210c24886c8844323341108ccd0c9a16843dd86c50922210a110c8cd04420ac469e88351dc10ac62d088cd25be1d1441d82568443233451388872a7a34f20a6c10d04422f846e182b104422f84462814d0faa2dec00a8bdf071a2d243248f1e856311645ed822117c200545ef87d516f60ac45b18ac9149629045048aad17b10ac600a8bdf0abe0e945a482b117c6215456c42b18abe08845f0880b002a2f7c34e82b10b372904955455f84422f8408681370c9a2314ae9887e88b3088453e8be0856300545ef836d074a217454a8a4884431f545bd8a9f0562157c5f18221149624146748d291722166c87a84588b37070c0aa83fd10e221bc0b387790f1a0d1c5ec81f30dfa4bacb1f455f8562043400a8bdf0faa2dec45c944704425a7c5258e5317211166158810d0faa2a7c1108a4b14a229244828ce9146a330c6238b911ee211643bc876f0ee2157c43883e10a2f0f64047c2910516023c009851725ee3a322afca9f0f26146634e880288b333a4504801517be1f545bd846b0d3a21b431184570fbe1f8428c853727ce01ec4b3855f060611622afc01517be1ce48d58bd9176e17b47cd8b488a3300545ef87d516f62a7c55c81f088af00545ef81c3153e22344478457052a14644e780791aa6455222bc01517be14dc22b4519832a07c414a846312c223ac2af936316650b863b087630db214c42b286fb0a210ac65ed877d021a1f541108a4b19d228847738cc707c20f5c1388fde829b202c00a8bdf0b0a05345f082b117c608845288a3505c22f6c8f7877d08af198440842e18faa05345f082b117c62a7c11089051722292c674810d08ae21bc1f082e1262a153c8fc42e18faa05345f082b117c608840868a9f120a2e4417086bb08ae292c674886f07c2018c28c856f0ede28dc1ec451998ea5a7c00944598cc2206222bc80b0ef23af43b742e185622f8c00a8bdf029a2f843ea8a9f120a2e445288a350b0a04343ec871f1022205c3bc877d05e62f6c3b787710a860a2c9a78ee100d10ac600a8bdf029a2f840e18585021a1f545bd88b9288e08845258e5317225a7c5ed877d197908860e18518829b202c08688c5044229044538a7d0d5e1adc8fb9187292a0532110cbe30d2a202c2c2801517be08843ea8b7b06ea231408681cd074a04dc24d854f0a8610245db8b910ede1cdc5ed885d198a3d5a110c7d516f600545ef8375118a043477b840914820ac41104137918a33347f5849903961b6a086c7d515ea10bc3ea8b7b0d3a00545ef813717c6115c5f0810d08b22f742cf847f176e2e44192807112ee29b49f3918305c1116600a8bdf026e2f8c21787d516f61a74405859a85c31784598410d8b9204dc5f1810d17ba116417045c9802a2f7c09b8be3085e1f545bd869d119a2f742cdc2e11492330c623888f11221f84192819327c217245984519802a19d45ef4459802a2f7c21787d516f61a745248cc3188e223c3f0832503264f845988aef039a1462086c01517be04dc5f1845717c2043421787d516f61a74a2c88450ef21c54714885d0c4629246618c47111e224432b86c5064a064c9f08ef3039a2bbc5984457821a231422b845917ba5164513848dad4234f222cc457026e2f8c2178459002a2f7c2468a490ce912364628c54891733146124459918a3334240864d0d91115e09b8be3085e00545ef87d516f6115c192847f172211641f08ccd0b422f745db8737151221745258a491306330c6238ead03263eac68d93e102b224a4852445988b233bc5ee447f88a24c0222cc01517be161422c87d3161a29045ec4459918a314222bc8c5002a2f7c2cf859b17ba2edc666873718ad04de217845508b2115c5028b91002604dc23f859b199a49a223fc64908ae281445c86c50902220a09bc01517be1f545bd8be11ca625dc52593e108fe0b849e7813685c300541708bde88ff00545ef859f05c319d45ee410d802a2f7c3ea8b7b091a0b8423f848b18ba115422c8b910026167c5ee8bb70e6e316c5f0810d1fe931765f18c6314822f8c00a8bdf091631745ee858505e610bc3ea8b7b153e2f84330832510ba292c5288a4919d234a451a8cc3188e43d477588192506346c0c98c6f8f26007a62ec2e10faa2dec00a8bdf063a167c41d883516c6004c5db92df08a61cf462e4c638916161423f82e1091a00545ef87d516f60ac418e859f107620d45b1801326664b7c2298c5d97c227dc5c842b197b20bcc00a8bdf17ba4aac42e8a51146a206440b87790f1a47bc5f088870ee20ac474a4c5b91065e244404c5790ba292462accc3236e31466318bda989f29045f0451999562242245c48b05c2001c28c448b8916123436343578d9a0d5a624c8cd0b3e168400993732c32115c18a95c886af00545ef81c310ba292c5048bd92446)))) (q (q (q (ReplayFast.packedGroup 6 0x100c1a9834f0732087a1f9c6631379054e329815283871a7c436402f805e2b9a0c1c7150a2904362c587db102100be00a8bdf176e00bc0c140ff8602407c10084fd1a2500ce03280d70b72239c269402f802a2f7c019802f174a10ec1bd8f24806700bc5d28bdd006604345f04033802a2f7c5db8725005e2e9400a8bdf176e0dec5ee84db261a03fc28b8a4b19d210ec03f8a511492330c54f88ef00662dec44787cf07e61244436877907ee285c2af81c30b764c3406d80691eaa1684041851b1852155a2afc77917ba2a7c36e937f01b601a46b5852b16c639246164491805e2e941fb930d0d3a2a7c17e852b13c90fce00a8bdf005e2e9421d837b176e1a7454f83f30921145e00a8bdf0e4a21721f9ca4b14aa165c67488f324d621ba07fc01517be00bc5d2843b06f62edc34e8a9f172203fc19683e507e62174525859719d2260c86344db805e2e9428b83e509b62e4228bc5170c46018c14d801517be00bc5d2843b06f62edc34e8a9f0abe2f643e2859710ba1c542f685bb2dee41ac0668b488b2f292c03f8ce92bda200a2afc73110ba292c03f8ce910061e5c43744db802a2f7c0178ba51112136c5db4517802a2f7c0178ba511122edc07f849109b70f841fa8b7b09b62f6439881c32d760a2cac144db80c61f1410d8d6b2681124600a8bdf06f60d763928cec81ff00545ef802f174a0dec5db869d172203fc1f28d0316f633b452d87310b9e2a545ec852d16c5070e0e1801517be2f640178ba50d3a21745258a0919d24df45ec8a9f17b61e0c1278db906ba3cda246d6bb26190e3652a88f31492311c525898308620e3222cd26926b20c3c899445791ce03321f9c0150e4a2f7a1c6c32d07ca3a1c7b983c7044e4f720a6d27310b904369168b9101fe35a45bd402f802a2f7c08687cf005e2f740a6865707e62f8c22c838d118a2f840e186611b9d0e3600a8bdf12ca0e34017801517be0fcc5f1814d0cae04343e7800705c6115cafe849e871b00bc00a8bdf07e62f8c086814d0cae1f3c3ea8b7b039a2d241c68dcf08af2f7400a871f17bd0fce0a6889f02190d5e2d689d8829b053456b8be2859b1e4c937414d805e2f741ab8be1029a1e543c982cd038600bc5ee801517be04343e787d516f611ac54f871f1e4a309c6e78ced032a294452483fd146a285c661829503e2258422588eb08c6205c2b3823116650b36166835717c205343ea810d0f9e00bc5ee878d17b21df45ed84570f261e5434e8a9f0c46200c835815507e64b04758447daec216fa22bcb7b1722106e03892da86af0b34462887f118a0b3474a841b11010b3600a8bdf0faa2dec3bc814d17c223141668457071a2d240e686490d850b363bc814d17c200bc5ee801517be04343e787d516f611ac5258a5114920d5c5048a351986072c61f8aff17b62f649558aad1bde46dc72c881324de06541668a431665115e3bc814d17c200bc00a8bdf10ba4aac2cb8afe86af1de40a68be1118a00bc5ee801517be04343e78a51149228d466183570d8a16142cd881086af23140178bdd0c9e3a5461f970317b610bc8db414d805e2f7400a8bdf021a1f3c3ea8b7b08d61a7433081c3002a2f7c714885d149629445248ce9146a330c87a886f07fa115a017c10d119a00bc40f847d17c20d5c31186bf021a195c0a68be30ff628120a6c10d005e11f45f083570c46070c46687cf002a2f7c67c814d1b9d11f640f8821119a1eec69e8ccd0c9e072c24e86c508b30bbc0d5858100250d5e0e1810d005e207c4108779119a00545ef8e29029a1b24a3686c7245e45da0a6c02f002a2f7c0e587c5187900be5db802f029a2f84324802f06ae00543a6814d17c2233444387450b42211c248901286af00545ef8459005e05345f088cd0c92221c2048745063a04341778357056211f472a954686af00bc0a68be1119a12043248886856323347828744829b00545ef8bd90e6204343e7869d038605345f1885d1b9e29445248a171986223c0ca87310d963c2cb2691c51225053608687f3029900be00a8bdf0e4a00bc62742219f8a46940708094805f00bc0a6cbdb038600545ef814d10b9060e2f08182829b1b4c0e1810d0f9e00545ef869d14a2292450b8cc31c4250dc3858bc709b62b8c6e7888f032a0b5c489402f919a04343e7801517be1f545bd802f0fe65db45f08be3038a070c392885d1b9e292c32b807110562e42086c7d516f600545ef810d029a2f741108be105620d5c50c8b63091a2f6c3d187270abe292c038851717211236086814d17ba0ac41ab8a1916c608845f0801517be1c9c2af848d021a05345ee82b106ae28645b1822117c223343ea8b7b002a2f7c5258a5100e2285c5c8858717c6229ca2395070d6e49f22c3c7271c911236086814d17ba0ac41ab8a1916c6173c24642e1911e0b4c170448d802a2f7c1108be1021a05345ee88cd05620d5c3e281cb093a29745f188350ef2070c42e8e291492188c66186c50cae3b221abc22117c21a745ec848d176e161c1ab8bda8b0f1f545bd822117c204345ec848d0abe292c0388b910562161c28bc3d71d8e145c3b745878faa2dec086814d17ba08845f0848d0abe292c67482b10a6a2824466869d153e1de4781886f10da072c24e831d16c646ac17e408f811e1dba246c01517be1cc45db42b184422f840a68bdd0faa) (ReplayFast.packedGroup 6 0x185e30b802e8c3318640174be399863362310c621005d2f869dc802e97bf09743448dce8907097446989050df63b242418c9297bb234c55991cd10ad2f6e4698ac90e462e924b2c03f12c9005600a941c8577005415d42b9802a0ae25ecc0151901015600a8054848f00541234101802a040229dc0150a7502e600a80b8841b005410641e9802a07a25e8c0152b690b7600a82dc8f3700543cd46b1802a1ac25e3c015185d0c8600a8320978300548864bb7802a3f825d7c01526d92e9600a956c958300545604b9b802a554a5c8c0152dbd2e1600a950496f700549624571802a15c2413c015104d2db600a949e96c70054a6f4b53802a4e825a4c01521b52ca600a94b4961b0054a474af5802a5482577c0152b752bae00a934095cf0054a2f4ae3802a4f7a56ec01522292b6600a8aea95af005456e4acd802a3e921dac0150769234600a88d0959300545b64ab3802a2faa53bc015156526ee00a8bae91af005446b4905802a2ff21d8c01507610ebe00a83ae876700541d948d3802a300a467c015119d228e00a88d290af00545e04843802a2f423f9c01517091dae00a8b528e9f005442b474d802a1d3a3a4c0150e911bee00a8bf48d8f00543a64689802a30422adcc7f05b6118a238c6050c16063c96840098012570222ec015182d0e368148d0285b300544dd423b8df604d20ffc5a9256904b64ec900718d216c42d3917a81e3141c304409b8ab64942004c01510aa04b400487fd175d00263f9845d025a026c0ff890501e200245ce40f181e200543f9845d025a026c0ff890517360026218800881e31fcc22e885503fe241445a944701e22b5c1bd823b071a2e3c5ca85a90d961c64363423badea392a04dc8b5013507fe217812d0fe622d422e823b08b6026c004c85501e22b5c3a881ff0c460024b7a82d9171e2e2c2d4868885b35bd416c85a908e22ea4344c37b0ed61b1a238c5a9065a1b2c2f089a517862e8452d8d0285b32f4c7358ba28013005455986b117a22f045d78b9b18122fd42d4871b09ba0f9436589d9134a271c0048a13140e296c4c286690cda0b6491188750792118c3cc812b03e107fe00a80f115ae117c07e869d0d1207fc55986b117a22f045d78b9b18122fd42d4871b07ca1b2cbb3884313b226944e38237046a03ac074899b140e261491183c7079204ac451893103e206fc14e8470914725542d38df10d9d07fe22f96f50ed61b1c2d48bd3171e49440ff885d00e2292a3b5d3ad0d965712363c6c70bc22e34ae88ff48d8f3e748ca4689802a3204928845e8af300549b39705175d117e00a94ca847722d4343859f0d7e1fcc09688b50d0e123422f412d802a08ec096952d0b3e1fcc45a88a308ba1d3492f8844847704b4a96859f116a228c18e96651e06072c363412d916a1fcca238315025a3ddc7a9920326fd04b600a88b50fe6511cad8916b02161a1c22e885501e215e43d3876b0a4e04b400e940d047515e600a8315116a20fca06874c88bb1fcc07887a314ee1dbcae088b508ba476456495b1288e15e43449507241631245664ac98fe6570422e87a311464e4222ed5c1116a1fcc3d1876f14ee03c49db859f24162b24af3801308ba57ca564d5c1116a1fcc3d18a77276e167c3b780f10b42149ca2382850e712ae642a8a9f802a510254ac01501e22b5c5e885a9020230247ba860494ef1e8ca9c4a5d860a17444b14a27802a37f4477885d2ad9286600a8c0917fa2fd4413962a93cb3ec48cc8a4b14421d845b48bf11bce2e024dcc32b0051023e047877092cb032405e4929832203ea493c8b9288d241645a880491e35db4b5d48e387262d5a463c7fb002522a600a8ab317362ff4099812b0051156e60f85510ab64a6c9b8923d262120062f28b4284c700545d98bad175e5b247929367182614b468b411b981a200408d8c06828b103c6b0411b833e48b48004119802a33bc91685bb0b7a194432984cf02a600fc05e81452daa047408d811904c65382400c01516ae30340cf88a917120c94a61880117f2231c8014691817e035c57f88850b6a1a4437a48c7a2663ee432480bf01ae1c545448aff1bd122a600a8f072005200600a8b89033e1cac36e880b16ae303419288010c92400a400c19f0b7616dc05f80d7097e2a2440088ba913f0054468857290870cb486f4835918e127a415d1471ba520864c98086903f03c456b4087810e1894304472f8ec21cbc3af47db933a29bc8c484791a364c9c47847d78cca33c23eac04721d507b60f6957a8f771a5c13d44b3896617422c0d2ff01d915d62c085750d811ce63b78c290a362bcc0344733a8ba470237dc92703e11bce77e80688db706cc21f84748db30094013834689fb031c1a24041a69213f40cf865d005e005432b80412672221227ec4fd11522eba35dcce31735067e0cf8c0a8053143c285802888af115c2dd4695870e461233ac31905890be63eb82f88cc316fc59484d10de6531a326c29524c1173e4478a771a8917263d187710ede393c9db435791c60cac1ab459b815e1da2054c0a9137109f668d832d0076002c3b4403784fa00da008c0111275165e44283d787ae0a2c74b455f8656174204cc0990ded155e5258a4919d2330c077888c8a2f1c3438886d509c51456154830282ef22bc0bb84fd915e4e9226dc59320291246225927e843f)) (q (ReplayFast.packedGroup 6 0x1de435883250fe614b406c8145099a32bcae088a3183e0c7e26895110de2086c18f462980b628a43d046078d622b64b1983250fe50a1e31e864100d2086c112828714f654422fec5070c2d171e3a686f68197190c034401980360064065458998fe346c27541ed811207b4037453b8d1e1a2c00944b5910221fc3218ccc82531b746588b9119de04a215dc9d714420aec30185fb10410aee4eb8983079a1d6413c808684eb533c2228a6d2592135c4c190090b6207c438483c682531b745c8890505761e1c3c28779025218fc13a83cb879616ea23bc63f077e0f2e1e783cb0b6d0f3e30b9457005d0f2e47e8e772426186a1dfc63f0b750cce31f802f0a76049499f889084eb18fc44283e1120a352c0cb81010b76067c05f857119ce08ee3f98bd90781083e4828015041e58ba0cbc63f1376067c36686dd156629dc2db885721a2185c29d868b0d1e004c1638ec90e3629d4678857117b223cc0d98474825326ec36e8b91120a0aec0cf87870f0a1dec5598a770ef2197419983bf025201e421e889314de29b45398a7512f2275c50188f3032e09d411d82c70026067c32e89bb087a224c53a88f314de25bc35d89050d9a1dac1e18d4b081e372474b82b300dd09d6559819f0cba26ec21e889314da275c53a88f314e6280c537897912de1aec36682750ed6067c53483c31a96103c6e488bd248d0f0e32e89bb14ee1fcc5ec8f89000205f41c2c901052d09d603c89bb156629dc11dc0fd03763d2c2f4864d0af211d423c815b22de3b720cbc19f0cba10f44498a6d1442275c53786bb120a29dc31186291a960c2c14b87f3125a18a436681970bf2171c4dc89c6832f01d43b382751202021c50a89c682530efc36e8b9106661aec55982bb033e19744dd89050f0e1e143668a770ef204a4286888d14de29b44b78a210ece065c3118629110a352c18582b707c21fcc48e895d04f6002c19481db067e0d141c280c6832f241432e888d14da275c286807714ee181430481970b6206e411d41978cba34bc2c4885682530efc19986bb15660aec0cf865d13761b745c889050f0e1e143bd8a770ef23b245378a6d14ea37f44eb88f3078606cc69783cb0c9a16644e689d108c6276c09486070b5217bc21f80e3032d06ce0dc81b3003d0f2e38d84f31a6d0f0e4dd8a770c4618a44428d4b056e0a541f087f312ce13ac21f81b30db611dc56e8304877f0aec00a819e86672acc15d819f137622ac15d819f137610d41db8ab30cba1b745c889050f0e1e143668a770ef2260c4eb83cf077e1d6465b83c30c0e0ccc96443c38c4617f444283e107950efe15d819f137610d4559865d14ee24143c28787079e224c5378a2113ae260c3668767104209e4314808707860efc25a8856879f275c4c1865d0fd21fac3aa8753155218a414a84eb0262183442683ce996f213430183ce90431d9c30282790b5e2082554c7e90fd61d4c30481310256007a26bc9d7130643ec0958aa8896b1e143c38297052a1b341e383c90eb209dc13c81311326240427584c309ae12d2659c5fb259122ae5368de085771b746588b910ef222ac6778d970576377a199c6bb066622a237ccbad0df22eaa658c90511a61dec37d4caf920a1df44694cad8f0649da096c363046a47240964b3f8bda2cfa3f3c6d323a61f9a655c6d30fca32e214cc74306325bdc41f829905d3085c33a429985d20a62654ca9d16b1327e5be90990fe5304e63092f300a9300e42a8b7927c61fca1bbc37b06ee2b2208ec3a5094205e408e4b33864e5872592c8130a72205a4c4c6350b6d1e7e31a8616859f0b3c40c46b585921ad2184cb3306110006194800088e32134238430f861e4d6234dcc132e4106c68a886fa81cb06c4072408fa49a023a001c77d0005195603196968be317c434d461f8be2195200cc5f10031006e2f8801a8a4f17c4293402f8c3e00ba30dc61b005d052e0a5802e82830504017463d8c7a00ba320c641005d1916322802e8c2b1854017413d827a00ba308c611005d050e0a1802e82930524017463f8c7e00ba321c643005d1a3e347802e8cff19fc017467b8cf600ba33cc679005d18ee31d802e8c6f18dc01746358c6a00ba291c523005d1a2e345802e8a4b1494017451d8a3a00ba068c7210efa1a743e88595102228c45108989103e426c0688a2f19862234333929d18065aac70f82a10f3e03da167c027059d15362a68e308d6b0a745924371894a0dc20b2c7d10d69025e21d8096800300040b2435f994a0d7a49cc44b127115ce2da8572861f0c3c9344b21a43a2c82072c66d01c919661bb865883bf23340ef4b2780ca2c9a64dd02b0fe52306460939a990b5bac2664c81ac0e210a40dc81b0df531f6a35819e93eb27d44e94c0b981636da54ec74329c1198691286608e7b1cf454e410d8e420432037d31f00dd31e6391972295bf009c56f4b0b80ce5b621c3c3872db90dbe1b78b0a885b009c2164c77811258b2639c8b9287122c691788b098e30e64aad430d88a20c32631d5a1099931761568d2698b71ebcb124c57a8122aca62ad51515653146ad28842989f42ec3f94c499d32215a61ed54b0df530bea9b89049837530c0cf4c17aac61aea609d5eb033d304692484cc98173d7c0cf4af795ee1bea604cf671591300e2f38a7697fb306c3f94bf59efa2b225f5c5e71741) (ReplayFast.packedGroup 6 0x1fcc5ec9295226602fc44287f314ee0f849a6847508e62d8c1a3830102ae2af2141c529001e0a0c6578a4109990a0e294800f07a21de42948283001e0bb437e82bf1b6a1702176c8cd05da1dac5828a1d0dfa1fcc5648055092b0c940f981cd0b6e16f498680bf257a0d0c21790e885db241417688430b7a2bcc05f83d30fe621541928373033e1bf437a8a9d03e61c545648343194e3922176c5e310ad0a0e29484d1001e23343bc84950506067c2bf966518e60bb400986f10ff620fa2bfc8cd06360c549868069140a150e0e586c285db2334b328c73170a004c12f849d114e1adca83428389a2233442b8905111200542a182ed15921ca41188e491436285c4be8a710dee15fc3218069058a0a0c2da94e30fe601541928c69085e127424c81cd07650a0e4668607038a07343b5837d162e1aec14187cb00262094a0c86be8c87072c3258607893a1b0c2178d9e8aff233418d883b261a5a847ad42ed919a28743a1831d23b20134acc82ed04d1150e44484d1119a1bc42a1831d23b22a74acc82ef1dc1150e37881f31112134426788cd120a2b2439482311c92286c4a98543107e5664177849d0932072c0e693e90765150e179831b049a01a41b680cf00a91256482800f0a5212543698542892b134465f84cd26e61fcc9a786bb00e229b44668905103e18d40cf85bb299e195c24a899f0b3e43bc73b86188a8713449a786b1119a215c3bc8543033e15fc3418a0510861fec74586068aff215c2bf876b0c2321542f188428aff2334a0296750b3e0afc5c2825f114d150e2688cbf099a4dcc3f9934f0d7601c45368a1312ee233442b87791e6a195c33588430a86037c2ec84d51a9e4be42bf8607a3b22b222a1c7f3119a4b647e2822706da01541b98743063a319c3b54529801e1de45c89209196113a655985db108512e63a1831d15c21bd2007c00f069f2ae40cf42bb8e12210a143cc1f099e307c92885510c3e54740b8821312c909d61a7835304320ed212ac855033d07be3a18e8283531b4c44481a911ae1d0c74181ef0cae14ec764831314da288412a82750c8a190c43e8069042e0a0c33a4275910a00bc9a685070a861d9c420827105de0f7a12ac61102962214b36934c83df1d0c74181ef0286052c25c86f5153a154430b41ef8e86186c31086450c8612e429494d300d215bc18c95d682532b244448571046204a20d4d3491102190c9a6412993760ddc701400f8c0e04a437d89050ef209d40f784cd195e1e2c3c4800f0d7600540d487150e86581456441a99112133455986f510ae13440d48ac921161ca49f48f6d06da111474241a994ee0b7c54e87f302aa01c414a8a6d23c64a7442f400f83de1334657827502521bec3038ab3120a005415d800f10860404b178a6f12f206a4b198eb90ed62b241188f92835358bc5368ce914de37f43be8a770fe63be47d181a915b62b3c4ee82550e7e3b2a12ad62f14de37f4369801184aa215a007c4cd0f121e2c3bc85c3001e2b240088856801f1b4c1db8a770ef20b7c3a187f305d2003c74180a3029613a45378a6d050e271a274c88d23c6195c217861b07b218f49a742878da61e243c58ce914423be40d4830b12aa16cc25884af13f9003e3f987890f1629dc3bc8a1319d2447c77c82870352002c007893c8023170c36984cd0e5213a450b8011128118a6138918e802329dc143800b001e0042143ca1714e22234333929d23c6284c51086d3076e0a1c2b684b10ecd0a1e36983b714ee284c50b8ce9144229c444691e3253a195c333856d0ece36b428389c50c2e016c1438ef90fe515b616987ba80231b4c2d98011127e270411590e326be284c3338665144253dc27542bb8da61334559919b14de29b46fe911f200e16a42d8884305762b2442b87291c110aee8cd8a6d19d21bec53b877905be1d0c3f98ef90352169c0eb82bb05d215b442b85e90ed61bd406684d10b765d2c05e456d807e1e143b542e9899e1bd215dc06700c62a720f7c27502521bec482860715661de40f784092456221446186231d2e18fc0a988d304221974b248a6f1bfa3e8c2d488430576085c42b97830b2a17a4697876b035e03341d280728577234c48293b1159107be15d827502521bec3bc81ef11090aee35d827502521bec4828607156618fc32e8e97053648943f9862314ee1b4c3f18cef11a61dfc6f78a6d1306275c510882113b21d6428682bb196e0fa4403427582522414303877b0eaa00544dd896d14ea23cc5398a6d1442275c4c18a6f12f21dac26689bb0df622245598a770ef215c417486bb1d122b2429687f317b2384490a8daf02fa0f8c406926b00c202b411a8473078e1d6413a887f11ae202c314830510ae14e44af8b0108c619942b642758da629dc311863f0cba181442b82750c3a2c0429c856c85d322242b886d3099a26ec37d8ab314ee1de40a2922b0fe62f6446b817d24d631a44058629159214ac812934d04e222141748e968f0b17a442b477b8252181c559890514ee1e2c3c487850c620a5c48d87551376241437d8a770ed61dec3f986d312da29bc4e393750d311e1648289bb02521bec30387550ed61dec3f98d9914b6330c4b6477b90ae22244dd89050a5a2b2400a87290ae20ddc742475581fa2b62303c60715b1032e32280ca8ea72acc384c5db10ad181e30381290df6))) (q (q (ReplayFast.packedGroup 6 0x346c35d89050cba1f841c184eb07d64a5ca78902f22d224b44ab8a611be205544b7901d0689193e55984a1093e48bc161842f08fe224421586570cba190e0b7861a827704dc266868711a6306c3f983730ed605c43bc805517b20db40e6813b00260c4420e8a6d0c86125c217911c8c870db45ec87790fe604dc34384cd06e61dac0e681710276004c02a8311083a29b44698c1b0c9e1a1c09b8c1b0ef21334917836d17b21fcc1b9876b039a05c409d801300aa0c4420e8a6d11a6101c9a791690a9e190c15c441d99d201c443786bb07c2114424b413b97b204dc266868711a6306c3bc813b07c221bc52d8cc3083a1eb49a7864f951a1aea20ec687026e306c3bc84cd02760f844378a5b19860b0c91787f306e61dac5ec81cd11a60ae43e48def0a9e3c4209dcbd900aa05c43f983730ed61a1c60d88d3026e133420e81cd06da07ac09d9169118d190e7888dee82772f641b687f306e61dac0b886871836234c09b84cd083a02243bc813b14da190c00392d301a5190e421864f186e483432186ba82771fcc1b9876b17b20734674807110da1aec311813b2921193e0aa818114ee1f843ef84eb0c9e29b4674807121ea21b435d82950c56190a327c8430c9e111463a86ba8c9f22448f086570c7604f609e861a883b11fc35d807114da2a3209bc7f306e61dac0b8805517b20db457f87bf083a04dc462864f14760c4400985a5254d04de3d58687026e10bc60d821111a61de4559888f14e228d492d8856826f1a1c60d87ab05722f643f983730ed62bfc0e38211083a1efc469805506da04dc24b8ab305e61a4c2ca885680833d5c44680410d751a4e3bc881510f23c72343cbd902e22e143f983730ed601541b68ab9039a22e424f88b10622004c50294a883bf153c2d2417180aa2f640b88c0306ea0dcc3b581df0d0e22e4b3a84c1862e0b0c51d41df98060dd455c41718d26215c34987f306e6077c46984c10d3a306c3bc8bd906da24f48b487ab099a233c48586570cba148c31081710c2d242e2ca81550ab211ac4a987e1121621b452d8a651986280c77889b98f9a1ab2485c6230c4e148c3c4802f27de242a4a9d6351c5e2234291862314da01c43c486ba927b13040ef869311a61fcc1b98c1b17b20db415c8211127a0344266493f885e22c430b493d91a616543b5877915fe071c43c888f14e228d492d487995fe10743df877908d610bc22288bd09361aec1798879102a0104b8b46938f76130660d81df17b2130463083752b0a2df45208b870c3245a400182b88c33018caf844c19836077c02a8bd906da1fcc55983730ed618648b482b922d2084457f84cd039a234c3bc88570e424e24620831709821bb445e85b70c4633f2260c1cd00ce0c5c34988bd0982089c32b935e918f01a4b4095d28c3318645594845883a28fa30cc0630c311fe629186168c331fcc1b98e130ed513060e688570e421f64447945b19f9077e3bc805517b20db418e87430f6a1f143db87a302aa0ae426086190ff21fcc559837303be1daa3fcc05517b20c741b68c6106ea077c5be461998360ae402a8bd9063a1eec1b687f3099a0dcc3b581c70ff222f4422868b002a478c3698cfd14da5ad431180710a0e18640a186ba917b10bc2228497269e1aea422c69d020222447678a6d07c20fac67486bb10da050c31194908ff30054b1a44c18ab21de41b6881f180622dc3fc837502ea211453b84cd085e115442b85850b3e1aec55986271da240bca788a6304f209cc13b88a9026604c42758bc709820a52455c8b7063a492c78a88c6914f1d54449c5230cf6185a42fcab1068920ee36085a50ade15d43b94821880a101c9c444f389e61c423fdc6670cca222c40b82a91aa6290c18447eb8a76147430b42b1919a333420e84091a7a5e6c2d093ef272a5d8c15847bb8bce31223d0c7cf20991e6e0c487cc8f17231474a86c88f13050c01747238e461c7c564438b866a0e2c5fa478791ae220a3c2d235180d066e00384e70b4a004c0cd85d88f03020c9e18a0d05024e22189c743062620fa346c68d017900465378dfd00211dfe0a5861a8ef7139c6a797830b7a086c6ce47678cd638ca3acc8b5114d1d5631b863b00d11cfe78f845e8d8b11fc24d46bf808e0df41284257919a3c54423847f04ad084e3a182128d6f052433f861a8c8b167c33d86c48c8705241ec46078fe6233402a83730e860c743b58f1508fe4bca1e8c2c704f50afe3a188cd063a071469f90dc85074dcc2d093ce84273f4456441d986e61daa04cc679024a186a007c099057e0a0c294800f0ef2076435883d10436084c986906b136d0f466b58aeb081610347ad41d9920a02643bc800f0a520a0c15f9209099a26ec42b81d90d760f946b5843115920ddc7448729046225dc63d898329e907664dd88571ad62b241bb8729046207643cd82eda4a20364709864729610766482819f0ae2005463d4099920a1de4007852905060afc90484cd1376215c3f9882717b207640cf881f064a215442185a91d161b4c4d28ac912d61d0c04c41d9864a1e2c36e8a770876274c34c8b0712ea07644bc89a118d2057c103894715b50afe294800f0ef232bc26686490b6e1344a6385290ef20a0c65784cd001e19244829359033e234c2b891b714de25bc4dd89790b6e134453a88f314da260c3bf87810dba) (ReplayFast.packedGroup 6 0xdd4601842b026e05d496a413786ea04ec0d381c3026e01a20e1c375034e134462485b70bce4c345be41a780aa0dd4601842b03860f8403e813b17b20db418b821718920b1426082b904120a2c0ba9783019a179c0d381cd16f9069e250849705ce11a40d39379119d13061ba8c03171210acac2800302ea2e1a215c05503860f841b6813b17b20c74bc5928e86e70d6444743618ede5aec28e806883870dd462485e716fa04ec0e1805506ea300c5c4836125d22f6418e87cf06da0734bc58c4d2eba465a1b0c1c306ea300c82f8b888387216c0e1427785d23a0c3bf41ff82925db404741c386ea070c624836d17b201541ba8175170e04ec0e6836103fe56142f08c5106e6001c30c827686c3300c5c4930d062e0d821b9c13b17b2073403e86c10b0a3ad43c692f1187a384c83585bb00ce0334144883a86c3188c9868d951a8a2dcc2178405092d09de09d8bd9039a0dd46018b8902ea2e1c1b682770c464c346ca830d16e509de1ba8c03171205d45c385e118a204ec5ec81cd03fe56141b6827700ce384c61e878d10de0c4e75a8a5b0b0a0a8e6618ec50d8109de163808d151601a42d2829b061a1b0495c8b730cae19e42228f351b2a3b3c316862b14da07c44c189551d5a0f1c1518cb283ff05d402a837518062e245c3807d02762f641b6831d251e304c46681cd2f1631242178c4d269e17846a2888f18a2188c536975d0b6e1b0c674842b000e21bc15a82ef06261e0c868877283871eec5be417586ea01f409d8bd91892179c5be81cd118a19242db93c10e8902ce2ca8515239901f609d805517b201f4059837502ea07fc5be41758f7602ca09ec6e30dd61b441558ade81672f6402a813b00fa05d40598c3d0ef2215c266813d04ee2acc0e1881f00120ae47688a611c560d820e1cbd900aa04ec03e817504ee306c55984cd0fe60db4059831d0ef2070c3d38f03038e035c45e83731d9e22441f083eb14da1aec9c0864101910dce32b865d0c8252b430b41c397b2015409d807d02ea09dc60d8ab3027a133405988570fe629dc61e877905720d845038c6d1c56330c5318b2b038622321b0c71b1e6d09de5ec8055027601f40ffc8cd09820734626861900d104f61b68055027601f45ec831d097e04f446681cd2f161304626922f1f6e01a20ecc1ff108505d618e8d3d1186211209ec13b00fa12fc1b6805517b20c7409e84cd15661de40ba80090f4e3c0c60d81c701ae22f42dc86230c8221b432e90a682eb12fc42b845d09fe13bc42a813b00fa04f426680b317820ae43f98c3d0ef2306c0bf8a131bb504f6bcb85b6827731840ec87f280fb02cc61e877900aa2f6409d87f311a6215c3448277183601f415c87c304222f040ba83611566165409e407d97b209dc03e80b3027605445b64171941205c2188ca6f14da38ac0b8cce915d21baa09ed7811ba620ac5198a31145e07ec1018e2b1442330c37187612c62270c6f740eb81d603a45e3407d97b204ec13b8c1b00aa02cc61e884306221a2442b88d30ef20db41b08373027a3a9c5388a3509fa084461f807d038e05c440c82f30942231422e44fd816630f409d88d30d1209dc60d83110ef205c440843738b161f7c722867286c31de43f0928314da29c45108a351ba6204c55982f3059223146498a3b00fa241209ecbd9027609dc60d846b00aa09040598c3d0fe6210c1888689064a234c53b80fd0ef2118c275891712be05c409e83610b5616b433181fb0dca281c5078a091986333c518881906120a9c02b937506890d864a089c718da28d453786e51032080c184413d978230fc3d981c7027a11720b8cbd90276215c46980550b2a05c4559431191a61294266427994ee118c5e380c303e109de059805517b2215413b968708ba22e4260836084ef207c09d8855108616a405988570fe60c944698bd9115e44bc5668bc11282285c89b4273988233320bac1cd02ea1f0a0c7c1fb138505fe5048ce915d905d646284c10f8e153c3c540c98286580c0bf80c90a4a00ba09dc375189205d409d805517b205c60e688c5098204f674a88c50f162c9c2a7806882770dd40598c0325a904de06b8c490bce4dfc5be40b3989202cc1ba8c61027604dc3e2413b81660dd409d82b918c205c45ec9585027a05d62f38b7c827b073409e87c10f7e16943c5413d98062e240018b86827702cc1ba8c6122d2312409bc5e70c322df2059c1370f6a13343f9817117b201541b9876b0f8a071c1b686dd064a1a1c60d87b70f460c7445e82b902aa1dac3bc8241027611fc35d807107d64a5ca78902f14da3b3c530818f04e609e413b888f1a3625bc231875d122e250c4e38207016613f209dc1c7063a1de424b83e110de296c6618015111d04de3438c1b0fe60dcc3b5832502e21de402a8bd906da234c09b84cd02762acc467813d0382071c009916906220ae410896350c9e296c6618ef11bde1a4c32b81751162152430b464f899a21bc5a983e108fe126209ec1370d0e04ec46784cd0fe605c43bc8bd906da04f45368ce900e221bc35d83e10d8904f609b86870276233c55984cd11a6306c3f9832502e21de402a8bd906da3bc4327831100261a4c458849b027a111435d8407269e45a42a482b9042237bcb1a8657127d04f655991b71122241432b865d027a45a2349c779085e11fc8db8891111e)) (q (ReplayFast.packedGroup 6 0x1bd209acc5908aa249c27440c9826e032426687f30d7601c450980b5103e215c469832514ee01f402a82410e4204d400787930f2a1df409581570f9e1dc4138957d130a261c1048a67114a10b4119cac5138d055e35d807114260fac40f832514ee3b2c0ab8947040e0824abe943b2b9e0b4c1ac844312ae39cc27542098d760fac4c2898712de299c850834482e33b2c0a786d50ba1055e1f58959052e573c72d88a4829f3b2c386870b046e2c02095c721026204ac0998295052e1f7476585d10daa13643854135826e234c42b8721099a1fcc35d807114620fac05a881f064a29dc09d80fd252e04345308135205e53c40a782d505923ada0a7c133026225bc1f584eb08ce24640a781db10bd04d609b87f30d76133494b8a5b1302298446980711462215c086872114260fac05a881f064a29dc03e805504822f6423583590882110c5d2846308ce257c09a957d0266053c36b8ac503d1053e480895b0ba104d613887710f9e3adc14e8302819304dc26687f30d7601c45188a13016a207c42b88d314ee1e34396929714c2296c715814f1f061b2c6508e4703d207ec26185b10c3a2f1c22194f0816b04dc4698c1b0fb204dc42b88d30e420824311813b17b2055c0e68c1b026e133442b88d30fe602d406483fb21ea1e5418940c982762f6460d8137099a1fcc03e805502e229b45388071146a1aec06482a31021032609b84cd0fe6306c0b88a6d00e21aec5388a3514de25e4311813b17b2073403e805506da16142c58591019208cc83586c1026a0a8e00782e71c2504d632b8a77061624b414b807113ae0734192824108d6204c17988e1083a01d422582cb000e0dac42180df0b5203a492a9379026a033430681d7096508ce09b8a770a310326120846b07fa18b406482a282e3188c09d8bd9039a04dc26687f300fa01541b69283111a223c61b8657089a1aec9fe842f06221a7453b823302e10c460e6852b269e07ae0f58e1284670ff43168eb5019303240074171852a13ac3378802816b082409d8bd902ae073434e8c1b026e133442b88d30fe60c9453b8055048211ac61e878d04663ad4408833d06760fec1fe8a33146228bc51a8e2b02e205fc66186cf098e2124368888d111e0bf414b85f706b602d42e84233899a1e34311885714ee16142c5859104660a8c1fe8295054a13ec18842a5a5062234475888e854721bc75b8a5b19864a0c4478309089a290a119c4cd21ea0a8c52d420982ae306c09b84cd10ae234c3f9832514ee01541208bd908d608242c58591046630f45cd878d10da33f45308a6308961134715896f146a01ec231881312ce0c0c02b829b07f60a943c88345097e02fc2e04233826e234c390813711a6306c11985910b1613343f9832514ee10ac4468ee5176e29bc53683fb07fa37f44eb829700b63b2c80389c512025792215c13711a6306c11985910b161fcc2668a770ce210ac2798a13142e33a453890f5114a4a0c350888e88570d6411b8cfd1a8a13ac3ca83fd052908ce2c581370fe6133441786bb02762f640e6807d00aa0904235836d01920ae40078c151dca33f453186570896113451a8a2500f6259c28195f705e60c0c45e829d0c6e17f43b14209826e1fcc2668c1b02762f640ab885711a601f402a836d0e4220bc35d81cd14ee090423580f7001e1e3437d80c9046608245368a7119d228d4861887084134a0c44686710cde0822119c0f7105e1aec3be87950f260c9453b846b085e11fc4478d450ab229bc5368a7107fa25e46fe89d7146a0a5c02d8817138a2384165836b0466401c48085d10a2602b430542e7862e1014145889c81930734173847f019210140f540c9839a1d54215851d269e0324034442bab66004c33f861685cf148c32a88a6841303dc3ca879300f613ac4b3829506060ff445f881682af306c09b84cd10ae234c3f9832500fa04ec5ec805506da2acc384884302ae082432b86670cca0b9c21584eb08964a0c53789791bfa1c8411b836b09834804388442b97b201f409b87f3099a306c559805502760db40ab82090cba0b9c32b88d310ae165453b842b0c4618c4317829507f643d43ca8a5b1d6a330c38a8689186e09dc35d442b97b201f409b87f3099a306c5598055027611ac1b6815704120b9c46988570b2a29dc120872101ee1e4c3ca829507fa3be46a28a6314b628d466187fa85cf199c32e865711a61f3c108888b09de1dbc3b885230a3a09c41738ff30d76023c23f96ec85cf29dc31186310c5e186c14a8125011e1e54a7886ba8413234c42b8ab30b2a133453b83750856188c3178209052a43d447a8a5a8413234c42b8ab30b2a13342608a6d14e201c451a86bb05ce1f644088f8f102e003c37d82f320d616dc2dd84d101ae0334034934f041113be3f0873a89834a0c778873b111910ae1ba86ad1a5e28044ff87e10fbe33a466190f510da3bc463743759df218c47134157919e2acc26681af06ea0ff477c816302ae296c661898113463ab435d86a7176e22443e78211085e126c3b7934f0a0e182428e4375956613344698a7701fa11ac1ba86a30cce19943e687e1089633f43c9879518410dd64678ab310ae234c0d786ab0fb22edc44683e114e2128451a82f3239901ce1748e83019a01ca173c8d303871c8442b41a78cae185a0bac8c51476221c18b8e94826f) (q (ReplayFast.packedGroup 6 0x29d447992510ed606ec23a83e1110a547c69e4145a44a19840a280db15fe531c44284d107590f46bb6932a83db07b400d43778af24dc41ad4373883e0e7a1b0c9bb17d62e9a1adc3771a2e26ea1acc0151e150cf60e68c4c86773d1c6198c0c86470f849a6847308ea14ac0da8a78862719746e743118dea1bf438a81f311350b6e192834285ab02a406342d38cbe13aa168c43708710b2e5d486f90dc50ac63e3826780d23a5c2dd81791109069653b8467178e06944d990e30e261ca427141ad8d761ac49654165a0ae2b2209dc72102c904de66c863f026e04ec6668891111e195c30b851d04b904ee09d889082eb00bc64483da8277336431f86570c2e186c09d8b2282af438430b413b8c7e4bb486c9586826f18fc44488d71ae6034e43f88830586185c30d8c830c7103260078905033e005476486d3286e376c8e2875f2d56199c16884ad0e05030e944808280fb14743ba406d811e30e2021c06d08ba01d431a813717b2010c1b6805502762b2c0e68075103e4bcc15884cd0fe6030c9a786bb00e2284c9f7807d10ae233460d806d108603248ec8c3d1e16005415c84d30d8619fc2dc950f0199032609b8bd900860db402a813b1596073403a881f25e60ac426687f301864d3c35d807114da10bc4668c1b0f9e40e444a40c3919a18dc9e9864508fd01d602a8bd900860c7409b813b06da01d426680c3039a2b2c9798ccd1caa0ac2061c06d08b901d609b806d00ea1aec5ec80550276010c1b6845d039a2b2c626934e80eb04dc036884317b2015409d807d0fe6010c03a8c1b0cd602f60388fa880eb0c7422e9665170a4bca036c85500aa2f64021831d026e01f409d836d1836032403684cd017a073456588cd25e60f840618c3d01a651642d0859f269e01d433c86c30eaa18ec8b6407590ae1c6c36587f30d7601c4509938d12ee10bc2e1832514ee03f40ab8175130a271c0d680750fde053a0d6c5af0b8603f40d6818128c2004a0d6c09508ce4b6449180ec82eb1fcc35d807114264e344bb8a7716c6312c0988271029e1dcc3f7852708ce128c491809501da4b620abc5b102663552069d2f315960c74bb687f51e4e1a1422980d30bb24f3c9e98db50dfe209413340c3839a01ca05ec13706da2f6402a813b00fa010c064806d099a1d4460d8857063a1fcc53b8ab302ea055c38a8743187a1b2c3eb81ad02fe030c13b80bd1de213ac14a85350f32080c71c40bd80fa0ae409b8bd9008601b426687f3027629b403886bb249a00fc0a580cd01790ae6292876e855334dc76584d509b2169c0518525185212f213bc44b0fde08dc2aa40c39df2296c66184911df2296c6618ef1064a1b2c53089c712de38ac31883fd02aa1f5c2e184eb070609dc3678345018616ca13bc9570ea237c41b086bb088a3fca0bfc6cb0fae13341928a770c4e197485a817f00ae0ff44528bb714c2296c3f789c7198616c42d78ef1178e13ac04a81fb120e255c13f417f8cba1b2c0d687d702fe298453794c11de20b6c00f417f8d9606b4715817f0f32080c372417f864a1b2c4e390b5056e0a5c0bf895d12021fbc13f81fb046a243a0d6d4bb1856488a0bfc65d2c6a22340bf8a6e82af0c740ab884082ff37f4365871b0f2e271c765838480e71d0c039417580da2acc26687cf2eda1fd420d81c101e61aec23f849707c205d40d681490c4e19745db41759566133432b868f0c4e2eda0abc06d099a0c743f98e4f02ae01942ce81750d76106c3e78f5282eb0c7423f8f532eda20a4ab841579c9e5884414876e8193306c09b87f3002a032435d841b008604dc03e813b00aa2f642668157039a05d415892f282af010c5ec8137099a230c35d8055063a01f409d836d02fe128424c81c102ad05fe09b8ab300862f6426688c30572306c00a800f14ee01f41f084b5088a1b4c32e94cf14da260c51084d71d5a04c43974157918612049f78469110e54049ca40c9826e010c5ec8055063a0db40648d25099904d6a3687ca8193306c09b801500862f6400782b910ae1fcc03e805501921bec3a181350c0e2aca09ac0c90df60edc36985c3064a29dcb1a815714de29b44e38ce91442263477c89f910da1d8418582b7026a419c4ae83d10a75055eb1a888f1d920d6432b813510da33a4509943709ee348209ac62304ed0326369871b02fe284c5368373286d02d628e96168087032460d80b5026e234c5ec8043118a2acc09a86bb0812055a151c52308fd055e09b88570e4201f45ec83c5110a0ae400781650c7d04d609b88570b2a1f643908bd91d460f140074043826e032460d80b510ae01f409d8bd9026a0f8466684090d76055c0e6979b0085055e29588d30fb21c8453b8ab30b2a2a345378a6d14e237f44c18a351d5a0aa409584b4826b01f444080b4819302d403e83a917b102d605a8137099a215c469807d02762f641b680c908aa055c61e8b9b0f1a0a8cae081cd1172215424f849b05e60f8409a87cf1d6d0a8e09b84cd11a6055c61e878d173602d442b87f305722f040bf8a1304b3215489b884282af02d40648bd9103e04dc42b88d30fe60c9403e813b00aa0db4390815705721b4c3e88ad482af115462c81571572073445c8a05093e126c12c934f06461bf20abc85710aa210c09a945d0382055c104c5db1565055e62c84551172281424d934f0646) (ReplayFast.packedGroup 6 0x1b04938861a839f43443ba419b8c9216ec05f801b0086066c95c81cf17122ecc5e28c07173e1cdc41641cf805a19240cd8613003616dc25f85bb017e010c0e788d50e2a37e459141cfa572010c3448ae3165221745448a4907c6522466191b71755066e324802d0b6e12fc07e801b008621a407f811b0d1221745258a491412330c7d88b2308760b2a044c67902ad00ce324802d011200cc07f801b0c92436495c83e1008644cc46a80bf0e2a2a245684033811200b407e801b00861a74344885d1492295462388f303362e245d983250066184c5cf8daf07c6369c544815f2aae24cc16a40338c9200cc97683e11f6a2a220cdc6890036010c42e8a49188e330c5258089005a03f4324819b0c263ce4447865702ae4784338827d171d066e324803302f31924976934d08ae02de1498afc811300b432480b728fe006c02188d501fe1c541e58df9011103fe2db88d509a21bb49f240b78036010c324868910ba292466180b7206a31f205bc649011216dc86886170cae4cf2016c8c10c92006c0168571033e117c89981cf21de16dc07f906b09a205e40cd90d90f5602dc133419b8fe61dac4dd8c9d164505e600d87f313760f841f1819b0d7503fe2db80bf00361fcc469876b137629dc1d8804301fe22141f08179193a08ec6ce93271a3634a4269899b06463a4a07fc6fb0fe60134021920f003a088c3a4871704d62b22016c64905620acc22f91330b6e00b486c87ab20d613440bc8069016f0ad43ba97650a4d00b605f804d00360ec4344946f149629445248a09146a3404661802d07c205e473193210e9209ac84a83251c7d00b6344801b0b6e12fc02683b1008621a497688850ef2483c00e84b704461d241359095005a2ecc5fc8bc5180e03fc5b8402d9f2a00b432b846d0bb239d405b42b38036010c32482b3226602fc2db84d105820f840bc934d2572184cb78871528de2a245248b8919862c8a160c2b308be006c89990ef0336184c00d92b9226602fc0218c1d2b2e2c8c5c48bb3105a2e7a0cdc6490b6e1344835971f14d248c40cd42b38036010c3248689226602fc2db82b3097e2b8c44283e1064a2a22159ceab12d10ac600d81cf08bd074e0bc816f03da16fa0e7c649226619e4877861a822715b464940f197de10d45c9401b80362ad4328925115b203c400d8ab50ca2108445681130a9e44e2078c0f115b106be803809481e3006c07881d3156a1ec432882b30842103c0e7913281e32b646b4801b081e184c55a865105660f8407883770d123ec42db84bf0a9631f41588b230cae29bc53a86c11c5623cc0d78475059508a6906888d0cba2f220f6c02f11fa186a0efc2c12a9a2f9a046c6a90f0d02260ef808d174501be09b909a8037022400d86492b81006e0448e9703da1ecc78092250ca2194c31f864911ae0eb406c801b183e4344a858dc880374da41458b0b00de29a400d852707a107b60f688550112192422e41ed8112489432886531d2e18fc32480f106ee0eb407e80d906e64ccc22e85c3183e134c0f6822910ba184c5248cc3188e3364b07422997de2e9c5f28b65172608a458941edaa2207b458543ad8112192456c417b97de2e9c7488464811305ec0448855011249a422e42c18cba4fd215ecb9320aa3972158cb291bf2303c81d888c83bf19ac99e408d979a2f3c21d91b6811303c41bb83ad0e8216dc25f841f117603c4928841f0b6e44cc06d8741009a0ddc4428c41241e0ac400e82c1057a2bac3a48269047e2f7c04680890cae077c9a8441fa266036c9ab441d9202119a1d6d25115b10e7e5258a091ce10d3e42b83338bc61daa159cab5081e1efc268825b875a16fa0a2cb1f00d103c61598f0706663c0415988ad0c9203c40a2913301b64bb461f840f156a073e8b185b7163e43443b78e4304b6073c2ba42b381e2234c1998f01028a1bec4dd834f24a23a5c329887d0cfa2b2439a83011b9207cc15986cb0f42321a1a7c0f106663c0478988d682f7547c97640f186663c044dd81d327562acc0cf817b01b24944311863f1d2e21f433e809f0cba2b245378a6d12f2275c0788e890d7503c61458b0b2b060494078932a82f74eac2b8819f0666074c55987a5101605144dd8a7706ee1dac0dd834f0c7e3a5c04f865d053629bc5368a7512f223cc23c817b0d620c8428090071dba19642d8823514b905ee3d288971e0221f474b8edf15d605ec5e8434f9a96531c44286b10d760f84284899b1332260c66183c9013e049428e802e86670514199819f27560d3c324935924d222b4a088ab50aa6153c93c9138869f0d3c199c905028a26ec21d841d11a646dc5378e2b06661924469800f0df616dc25f8e468667107410881450df6234c48289bb087646dc5368a21192629d44798a731406275c53789791c562c0c56496b70a0e003c4448bc114ee0ddc55988d70666220c311863f1d2e197420f876b01b20e7a20fc50f0a1a142c0dd8f4b0bd211e44078f3712561ad42644333956610ec53b83e1081e11d436d86bb03721cbc199441d9ad22acc20e863f1376027c5378e2b1d2e107c0a28bc1001e1bec2158c1f097e1ba40f98dc8885726ec559841d0c7e027c53a88f314da288474b97970876051437d83770ed606ec23c82f3083e241400780152d562c3c1388ac9042a158a20ec9bb06ee2acc21d890523c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x502a037c05d033e006c3f989bb001e241403786bb064e10d400a8e5d0da63844b5a8a6f138e049428386030c7e00ba037c05d033e241442b802d0036023491588d70f6a034c037807501e101be02e801b0fe601bc4dd40f180ba067c016808d2456235c00a800f120a1b4c55988570f6a034c8cd8a6d14421d7c00d87f30e860ba474180a3033e466c53a88f314de25e44b789bb14ee15c490a817d064a08d48e5802881a700b4046805d002a13a4482801b0fe626ec0d4806f95921ca49c2405d82360172030c95503e1017602e8ba100ba00b42f38ba680bb0464069806f005a0184800808d0f6a006c0168bd900ba25ac524885d182e1c547fd8da480bb006c016808d00ba197488c405d97b20f545c98c5707c6017442e8743149629246948cc3067e077c0f9963c80c30464069808d00de1ed400d802d17b21b7431f888507c23a4c078816f1496294452a814d1a52260c50b88f3178a2e7ca7797930e4a369403082410e8616dc0f9963d03a607b46008069024a1f9c655829b079a119c0ed91c682df18fc42e8ad90e2a23520a6c01b005a046431f808d00de1ed44428c191d262924661814d0cae1a3c29d93f52eda1dc41428266829b186c30b816f255d03c600d8119011a01bc3da863f110a3a4c069880b005a2fbc5c980f10b6e017412484cf2ab2303cb7886570c8504660d78ffd003600b40468bd900de06e40d78c190232292466187b50cba2244446814d051104663da885d15b21c5407f82e902a6033408c4289835e06e432e919b26b505360a69661085e1f3c208934d08263d6c78487430c1d09ae194855e835f06e4069806f1016006c0168bd915462fbc62b885d1496292452a88ef1a52330c62388f3209e4c9c858807b12ce06bc192843b2a2e1f6c8e583048373034c046806f0f6a006c5ec863f110a0f849a684d10b7e02fc18840d3803600b464f406f803600b45ec808d0dba426c46b8d892456034c21a81b9064e0f8c1dd826b00de29bc5368a7512de260c4798da50682472c2f59479078e05f40ed8207014e252448f80c684d70af45f48bb914de1cdc01841b9803600b485440d397262e5c5cc8b8d0fa61cdc1898dcf0c7e195c069419b826251920cbc3271202264c4ac9171052d046e42a811a82f706e49fc408d811a21540cd41798f1e371a0a6c891085e165a08dc02d1831029631f8c5f11ae1e9444280b726990236016909b011a066c00d811b029a01d400d85c3005a2acc32e89bb0d7610d43f983e31e7205e452b8a6f14da29d4b62897909ae23cc05282d500c216020a6c01b005a023408d8bd902f6053495c86131e7229bc5368a7512de25e4477898311e60d842f5885d182e179c5cd933316ee2eec120869507c651e464a834115623b74883830482f72f6432e8aa307aa2e9c5f28b9316fa03c415883e310ba292c5248a551306330c47983c9192a11d4099860111fe236c7c8414d974e2e4c158814c8237006c31f81570cae023402192b9023626ec3f986bb07c6406c607411b8036010c016863f02ae195c046811b02f6179c5dd417b811a184c00d80430c7e055c32b817b17422ddc5c68c0f091609220bdc02d0036023431f81570cae010c2f3811baaea0ac46fc408d811a00b4434811a811b006c046817b04d61bec0cb80fd005a2acc3f988571376317c46b87a5008615c404f832514da0a24295934d04ce0a2c365871b1fce385c56481f30ce90a2602189bb0fe6027c53a88f3064a29bc4b791cb0d960f0a135c17b005a317c46b87a5011a006c5ec819704d65bd414442b197ca1cc45dc428998be21746e78a490f9e330c926889108ae10bc43e83d684d71974337867115462f945be96f510ba0c9436582771496292470b89a508ce07ec4804223adea27220d7cb7d174e5c6c0708325035e4a520bdc08d003600b40bd88570df6003c4828bc11566065c07e87f31376010c2b8809f064a29bc5388a7512de23cc8e583c3098e142c2c786250a81065e0168ad882f7006c5ec817b14de23bcb7a885c82f75084016808d0cba2f949c7873102f502360168869011a046e0cf805f02350236016819b0c7e055c347853b04d6195c11186fb001e24145e0828914de38ac56c801b0fe618fc2dd85b701ae12fc04686e907c24d34101852b032d0a262b8889084d718fc62f829111ae0f443d2851d27c9088e00d802d17b218fc0ab865721522b642dd80d7017e02341f0942114de25bc1e0419b805a1172078c0f1174d05e64dd823b2e5a25aa05bc51d03fe00ba04ccb3f16ed00ce2df90d1005d00b622c88c1005a006c0218649006626ec2b8819f0fe605e405b86bb0336210c2dd85b701ae4bb461f84231d260ad40e7906b0ee25d943ba87cf0a4e0264708419b803600cc3f989bb005a15c40cf8649008605e405b86bb0336006c32490d91d261eac83583e3064a010c8998267017e033414487710f9e5374b8e419b8fe61aec1f183250c9244cc2db80bf21a20d041e792e712d502de32488e70b7616dc07f80d7019a02dc2694179864a234c482800f042246dc7018a6f14da29d44b78a2111e6472c0bc83cb0d760f8c70891d511523d0a0bcc8d3120a46dc5378e2b001e16dc07f84bf0d123cdc37d4033805a192400d80330b7616dc06b819b25da30fc0bc8e9308460ad40e7906b0eea5d9429385a50cf2) (ReplayFast.packedGroup 6 0x99c40141fd800a522a0dfcb391741031eb148bce80af015c0fe82fb1fd20d1c23d832b037e24cc063428590b22eca13fd09f1496282467491ab0a6a2294185892d052e275c69489f704021b3c023826b000221ec19f890110d6469a139c8cd2826001a133c16702d20d1a12acc370ec20a841ff402d839600b2125c315002509265e089e68487439c92e81d084230fec101914283a313ac27785611f1d06b68e6851682ef07ec5e341758a4222aa0a9d37901be0d920a8c3411a7621d20a7c3fb0406404209dc155114a0ff4781867919da07fc16940cb89da59346748535235201c44eb866b114a47840f88b151206169c25692c681930ff46768167151101160a18f0303fd0106002819f099a29dc2b88b11137500d630b85250efd00b6203813a803700145d48bf70f0630ca002c01b005a2904016827f003600b446280050c9229f46a4815315921fcc37d8acd0d760804193814f11a6099c5568cf5140e283c2d48cc31916333c42182550b760844b1880bf192617fc1a283b9112900b600d804102a20114677802d1566067c064865d006a0efa064c04102a2006c0228cef005a124c686800505b901160208d0d0082054400d8419000a0324065863f005a234c39a8d15110a003c48286fb1782067c23b87d3008a0ac40f98a6d1ab2288424486290ec1054600d8cef02a103260a9890517821bec0078ab3000a2b240cf865d029e234c39a8def1da629bc6f58dfd04862f6a05cc1f9049901166f586e51f3e0c42020c0050036010c0a98ac90fe60104457817719de011456686fb11a602e435d8201155a0f84664404185a203240a9819f15660014564801b08d6003c482814f11a608440ba8def0082197431f417594e228d4806885681930b440a987f3000a2b2437d8201033e2acc00789051782053c469873504222ab40e88deb140e2c6c6528c8b01910116022801a82a7006c677802c826f19943f48dce8197006c46180ca800b053c0028137005a210c42b802d0bb60a145594005805a1bec3658689026e210c53b88d300360b4400789050fa200140cf881f0b5205443f98043064a4ab46c089d91282383402284e109be25dc51286bb15a645d44de89a920f10546016801b083202e2002c02d11a60b4448287d1001e1a2437d8137108629dc120801b08d60544559810116364d7c13b8ed3090629bc11a829d1bfa0c0c834895f12c62b3c0028fa282a300b446987d10d96006c46282670c9216a43358d49035904de09b814f99de006a065c4b50f7a34f40658d82827711fc24e413784e621540168137033e0b441088905001e2acc469801b08d6215c390813b1ba618fc5178cc3008104de01682d1033e2414007802d1566234c42b813b0c7e1bec55988d310ae1a240ab86571cd100b6016801b115e0ea409b91270c9233342a9830f0b7104de46c802d805a09cc80040ff8b2a1322016c0ff1a1a00b207fc1370c7e00b416882c3079618fc07f4137826e0b441398043029e0b0453788ef02a249b45dc414f8086053c0a8c2d104e6054460e831282a31f4c617414f80361024021802d05a20b0c07e827315462f9c82a8b7d1772306419287370b862174aef8dcf0d2203fc2de8a4b14a229243388153099e402450b8c470146092436b814e8233119c4808912806b006c20c80db0c7e4bb2016c13702320b0c0168035003500b601682c301fa09cc02192b9184a292c5248cc3188e05d40a890b70cba11da0bacb931832064c2228c370b8609f2016c02d026f09cc2c6402d805a04661398348805b0b0c00d96330646010c13983b7184a292c5048a2114a228d45248cc3005a046400d840904e618fc09b8885085e3aac0ba8a3d146d04666128a4b141228845288a351492330c125802d8e562f9c82a934716fa3964649811903b600b2194c53b00dd0c8e00d849302a309cc1618c1902a2006a188d1b70fa610bc3148c9285a7188c30d42d1878a006a037c7f900dd0b2e30b861b013a44aa161c27315b10b0685b865d2c762e4a139c64900362314893827310fd0af65c182b3864a3e12158cdef236e195c2178617147a589a144c66b17690a16520801a84ff0e8c00d4267803623143248d4914fa12d452091270586589c66683cf23f5096eaed8760845b0a5415b82d109d625241b1822d040d0926331892109d603b452641df846a09fc48841d3a00e2b944ec41b98cb60b4a0d7cc430b3106a692183a6829b1994333814c82fb2e9cb178ba282df587c528414d80f606cc4b3811a82930c9c1f18fcf1b4905061c88ea882532f2ca8c920c824b10ec792411b88f22cdc23a4075964a01d208cc6cd1889044e2b8888e81e30dec74340a584821d32046c1410c3501d6465881680df004c0a4861a80bb0a4c4a5402d9bde46dc3e9926f032a044a00dc05d005a2ae402e819f005a2acc00d87f31376023403787ab1b12235c03a86bb064e0f8c21a80a51bc229b44c183c704e21dd43b8976510460ba437a84d10a4d029600d805d0fe626ec03a86bb07c60c9c016808d00de362446b87ab033e18fc86c8e9304b6133c22e80a5159226ec21a8e890252034e4bb87cf13064332052c7ab0e862a74b1e8e830282542c30d8e4f26f614ea03ac02d011a01bc6c488d70f5601740cf8ab300361fcc4dd80a5064a196456487432c7a1bd410b84d11d2e)) (q (ReplayFast.packedGroup 6 0x481c437932303f605a41c282fc83ff001434e868910ba292c5048d6d15e201c4b4d8a49188e330c5288a17094a2fec0ff863505c200149d485e12ea907fe3448ce90a6a28240ff40998196015c34e80990e321b2c42e8a4b141233a46948d6d0556088c5c48bb3186636643cb82851dd6200a142c71910ba292c6748c330f2e1b2c50482ab1a52229414b885903f624046fd422f8b5237ea111c71910ba29246618a4b1016090434e82230c6a06245ba807115e22e2c5d586b7008a186c32b867b11221a0400941898e3221745248cc314a2285c71b8a4b23521b2c5048ce905562954479822f031210fc03f8867023508be38c86cb238a38dc57d807b07f2259c61d8cec84471c6442e8a491986294450b86cb238a38dc52591a9141233a41558c4704a60c0c5ba4099919a02641118bc5021251f2111c09917122aec365871904461d4402b831d119a032c1178977178a17b45ab8a1d039a0cf4979822b25720f842178b9f27c20d8c06f823526f2047405f806906820a6c4b8896b18da26044d29223032f16bc0cb40998e32088c02b831d119a032c42e8a4b141235b404c863502122b4403882852c19026638c86cb10ba292c5048ce9055629246618a51142e47146238099060722949f38b1485f751643e585a11db5026614e8b7304560262155c79910de0aac372429d8e3221745248cc314a2285c525829d07de56aa14ecce921da1c6436591c523522c5440391ec850b1adc022976d0c3600bc35c867b0a3a364a0e5cf030c96072c2038273106108be0388b9f0eae08ae4668a1d067a4d3a111c0cb0f061c64714885d0c46292c504971081bb00146948a090d961c6455b83ab08ce28a413589d9265e24040fd80dd1941042631a8679133e0b2a065c005170e001434e87190d9621745248cc3181a294450b8e37019647145258ab703fa170c1118c0514563c946e781950212119a111c00517860b4c40587510d961c6442e8a491986294450b91c51c6e311c5258d291412088c65086e70d9e14f49f38005156e0eac2338a2904d608aa111c00510161d444eb8a090d961c6455b81fb27ce0e0c2338223125a240402c84c7264627647c884710a661b8a111c005040607ec50486cb156e0eac2338a2912021e744ec822304d508ae997879c81970014606885d1492330c5288a17238a292c55b94b9149e373c447819508ce032c084c913064a3b2c43040cb9d960d5a02bc22b0212015c9999199149628246748d2901962dc410082852332292c5048b710402481c6038d8d0ef2425c9998ce9235601c45cf85351ada294450b8d0108d608bc452829512c2448c5e284f1181508be31a86b702771b1c12540cb80ae08ac8cc8a4b19d214d49998a091ada29246618a51142e34a4084869d0276129471b91a916d60804065965d1b32094c14e40cb800a4ccc02b810904564664525813b094a2dac038969b1492277c6238cc314a2285c06593a9045e18d4170c6790652185c14884510a3a20e2117ca0919d214d499981ff9ada229413f40cb8d9647145048d6d019618d41009035212d04ee8cc8a4b19d214d49998a091ada29544798a4913be311c6618a51142e01c40ff822f05c22d6c5ae813b07ea497457d42e199d214d40388d291412080442c8b8b027609fe9f38afa845f1b2c8e28e37101608bc674853516c22d747528d99162a118c49b8aa0845f34a46748a090402425c42c84bf045e2e8a0ffd199149633a429a9333141235b45248cc314a2285c34e88cd03fe1b2c8e291a904fe1b1c12587791e0638a4650886f02aa200c0fd833710c509fe6748535030207143428b150d86229431a424b919a5db441e883f0b3e092a0ffc3e72332292c9998a511a0229246618a091ada46a43658a17238a2334235880b00e233a43a882011b1a1de41708b8f0d8e2ed4367827f0c6a07fa13fc2010a6a22940f88295084e2584289827f22450b865258a090402425c25f93331ada29244ef8cc314a2285c117c0cb131107fe35b81ff2eda186c41f867b0495032e36585a913b20cac065422b800a042402b933325aa2a2c5c48b5910ba292c5288a49141246a450b8cc3217e59341158b7327c62de41178b7504a60b4e31a808884a721745248cc3139607c41fc95aa845f294450b943f2666233436394bd0f9e46f49a782732d764c342a194a484572e24999885d14922d6462386b28213015c34e81090f063ec499991991bce292c5438af116d104263c1933317122e045ac92e910ba4f346e789e514962924117822b141233a45108cc3265a29144378c91111e0ee44e14057800a1b2c6068b6f266646646428a4b14a2292452a8a091a52340450b8cc311e60b8402b8c051456341a02bc0050ea22dbca8490970a7a1b2c8e28e370ef22e1c34e880b05a62e741818bb100ae3a949938bd30c6a19e40ff861a80af0eac514879d07e20bec59d91f100ae04241294303800a2e1c5b79509212e14f43a8880b05a62adc235832511ed0b4e0028ab705a62a9455f42e1800a1b2c60694b91c110b761938cd285a70fa44b942d1800a2f0a0a4c00517622e74aa8814885871e4c3158e28858327cc41e42b1974e10ec4ba41578c6a055a09bc6410651043e087935481df00145fb885d149633a443783fb1492330c5108e290c6218bc55381370aae03bc1709682853b) (ReplayFast.packedGroup 6 0xd0c383931718b9047e04a817111160d8a084c8cd1776072c42e8a49198629446808dcf11221f3c217810905e60c5418e831b000e2d9c986899f04621cf45a64109919a0bea082c0cb006e2dfc06e96f5000a18d45fb8bf910ba292c5288071142e2e54a1380ef808a088c151802e81bb233408440cb800a00dc5fb80cb293a2dfc5d48be517f203740028ba917ca2fdc53690472a35037600280dd17ed032e60c803717ca5bd4002846b006e2fdc5fc880b16fe2a9c42e8a4b1492294c6748cc314063be494e80cb062619743138ed12982466c3f78c2d0a721ab42f5879a8197001401b8bf917ee21745248cc3253a2dfc5258071172a311c2e1846b10162a9c07780b7008a4d3cb0196b3020a12440c986d50dae13ac33180a3045e032a077c00517ee2fe4a8c8bf10f06373c33380ee820b001401b8bf710ba292c6748b7f2d6604141fd886f055a47f2082c00517ee217452589d91492330c94e8491188e064c1c1906708c624c42758945123233a477c8a531406294450b8d011a525a0c535862f10da14e4082820703ea0b6a082c11f046209443568367020a06f202bc3250d960a5c15b890112ba07ec0ef403780ae236401b40b38b6e16f431180bf02a100de00280370d12015c42e8a4b141235b45248cc314a2285c96a942321361b2c8e280b32d9231fc0ff8a2b2222223a0ffcce90a6a3be458a40b3800a015c01b909b0d1221745248cc314a2285c71b86cb238a28d452592d5284611ac0ff8a2b180a373c668866708c60eac4af89b5064a341c4ec80b31fc507fe002909b0d1221745248cc314a2285c5258a091ada311c67494230a6a3be413f40dd99d229fc6cc4037800a00dc02b871910ba292c5048ce91ada03746068b8917de2ecc0388ef90566366419d8b9f0c46189c022802f0c36149429181ff0a76004cb8381ab1e5e1a320ffc005149630340388b9f07ea0a441ef842f15210376002871910ba29246618a51142e292c6748a090d9603745c38b7d16ea0aac63f880915f5037600280dd17da2ec460c871910ba29246618c7f0bd6170c38c885d1492330c5288a170d9647146238a4b1bf6213421d888f0b364f820a4c0052aa2478c0a440dd9016037438c885d149634a46748ef907fa2e9c67681890402099a06ec71910ba292c67486cb14120aac5248c471986294450b827e806f015c01b80dd03fe2fbc7ec871910ba292c5048d6d1492311c19282a9046f3bcc11b824685530014365871910ba292c4ec8a0919d20aac77c82b300b6271415b8a2d132a257414b89ab03e201c45288a1714420aa47a38c011e7e1b9476884a9099207ec655876485531b2c38c885d149627642e18b9f1492311c5288a1710161d44154842f08fe0d8c9f08559046a02bc3f88ee30ba10aa638c846b0552113c1b182351202088a154c75113661b2c405818100ee5db43f88f710e163b2c25784e31202169c15480a31e061494320878885671e5c3178e2883ff1c6442e8a4b141235b40ff42858b5e189c289860884470114b7680b78c7a1e9c05b41ff8e3221745288a171492330c52586cb141233a41558c47064a032413f40dd806e1c64365805710ba292c5048ce9055635b45298a031492311c6618a51142e275c4058b8916fa46a48e2964d03fe2134a2285c301ba18c4732887102b605840d7819309d60e0c11189451352419c12082050dce12a4829422f8a4a195c3104223909a2d6464d823106ce12bc05785b2835f18c432e85af0c121ab428985e7035d07fe02b8b7d17121c6442e8a4b141235b45248ce9006e511406e91010c622dcc127887107c227bc02283d9246211fc29d810b8a46188206ecb890e321b2c42e8a4b141233a41558a491986294450b8b7d0e323bc457d40cb9b9e59843e780a30a4a1ddc31082910a7501662f38022806f0014235880b00ae2e1c5f68c0d0e321b2c42e8a4b14a229245048d291442285c6618c47238a38dc60c85c3019621349978037076e03740c98383075601ec83389c512ba09ec0858751008a016499684a90b6602ac0578a8927c20f84217960307b6028c14885250a76188202cc71910ba292466186cb14a2285c8e28e37188e21340c983ab14520e0c4c5891d14962824694932f0f3a0164200834103eb17ac9ba410b800a30345ff94b9149e12bc6d640dd800a1c6442e8a4b14a2285c5248cc31c6e1b2c8e28bed23363bc406e4037800a1c6442e8a4b141234a4065884d265e294450b8a49198638dc36591c5188e260c5f68b9d231a0e0c03d892d12ba557458b8fc523c6336411a803681bb16bc06e40cb8e3221741598a4a80af015c42a87191fea032c02b810b18061c6440f869d141235b40fa85a904462f3a0fac2bd0f1a4c3a085c0570216032c42a80090e32300c40f8ff50d9633a419289d90b522e8c0fa8bcc8217015c60180cb10aa07fc22f81cd074a4bcc085952d140a167c97241ff80121e0c42a81ff142625dc4a6846b0012202c38c822f16c22f341008d8d278a283c2c18ccf064a1c5c11887e5067e4a4c1b3824d032229aa117c6cb0e32207c2d485e120ae2d7a0ffc6cb103e28246c68855045e2d82065c00522fa015a04cc00522f9015e002869d00ae090406580990d124b5442e8a4b141235b41118c07031207fcb2e42238d9621745258ce90a6a28243c68d9b261e))) (q (q (ReplayFast.packedGroup 6 0xdc0048bc115660024007818f0fe6207c3138325158a4ad201bc01b055200dc04381a70036067c37d880b031e209c4dd8ab30fe629dc38e816b14de29b453a896f19d223cc29a94bb1df221bc1d6830b0dc2258448e833f068e3b64195908082d726ec0b581011af105ae4dd8ab318fe4a7438e871b0d961c540c788270fe6170c0a681b3186629847158357120a00548cd91e3191e323421e816b09d61ba44ab820303f609ea1abc7f3156626ec2e1814d0d762b241ab86570cba02dc022861b0c823c0c034915b063210bc737883e86af35e44dd41b38b86053435d818f14ee003c37081b30cae1974022861b0c460c946a0403780362acc04381a7006d053663f818f14ee0c9c0388e5d086a303c4bb899b0ad6442457c80a90ed100de00d818f104e26ec0cf87f30df600dc1db814d001e241400a83571866404468c8c8f191a298452d81fb1bfa330c71b89c31d9105360c7882713761fcc53b814d14de29b453a896f12f233a4479853529763be4185891d0ae208ec79482d4829b202c4dd819f031e4a7463f814d229230cc8088a6114ce080c6fe88f31c6e118c4af83050ae246ea0a6c80b1376067c0c78a770f321e5c0d986570cba02dc022861b0c4619046cc806914c2299c8ad8dfd11e610bc71b8041029906ce3cb87990ef231fc94e9639111a156c0d984eb0f9e07c41d6837514ce16144798ca2875b14d4a5d8ef905290eae1d186fa810f006c0438a9e806f1fcc0c786bb006e1f8c20d408780360aa400d86fb0746021a1d4c90d2502118a1d1c71b10ad0a1e038897708361c0458b40bd817a063a043c01b010e1bea002c005050d0e16002861e86ef0014b4d4373800a318a1b0c00515290d5e0028a1884c700141314349800a227a010c00500410836002820c868b00145154343800a5ab219dc00522210ce600296c8866f0014baa4323800a1a6a0a3c005028d0c4600290c8861f0014b704303800a5be217dc00508510b860028b7a85af0014a0342bd800a5142156c00529710aa60028b6c84ff0014a794267800a51c2123c005169108be002955c84470014aa841ff800a53aa0fac0051821077e0029312837b001455b41b7800a23420d8c00517fd06b600288ce834f0014451418f800a13320c6c005176105fe0028b8682cf00145aa4159800a30120a8c00517d9052e0028c0c825300145e9410b800a1092084c00517ed04160028b6e818b00145ce4087800a067c55987f3099a29dc3658087001e241400a8d19083603145308a6314b638ac6fe8a2519863cec3728c912d5638dc0c7888c818b58d468c86cb2976399477c8623056e0a544ae80c10cae1994333861709d6141cb5a8c9105ae588c51140c19d924d7c536914f2925021e002819f0d96202c2e18ab30fe613343a8803700a6197406093811da258d45008a6d14c21fb43f788911c56084437286e303f6021c08480c4810f00142668ed114b6268c53b852f098a578c04385b1031a2f1a062ca77052a0312060c0051566067c3a886cb1016170c2668a770f2e03045308a5b14ca37f46618a03238a38dc08281099de2118c4f5817f000a19742668627122a1ab40db85ee820b330c01e80c59de213aa060c005099a1e5c3cc8ab30c4e0edc3a8819f101629dc77c8871007a05fc185892d052e197436580c11402284c53691c51c6e2244326957709d503064d586cb1412030480389d909924c1448040c193ae34a4504847106720cdc83c924e80a7088c022847f0d16042a01bc0050d961fcc2668a770d760c9c03883eb142629b48e28e37231a119c03d84eb1236257401b805310de2b048088a6114b637c44e389812afa05649ba405387d60c9c3cc803d1df218c452d8fc71a8226040ac8676806f001426687f30d760fac53b8037007a21bc560901114c203041018e2b164100f63cc8b46806f0fac1938631018a3f1a00dc01b006e2154aa7401b800a00dc5fb8b7f00362fcc6138a4b00e22e5467490f514aa23cc5248cc31a521a245538bf90dde000c4468bf10cae00f45f281051752014c8738c330c461e4c129879f100601bc30d85251542099c0a5948703e631da082c00517e61a245fc86ef007a2f947928bf7184e2924661888d032a195c0018bf1085e292c0388b9519d243d406582c3114a577c9419682819718d43cf806f0a3a3b6a01ec0051e4a2fdc6138a49198622340ca8a4b19d243d45288a17146a2a9c94e85dd1df2136cb4182971aa60b5c4d981ac803700dcaa78855000a00dc5bf8bf717f2032c01e8109020a54647d88bf10f06006c5318a5b144a330c3af81291d92141c31a81a68213001401b8bf7007a52745d480cb0d3a2fe45bf8aa70b860414a8c8fb117e21e0c00d8a6314b6299c5128cc311e61d7c8588ec924ba159423389130a1e17fc13589a4820b001401b8bf7007a2ea45fc8b7f154e04145258a6d10ba10ec4e98701111d04160028751006e00f45d4880b16fe2fdc5538ce91a523664619853f03624a8c0b382ad185900f601b954f000a041401b8bf717f200f4a8c8fb117e21e0cb7a80a790ba373c7148a4b0bea226201ed6f5000a0414065803717ee2fe45bf8aa710ba292c5288a4911de33a46948071142e330c62388a5172a413c5dd81090ce25acc248900709d6119c4a2811f0b62276487896830c5600f443680a7015a) (ReplayFast.packedGroup 6 0x2e2c5c98b5b0e4e29fc67640a38146306207fc64100d1028e018908b01462e245be8b5916e603fc3938b8125d221743698cc12979028e80080312116028c15e8151020a04fc3938a51142e03fc72481b081ff03fc02940a3982e028c09f8a51142e30bc2c38c08814700042e1846b10161e8c029823d01fe315c5dc8b6528662174192838914a22924a8b8d01142e330c623844b089a159c1b38a6b0706093435f892503e603b49dd9783014503fe00080ff14de23bc09fc85d0e4e302207fc65d0f463364446808facc210bc3e796bb011e08747ad840707b100c60188c1881af1f3c2e4407382fa2eaa018d0a9028640040008073034e053c60b80ff01ae2a8c1588c570061035e26884cf01ea04fc3bc87c501ae19749c08a6d284104fe26884cf0e863a0cb10831900d204fc4b28ad881eb1d0c3d182c1153a3a0cbb6813f2d3a03d2039d0a900e6050e0a885e705a101ce3a7800102ba05ac268934f00e62b6206bc1430c8207b2039c3a5153a035c0e381770b7601cc5e286230ef21c947144177874a035c0e385bb00e620cc31186410ef210bc4368e2914b62f8c62b416b81fe00020b2c6410c7a01a2020c31d0e861e8c7f880411d060ba42688877269e2a7409f896507b20134244826c82bb558c0a7c0711496217462b85e7050e2f12093c98d03e103fe3a180ef95e659ca05dc725171901063d184b88003006c37d83a30036063c0208827000200242948bc10fe60c9440f86fb0157215442185a91c1a12fc059404180360004004852917821fcc37d80ab00822b22055c325103e080438e8ac520a1010600d8001001214a404388b5031e0c740208a6110de0f8451d80a990aa117a020c01b000200243f98bc1064a08cc40f40018002006c1d540018036067c3f986fb031e00044dd88270082234c3c68c35029e29845318a5b14ce38ac4b78979146a330c47982430ae208ec054939902be2c8204bd6bb0de5010600d818f0df61fcc00088271016021c4dd819f031e29dc2b88041064a09dc4e98699012e2c1c11a80ab040602ec2d789010b4e258c18291bb133633a443788a50f2e07c205dc63513c502c698681cd067a4d3c03481c90176524202bd50d00d1000600d819f0002210c02b808700361fcc53b869d0df6063c4828af114260d6442b4057803600040cf82a90036210c04386fb0fe61d4402b80b10d7603bc2d486cb02ca006c42186fb0fe61d4402b80b101fe1aea077c63501dd02c60c7814f0d9629dc193807107d64a5c5098a6d2022298452d955f1c6e07ec71589c713021b8c2d585ad10ae131c2e88959024e573a02bc01b0df61b2c4058751108611ac3f9818f0f321e5c02b85a9016203fc5648201064a276458c40ff810e08ac22f40b18b5219ac36587f3031e29dc35d817b064e3f0c31692550fda201a02bc01b031e1bec3cb87990d96021c34e87f30c6a03bc35d832700e2284c536955f1c6e02c45648201158611147e4896b1122015c4d285cd0e1d02c600d86fb031e1fcc043863501de1aec0388a1314da38dc365955f07d60c9c3cb87990ef21a7418e88571e1613743e7870f057251642d084d300ae3da47e34057831e1fcc35d83eb064e29dc40190d702ba25ac4c089a52afa2d8c2d585ad03c211245e340018036067c00082a900361fcc04386fb031e003c0a78bc10fe629dc34e818f120a2bc45368a13001e037400a91e31b9a47146ed8e371d9219c4472846712ae0c942228ecb229e240412d40018036067c1548001010e006c3f980dd0df602c40c7814f0d960c9413b805710da4ad45308a5b0b6216bc71589791bfa330c3728193238a05da02bc6bb0ea2063c53b86230c5618b407f80570ed502c63a8818f14ee02c207fc8cd067a267c9a7827281631b2c193807107d64a5c5098a6d2022298452d91c51c6e080c0fd8e2b138e26040b59323032d0006043801b031e1bec3c688d301ba1e5c3cc87790ea21fcc53b86cb016205ec192827701fe298452d896f12f237f44e38cc3238a16c42d7819308c62f1c0f881fb23d6000207fc8cd076e1d4437d818f14ee229443883e104e6015c3b5822b133e59d4363831b04ad015e0f88277064a1b2c0bc805712ee284c07f417b8fe6063c53b86bb15ea0c9c7e48a6114b607ec4e38981032d02c637d86cb031e1e3446987970f321d442358a7710d618b401e81f101621aec192827706e22b24115876b02f2015c2f9897714da35348d284ea82f3213c4a089d912fa285c07fca6d234a471423140b18d9601c45098a6d238a38dc40391ed09d5021e043868900362acc37d8037103e063c04388d3132e29945018a63146a29847158a5b0f1a189c3f98a77016226ec413914303f605e4482832504923cdc17c91af0b6216bc2d38663122e269c0dc817b0d5a164c07f417991a61d44559881f031e265c52d89a314c628d45308dfd1c561e347238f8310aa210c1b085db0a5e129c64c90788163006c37d87f3006e021c469818f0f1a2acc40f899714c2084452d89a314c6289451a8e2b14ee55849038e4703f602c448280d110a102c60c78ab3103e265c5308e2b240e07ec6fe8a63146a1e347c18d8d1c8e5584365846b14b6268c3138a770ea205e442a884306c216a46a89079094e271c058885282f316540bc84c3059d05ae19392b512021874b3f40878036)) (q (ReplayFast.packedGroup 6 0x28c52383e1036235f42ec809d09ce542cbc140a385a2028c082414980e2292c143885c821703140e288cd0116000405d960d10ba1a1452586c319d2188c325930d10e21f1418d83e103da35f43bd85d881df043c018800101de063c53b87f3033e1aec193807107d6266c5368149021626ec21a8c0f264e397457c8b07273211cc8e48015017e07cc0af82f3163a07c43d1937f058a18ac1388ff282930004018810f0fe6215c0c7807113c225dc193819f0292210c33585a909ba174c0cd845f01be192c3e2815d0e8607bc9bc82e9019905767ea8ac8829300c44668001021e1fcc42b818f00e229b450983eb064e067c2e181490c4600fc38a874315920574482800f002a1b4c9e28cab1bb6287c43a84d9112a298422489c70b6206920aec64b0f8a4c34466976d1fba167caca80128293063c1f583270b7616dc8358d5b017e13442938341032e25c44b5896f120a003c00a8a2514c21b4c8f2875f0bf221d2077c0010062043c0be80ef029605240bf40a383920c9c0de80fd0d6625dc6948983200e39b41a08ead03ee04cc4d78ab0807f4c3418d864b0f8a028c423883f1e2a566401f86bd25520bbc026849f257a09a41d9414985a21c94062885d1496292469489831986111c827815d031a0524993869682bb0b44392885d1492311c5288a17018a192c98687c502d60f840ae88cd01460a6413f416b85a21c9442e8a49188e292c6948e6d03e61b7c0aec74302b903be0be8623006200040778a8b17122dcc5bb87251c52217454081e10ef229245ba8b81188e2334bb691d902d503be0be862302e62e7c5e283eb06b900fe98680ef2dee0ba44238f15007e1abc6a785d882e705f43118031000205cca518ced0e2a02ec7e481f30dbd05ce311800102e60fac7e48ced03e61c5436f4173919a188c0008b8d0e4a191c325930d10ba33b43e2831b07c207b40b9881d153a07ee1d984a082e70a640b941ed919a073451d849d16b610bc95c951683c321747148ced14a229241f78a171986111c59a417d821e00c40be8ad128fe07f4b068071149629b442e819b0ffa303c39282888337117c466873f0b3e17c44cf417d821e000436e880b02fa066c5458b8902fe2dcc0bbcb7716ea1c9421a885d1502292c5248a5500fe18ac6748cc311e605dc93b419b8336052c0e3cb9f178a01c43928ff4833705f408781c7037a0634062822305a20c9c392885d149629244c18cc30606066c8278447181e180409981d308cd071e0be94a3021e16ec05f92b90c260d047e3896b199e330c4c08f390bee17cca1d884f151e27d45c5417d821e00c400088cd02fa2e245b98b770e4a21745248cc30b6e41ac6ad84d10a4e065caa0417d80622334087800102fa052c55d8b9f2f262f1403883eb0e4a25dc50985ed16ae41ac6ad833d0b76149c009813f1f3602fc0cb82c716e2075c6008c690da62ccc6558443083905f60878031000205f406282d1119a16dc8358d5b09a2149c0cb81b1038e07262f68166838f04fc523810482fb00c408788cd000216ec2db906b1ab602fc6a784d10026149c18a817d03660c9c03883eb253e29b454487790e2a20fc3e782ef111a480c32b900f0bb106ce5a085ed1719065e00987a32b6505f64668081039a384c09f8f9b0d925bdc14088250e2a1dcc0b9885c82f71ca43698179142639220bccce9144221b43af86230bf905de93591e3185905065c5814116b505ce5258a5100e2285c5ad8587172d05ae3598b5882bb1acc082410f8062043c00041278e4e1c945af410f8e9e18d42dd8679028603d430b81271c260274b7b810f0bb1053622f81438c6a19e4165413f810207bc7cd41278f8a05cc41840f58c6a19e47cd82ca817b03743a740a38f46092a046c33b05c101062c38b3c80630004018818f14ee1fcc0cf8041159202344dd808f8462274a046c03100021fcc020908b1566067c15d86bb15922acc3f98a77031e215c394808d120a003c00a86d3011e29bc5368dfd19d22884a1b898d01463d8c3b0408f9566063c2e187f314ee02f2046cac90002215c394846b0fe629dc0c786dd10161d44029865d0c4e0c940468a6f14da29cc2f489791bfa33a44eb9381140631a477c94c1055e11342258c2d109214e49c689b8811b1e8c446808f11210106559819f008226ec04686bb0e9e069c4dd819f031e03d400780151866296c661811281eb1d0c3d18ff105d2134407a408d831e01c421a8a6d1a660532020c19f0e9e02341db8ab314ee063c2e18041064a241400780150da658d405e8a6f14da25e44e38ce914423be44fc898d01461d843af805b12aa12c48a7893b015e0d9a05ed6350da60c9494e8ef123c60ea4225838301462984531896f138e289483387610ada0a7c1fd833e81473be44fc8126811b2acc35d818f011a005420d408d8e861e8c7f88e8305d2134405e8a9d0cae1974320808c806300044058031014604fc0a58bef17122ecc5b883f502821c9c67686310c5e052c5d98a4b19d230cc5248c4714a2285c6948b710e4e0fd455d86dd178a0c949518389030a07dc6168cab045904fe01880a3027e2df40a88aa3174e2d940a088ef056104fe018908b0146050c000813f034e2924661815d1492330c61785e729fd05762e487cf0fee223444786570cba10bc03780b7008a48ca0a1c0c52946) (ReplayFast.packedGroup 6 0x2c43c982c3165900fe60c8059007e21540bf838b020a00041378a51142e05641928a49188e08c41b380df0e46426c1a28dcf0e22195cba282d6812313d440b4059983200fc23580fd10aa015602a8001213601645be8aa31bc62fa462a8b652866373c1378f25064a0e24081819514a2292422580c9142e330c388856711ba0b0c489405980aa000402c905f17fa2e0c2ee8dcf1ffe3c9452880911491016602c85dd00aa0004391826f0fb23c945288a491b9e024651a8a171986199433387d90bce1a9404887fb08ce08c44d9851680b301540008b6b04de1c9c19282312a2e29445248389089a112c6808a171986159c2338a6b11f20164128408f97322dac39389f6807f23640218241000211ac84d803f068a05440ac871f1e4a023c42e403fa136010c01f809d16f900fe235803f000206b484d8043074a09040518aa31bc62fa462a8f2510ba0c94225842f1496294452480c919d228d466190f5016214ac6188b2481630a5447082a5102d028e84d8043013b090423580010bce30745df885d0fb23c94047ca511492373c51a8cc30d4a1fea01fc0012136010c02b803f011b08bc045cf2502b1015e0218001170604545b9403f8002426c01f8de308362e4a01fc0430bce053c5c640318bce0542000c043000100b66749101231a2bea000c001031e00fc413802d0012003c4828c03064a207c3698031108616a44d28a5b12d64572000c03103fa00c422f8057000200c4016803f1806384c0338063153a1ff41fa8325024e02061c38dbb19d900fe0168c03000200c401f884308ba0c941a78009120a207c42b8e8b01162b2201fc03108be023402b8001006200b4601803f25720204a02833d0afe59940e6803f0012591445b881f0da6049ca96849d07c25d7403492bd056a097c3ac94470d5e0bc42dd8f9b044e02fc0eb834112e225ac50b8c47134a1c3c3ad85a90b6216bc2b48a9b171e0fcc640408d80ae0004018802d08be022e18e8743116e02040ba4057983200c642a802d8062000404687f3033e00b44dd8a77031e023c4f180a3159100b6016808b0062000422f803f845604d402780b0805b0004018810f01162334046819f0fe629dc0c781331042047c482800f002a00b4311864b261a00fc3e2831b00ae284c109405785361b4c6748d29144221d4b55875f07fa09c4285850f058a0a5c13581f30de236aa016c821026623346ad85b7002611fc2688315005a015a046c09d027e02740458031000202345bb939d0e4a21745248cc323c6223c5c087cf0f464934b5d811c811b00c4085809d021e202c0778127011a0ebc42e8a4b149223bc6948cc3209e057c1fa86d91671057e093885d1492311c6618a511a02013c0c08ba116ba0e24118849114d6394435f80df2baa2d0a085c09d021604fe0a58b8917660fd45e2872510ba33b452586231a5216ec05f832282170274045810b16ee1c9442e8a49198600c4000811f2a564e74447410b81de0274045810f00620004046810b024e21745248cc3149634a4477811f027e0fd485886d913d259044ba411f8f465db4478924d023b4dfc9c487392d39042e709829b11e2042c1fa815f0e4a21746768a4b149218ac6948cc30db242c4129410b97422d745d5872502de410a077c09d021e00c4000810b031a0b44392885d149629445248a171986311c82790b1264e119c0778167031a4c9c82781bd067636bc448832501c2401c08f410b821604fc08e85ed02bf2a5c21d83f5037e23bc4f189d310ba188c3808d44823b0fd45a28a830e4a04744f1413fa2362d0a085c00101df04fc051c6470c962a7204ec0a328fe022c018813301460004018808b178a02740778821261a0c6c0858a988147022c01880a302be000415f804f08be02c60e288cd067a2964058415f8146022c018800108be04d6466822b039a0cf4027934f016249f43dc831b026a004a051c08b006204cc051415d8bda0b42099c685038a233462686c32a664372051c0a3011504763118cec814700c4466800110420274077864b261a00fc3e2831b0e2a21745248cc3021607ec35e94590f9e223c21780a2821723340e6978b24fa12740098007236903be41088cd1ab616ec009847f062a49d4051c3b30931027641088cd0e8608ac01f8d5b0b7611fcbb0408b821e202c045818f14ee1fcc0cf86bb064e01c41f58977133629b404e89bb1cba10d458387ef08e647244e5895f1d120c1204ec08b0d76063c3f9807113c225dc193819f01de043c0188001119a071442b809d108619ac2d484dd0ba6117c06f8c4d02ba0c7408e8a9c813b063c0388977064e1a140e288cd033e3134361864b1faa2a74564408b8116052c0e38b888117022c0778181021e027405181bd02fe0634111832705a21c9442e8a4b149234a44c190071986369416e830f088e413c0ed813302d9028e04e808b021e000436e880b01462a2c0bb40a38292027604580c516e62a3c5c580bb10ba23bc3098974811703bc04580310002233404e8b89178a17b45ab85e1067a2f5434280f31c2602042ec806309ce353c54e9783092a2dc204ec0ef006202745b981c5119a00045bb87250bc221745bc8a490d0a311c62686c30c961acc654409d81de00c4087800102160714466808b02920b442f081290d0a3134361864b261a1f1418d8a9d020a)))) (q (q (q (ReplayFast.packedGroup 6 0x27547cd405780161fcc192818f0002234c55988570482067c3ec8a7708d601dc46988570e422acc2ca8a77031e29bc5368a7112f233a451a80571df243d45ee84db11c101de39085950fb23bc4941929d111a223c231869f0ff603dc51887930f2a33a477c81f080eb11248f64017864a21740648a4b149233a46948cc3188e43d4012928327ce005a02bcef32315005eaef82c3003d002e0058017009705740b3403f90aa179409440178002002c0ac817f037a11ac01f838b020a309c5248c47002e0edc0258855064a031c094404b8002002c0ac817f007e0e2c6138a49188e294450b81050e3e06f41a2814b1b9e195c02581030251012e11884c11ca1005e000800b02b205fc01f838b184e04140de80c503fe0c9ca8b844310aa005c094403f80160264005814b0002015c0258159007e010c792842f1042037a02bc0430035012e00580c503fa000400581590086309c5248cc3151a0382011c85529f9002e0218023007e1a74235800100162a2c6018bfd1712217482f80031e4a292c5288a491b9e33a44eb8a35142e330c0ca80570586577c2488ecb09d6119c48089bf00b2003414a8e090c5a1b54676851302b6182a006c85d1492330c2488463139a257c27589bf08ce294450b8ecb12020b0c51a8a4b13ae000c05883090c5a205c676804b02b605c4305800d0a2501663ca8813054e21ba02bc00b004600fc6018b8900022ff482f80571e4a10bc0018b811b9e195c065405580260a2c3aa400b80aa015c1db801b0dba008c01f846b0e3e309c5258a51149233a469489d7142e311c87a808f05862294056802503e20a5c077842700ea16a4834826b03a6464c4ec80770bae002c012829704d60c2c48e82b712920a544c7820700b203a407a82da80eb309c5258ce921ea1c7c16188a51a52009414a898f052e11ac34e83b7015a29246238a51142e340451a8bd5064a3b2c8038901232603b45e6945d0302027411892110e22113c03c8edd060e024403a409d864a0c2c48e82b712920a544c78921040e027416d8e9d01eb0b54869844e804b009401382da81df023c01f805700aa008c05687cf0fa203b401185e10f9e015c01f958d11721154a23969f2cf503b65ea8bcd11721154402407589d60bdc03a40778b5201dc336812f21ed02b66138a4b19d2229438f82c321ea292466187d91e4a5d44aef888d032a2a6c14a928309d5023e0478055807e015c42a80550b860edc011846b0e3e309c1618a4b14a229246748a351a02285c62390f5114a02b40768b712e2a2aec1188295064a0d8c4c789b10322113c07d80791dba0c1c38880910a2d03b66138a4b19d2229487a8a49198634a438f82c30fb2577c4468671064a12447df801e815b309c5258ce9114a43d45248c4714a2285c694871f0586215400d86dd048202b455d8325200e02745ab882101d9027619282950e3e027402c40ed84821b7407e80df10aa10bc55d82b706160c944a4891d06c60b5411a820705b502b61208c27149633a4452871f058611ac6138a4b19d243d45248cc314a228d469480ac81bf07341d281ea80ab00fc33c8057103e0edc00d802308d61c7c6138a511492285c623805501da2dc4b8a8231064a545c06f819101f65d1438840ed9e4a10bc0a186351c263b547cd4055807e015c00d8055028502b61928fbf016101561d2805480af02b460180571711031e1189517020624a472840ad815a008c6138a4b00e25832056c023007e02b46138a4b149233a469480711986311c87a8ce516b61c7c06388a505860a5495c82312a2e21547288b9f0322413c49c84ea818f309c52580710e3e2d6c5248cc314a2285c2e1869d103e2e7c3ec8f251b9e065495c82311272159c48940ad8046090405692b908d61c7c61382c30192292c5288a4919d234a40388a35198643d4672916701631c7c3ec9283016102b612085c3004600fc34e846b2572207c000871f184e03245258a51149233a46948071146a330c62390f519ca2e7c941953527ce1f6448982cd0161004e35b88930025023e40f874e8047000414680011706031c1c5826f1492311c5288a17011e0edc5b5872714962abc2358023180e207c42a83250462545c5e790071ca2040c2e580e90b8a064477981e30ba22644227402381fa00045c180c7071609bc5248c471986294450b8d011496275c694808f16d61c9c00d8aaf007e11ac2c38bfb047a0c9411883892a2e3bac24893e71ca2159c1c1846709d629ac49288f9052a0944126802309f207cc2f092f90e224eec5e780ed1092222c07a80ad21f1031e0218001018e03bc42a8c0681df000401f801b051a0e940e68b831c2630740a4806700c60c5c42e8b99269e125c524842f19862c8c8b482e680ab19e40e686351c261adc3608617061a15bc009403f807e01541b940e190aa052a051c8550251016615b82971292028a02ac03f000211ac630805900aa2df45518be918aa2d94a198b4b184e0c944fb83892a2e292c5288a49019233a450b8c4706ce038c07080fb1c123b2c36a85d1052e1e4c436853726c50156235805911b217ac02a40a3840e4a842e8409d846a3b2c1b380e30fb9016646c803f189e00fc56b80012136090401f8c6108d6170c0518aa31bc62fa462a8dcf184e3c94192819514962944524844b019233a451a8cc321ea) (ReplayFast.packedGroup 6 0x33a44eb8a171986280c6b6802d00f20ddc5cf8b5b17262e54405904f2352392485f8ef11976027c313865d162a05840ad8070805b4ccc8cc8a4b141235b45248c4714a2285c6748049005a2fbc5638b7118161b2c19682b3220242fc7048c69052a15a44de402da66646645258a091ada29246238cc314a2285c01686b316cd00b667490ed005a1acc5b2404980024ccc8cc8a4b141235b45248cc314a2285c5cf8b5b17262e5485f8ef1253a2c543188ced07c20fe45c58e3529d9006e062814b02120544117871910ba292c5248cc3188e223c8c685eb04f9005e120801b002e5bd400083e508d6184c42e8a811496292452a807f0c4628246748cc311e635b493b847308ea49ac29f829511fe2eba00dc04900ee006cb7a807990ba2924661807917f22f942228cd880f321745258a091ada0a7484d407780022ea45d994e915261c64928832d0c4601e41f78cec80375bd40008077073221745258a511492285c00d91ff00ce18f428e8043005e28dcad9401b941235b47d88af71986006a03cc85d149633a48768a49188e330c5288a1703262bea03bc00101b24944320863d18e10126005837717162a3c5cf8b93172a202c365871910ba0acc5258a511492294c4778a0919d2275c50b8cc314060aac8e28ef1162a05543188ced049e39941f0816102b63c0c024865d00e306bc073404980020e641a691ff0a3a542a021c63d0fd5006e0008ce914123fb46008be7055600b200bc377151e2e7c5ca880b0311002e19a80018086000446981c3002e300c02183250002234c00589bb14ee063c5ec881f0036210c2d4807100ee2984531896f12f222cc6fe89c7146a4a8c1b7880d23721b5436b885709ba178c024810d08ce03ac4a385d71ca2081c38282fe8093215c0f986fb11a6063c3bc87930f2a1bf403c8279097e252463c858b11f6012428240778086005c601818f001626ec00088d3064a207c00d88430b5201c437d882714ee2f6487a8c331b3222943bc8793052e07c44a3885709ba01dc36a86d70ba203a403c8e1d12d6311c4ef88e90cd2174a03cc1f3040e029437b4077938e36044ce807880e31b2c8b98c348087010c00d81fc8087000460e801718060c9402183f500162f640404043802e215403b40378c5618b40f88993012100963659173260d006e42a80178002002c00b818f14ee1fcc4dd882711a6067c15487d917b215c419289d3196a106c4478d45160e089c48286bb193a188c0f9876b27763e6a00bc00100162f6400d86dd002e052c5c48c0715762ecc38f932507ea0c945258a51149229540c28ced23fa03246748a35142e311c47990f5186620343c98079052e0a54765894709d6081c118855d2295005e012801700162f64092402580162f64038804300022abc01b88ef183a217200bc00b17b201c40218025000206dc5d690730e3e373c00b86570c6a4c0c3cf407998d6061c0b1829480ef002c3fe40258002002c84d8025031e29dc3f989bb104e234c3ec85710d3236ec6a24025a136002c5ec802500e3002c000833b0115009684d800b17b20094021c00b00024e747928b82804b002c000909b17b2307442e8a4b1a5223bc01282b10bce06fa01bc00b00024c644ba8bac8017010c0058037103e000446987f310aa210c2d4832500e2241488f8a1304b2215a038c071006e1154005808700ee01e442a884300024c340474071806e002c42a88430002234c3f9818f0d7601c45098099120a44dc42b409980161aec0058037010e063c3f9807112ee0c9c03c885510860004047930d069e1ebc45c81cd01322b24634842f257a171a04cc8b9062e148451d945d1f8102464aa95ce811f22e442b85e30ed6073470980671845021e0058ab30576215401b40798016000404386fb0d12000400588d3006e1fcc03c86bb0d96207c42a88430b520c940c7878d1c1a12fc46f8ac908aa22e404789c714c24ad4437862307c211f2047c1e707c202ca03cc18f0f1a1b2c40f832707d602aa02bc05700f20a8c32a407980ae01de2028efe80af19e45f040378e9e002c00082a9006e067c46987f314ee063c02b83b7104201dc5648723011e050c03c8caf120a0c941188091144e15da03cc00111a61f643f98079261a0c941188eff085e380a047c0010016234c03b8723159200dc15480571042170c0cf87d90d3a1fcc0c783251c2608c449c8e03085e113477f8caf120a289c1d0935f0c66244a03bc03700ae0edc00580010552067c46987d90fe629dc0c788570e420c9403b8143011e32bc48286d30742024460a8e2f19fa4ad45308671089616c46fe817108cd024636987d90c4618b431585bb017e46bc1fd81f112aa03042f989c70c65023e4108079261a1ebc17340798b7641ac877960307ba5a74145938880ef20840e683a51c26037c18b8217061a10bc23f8007111e380c537822712f209940a981110bb258dc27280cc80af002c000819f11a61f643f9818f08361aea01bc0770002002c02b8ae71592067c46987d9035a00dc55987f3031e0ecc19282311c0610bc42b874d01a2241403c88351d7e3cbc1ec93371fed01e6b4f829105c60f7c75f849e80ef0004005805715ce234c564819f0fb200dc55987f3064a08c4701842f0002002c469818f10ae1d34068890500ee5d3437b86f514be134441c40778b6e)) (q (ReplayFast.packedGroup 6 0xac9cf93ef1a5a071462691fe819b00040e692f3159603340d5846926e61684a939012819b00041418aca81970e045a5404980023db48ff8f03009103262308000818f00049d98ad8818b00042f68b0502cd02fe000914d07a603fc2df40bba3fe000205ccdd708bd02ce31a92508163188c056c00124a216ec1a485b6814b105c0004075a9fa1e34a5b403f80ce47fa01dc7351c51005e00b807503f9005e00b80a9000202b4296803f014a307442e8a4b19d200ec928809d0c46381a056c03f014a005c344885d149629246748c47091e188c40d80af015a1e3401f8689206a0c42057d251000102b65cc88551269029601d8017014702a403bc00101b20e6c0e681231bae013a038c85d19d6528201fc077007e0414038818d002e00240d886d3018a207ca2585a9014500fe03b8017007e0004038809a807f00fc0b34095960a0002048c32d1ef20d94071809480ef024400080a50e2a01dc98d8126814b024405280752c1a00043fe8e9b1cd502ae00087432635029604880010736219403bd6f500ed0246054801680ef01dc8cc8a49188e292c00b800900e201dc7d8881f10aa56fc2d489d9065a00046748a090f062e545cb8ca11b7207cc1f08aea80ef217400b80090f0601c403b808b149633a442a960d24ee20045d1408b9bae000203bc017103e5bd43c1885d1c52292c3138ce9174e32b45c9407590aa005a038c001002e00ec58280a88077236400b403780020e6445b88d9160a4f0c22f804d005a00ac341819d2a760d3200bc0370076052c111808b000200ec0a58037031a005c1238d63055a119439282d0807700dc01d80ad014a00ee0008037002e00ec5cf8613065a545c5b8852d0ead00ee00080370c2600ec00b8075015601dc038885d0e2a024452d92771a061de431182e92dce26da03bc0010dba358c093885d00ee294454b8a871a0235da055c0750156062c05d8464815700045478075006e184c01d80171ac605045ad8127171a2924a8b8aab01f2330c425884d065e0cc41af87ef264e2c0203ac001006e184c00b8b8b065a545c5ae8d63284a29bc47796ff10b901c621a8a4b149229540388ce9198623cc93b8d03209e478c03a844724d614fcb42403b806e00ec05580ad95762e7c5d98c070e3e2422055c03b014b00dc3098263002e1b747928b99155e307403b40998866499a048ccc3188e5c74a12870101e2062a046cd6b000100ee000803b0c6a49440a6403b800200dc00b803b173e2fbc309832d0bd6545c5ab852d16e100ee01b86130076000401b872517422e345dc818307ca54942e7403b806e184c0d380170dba21745248cc323c6223c3e785c903160dfc03b8baa806f00ec0a58037011900ee00b803b173e024401b80992136023c04ec00127861d348434099980e309c5258a2119d21c7ca688c010f0a21b443796ab1e861b4c1de85f9232900de000803b002e026401b8c18813302040039484812300ec000909b0c6a49440a1874e810f13443d68086807700ec3a7408780024fa437e82190e9900ee01d8c1d000200ec00b82df024d01e61a680008077000403c801701224f0c9c4821b082a21745248cc3188e292c2e1803b013217b4043409999aa0002003c00127864e240338415043623343e2831b2f060b1417294e30f020f4c0038c970b6a356ca3493548123005c0408ad8811f1d2c00040878d662d7a03cc079002d0206000839b10c901e6000807927864e2410d8415097606ca03cc001172617ac9d98b4080ef3c9442e8a811496292452a807119d2330c479927723c649ac29f8c2c80e310d403f4017802e1d3a024c0010c7a14741e79790807700ec11a8b1680370bf443740178036005c062814b020a08bc1969516806f2c143ab401780364ccc42e8a4b14a229245048d01142e311c6b680172c1e2e7c5fc8b71181601dc235832d0d9608c485f8c69046e0d9c70489d9088615a425780af14d6119c05c85d0802f006c999885d149628246b68a49188e330c00b85c3006e01e4024807080f33ce432b8156806f006c999885d149628246b68a49188e330c00b85c305a6012400082d308d629246618a51142e34045258a0926660ddc5ad8b95006e202c582964d209e08c485f8181168229ac35f8b8c80e34ccc5258a091ada29246618a51142e2d6c5ca8b8b2352593485f8252806f00045288a1727860ddc5ad8587172e3c0c09d401b802e006c0a581090d961c6406281bd0d3a170c42e8a4b14a2292450b8cc3188e111c8e2832d1e6a2c5c0c989d9046a0462016c001042a082c98681448057000418e8b0507320a3c5eb8d5f0b42191c6208b09038a356ca2c92a9273d006eb7a800b002e00b400d885d1496292452a8a0919d2260c62388f31ada01c45fc832d0d96401c1558077180e00ac30994d9176604b411a83e51a06498c01b40779b361e343119710805700ac000407190ba292c5048d6d1492311c6618017005a006c2e1804980ea0a7482795fb065a111458b827d200e0882016c00104820ddc5478b9f172a202c0c48719171600ae42e8b05063a292c674802b0b6e188c9868e29049e10543bc881d12a100ae000871910ba292c504831d07321b2c25f932d0dce1de43c181f3273e434411382e500564f3200dc2d3002f002c2e1801b002e46649998a4b14a2292452988ef1412) (ReplayFast.packedGroup 6 0x292c5248e29141233a4661862b0c5a21bc02f8bf91752413c99390b1292d017e714862d0c56188c026d03500d900be011801d002e055c05d814903e600bc7d8803f295e1b94636815f14c6475a01fce290c46057a017c0bb0f4e0132011c01d0046202c03a80230f1a2a9c3ca880b0f061de4120801d002e215407596890dde3c9421d844d175200fcaef83130019008e3c1801d005e0024011402f805e2fccb448aaf003a2d44120801725c206245d685eb018a0524081802d17d100be3c18779005e1d3c00e804d0af100be3a7885d149628246b68783005e1de402680170f0621745288a17023a1de4120801d00de01fc5fc8b570d96017c05a8ced07c217ac0418bee816b1e0c3bc862302be16dc868924080bf00745ab806901b64dfc02f407f94aa23cc5248cc30f061d440c4843b013e01fc9358be5185a04fc846406f8f0621745248cc314a2285c5258779003a2ecc5a18ba9209e1e64365806f162a0554316806919da0f842f58ba701074dfc00b83a70526020c265851b2dca37cc25e406f8ce21134448404d802e047400e80d7018a0c740ab80bb02b6030c8c084cb0a3608fc464847f009a057476b826c805f1e0c3bc8241003a005c0178bf32d1200fc0638aaf03122eb201fc0d7018a055c05d813102b618f406180b5246e01bc265857c805f005c00e802f023a02dc022810b017601a41ec80db0c82075201dc11d016e01140858069246204da013c0730009007608c88550076009c00e80e3007e056208cc03b03f900fe0a5833b1e4900ee00b803f00e600fc00e8027002e036404585bb26fe188c323812d0222490c01d8267025204640d187330ee100ee013801d1a2e00ea055c63d0c8204440658068806704a40b28032807f306401f8027003a054c06c80050b76345cb09874d0c82188c7148779026900fe013801d002e036402785bb0b7a00fc2a8877904ce042c08888550351007600e8017016602ac60c400b80160952036c00b0279000603680008187030c000416784ea0002002c0050001058e11c800082c3358c000415f963e00020aecbd70001056e10f800082af0de400041538a5a00020a8d14d0001053e8c78000819f033c000414d85be00020a4c7ff0001051e4f88000828b316c00041439a0a00020a0d0870001020e0418000827f4f0c0004135a7d20002098d73f000104be0058ade825b402c000412996160002091d669000104869d98000823f002c1ff411d9dbe000208ccecd00010456b19800082235444000410f95d60002086cc1f0001042e91e800082133e640004105a47e0002081cf6d000103ee542800081ef3ae400040f59aae000206dc0db0001036606c800081e730e400040f180160e5a077c00b040903b61a9800081cf102c00040e1881a000206bc403000103561a580008197086c00040c984320002062c399000102ce00088b501b249449bf900b1d9a57d422d88a11a1102ae42a801c807f000406c8027009e16ec68b862304c1007600b801d00e600fc800409b834e01148c0809b074e14ec3b68620807f00740558127002e007401f807385da000201fc001007e00740558027034e345c42e8a491986001403980d7045101ce66180730876344201fc077004e00740d38001002e02ac01380d9183e494418f86410f89004e3aa8012803b000401380b3021200fc0628105213e29246618a4b1412052c0fa801701b2007419d888f0b761f3c60f937f0c8e12fca8881f32d76051c37340b38002009c01f93331a2e21745258ce9003a005c06c92510002188c986824f0816402c25540778166000202ad53f18ca094a009c0130001014e022923100aa0f72009c0450025007600e803f00a5018e74d800080a7000406c80170b76307c2a883852a22134c0318244803b000401f8027034e036400080170b7616f4320863d09a65444034801d272657d43639620805f000476f80450eaa004e01780130a3a0da201fc027009d00e65288a17178a2d7c2c38bbc806f014c3a74027800258cc00b401980020e6c201881f19be11548c7924300720d5424b80d50382006200bc017004e03b42bc403194f60002013c017004e3dac03b80272706005a013c0010062009c2968855206d009e00b80370d12032497094af01c20004018802711721a0c9e1803f2949009e00085c3002e039c3c686cb036600c440f80cb0c4e265c47685e7141629845318a5b19d2009c6fe8a352ac2268c7c191ff065a14ac4d285b10b5e132417a89a713521f442138463037204c41424037806e00c2070c01707024cd2018c0170062345c00b803101c215e2063c0c706720e4c1a140e1809e00c6018801701da3daa042c0e12d260e5404240ed8002005c1b69251183e15440ef40e9866e2f12018c0e90062005c1b6808b01d6000410c835101b600fc9c440eb87020d0a074c0c915b1039e1c0816681c304141ca8166806300c407040e386f60632070c0170af2013c68b40cd969a0e4c5d440c791c62eca05cc0b9000103160c683910209026e3b787710a3a148c2d193b6809f026c0004031809e0b440628030809f031c0279036818f000458280c6809f000406388cd002e0db40668f6b277a0734027812101e60bac18a84a1093e0f849b9842f0a9a404a06fcb71072a2d5a066c0c7002e0db4015c001019a0c7446693c3005a))) (q (q (ReplayFast.packedGroup 6 0x1c6c0cf89bb0d7610d43658f39064233c453785b10b5e25e40484035803e022c016c2d308bd007e001801d002e002c4dd86bb033e10d41f286fb0d962acc00f8ac90e3a54fc632802d0ed64414a4081bb071e26744cd8d431c5633a499189fa805b000c35d8003002e2b240578e890c460e32015c003002e067c00780152599007e001819f15661bec0278003002e00743b589bb0d7610d43588579125e47cc85e899d133214fc3cc863112f2330c14a880d0b11002e001800b003e00b40cf802b0006005c37d8ac90e3a035c46686cb00fe241400780151c92284c5048a21233e3cec3b081f3097e09c403c85b7261a089451e847f090e167c78d402f812a2c3200fc01f001600ae04a845e803f000c00580950ed61aec46686fb0d96067c358813f088a007c564871d04621d1c4bd8d01142e392470489050f9e3c0c42b86c70d7e0bcc41f401f818a00aa005c0170006002c37d819f1566189c32e8023003e000c559865d0df61b2c0178ac90e3a00e43e78035007d00e66d9888c806b005c32e87791e061ea49c080db14da59840ad402f81ae055c02a976d08a603cc0cc80f4803f000c35d819f00162acc0178ac90d62007c3b5810d015e02942a88384805f005c00e80030d761bec0058ab3033e197423582410d620c842228f350b6216bc5378a6d12f233a49c094bb220243b401e81f112fe169c11a8f7906d6041c07840238006005c0cf8905002a38b2005c0bd0006008c559846b0df6067c0178ac90e3a00d44828e491bfa29bc005403581061d3a005c003003a005c37d8a612976288c3658905001e0054127820d0c62002a017c02f0047000c35886bb1566067c0118ac9003e04843b5401f8006005c00e86fb0e3a09dc118844506fa1d1c701897712f21fb45048ce914de42fca5d9101231a007a011c45d0006005c00e8241033e1aec22286fb0d96170c42b871b00462414007801523c633f402f8a6c80470314024401d800629da00bc18f0007000c60e801d0006005c0298126803b5bd4001c0030069003608580e1010d000e42a804b000600742bc80030046007400b80f71ed5000e001800d008221745288a17146a292c5108ce9002e0edc55d94d11802301c3c28e2910de314cb558f4300b205a48a7853100c1000e01180170082003442e8a4919862c8c00180f70071000eb208003263100360208043036e003484d8023003a005c04e806d0192039c79e857301d9010e020800d002e008c84d80f7013900363a78043008221745248cc300ae3e5432e802300de049442e8a4919863e5433786710cba294451a8a4b19d2008c8398ba7152601640068241013901be00b931917d2223c03687cf25d5015e011801701ee010400e809d15b1010e02b8023003a005c021829100de042c0b3923701b645a2037c7ad00f9015e00b802300ae01d2021c0170652188c71487790046010c05585b5017d019e3d19181008a004c04d83290a7618842a3810a80830104011801d002e014c1da806700ea01b609f938880cf019c065810480a703243a1808d073a1f1406d8110806304fc0a1803101964e22020c053004500e602085ed007101065288a17003a2d5c0208b4e80a7007401a800715b1004e00980e700a5008e011804b803a012a02ad6bb007e056c06d8f02805f055c01780ba807f5aec000924d08fe056c06d80968047008c42a80348047008c00b83b700aa1e0c7d8806f007e02140388261233205a45258a51149228246748a21146a285c6618d6d05561b8c9918295023e07c4213808904ba5924591806d227a10fc21e8c9103a22fea044cb71180e045c6004085803a021406f406f80aa3ec43c18023003a02245fc80df00dd022604480551f621e0c011801d1ed601bc5f893f3014d022602a8fb10f06008c00e80b7034202d40378635011252da05bc0551f621e0c011801d1ed602d406e845e816b00740378af680ab015400e83430bda03a202ac055006901b69938afa80ab01b400b802300aa04fc781823d016a188c2dd85b7009a4eec149918101aa5d4a02ac017010601b4011801d034246645258a091ada02d4313862b174e2f945b2805517dd02d6011801d0342005c1308ced0ef20f8491b97532486043a041c0b7008a042c91883dd06520a2c07f407f839601fa036c06d0e9d017606b814708a60172036c017004600747b5806d0c4609843bc807500ff04cc09d4075803a2b62036c0170b6e16ec06d8f03009a3d5414981472ed901360af80690516073a01dc4510522053a011c023006b007481b402f8c7a057a011c855004500b60628149020600b2011c023003a00bc01a8fb10076031c037803f97e62fe40018bf0807700bc011801d002e055c05d80eb007d00d60178023003a005c0758e290c4600ec01a8bf317f204945d44035802e008c00e802f01d638a4311885d149633a4437803b02d2282412080350c56013201acce910de0f843118017065248c414895830eee058c30a80348077055c0af80ba805f008c00e802f00763ec403680750af201ba03acfb1003a2fe45f893f3019a029a037ce2910ba188c1cf406d9f6200bc2e1802304820074a378579149629247148a09198635b402f8ac7175225b45f8405f99d221bc0b48a090dca0aac991812f0616419c0ee89d8807700bc0118241003a005c01d946f0af2) (ReplayFast.packedGroup 6 0x1c841d086d30fb20aa407b86bb2f022a34222859114da024cb5a8ce90a223b9c1f6806a800f1d3c00280030002002c564823105521d340cf87d9000602040a0876b0c820df4003803b0651002e0018001011e0aa2004ce49007237f4319400780061aec358959a800b000400188d28003001422f8003002e000440f8005108616a4003800b1376002448286d3001e02cc0f486bb14b60f9403188748017000c0038005005d001e22e800590aa000600b80030016067c0088007001e0054b1a8ab300020014029806d01ce032c0874007800600140058857000e210c00985e300e61daa009c0030ea5001e00180050016014c56487a310ae1ca400089bb0022067c013823d076a048c0188ab3003e197432c87cf109600e2000c017000600140058011033e0454000800f002a58d4559800708bd0006001800b0042000c002800b00a62b2408a876b0f46215c02387290022067c0038ab30cba08c41be80010f9e5db4446805d14de5e0c4a7927a80031dbc0008e4f08fe12140818096800b000c35d819f000a004c4dd8e5d14de25e401580031376002c0b08e891591001600186bb0022002c0cf801502c22b2400989bb086a0014421883723c10016001819f002a004c4dd800b02c22b243e786bb00220014036813f01960bec0874005802e000c55980050cba52043b540138006002c00980219086000c42b80810665004e00186bb0016001c04086b11566004c3b5401f834e1722008c74f0006067c00580110042019c00a890500a62b240898a6f1bfa007c7244021800600444dd86bb0056005c001819f002226ec35d843507ca002c3d1816115920d6c3588e890462034c70140118006002c06e8081156600443b5401f8e52215a009c00300160534564837d046211ac0cf880b088a3de4701897b12f21fb43f78d0114de463403d885712ce1ca43ea40118006005c005814d1592067c0088037120a003c00a86d3002633f4436842f14c6053c51292ce8027005c00e86d3076e11ac318862f002629b46748a2110de1d84150811e8027005c0018ec90cae05ec42b4011802e000c005814d15920df4118846b033e202c35d86b1088a3de4701897712f625e43f687ef19d2260c6808a6f218e463453588570e521afa005c003002e00740148843033e004c33585a9003e0edc00589bb0df61b2c0088905001e00540118ec91f4618b43158a6f14da38ac6fe8ce914420d649be80510ec21d7c02d894912ba079428789ad0182132438e80ef0dd100460018843033e1bec365801b15920084008920c8043006c01087cf08be123405740218006005c37d819f1592210c559862715ae00b401081090f9e0f843b3402180062b2437d80d9005a042407d80e1004100b6001801d1376067c1b685711af637fc597401b81721172009c003002e007400f800b13761bec365819f005a1a740098905001e00542b8811319fa5ad4536853119d24df400d402d8006067c00f802910862b5c00186fb00ee0364559803310ae0114107402980061bec0cf800b137600a4564802d003e2c3c3e780152d7600f2014c003002e007401a802d003e002c4dd86fb0d96067c2b8803f120a003c00a91e319fa5ad45378a6d0c5a17e44e38ce92a5e0cc49be8028807f047401ed30d027e16dc78180690a8a49040264035800600d4016c003002e0074016876b001626ec37d819f10162acc0dd803d159254fc632838f007e189c32e85710cb2027c6a1884d14da29cc1fc89d71406147c302403f802e000c016876b001626ec01e8ac9071e1bec0cf8c652a7e1c74559801f076e020c0018017003a1bec365819f120a003c00a803f087e27b43338cfd02d203043178060807f000c00b819f002a003c48286fb0d9600fc127802314c2298c3328e2b144a13ac79d875f137e467201fc017003a18c431782b7052a25742758665018100f60018017003a002c4dd802d0ed62acc0dd86fb033e202c120803d0c4e19742bc8571013e02846a18a7314ea1e643cb83f9140623cc14a8f4b08f225844e785e923d100f60018241001626ec016876b156606ec00f86fb0d96202c2bc85710106000c00b801d033e241400780151342478c67e816907ee29b453a862f056e288447989670ec211e4164811a805b007c005802d007a00fa01ac01f00161bec365819f0ae200d201fc003159226ec37d819f01b202bc9bf864701ce04b40888b0f24860e9c00a403d811600b201ac003002e19e40098905001e00548f1817914d900b600f800b005a0364057810d009e154408583852d860442016c003003e002c4dd86fb033e00b40018ac901060054587402d8016013a00fc003002e007400589bb0df61b2c0cf86bb086a00d4564871d2a7e319401e876b007e210c00f866b23c24b0c2ea8a6f14ea1e5c3168dfd01ca0a54aaf84ea803f00f4016801e807f000c00b80351592002c4dd803d0ed60e3c37d819f18ca007c34e86bb086a0f942e18e8905b225dc4bc8ce9130626745378d031d5a02642fd8b30807b000c01a801f0d3a1aec00586fb033e03f400b800313762b24632843507ca0d6c7448b0f12ee25e43f68983133a11bc75640358006007400b8035001626ec35d801f01161dac0cf843507ca1bec36586b10af2215c38d8277007e15ec338866f09d600f431681b51a8500fe001801d0df6)) (q (ReplayFast.packedGroup 4 0x3240a986fd001602a400b800100060074002800909a2215c3c98795000e067c2b887d9111e29bc5368dfd130602b431a85b502ce04441f086bb02563ab2005c00902a62b62004c001000a000c00786fb0d961a2400389bb0012210c0088ac906b60c04118800b002607cc087810b0c8e02bc1a74013802e00143c686e51a620932005c0010006005c002801d0552207c42185a90df61b2c3c686891566002c08088ed0c4e39840fc81d9141641e4253833110a50046004801a801f00040018017000a0074154881f0df61e34344800713761aec358930707ca10c49d3802514c2298c52d92451c5637f451a898119423e0c1e381db0c390026000800310aa0aa2003c0030012001c010400b80060822003c855000d00260018009000e1bec36588550146001400b80030002210c37d878d103e2acc31385df03b21dac00c86b08013001c42a801a800f00040018005002e067c15487d910ae1c84003800b195e2414369800f01ee0024564400f8006001400b86d30fb21aec3588445285e33f42fc96b48017000400182a910ae023c3a6814500060204036876b0bd22aca003c003002e001400e88570e42067c3ec8007120a03440058ac91c92284c6fe8ce91466412c87f8c1505fa3b9a005c0010006001400b801d10ae001c482819f195e) (q (ReplayFast.packedGroup 3 0x15c40588cfc801b005c0008003000a24146578007142226ea005c0170002000c0028009000e26ec005800d15922bbc391835b060208c442b874d0282051403280db02224dfc0f98ab3049a28e46e8400d800600240a9876b10ae18440028001002e000c005800902a6003406480071376067c0db85710fb2223c5368ce9015a01b4311864702a215cc43981110d75003600188571566570400180050e42001c0cf85710fb204e4447400b8006005c0008009000e1de40058aef001e01cc006874d076a050417480ce801f000c55c80050002000c00389bb15920c041ad8723033e15c43ec80f9145e2f72005c7790012) (ReplayFast.packedGroup 1 0x60024005800d1592054c5868855000a005c00180010016241442b80d115661f446578007033e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2465292 : (runProg 6 (evenMask 217) (s2465292,get4 s2465292 0) p2465292).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z536 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1807 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1808 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1816 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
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
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3407 := (m.bitC 8 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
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
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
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
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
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
  intro h27 h44 h51 h58 h61 h64 h100 h106 h123
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u91 := (R u27 Z1322 27)
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u115 := (R u51 Z2594 51)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2465292 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z2853 u115 115),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z860,Z3759,Z860,Z860⟩,⟨Z1505,Z4161,Z1505,Z1505⟩,Z2289⟩,⟨⟨(R u71 Z303 71),(R (R Z3206 u122 122) u125 125),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1031,Z3902,Z1031,Z1031⟩,Z1616,Z2413⟩,⟨⟨Z529,Z3375,Z529,Z529⟩,⟨Z1181,Z3979,Z1181,Z1181⟩,(R u44 Z1814 44),(R u51 Z2601 51)⟩,⟨⟨Z686,Z3589,Z686,Z686⟩,⟨(R u27 Z1385 27),Z4058,(R u27 Z1385 27),(R u27 Z1385 27)⟩,(R u71 Z2004 71),Z2757⟩⟩,⟨⟨⟨Z35,Z2889,Z35,Z35⟩,⟨Z895,Z3803,Z895,Z895⟩,Z1526,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u123 Z3255 123),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1065 6),Z3922,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1639,Z2437⟩,⟨⟨(R Z578 u108 108),Z3424,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨Z1212,Z3999,Z1212,Z1212⟩,Z1890,(R u51 Z2653 51)⟩,⟨⟨(R u71 Z723 71),Z3619,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1416,(R Z4090 u100 100),Z1416,Z1416⟩,Z2051,Z2779⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2908,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z951,Z3839,Z951,Z951⟩,(R u27 Z1545 27),(R u106 Z2362 106)⟩,⟨⟨Z424,Z3304,Z424,Z424⟩,⟨(R u70 Z1102 70),Z3940,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1694,(R Z2483 u108 108)⟩,⟨⟨Z613,Z3483,Z613,Z613⟩,⟨(R Z1292 u58 58),Z4018,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1926,Z2684⟩,⟨⟨Z771,Z3666,Z771,Z771⟩,⟨Z1440,(R Z4110 u100 100),Z1440,Z1440⟩,(R (R (R u106 Z2169 106) u108 108) u122 122),Z2797⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u123 Z3085 123),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z996,Z3876,Z996,Z996⟩,(R Z1582 u91 91),Z2387⟩,⟨⟨(R u27 Z477 27),Z3320,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u71 Z1144 71),Z3960,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u51 Z1763 51),Z2554⟩,⟨⟨(R u6 Z647 6),Z3546,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R u27 Z1339 27),Z4038,(R u27 Z1339 27),(R u27 Z1339 27)⟩,(R u7 Z1968 7),(R Z2722 u61 61)⟩,⟨⟨(R u1 Z804 1),Z3718,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1481,Z4138,Z1481,Z1481⟩,(R u44 Z2231 44),Z2815⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z2858 u115 115),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z872,Z3776,Z872,Z872⟩,⟨Z1511,Z4165,Z1511,Z1511⟩,(R Z2300 u61 61)⟩,⟨⟨(R u71 Z311 71),Z3211,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1037,Z3906,Z1037,Z1037⟩,Z1620,Z2418⟩,⟨⟨Z538,Z3382,Z538,Z538⟩,⟨Z1189,Z3983,Z1189,Z1189⟩,Z1857,(R u51 Z2613 51)⟩,⟨⟨(R u7 Z695 7),Z3598,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1389,Z4062,Z1389,Z1389⟩,Z2016,Z2761⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2893,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u27 Z900 27),Z3817,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1531,Z2333⟩,⟨⟨(R u1 Z376 1),Z3291,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1073 6),Z3926,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u1 Z1649 1),(R u44 Z2446 44)⟩,⟨⟨Z584,Z3443,Z584,Z584⟩,⟨(R u57 Z1225 57),Z4005,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R Z1901 u69 69),(R u51 Z2657 51)⟩,⟨⟨(R u71 Z730 71),Z3633,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1420,Z4095,Z1420,Z1420⟩,(R u57 Z2076 57),Z2783⟩⟩,⟨⟨⟨Z162,(R u57 Z2926 57),Z162,Z162⟩,⟨Z964,Z3858,Z964,Z964⟩,Z1550,(R u106 Z2367 106)⟩,⟨⟨Z448,Z3308,Z448,Z448⟩,⟨(R u7 Z1113 7),Z3944,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1715 u42 42),(R Z2487 u108 108)⟩,⟨⟨Z622,Z3495,Z622,Z622⟩,⟨Z1307,Z4023,Z1307,Z1307⟩,(R u70 Z1941 70),(R (R Z2694 u100 100) u115 115)⟩,⟨⟨Z778,Z3680,Z778,Z778⟩,⟨(R Z1451 u61 61),Z4124,(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R u44 Z2177 44),Z2803⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3158,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1000,Z3880,Z1000,Z1000⟩,(R Z1586 u91 91),Z2393⟩,⟨⟨(R u27 Z490 27),Z3327,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨(R u71 Z1152 71),Z3965,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R (R Z1796 u100 100) u115 115),(R Z2566 u58 58)⟩,⟨⟨(R u6 Z653 6),Z3551,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R (R u27 Z1347 27) u59 59),Z4043,(R (R u27 Z1347 27) u59 59),(R (R u27 Z1347 27) u59 59)⟩,(R u7 Z1977 7),Z2729⟩,⟨⟨Z814,Z3724,Z814,Z814⟩,⟨Z1487,Z4143,Z1487,Z1487⟩,(R u44 Z2241 44),Z2820⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z2880 u64 64),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z878,Z3784,Z878,Z878⟩,Z1516,Z2306⟩,⟨⟨Z315,(R (R (R Z3234 u59 59) u61 61) u64 64),Z315,Z315⟩,⟨Z1045,Z3912,Z1045,Z1045⟩,Z1627,Z2422⟩,⟨⟨Z555,Z3388,Z555,Z555⟩,⟨Z1194,Z3989,Z1194,Z1194⟩,(R Z1874 u5 5),(R (R u51 Z2619 51) u59 59)⟩,⟨⟨(R u7 Z703 7),Z3609,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1393,Z4081,Z1393,Z1393⟩,Z2023,Z2766⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2899,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u51 (R u27 Z907 27) 51),Z3827,(R u51 (R u27 Z907 27) 51),(R u51 (R u27 Z907 27) 51)⟩,(R u27 Z1535 27),Z2345⟩,⟨⟨(R u1 Z385 1),Z3296,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1086 70),Z3932,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u1 Z1658 1),Z2464⟩,⟨⟨Z596,Z3469,Z596,Z596⟩,⟨(R u57 (R u27 Z1232 27) 57),Z4009,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,(R u6 Z1914 6),Z2661⟩,⟨⟨Z745,Z3644,Z745,Z745⟩,⟨(R Z1424 u91 91),Z4100,(R Z1424 u91 91),(R Z1424 u91 91)⟩,(R u57 Z2083 57),Z2787⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u123 (R u121 Z3026 121) 123),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z976,Z3862,Z976,Z976⟩,Z1562,(R u106 Z2372 106)⟩,⟨⟨(R u106 Z454 106),Z3312,(R u106 Z454 106),(R u106 Z454 106)⟩,⟨(R u7 Z1122 7),Z3948,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u106 Z1736 106),(R u57 Z2497 57)⟩,⟨⟨(R Z630 u69 69),Z3512,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R (R Z1319 u89 89) u122 122),Z4028,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u70 Z1949 70),Z2700⟩,⟨⟨Z787,Z3691,Z787,Z787⟩,⟨Z1457,Z4129,Z1457,Z1457⟩,Z2185,(R u51 Z2807 51)⟩⟩,⟨⟨⟨(R u7 Z292 7),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1004,Z3884,Z1004,Z1004⟩,Z1608,Z2398⟩,⟨⟨Z504,Z3335,Z504,Z504⟩,⟨Z1158,Z3971,Z1158,Z1158⟩,Z1803,Z2583⟩,⟨⟨(R u70 Z668 70),Z3568,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R u27 Z1377 27),Z4047,(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u71 Z1991 71),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3735,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1492,Z4148,Z1492,Z1492⟩,Z2276,Z2830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z2885 u64 64),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z886,Z3791,Z886,Z886⟩,Z1520,(R Z2324 u105 105)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u123 Z3243 123),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1056 u69 69),(R Z3916 u100 100),(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1635,Z2433⟩,⟨⟨Z574,Z3413,Z574,Z574⟩,⟨Z1202,Z3995,Z1202,Z1202⟩,Z1883,(R u51 Z2649 51)⟩,⟨⟨(R u71 Z714 71),Z3614,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1412,Z4086,Z1412,Z1412⟩,Z2034,Z2771⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2903,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z925,Z3832,Z925,Z925⟩,(R u27 Z1540 27),Z2358⟩,⟨⟨(R u65 Z399 65),Z3300,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1095 70),Z3936,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u65 Z1673 65),Z2471⟩,⟨⟨Z607,Z3473,Z607,Z607⟩,⟨Z1275,Z4013,Z1275,Z1275⟩,(R u6 Z1921 6),Z2665⟩,⟨⟨Z755,Z3654,Z755,Z755⟩,⟨Z1430,(R Z4105 u100 100),Z1430,Z1430⟩,(R (R u106 (R Z2165 u105 105) 106) u108 108),Z2792⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3052,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z990,Z3868,Z990,Z990⟩,Z1570,Z2383⟩,⟨⟨(R u106 Z463 106),Z3316,(R u106 Z463 106),(R u106 Z463 106)⟩,⟨(R u7 Z1129 7),Z3954,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u51 Z1749 51),(R u57 Z2505 57)⟩,⟨⟨(R u6 Z638 6),Z3521,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R u27 Z1327 27),Z4032,(R u27 Z1327 27),(R u27 Z1327 27)⟩,Z1958,Z2710⟩,⟨⟨(R u1 Z795 1),Z3701,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨(R (R Z1477 u89 89) u125 125),Z4133,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,(R (R Z2218 u105 105) u108 108),(R u51 Z2811 51)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3198,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1022,Z3896,Z1022,Z1022⟩,(R Z1612 u64 64),Z2409⟩,⟨⟨(R Z525 u91 91),Z3353,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨Z1172,Z3975,Z1172,Z1172⟩,(R u44 Z1808 44),(R Z2590 u113 113)⟩,⟨⟨(R u70 Z676 70),Z3575,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R u27 Z1381 27),Z4053,(R u27 Z1381 27),(R u27 Z1381 27)⟩,(R u71 Z1999 71),Z2753⟩,⟨⟨Z849,Z3749,Z849,Z849⟩,⟨Z1497,Z4152,Z1497,Z1497⟩,Z2281,Z2840⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z2854 u115 115),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z863,Z3762,Z863,Z863⟩,⟨Z1508,Z4162,Z1508,Z1508⟩,Z2294⟩,⟨⟨(R u71 Z308 71),(R (R Z3207 u122 122) u125 125),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1032,Z3903,Z1032,Z1032⟩,Z1617,Z2414⟩,⟨⟨(R u44 Z531 44),Z3376,(R u44 Z531 44),(R u44 Z531 44)⟩,⟨Z1184,Z3980,Z1184,Z1184⟩,(R u44 Z1816 44),(R u51 Z2606 51)⟩,⟨⟨(R u7 Z688 7),Z3591,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1386,Z4059,Z1386,Z1386⟩,Z2005,Z2758⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2890,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z896,Z3805,Z896,Z896⟩,Z1528,Z2329⟩,⟨⟨Z368,(R u123 Z3256 123),Z368,Z368⟩,⟨(R u6 Z1067 6),Z3923,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1640,Z2439⟩,⟨⟨(R Z579 u108 108),Z3425,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨Z1213,Z4000,Z1213,Z1213⟩,Z1892,(R u51 Z2654 51)⟩,⟨⟨(R u71 Z726 71),Z3620,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1417,Z4092,Z1417,Z1417⟩,(R Z2059 u100 100),Z2780⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2909,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z952,Z3840,Z952,Z952⟩,(R u27 Z1546 27),Z2363⟩,⟨⟨Z427,Z3305,Z427,Z427⟩,⟨(R u70 Z1103 70),Z3941,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1696,(R Z2484 u108 108)⟩,⟨⟨Z616,Z3488,Z616,Z616⟩,⟨(R Z1293 u58 58),Z4019,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u70 Z1935 70),Z2686⟩,⟨⟨Z772,Z3668,Z772,Z772⟩,⟨Z1445,(R Z4111 u100 100),Z1445,Z1445⟩,Z2170,Z2800⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u123 Z3087 123),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z997,Z3877,Z997,Z997⟩,(R Z1583 u91 91),Z2388⟩,⟨⟨(R u27 Z480 27),Z3321,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u71 Z1146 71),Z3961,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1768,(R Z2562 u58 58)⟩,⟨⟨(R u6 Z648 6),Z3547,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R (R u27 Z1344 27) u59 59),Z4039,(R (R u27 Z1344 27) u59 59),(R (R u27 Z1344 27) u59 59)⟩,(R u7 Z1971 7),(R Z2724 u61 61)⟩,⟨⟨(R u1 Z806 1),Z3719,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1482,Z4139,Z1482,Z1482⟩,(R u44 Z2232 44),(R u51 Z2817 51)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2859,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z873,Z3778,Z873,Z873⟩,⟨Z1512,Z4166,Z1512,Z1512⟩,(R Z2301 u61 61)⟩,⟨⟨(R u71 Z312 71),Z3231,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1039,Z3907,Z1039,Z1039⟩,Z1621,Z2419⟩,⟨⟨(R u44 Z540 44),Z3384,(R u44 Z540 44),(R u44 Z540 44)⟩,⟨Z1190,Z3984,Z1190,Z1190⟩,Z1860,(R (R u51 Z2615 51) u59 59)⟩,⟨⟨(R u7 Z697 7),Z3602,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1390,Z4077,Z1390,Z1390⟩,Z2017,Z2762⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2895,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u51 Z902 51),Z3823,(R u51 Z902 51),(R u51 Z902 51)⟩,Z1532,Z2337⟩,⟨⟨(R u1 Z377 1),Z3292,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1074 6),Z3929,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u1 Z1650 1),(R u44 Z2448 44)⟩,⟨⟨Z590,Z3445,Z590,Z590⟩,⟨(R u57 Z1226 57),Z4006,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1905,Z2658⟩,⟨⟨(R u71 Z732 71),Z3635,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1421,Z4097,Z1421,Z1421⟩,(R u57 Z2078 57),Z2784⟩⟩,⟨⟨⟨Z163,(R u57 Z2927 57),Z163,Z163⟩,⟨Z972,Z3859,Z972,Z972⟩,(R u27 Z1552 27),(R u106 Z2368 106)⟩,⟨⟨Z450,Z3309,Z450,Z450⟩,⟨(R u7 Z1116 7),Z3945,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u106 Z1724 106),(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨Z625,Z3508,Z625,Z625⟩,⟨Z1312,Z4024,Z1312,Z1312⟩,(R u70 Z1944 70),(R (R Z2696 u100 100) u115 115)⟩,⟨⟨Z781,Z3686,Z781,Z781⟩,⟨(R Z1452 u61 61),Z4125,(R Z1452 u61 61),(R Z1452 u61 61)⟩,(R u44 Z2179 44),Z2804⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3178,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1001,Z3881,Z1001,Z1001⟩,Z1587,Z2394⟩,⟨⟨(R u27 Z493 27),Z3328,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨(R u71 Z1153 71),Z3966,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R (R Z1797 u100 100) u115 115),(R Z2567 u58 58)⟩,⟨⟨(R u70 Z661 70),Z3563,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R (R u27 Z1348 27) u59 59),Z4044,(R (R u27 Z1348 27) u59 59),(R (R u27 Z1348 27) u59 59)⟩,(R u7 Z1978 7),Z2736⟩,⟨⟨(R u65 Z821 65),Z3725,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1488,Z4144,Z1488,Z1488⟩,(R u44 Z2242 44),Z2821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z2881 u64 64),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z880,Z3786,Z880,Z880⟩,Z1517,Z2311⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R Z3236 u59 59) u64 64),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1048,Z3913,Z1048,Z1048⟩,Z1628,Z2424⟩,⟨⟨Z556,Z3390,Z556,Z556⟩,⟨Z1196,Z3990,Z1196,Z1196⟩,(R Z1875 u5 5),(R (R u51 Z2620 51) u59 59)⟩,⟨⟨(R u7 Z704 7),Z3610,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1394,Z4082,Z1394,Z1394⟩,Z2025,Z2767⟩⟩,⟨⟨⟨Z88,Z2900,Z88,Z88⟩,⟨(R u51 Z911 51),Z3828,(R u51 Z911 51),(R u51 Z911 51)⟩,Z1537,(R Z2351 u42 42)⟩,⟨⟨(R u1 Z386 1),Z3297,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1089 70),Z3933,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u1 Z1659 1),Z2465⟩,⟨⟨Z599,Z3470,Z599,Z599⟩,⟨(R u57 Z1234 57),Z4010,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u6 Z1915 6),Z2662⟩,⟨⟨Z749,Z3645,Z749,Z749⟩,⟨(R Z1425 u91 91),Z4101,(R Z1425 u91 91),(R Z1425 u91 91)⟩,(R Z2086 u42 42),Z2788⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u123 (R u121 Z3028 121) 123),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z977,Z3863,Z977,Z977⟩,Z1563,(R u106 Z2374 106)⟩,⟨⟨(R u106 Z457 106),Z3313,(R u106 Z457 106),(R u106 Z457 106)⟩,⟨(R u7 Z1124 7),Z3951,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1742 u100 100),(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨(R Z631 u69 69),Z3515,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R (R Z1320 u89 89) u122 122),Z4029,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u70 Z1950 70),Z2703⟩,⟨⟨Z789,Z3696,Z789,Z789⟩,⟨Z1462,Z4130,Z1462,Z1462⟩,(R Z2196 u59 59),Z2808⟩⟩,⟨⟨⟨(R u7 Z294 7),(R (R Z3182 u61 61) u64 64),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1013,Z3885,Z1013,Z1013⟩,(R Z1609 u64 64),Z2399⟩,⟨⟨Z507,Z3339,Z507,Z507⟩,⟨Z1163,Z3972,Z1163,Z1163⟩,(R u44 Z1804 44),Z2586⟩,⟨⟨(R u70 Z670 70),Z3570,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R u27 Z1378 27),Z4049,(R u27 Z1378 27),(R u27 Z1378 27)⟩,(R u71 Z1993 71),(R Z2750 u125 125)⟩,⟨⟨Z845,Z3737,Z845,Z845⟩,⟨Z1493,Z4149,Z1493,Z1493⟩,Z2277,Z2834⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2886,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z889,Z3792,Z889,Z889⟩,Z1522,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u123 Z3244 123),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1057,Z3919,Z1057,Z1057⟩,Z1636,Z2434⟩,⟨⟨(R Z575 u108 108),Z3415,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨Z1204,Z3996,Z1204,Z1204⟩,Z1884,(R u51 Z2650 51)⟩,⟨⟨(R u71 Z717 71),Z3615,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1413,Z4087,Z1413,Z1413⟩,Z2039,Z2776⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2904,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z948 u91 91) u115 115),Z3833,(R (R Z948 u91 91) u115 115),(R (R Z948 u91 91) u115 115)⟩,(R u27 Z1541 27),Z2359⟩,⟨⟨(R u65 Z405 65),Z3301,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1097 70),Z3937,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u65 Z1679 65),Z2475⟩,⟨⟨Z609,Z3477,Z609,Z609⟩,⟨Z1280,Z4014,Z1280,Z1280⟩,(R u6 Z1923 6),Z2666⟩,⟨⟨Z758,Z3656,Z758,Z758⟩,⟨Z1431,(R Z4106 u100 100),Z1431,Z1431⟩,(R (R (R u106 (R Z2166 u105 105) 106) u108 108) u122 122),Z2793⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u44 Z3072 44),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z992,Z3873,Z992,Z992⟩,Z1575,Z2384⟩,⟨⟨(R u106 Z466 106),Z3317,(R u106 Z466 106),(R u106 Z466 106)⟩,⟨(R u7 Z1130 7),(R Z3955 u100 100),(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u51 Z1752 51),(R u57 Z2506 57)⟩,⟨⟨(R u6 Z641 6),Z3522,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R u27 Z1328 27),Z4034,(R u27 Z1328 27),(R u27 Z1328 27)⟩,(R u7 Z1962 7),Z2712⟩,⟨⟨(R u1 Z798 1),Z3703,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨(R Z1478 u125 125),Z4135,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R u44 Z2228 44),(R u51 Z2812 51)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3199,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1025 u5 5),Z3897,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R Z1613 u64 64),Z2410⟩,⟨⟨(R Z526 u91 91),Z3357,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨Z1174,Z3976,Z1174,Z1174⟩,(R u44 Z1810 44),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u70 Z677 70),Z3577,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R u27 Z1382 27),Z4054,(R u27 Z1382 27),(R u27 Z1382 27)⟩,(R u71 Z2000 71),Z2754⟩,⟨⟨Z854,Z3756,Z854,Z854⟩,⟨Z1499,Z4158,Z1499,Z1499⟩,Z2283,Z2841⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z2855 u115 115),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z866,Z3763,Z866,Z866⟩,⟨Z1509,Z4163,Z1509,Z1509⟩,(R Z2297 u61 61)⟩,⟨⟨(R u71 Z309 71),(R (R Z3209 u122 122) u125 125),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1034,Z3904,Z1034,Z1034⟩,Z1618,Z2415⟩,⟨⟨(R u44 Z536 44),Z3378,(R u44 Z536 44),(R u44 Z536 44)⟩,⟨Z1186,Z3981,Z1186,Z1186⟩,Z1822,(R u51 Z2607 51)⟩,⟨⟨(R u7 Z691 7),Z3593,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1387,Z4060,Z1387,Z1387⟩,Z2011,Z2759⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2891,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z897,Z3806,Z897,Z897⟩,Z1529,Z2331⟩,⟨⟨(R u1 Z370 1),Z3257,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1069 6),Z3924,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u1 Z1644 1),(R u44 Z2440 44)⟩,⟨⟨Z580,Z3427,Z580,Z580⟩,⟨(R u57 (R u27 Z1220 27) 57),Z4001,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,Z1895,(R u51 Z2655 51)⟩,⟨⟨(R u71 Z727 71),Z3625,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1418,Z4093,Z1418,Z1418⟩,(R Z2060 u100 100),Z2781⟩⟩,⟨⟨⟨Z141,Z2910,Z141,Z141⟩,⟨Z956,Z3841,Z956,Z956⟩,(R u27 Z1547 27),Z2365⟩,⟨⟨Z433,Z3306,Z433,Z433⟩,⟨Z1105,Z3942,Z1105,Z1105⟩,Z1699,Z2485⟩,⟨⟨Z618,Z3489,Z618,Z618⟩,⟨(R Z1294 u58 58),(R Z4020 u100 100),(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u70 Z1938 70),Z2688⟩,⟨⟨Z775,Z3670,Z775,Z775⟩,⟨Z1449,(R Z4112 u100 100),Z1449,Z1449⟩,(R u44 Z2174 44),Z2801⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3096,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z998,Z3878,Z998,Z998⟩,Z1584,Z2390⟩,⟨⟨Z481,Z3323,Z481,Z481⟩,⟨(R u71 Z1148 71),Z3963,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1783,(R Z2563 u58 58)⟩,⟨⟨(R u6 Z650 6),Z3548,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R (R u27 Z1345 27) u59 59),Z4040,(R (R u27 Z1345 27) u59 59),(R (R u27 Z1345 27) u59 59)⟩,(R u7 Z1973 7),(R Z2725 u61 61)⟩,⟨⟨(R u1 Z809 1),Z3721,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨Z1485,Z4140,Z1485,Z1485⟩,(R u44 Z2233 44),(R u51 Z2818 51)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2863,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z875,Z3780,Z875,Z875⟩,⟨Z1513,Z4167,Z1513,Z1513⟩,(R Z2302 u61 61)⟩,⟨⟨(R u71 Z313 71),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1041,Z3908,Z1041,Z1041⟩,Z1622,Z2420⟩,⟨⟨(R u44 Z543 44),Z3385,(R u44 Z543 44),(R u44 Z543 44)⟩,⟨Z1191,Z3987,Z1191,Z1191⟩,Z1866,(R (R u51 Z2616 51) u59 59)⟩,⟨⟨(R u7 Z700 7),Z3603,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1391,(R Z4078 u100 100),Z1391,Z1391⟩,Z2019,Z2764⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2896,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u27 Z903 27),Z3824,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1533,Z2339⟩,⟨⟨(R u1 Z379 1),Z3293,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1076 6),Z3930,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u1 Z1653 1),(R Z2459 u64 64)⟩,⟨⟨Z592,Z3446,Z592,Z592⟩,⟨(R u57 (R u27 Z1229 27) 57),Z4007,(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,(R u6 Z1909 6),Z2659⟩,⟨⟨Z735,Z3641,Z735,Z735⟩,⟨(R Z1422 u91 91),Z4098,(R Z1422 u91 91),(R Z1422 u91 91)⟩,(R u57 Z2080 57),Z2785⟩⟩,⟨⟨⟨(R Z189 u100 100),(R u57 Z2928 57),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z973,Z3860,Z973,Z973⟩,(R u27 Z1553 27),Z2369⟩,⟨⟨(R u106 Z451 106),Z3310,(R u106 Z451 106),(R u106 Z451 106)⟩,⟨(R u7 Z1118 7),Z3946,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1725,(R u57 Z2493 57)⟩,⟨⟨(R Z627 u69 69),Z3509,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R (R Z1317 u89 89) u122 122),Z4025,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u70 Z1946 70),(R (R Z2697 u100 100) u115 115)⟩,⟨⟨Z784,Z3689,Z784,Z784⟩,⟨(R Z1453 u61 61),Z4127,(R Z1453 u61 61),(R Z1453 u61 61)⟩,Z2181,Z2805⟩⟩,⟨⟨⟨(R u7 Z286 7),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1002,Z3882,Z1002,Z1002⟩,Z1589,Z2395⟩,⟨⟨Z496,Z3331,Z496,Z496⟩,⟨(R u71 Z1155 71),Z3969,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1800,Z2579⟩,⟨⟨(R u70 Z664 70),Z3564,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1375,Z4045,Z1375,Z1375⟩,Z1979,Z2742⟩,⟨⟨(R u65 Z824 65),Z3727,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1490,Z4145,Z1490,Z1490⟩,(R u44 Z2243 44),(R u51 Z2823 51)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z2883 u64 64),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z882,Z3787,Z882,Z882⟩,Z1518,Z2317⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R Z3237 u59 59) u61 61),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1051 u69 69),Z3914,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1629,Z2430⟩,⟨⟨Z558,Z3407,Z558,Z558⟩,⟨Z1198,(R Z3991 u100 100),Z1198,Z1198⟩,Z1880,Z2647⟩,⟨⟨(R u7 Z706 7),Z3611,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1395,Z4083,Z1395,Z1395⟩,Z2028,Z2768⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2901,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u51 (R u27 Z913 27) 51),Z3829,(R u51 (R u27 Z913 27) 51),(R u51 (R u27 Z913 27) 51)⟩,Z1538,(R u106 Z2356 106)⟩,⟨⟨Z391,Z3298,Z391,Z391⟩,⟨(R u70 Z1091 70),Z3934,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1661,Z2469⟩,⟨⟨(R Z601 u5 5),Z3471,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1269,Z4011,Z1269,Z1269⟩,(R u6 Z1918 6),Z2663⟩,⟨⟨Z751,Z3651,Z751,Z751⟩,⟨(R Z1426 u91 91),(R Z4103 u100 100),(R Z1426 u91 91),(R Z1426 u91 91)⟩,(R u106 Z2161 106),Z2790⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u123 (R u121 Z3037 121) 123),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z981,Z3864,Z981,Z981⟩,Z1564,Z2379⟩,⟨⟨Z459,Z3314,Z459,Z459⟩,⟨(R u7 Z1126 7),Z3952,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1746,(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨Z633,Z3517,Z633,Z633⟩,⟨(R Z1321 u122 122),Z4030,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1951 70),Z2704⟩,⟨⟨Z790,Z3697,Z790,Z790⟩,⟨Z1468,Z4131,Z1468,Z1468⟩,(R u123 Z2213 123),Z2809⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R Z3183 u58 58) u61 61),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1017,Z3886,Z1017,Z1017⟩,(R Z1610 u64 64),Z2401⟩,⟨⟨Z513,Z3341,Z513,Z513⟩,⟨Z1168,Z3973,Z1168,Z1168⟩,Z1806,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u70 Z673 70),Z3572,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R u27 Z1379 27),Z4050,(R u27 Z1379 27),(R u27 Z1379 27)⟩,(R u71 Z1994 71),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z846,Z3739,Z846,Z846⟩,⟨Z1494,Z4150,Z1494,Z1494⟩,Z2278,Z2835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2887,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z892,Z3795,Z892,Z892⟩,Z1523,(R Z2326 u125 125)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3245,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1060 6),Z3920,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1637,Z2435⟩,⟨⟨(R Z576 u108 108),Z3417,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨Z1207,Z3997,Z1207,Z1207⟩,Z1886,(R u51 Z2651 51)⟩,⟨⟨(R u71 Z720 71),Z3616,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1414,Z4088,Z1414,Z1414⟩,Z2040,Z2777⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2906,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z949 u91 91) u115 115),Z3835,(R (R Z949 u91 91) u115 115),(R (R Z949 u91 91) u115 115)⟩,Z1543,(R u106 Z2360 106)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3302,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u70 Z1099 70),Z3938,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R (R Z1687 u105 105) u113 113),Z2476⟩,⟨⟨Z610,Z3479,Z610,Z610⟩,⟨Z1281,Z4015,Z1281,Z1281⟩,(R u6 Z1924 6),Z2667⟩,⟨⟨Z760,Z3661,Z760,Z760⟩,⟨Z1433,(R Z4108 u100 100),Z1433,Z1433⟩,(R (R (R u106 (R Z2167 u105 105) 106) u108 108) u122 122),Z2794⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R (R Z3074 u58 58) u59 59) u64 64),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z993,Z3874,Z993,Z993⟩,Z1576,Z2385⟩,⟨⟨Z468,Z3318,Z468,Z468⟩,⟨(R u71 Z1139 71),(R Z3956 u100 100),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u51 Z1754 51),Z2541⟩,⟨⟨(R u6 Z642 6),Z3524,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R u27 Z1330 27),Z4035,(R u27 Z1330 27),(R u27 Z1330 27)⟩,(R u7 Z1965 7),Z2713⟩,⟨⟨(R u1 Z800 1),Z3706,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨(R (R Z1479 u89 89) u125 125),Z4136,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,(R u44 Z2229 44),(R u51 Z2813 51)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3200,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1027 u5 5),Z3900,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1614,Z2411⟩,⟨⟨Z527,Z3372,Z527,Z527⟩,⟨Z1176,Z3977,Z1176,Z1176⟩,Z1812,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u70 Z679 70),Z3579,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R u27 Z1383 27),Z4055,(R u27 Z1383 27),(R u27 Z1383 27)⟩,(R u71 Z2002 71),Z2755⟩,⟨⟨Z856,Z3757,Z856,Z856⟩,⟨Z1500,Z4159,Z1500,Z1500⟩,Z2285,Z2846⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z2857 u115 115),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z868,Z3775,Z868,Z868⟩,⟨Z1510,Z4164,Z1510,Z1510⟩,(R Z2299 u61 61)⟩,⟨⟨(R u71 Z310 71),(R Z3210 u122 122),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1035,Z3905,Z1035,Z1035⟩,Z1619,Z2416⟩,⟨⟨(R u44 Z537 44),Z3380,(R u44 Z537 44),(R u44 Z537 44)⟩,⟨Z1187,Z3982,Z1187,Z1187⟩,Z1852,(R u51 Z2610 51)⟩,⟨⟨(R u7 Z694 7),Z3596,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1388,Z4061,Z1388,Z1388⟩,Z2014,Z2760⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2892,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z898,Z3816,Z898,Z898⟩,Z1530,Z2332⟩,⟨⟨(R u1 Z373 1),(R Z3261 u125 125),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1071 6),Z3925,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u1 Z1647 1),(R u44 Z2442 44)⟩,⟨⟨Z583,Z3441,Z583,Z583⟩,⟨(R u57 Z1223 57),Z4002,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R Z1900 u69 69),(R u51 Z2656 51)⟩,⟨⟨(R u71 Z729 71),Z3632,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1419,Z4094,Z1419,Z1419⟩,(R Z2063 u100 100),Z2782⟩⟩,⟨⟨⟨Z161,Z2911,Z161,Z161⟩,⟨Z962,Z3854,Z962,Z962⟩,Z1549,(R u106 Z2366 106)⟩,⟨⟨(R Z443 u42 42),Z3307,(R Z443 u42 42),(R Z443 u42 42)⟩,⟨Z1110,Z3943,Z1110,Z1110⟩,Z1705,(R Z2486 u108 108)⟩,⟨⟨Z619,Z3491,Z619,Z619⟩,⟨(R Z1295 u58 58),Z4022,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u70 Z1940 70),Z2691⟩,⟨⟨Z777,Z3675,Z777,Z777⟩,⟨(R Z1450 u61 61),Z4123,(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R u44 Z2175 44),Z2802⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z3104 u108 108) u122 122),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z999,Z3879,Z999,Z999⟩,(R Z1585 u91 91),Z2392⟩,⟨⟨(R u27 Z484 27),Z3325,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨(R u71 Z1150 71),Z3964,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R (R Z1795 u100 100) u115 115),(R Z2565 u58 58)⟩,⟨⟨(R u6 Z651 6),Z3550,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R (R u27 Z1346 27) u59 59),Z4041,(R (R u27 Z1346 27) u59 59),(R (R u27 Z1346 27) u59 59)⟩,(R u7 Z1976 7),(R Z2726 u61 61)⟩,⟨⟨(R u1 Z811 1),Z3722,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1486,Z4142,Z1486,Z1486⟩,(R u44 Z2240 44),(R u51 Z2819 51)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2878,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z876,Z3783,Z876,Z876⟩,Z1514,Z2304⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1043,Z3911,Z1043,Z1043⟩,Z1623,Z2421⟩,⟨⟨Z554,Z3386,Z554,Z554⟩,⟨Z1193,Z3988,Z1193,Z1193⟩,Z1869,(R (R u51 Z2618 51) u59 59)⟩,⟨⟨(R u7 Z701 7),Z3608,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1392,Z4080,Z1392,Z1392⟩,Z2022,Z2765⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2898,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u51 Z905 51),Z3826,(R u51 Z905 51),(R u51 Z905 51)⟩,Z1534,Z2343⟩,⟨⟨(R u1 Z383 1),Z3294,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1077 6),Z3931,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u1 Z1655 1),Z2463⟩,⟨⟨Z593,Z3467,Z593,Z593⟩,⟨(R u57 (R u27 Z1231 27) 57),Z4008,(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,(R u6 Z1912 6),Z2660⟩,⟨⟨Z739,Z3642,Z739,Z739⟩,⟨(R Z1423 u91 91),Z4099,(R Z1423 u91 91),(R Z1423 u91 91)⟩,(R u57 Z2081 57),Z2786⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z975,Z3861,Z975,Z975⟩,Z1558,Z2371⟩,⟨⟨Z453,Z3311,Z453,Z453⟩,⟨(R u7 Z1120 7),Z3947,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u106 Z1727 106),(R u57 Z2496 57)⟩,⟨⟨(R Z628 u69 69),Z3510,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R (R Z1318 u89 89) u122 122),Z4027,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u70 Z1947 70),(R (R Z2698 u100 100) u115 115)⟩,⟨⟨Z786,Z3690,Z786,Z786⟩,⟨(R Z1454 u61 61),Z4128,(R Z1454 u61 61),(R Z1454 u61 61)⟩,Z2183,Z2806⟩⟩,⟨⟨⟨(R u7 Z287 7),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1003,Z3883,Z1003,Z1003⟩,Z1598,Z2396⟩,⟨⟨Z501,Z3333,Z501,Z501⟩,⟨(R u71 Z1156 71),Z3970,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u44 Z1801 44),Z2580⟩,⟨⟨(R u70 Z667 70),Z3566,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u27 Z1376 27),Z4046,(R u27 Z1376 27),(R u27 Z1376 27)⟩,(R u71 Z1988 71),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u65 Z830 65),Z3733,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1491,Z4146,Z1491,Z1491⟩,(R u44 (R Z2247 u42 42) 44),(R u51 Z2824 51)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z2884 u64 64),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z884,Z3789,Z884,Z884⟩,Z1519,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u123 Z3242 123),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1053 u69 69),(R Z3915 u100 100),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1634,Z2432⟩,⟨⟨Z565,Z3412,Z565,Z565⟩,⟨Z1200,(R Z3992 u100 100),Z1200,Z1200⟩,Z1881,(R u51 Z2648 51)⟩,⟨⟨Z709,Z3613,Z709,Z709⟩,⟨Z1401,Z4085,Z1401,Z1401⟩,Z2033,Z2770⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2902,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u51 (R u27 Z916 27) 51),Z3830,(R u51 (R u27 Z916 27) 51),(R u51 (R u27 Z916 27) 51)⟩,(R u27 Z1539 27),Z2357⟩,⟨⟨(R u65 Z396 65),Z3299,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1093 70),Z3935,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u65 Z1670 65),Z2470⟩,⟨⟨(R Z602 u5 5),Z3472,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1274,Z4012,Z1274,Z1274⟩,(R u6 Z1920 6),Z2664⟩,⟨⟨Z752,Z3652,Z752,Z752⟩,⟨Z1428,(R Z4104 u100 100),Z1428,Z1428⟩,(R (R (R u106 (R Z2164 u105 105) 106) u108 108) u122 122),Z2791⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u123 (R (R Z3050 u91 91) u115 115) 123),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z984,Z3866,Z984,Z984⟩,Z1569,Z2382⟩,⟨⟨(R u106 Z460 106),Z3315,(R u106 Z460 106),(R u106 Z460 106)⟩,⟨(R u7 Z1127 7),Z3953,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1747,(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨(R u6 Z635 6),Z3519,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R u27 Z1325 27),Z4031,(R u27 Z1325 27),(R u27 Z1325 27)⟩,Z1952,Z2707⟩,⟨⟨Z792,Z3699,Z792,Z792⟩,⟨(R (R Z1476 u89 89) u125 125),Z4132,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,(R u123 Z2215 123),Z2810⟩⟩,⟨⟨⟨(R u7 Z296 7),(R (R Z3184 u58 58) u64 64),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1019,Z3895,Z1019,Z1019⟩,(R Z1611 u64 64),Z2404⟩,⟨⟨(R Z521 u91 91),Z3351,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨Z1170,Z3974,Z1170,Z1170⟩,(R u44 Z1807 44),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u70 Z674 70),Z3574,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R u27 Z1380 27),(R Z4051 u100 100),(R u27 Z1380 27),(R u27 Z1380 27)⟩,(R u71 Z1997 71),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z847,Z3746,Z847,Z847⟩,⟨Z1496,Z4151,Z1496,Z1496⟩,Z2280,Z2836⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2888,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z894,Z3801,Z894,Z894⟩,Z1525,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u123 Z3254 123),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1063 6),Z3921,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1638,(R u44 Z2436 44)⟩,⟨⟨(R Z577 u108 108),Z3418,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨Z1210,Z3998,Z1210,Z1210⟩,Z1889,(R u51 Z2652 51)⟩,⟨⟨(R u71 Z721 71),Z3617,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1415,Z4089,Z1415,Z1415⟩,Z2045,Z2778⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2907,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z950 u91 91) u115 115),Z3837,(R (R Z950 u91 91) u115 115),(R (R Z950 u91 91) u115 115)⟩,Z1544,(R u106 Z2361 106)⟩,⟨⟨Z421,Z3303,Z421,Z421⟩,⟨(R u70 Z1100 70),Z3939,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1693,(R Z2482 u108 108)⟩,⟨⟨Z612,Z3481,Z612,Z612⟩,⟨(R Z1291 u58 58),Z4016,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u6 Z1925 6),Z2673⟩,⟨⟨Z761,Z3663,Z761,Z761⟩,⟨Z1436,(R Z4109 u100 100),Z1436,Z1436⟩,(R (R u106 (R Z2168 u105 105) 106) u122 122),Z2796⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u123 Z3083 123),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z995,Z3875,Z995,Z995⟩,(R Z1581 u91 91),Z2386⟩,⟨⟨Z474,Z3319,Z474,Z474⟩,⟨(R u71 Z1142 71),Z3959,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u51 Z1760 51),Z2548⟩,⟨⟨(R u6 Z644 6),Z3545,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R u27 Z1336 27),(R Z4036 u100 100),(R u27 Z1336 27),(R u27 Z1336 27)⟩,(R u7 Z1967 7),(R Z2721 u61 61)⟩,⟨⟨(R u1 Z802 1),Z3716,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨(R (R Z1480 u89 89) u125 125),Z4137,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,(R u44 Z2230 44),Z2814⟩⟩,⟨⟨⟨(R u71 Z302 71),(R (R Z3205 u122 122) u125 125),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1028 u5 5),Z3901,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1615,Z2412⟩,⟨⟨Z528,Z3373,Z528,Z528⟩,⟨Z1178,Z3978,Z1178,Z1178⟩,(R u44 Z1813 44),(R u51 Z2598 51)⟩,⟨⟨Z682,Z3582,Z682,Z682⟩,⟨(R u27 Z1384 27),Z4056,(R u27 Z1384 27),(R u27 Z1384 27)⟩,(R u71 Z2003 71),Z2756⟩,⟨⟨Z858,Z3758,Z858,Z858⟩,⟨Z1502,Z4160,Z1502,Z1502⟩,Z2287,Z2847⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2465292 ok2465292)
