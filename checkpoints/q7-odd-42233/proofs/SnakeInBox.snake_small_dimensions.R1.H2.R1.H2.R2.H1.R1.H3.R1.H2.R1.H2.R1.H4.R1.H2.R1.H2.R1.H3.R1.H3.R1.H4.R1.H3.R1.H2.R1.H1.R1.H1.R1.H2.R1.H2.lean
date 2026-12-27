import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s1821197 : Store4 := (node (node (node (node (node (lf 286739) (lf 11879702699) (lf 16040714443) (lf 1941725)) (node (lf 86871620378770) (lf 855785096552431766) (lf 122610379350227) (lf 3473719)) (node (lf 14966579355) (lf 516143) (lf 128108474179749) (lf 3187075)) (node (lf 100617059360931) (lf 99135754527527676485877828) (lf 15906726061) (lf 126458065109076))) (node (node (lf 1417373) (lf 401449) (lf 5704933443) (lf 3326211)) (node (lf 7969822186296669536392) (lf 12416639129) (lf 6241869909) (lf 3424585)) (node (lf 3422871587) (lf 1441185969645944864) (lf 130857454854342) (lf 1245208)) (node (lf 8560081976655523119240) (lf 8560262142083443769480) (lf 131407411994799) (lf 8560081976655523119240))) (node (node (lf 10403111059) (lf 12282388643) (lf 102762974708232082422267924) (lf 3244303)) (node (lf 837756402579759250) (lf 103916399583387) (lf 778271) (lf 3514795)) (node (lf 10773132750418941878306) (lf 55530505150531) (lf 128108608659625) (lf 102266661453876)) (node (lf 129205167022243) (lf 981897982156300482) (lf 958563) (lf 129205167022243))) (node (node (lf 117110136283283) (lf 103915996881045) (lf 5973385289) (lf 3424553)) (node (lf 12684894365) (lf 4094074909) (lf 6778806339) (lf 3375473)) (node (lf 1368103) (lf 1026937276696404162) (lf 130307900137643) (lf 109963645616186)) (node (lf 11879686309) (lf 15906480325) (lf 7852564565) (lf 11879686309)))) (node (node (node (lf 1597603) (lf 11745452199) (lf 8781650092566125297862) (lf 1720442135784570974)) (node (lf 18143619768341) (lf 31339772813353) (lf 121510733439131) (lf 3522875)) (node (lf 8191210140627843104918) (lf 4228309023) (lf 127558718357668) (lf 3383707)) (node (lf 819750800968704162) (lf 110514274869385) (lf 1957999) (lf 1884262))) (node (node (lf 148439304618014) (lf 1466419) (lf 14698586323) (lf 3547567)) (node (lf 50031738724379) (lf 12416524441) (lf 6241820701) (lf 3342667)) (node (lf 12013838499) (lf 4765294659) (lf 130857387475110) (lf 128653061865496)) (node (lf 1400875) (lf 58829979639883) (lf 131407076245678) (lf 1400875))) (node (node (lf 14161240211) (lf 6863008549520194945170) (lf 119311307530389) (lf 3277079)) (node (lf 1946378261) (lf 102816351084699) (lf 14966964382) (lf 3424613)) (node (lf 99517413499043) (lf 11953868503918762827842) (lf 15638241481) (lf 119858847760436)) (node (lf 1053944579064422562) (lf 7315497035) (lf 974947) (lf 1053944579064422562))) (node (node (lf 117110136348821) (lf 846776247694688404) (lf 14564368585) (lf 3195179)) (node (lf 14832607389) (lf 12685107373) (lf 7181459523) (lf 3482023)) (node (lf 56628540153895) (lf 56629748359235) (lf 129758144315562) (lf 125356808634426)) (node (lf 15906218149) (lf 5436465223) (lf 974951) (lf 15906218149)))) (node (node (node (lf 145138219417609) (lf 16040452263) (lf 663629) (lf 1720439936224313406)) (node (lf 101715094462613) (lf 3825639465) (lf 122610245001371) (lf 3440961)) (node (lf 270361) (lf 105015844192414) (lf 108203214782563847118798918) (lf 3506559)) (node (lf 26940786663461) (lf 128107668906181) (lf 909415) (lf 128657491050586))) (node (node (lf 13825851550) (lf 3557187603) (lf 14698569875) (lf 3227913)) (node (lf 10404224882845128286226) (lf 94905178124558541550665754) (lf 14832853197) (lf 3490133)) (node (lf 801734203301724323) (lf 13356277955) (lf 7047274569) (lf 109962437656616)) (node (lf 10994736874783114616866) (lf 120410416455883) (lf 7047094321) (lf 10994736874783114616866))) (node (node (lf 46732801122323) (lf 93091568025198314593337380) (lf 121510599237781) (lf 3162395)) (node (lf 6241394717) (lf 846779546229620890) (lf 6241787937) (lf 3408231)) (node (lf 125905692598437) (lf 125907840311491) (lf 1049465172316979368) (lf 102266795671606)) (node (lf 3288703013) (lf 14027432139) (lf 1007699) (lf 3288703013))) (node (node (lf 1237015) (lf 93696104730989123407855638) (lf 119311240331416) (lf 3391797)) (node (lf 6375596059) (lf 851282596235411612) (lf 107598678076773038304280644) (lf 3391859)) (node (lf 10847144907794660253730) (lf 127007083520195) (lf 7315742797) (lf 1638472)) (node (lf 3288719399) (lf 6375989323) (lf 1908921) (lf 3288719399)))) (node (node (node (lf 11275534473) (lf 3288719401) (lf 14027440328) (lf 3195139)) (node (lf 119307280490633) (lf 101717107974313) (lf 999920078253801626) (lf 3547567)) (node (lf 1335331) (lf 4228259873) (lf 131407277777095) (lf 100065759117336)) (node (lf 101716168319113) (lf 8560262142083443769540) (lf 909359) (lf 101716168319113))) (node (node (lf 1812127763) (lf 12550840499) (lf 51132995510293) (lf 3260685)) (node (lf 120409073885339) (lf 105016045559979) (lf 1826911) (lf 3408225)) (node (lf 29140078370853) (lf 14161600707) (lf 57731139051561) (lf 125355600674856)) (node (lf 129205167038635) (lf 129207314784459) (lf 1657385142991847472) (lf 129205167038635))) (node (node (lf 99516071190675) (lf 93091568025198314593222676) (lf 972894631594852500) (lf 3227941)) (node (lf 10537361557) (lf 4094124077) (lf 1585318751787155488) (lf 3359083)) (node (lf 1026915284316102818) (lf 125908377215173) (lf 109412288176133265261609002) (lf 119858981978166)) (node (lf 11879686315) (lf 14027432133) (lf 679987) (lf 11879686315))) (node (node (lf 1252030385236402194) (lf 105015642742935) (lf 104576584825608357357961290) (lf 3522869)) (node (lf 12819112095) (lf 516155) (lf 107598678076771388835266596) (lf 3539315)) (node (lf 127004935774371) (lf 126457260597442) (lf 15906726117) (lf 128656283091016)) (node (lf 4228243495) (lf 14966989007) (lf 1007707) (lf 4228243495))))) (node (node (node (node (lf 141841429446674) (lf 11879702695) (lf 14966972615) (lf 1941693)) (node (lf 100065759912082) (lf 855784546461073558) (lf 122610379350219) (lf 3522871)) (node (lf 12819095703) (lf 516127) (lf 130307497435301) (lf 3219847)) (node (lf 127005338427555) (lf 99135754527527676485861384) (lf 15906676941) (lf 128657088397396))) (node (node (lf 1679517) (lf 11879694508) (lf 5704933395) (lf 3449251)) (node (lf 7969822190145161576584) (lf 101716973658265) (lf 6241869901) (lf 3490121)) (node (lf 6644097059) (lf 1441185969377509408) (lf 130857454854310) (lf 119856968712216)) (node (lf 8560118005452542083208) (lf 8560262142083443753096) (lf 131407344877774) (lf 8560118005452542083208))) (node (node (lf 12013723795) (lf 12282388627) (lf 102762974726246480931749908) (lf 3277077)) (node (lf 981871590655615122) (lf 105015911276715) (lf 6376087583) (lf 3539297)) (node (lf 10773348923201055662114) (lf 55531042021443) (lf 15638257865) (lf 109963242962996)) (node (lf 837765199746654370) (lf 1053955576194228418) (lf 958547) (lf 837765199746654370))) (node (node (lf 99516339658901) (lf 846777897163571364) (lf 5973385241) (lf 3457321)) (node (lf 14832378013) (lf 103916399665325) (lf 6778806307) (lf 3408241)) (node (lf 56627600613411) (lf 1026937276964839618) (lf 131407411765419) (lf 116560715481146)) (node (lf 12685025453) (lf 15906611405) (lf 7852564533) (lf 12685025453)))) (node (node (node (lf 13020446866) (lf 12819226795) (lf 1712209) (lf 1720442135784570942)) (node (lf 84628054252200188107210772) (lf 31339772813337) (lf 121510733373595) (lf 3350935)) (node (lf 1318945) (lf 105015911309487) (lf 129757741613220) (lf 3408255)) (node (lf 1035923583082487970) (lf 119311039013063) (lf 7449960551) (lf 1917034))) (node (node (lf 1433759) (lf 3691421747) (lf 14295916739) (lf 3383707)) (node (lf 50029859659795) (lf 833265998702641304) (lf 121510733455565) (lf 3391829)) (node (lf 11476983971) (lf 5033730115) (lf 1908841) (lf 98967321215016)) (node (lf 58826892337187) (lf 58829979607107) (lf 7449976913) (lf 58826892337187))) (node (node (lf 1220629) (lf 1482805) (lf 121510330785989) (lf 3408153)) (node (lf 4093878299) (lf 855787295844221098) (lf 6376104017) (lf 3457381)) (node (lf 125905692565667) (lf 117111478853827) (lf 15638241449) (lf 125356405981236)) (node (lf 1417261) (lf 6241787981) (lf 974931) (lf 1417261))) (node (node (lf 810733705035423890) (lf 846777897163456660) (lf 119311307448473) (lf 3244331)) (node (lf 8117414157133615939732) (lf 12685107357) (lf 1876069) (lf 3506545)) (node (lf 56628540137507) (lf 56630151028807) (lf 130857655943338) (lf 126456320278586)) (node (lf 15906349229) (lf 6376005711) (lf 974903) (lf 15906349229)))) (node (node (node (lf 145140366901257) (lf 16040583343) (lf 663625) (lf 14093861976347205419070)) (node (lf 119307280507029) (lf 3825639449) (lf 120410684874907) (lf 3473729)) (node (lf 10805821596) (lf 105015844126878) (lf 108203214782563847118798886) (lf 3539327)) (node (lf 89464347826477860678582308) (lf 119310502109321) (lf 7449927759) (lf 126459138850916))) (node (node (lf 1543675923) (lf 3959873587) (lf 981901281160872082) (lf 3178765)) (node (lf 10404368998033204142098) (lf 94905178115550791936065562) (lf 14832853149) (lf 3391835)) (node (lf 1351717) (lf 13624713411) (lf 7047274537) (lf 116559507521576)) (node (lf 102816082665643) (lf 129206509478091) (lf 1657385143260479568) (lf 102816082665643))) (node (node (lf 46732801155093) (lf 93091568025198314593337364) (lf 121510330671253) (lf 3195163)) (node (lf 6241361941) (lf 855786745484361882) (lf 1585318752055656528) (lf 3424615)) (node (lf 125906229469349) (lf 125908377182403) (lf 1925227) (lf 109963377180726)) (node (lf 7315267629) (lf 13758980293) (lf 1007667) (lf 7315267629))) (node (node (lf 30238247673875) (lf 93696104703966975552176150) (lf 1794139) (lf 3424565)) (node (lf 6375596055) (lf 1564735) (lf 107598678076773038304280612) (lf 3424627)) (node (lf 10847144912193109418018) (lf 127007486189767) (lf 7315742765) (lf 119860189937736)) (node (lf 7449485359) (lf 6375989319) (lf 1777849) (lf 7449485359)))) (node (node (node (lf 13423018121) (lf 401455) (lf 14027423944) (lf 3219847)) (node (lf 6789122479188201341064) (lf 101717107974297) (lf 990912328639266970) (lf 3178821)) (node (lf 2617548835) (lf 3825606689) (lf 131407277777063) (lf 102264782405656)) (node (lf 128105521160357) (lf 7969930299079227113608) (lf 7449960551) (lf 128105521160357))) (node (node (lf 10134659219) (lf 12148170915) (lf 102762974726248130400632900) (lf 3326221)) (node (lf 120407194820755) (lf 105016045559963) (lf 778331) (lf 3440993)) (node (lf 55528357437477) (lf 14161633475) (lf 7047028777) (lf 126455112319016)) (node (lf 102816082649251) (lf 120410416439491) (lf 1657384043480219696) (lf 102816082649251))) (node (node (lf 117108257235091) (lf 101716973740181) (lf 990909030104334484) (lf 3162407)) (node (lf 12684861595) (lf 4094124061) (lf 1585317652275527712) (lf 3391851)) (node (lf 1026919682362613922) (lf 125908377247941) (lf 109412288176132714901618730) (lf 125356540198966)) (node (lf 11611234469) (lf 14832771277) (lf 111830139851395718072385586) (lf 11611234469))) (node (node (lf 100615582834835) (lf 855785096552530086) (lf 104576584825608357357961242) (lf 3359031)) (node (lf 14966595743) (lf 4228309039) (lf 107598678076773038304034852) (lf 3228021)) (node (lf 100617059377319) (lf 126457663250626) (lf 130307900350669) (lf 1736788)) (node (lf 7449468967) (lf 16040730831) (lf 1007675) (lf 7449468967))))) (node (node (node (node (lf 1335443) (lf 12819243183) (lf 16040714439) (lf 1810621)) (node (lf 100066162565266) (lf 1515577) (lf 122610379350171) (lf 3391803)) (node (lf 14966579351) (lf 4228341815) (lf 129757943210180) (lf 3416479)) (node (lf 127005875298467) (lf 119310502125765) (lf 15906676909) (lf 1785946))) (node (node (lf 1679533) (lf 11879694504) (lf 6107586627) (lf 3482023)) (node (lf 7969822190145161560200) (lf 12416622761) (lf 6241869853) (lf 3162443)) (node (lf 11208532131) (lf 1441184869865881632) (lf 127558852591782) (lf 125354526933016)) (node (lf 8560118009301034123400) (lf 1663051) (lf 131407344877742) (lf 8560118009301034123400))) (node (node (lf 14161207443) (lf 12550824099) (lf 102762974726248130400518164) (lf 3211543)) (node (lf 981886983818403986) (lf 105015911276699) (lf 14967062734) (lf 3375461)) (node (lf 99517145063587) (lf 55531042054213) (lf 15638257833) (lf 116560312827956)) (node (lf 1053937981860438178) (lf 1053962173263995074) (lf 958515) (lf 1053937981860438178))) (node (node (lf 117108525703317) (lf 846777897163571348) (lf 48933972287513) (lf 3522857)) (node (lf 12684861589) (lf 103916399665309) (lf 7181492323) (lf 3441009)) (node (lf 30239724216359) (lf 1026937276964864197) (lf 130857723322570) (lf 1523770)) (node (lf 15906250925) (lf 8707854109071898132676) (lf 7852433461) (lf 15906250925)))) (node (node (node (lf 1122313) (lf 16040452267) (lf 663631) (lf 1720442135784439870)) (node (lf 84628054252200188107194376) (lf 3825655849) (lf 122610245066955) (lf 3375425)) (node (lf 270367) (lf 105015911309471) (lf 1062977070777794724) (lf 3441023)) (node (lf 1035927981531652258) (lf 128107132035271) (lf 909419) (lf 125358956118106))) (node (node (lf 1695903) (lf 3959857203) (lf 14295916691) (lf 3178761)) (node (lf 50031738740763) (lf 1531963) (lf 14832853205) (lf 3424597)) (node (lf 12013854883) (lf 5033746499) (lf 7047274597) (lf 100066832859176)) (node (lf 58827831894059) (lf 12175256455500821782594) (lf 7449976881) (lf 58827831894059))) (node (node (lf 29138736029715) (lf 31339638579221) (lf 121510330785941) (lf 3424537)) (node (lf 2214830101) (lf 855787295844221082) (lf 6376103969) (lf 3539301)) (node (lf 125906229436579) (lf 125907571876035) (lf 128108474212521) (lf 126455917625396)) (node (lf 3288703019) (lf 6241755205) (lf 974899) (lf 3288703019))) (node (node (lf 954848893111279762) (lf 1499191) (lf 14564368537) (lf 3522863)) (node (lf 1302559) (lf 12685058221) (lf 55531981545509) (lf 3539313)) (node (lf 56628540203047) (lf 1468216364308684866) (lf 1941613) (lf 128655343566906)) (node (lf 8707709976289488486564) (lf 7449747535) (lf 7986798647) (lf 8707709976289488486564)))) (node (node (node (lf 145140367032329) (lf 8781505959783715651750) (lf 114912858317001) (lf 3162371)) (node (lf 119307280507017) (lf 31339638497305) (lf 999920078253867210) (lf 3506497)) (node (lf 10805821592) (lf 105015575691422) (lf 108203214755541699262988326) (lf 92369177608216)) (node (lf 89464347826477860678565896) (lf 128106595131529) (lf 7449927727) (lf 128658162139236))) (node (node (lf 1812111379) (lf 3691405331) (lf 1744981) (lf 3195149)) (node (lf 120407194837147) (lf 94905178124557991190806554) (lf 14832804045) (lf 3490139)) (node (lf 29139809902627) (lf 14161584323) (lf 7047258185) (lf 1376296)) (node (lf 102815948431523) (lf 120410282221763) (lf 1657385143260479536) (lf 102815948431523))) (node (node (lf 46732801187861) (lf 93091568007182266614972436) (lf 990910679573217476) (lf 3244315)) (node (lf 6241624093) (lf 1548349) (lf 1585318752055656480) (lf 3457383)) (node (lf 125906229502117) (lf 117111747322053) (lf 58830516477995) (lf 116560447045686)) (node (lf 4094009381) (lf 14832738507) (lf 811091) (lf 4094009381))) (node (node (lf 30238650343447) (lf 101717107957927) (lf 52233044189259) (lf 3473717)) (node (lf 10805829787) (lf 4228341815) (lf 107598382910851810972958756) (lf 3473779)) (node (lf 96218610196643) (lf 127007486173379) (lf 7315693645) (lf 125357748158536)) (node (lf 3154468903) (lf 7449862223) (lf 15571026104) (lf 3154468903)))) (node (node (node (lf 13423149193) (lf 3288703017) (lf 1728595) (lf 3227907)) (node (lf 7969714099905612644488) (lf 12416639157) (lf 999919527894007962) (lf 3342661)) (node (lf 2885984291) (lf 1441185969646010416) (lf 128108608413863) (lf 109961363914776)) (node (lf 6789194545579406164104) (lf 8560226109437932765320) (lf 7449927759) (lf 6789194545579406164104))) (node (node (lf 10403094675) (lf 12148170899) (lf 102762089264516544363790356) (lf 3162383)) (node (lf 120409073901723) (lf 103916399648939) (lf 6376087583) (lf 3473761)) (node (lf 55528894308389) (lf 945866985711370435) (lf 15638257893) (lf 128654135607336)) (node (lf 129204361715875) (lf 129207314800843) (lf 974965) (lf 129204361715875))) (node (node (lf 99516339626131) (lf 103915996995733) (lf 990910679573102740) (lf 3227943)) (node (lf 14832345243) (lf 33539064504365) (lf 6913040483) (lf 3457387)) (node (lf 1026919682631049378) (lf 954875284611965122) (lf 131407546245323) (lf 126456051843126)) (node (lf 12684992683) (lf 15906513101) (lf 1728691) (lf 12684992683))) (node (node (lf 100615985504407) (lf 855785096552530070) (lf 104576584825608357357895706) (lf 3408183)) (node (lf 10671579287) (lf 4228309023) (lf 130307766132933) (lf 3252619)) (node (lf 127005338443943) (lf 1646665) (lf 130307900350637) (lf 119860995244116)) (node (lf 7449600047) (lf 13893198023) (lf 8255266907) (lf 7449600047))))) (node (node (node (node (lf 1597587) (lf 16040468655) (lf 16040845519) (lf 15839494332)) (node (lf 1253401) (lf 3825655861) (lf 121510733439179) (lf 3440955)) (node (lf 14966841503) (lf 4228309039) (lf 129757943210148) (lf 3359103)) (node (lf 127005875364007) (lf 128106595147973) (lf 1067481769849749676) (lf 1867876))) (node (node (lf 13691617436) (lf 11879678120) (lf 6107586579) (lf 3514795)) (node (lf 1269787) (lf 12416622745) (lf 6241820749) (lf 3195211)) (node (lf 11476967587) (lf 1597507) (lf 1071984270166769830) (lf 126454038577176)) (node (lf 8560118009301034107016) (lf 58829979623499) (lf 131407344681134) (lf 8560118009301034107016))) (node (node (lf 12013756563) (lf 12550824083) (lf 119311307530437) (lf 3227927)) (node (lf 1286173) (lf 105015911211163) (lf 14967062686) (lf 3391845)) (node (lf 125905424130211) (lf 55531042086981) (lf 128108608430249) (lf 1474612)) (node (lf 1053944579064430763) (lf 5167996997) (lf 1007735) (lf 1053944579064430763))) (node (node (lf 117110136316053) (lf 828761849185206420) (lf 5973286937) (lf 3162411)) (node (lf 14832345237) (lf 12685107381) (lf 6913024035) (lf 3457393)) (node (lf 56628003282983) (lf 1630279) (lf 130857723322538) (lf 119859250413626)) (node (lf 12684992677) (lf 1695823) (lf 1675403389523623988) (lf 12684992677)))) (node (node (node (lf 40134926082057) (lf 12819226791) (lf 5436448841) (lf 1720442135247568958)) (node (lf 84122774184073) (lf 3825655833) (lf 122610245066907) (lf 3408193)) (node (lf 270365) (lf 105015844192430) (lf 1892455) (lf 3473791)) (node (lf 1384489) (lf 119310502125705) (lf 7449960495) (lf 126458467762266))) (node (node (lf 1695919) (lf 3557187619) (lf 14698569923) (lf 3211529)) (node (lf 50031738707987) (lf 94905178124558541550665770) (lf 121510733455517) (lf 3473749)) (node (lf 12013887651) (lf 6644392003) (lf 57731273498665) (lf 102265856147496)) (node (lf 10994520702001000833058) (lf 12175328513094859710530) (lf 7315529777) (lf 10994520702001000833058))) (node (node (lf 46730922074131) (lf 93089501971846011145191444) (lf 121510599237829) (lf 3490073)) (node (lf 4093911069) (lf 855787295844155546) (lf 6376005665) (lf 3359079)) (node (lf 99517413531813) (lf 117111747289283) (lf 15638012073) (lf 128654940913716)) (node (lf 3020251173) (lf 7315628109) (lf 1007715) (lf 3020251173))) (node (node (lf 954862087519248530) (lf 93696104730989123407855654) (lf 14564270233) (lf 3375413)) (node (lf 2080595991) (lf 12685058205) (lf 59930162274341) (lf 3359091)) (node (lf 10846928735012546469922) (lf 113812943986883) (lf 7315742821) (lf 116561655005256)) (node (lf 3288719403) (lf 5302214727) (lf 1908953) (lf 3288719403)))) (node (node (node (lf 110512261243017) (lf 1450033) (lf 14027440332) (lf 3187075)) (node (lf 101715094446217) (lf 3825541145) (lf 999920078253867162) (lf 3522881)) (node (lf 10805805208) (lf 4228358193) (lf 108203214782563297027211302) (lf 98966247473176)) (node (lf 128104447402149) (lf 119311039013001) (lf 909391) (lf 128658296356966))) (node (node (lf 3422724115) (lf 12282405043) (lf 46734814781461) (lf 3244301)) (node (lf 120407060603027) (lf 105016045559987) (lf 14832803997) (lf 3375457)) (node (lf 55528894275619) (lf 13624729795) (lf 7047258153) (lf 119858042454056)) (node (lf 129204227498147) (lf 129206375243971) (lf 1657385143260282928) (lf 129204227498147))) (node (node (lf 10182981046451145187346) (lf 93091568025196665124454420) (lf 990910679573217428) (lf 3178789)) (node (lf 10805813403) (lf 4094124085) (lf 1585318752055590944) (lf 3539303)) (node (lf 810742502202319010) (lf 125907840344261) (lf 109412288176133265261609034) (lf 1490998)) (node (lf 7315234853) (lf 15906480331) (lf 811059) (lf 7315234853))) (node (node (lf 1252017190694215698) (lf 105015777091751) (lf 52232909840411) (lf 3506485)) (node (lf 10805829783) (lf 4228341791) (lf 107598678058756990325784612) (lf 3506547)) (node (lf 100616656707747) (lf 113263121064130) (lf 7315693613) (lf 126457259802696)) (node (lf 7449468971) (lf 14027448519) (lf 1007723) (lf 7449468971)))) (node (node (node (lf 147339658756124) (lf 401453) (lf 6107603027) (lf 3260675)) (node (lf 7969822190145161576596) (lf 12416639145) (lf 1810525) (lf 3342663)) (node (lf 2886000675) (lf 1441185969646010400) (lf 131407143297191) (lf 116558433779736)) (node (lf 8560118009301034123428) (lf 8560262138234951729288) (lf 131407411994831) (lf 8560118009301034123428))) (node (node (lf 12013707411) (lf 12550856883) (lf 102762974726248130400632852) (lf 3211535)) (node (lf 120409073868947) (lf 103916399648923) (lf 778319) (lf 3490145)) (node (lf 55528894341157) (lf 1613893) (lf 128108608659657) (lf 100067638165556)) (node (lf 129205167055019) (lf 129207314768067) (lf 1007733) (lf 129205167055019))) (node (node (lf 117108525670547) (lf 103916265447589) (lf 1777753) (lf 3375401)) (node (lf 10805813397) (lf 4094074925) (lf 7181475939) (lf 3285391)) (node (lf 1026919682631073957) (lf 1026932878649893058) (lf 131407546245291) (lf 128655075131446)) (node (lf 15906218155) (lf 14832738501) (lf 1720498) (lf 15906218155))) (node (node (lf 100615985488019) (lf 828762948696850582) (lf 104576584825607806998102042) (lf 3424567)) (node (lf 12819095707) (lf 516151) (lf 130307766132901) (lf 3449251)) (node (lf 127005875314855) (lf 44535120437257) (lf 15906726093) (lf 125358553464916)) (node (lf 91277957943850287122169894) (lf 14966972619) (lf 8255135803) (lf 91277957943850287122169894))))))
set_option maxRecDepth 524288 in
private def p1821197 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ad22f3c6fb0bcd176e37c85da8cdb1bdc2ed463b8de6176a31cc6f50bb507fe33681fe803f18ec00f46378c6e007a310c639003d000e31080028c3f187c001461d8c3a000a28ac3e3004d0a2e2f6851481130a2c04446eb8a721baa43ac5eb10e9237e02388de901f17a4407483d8bf620f246dc52d11b50c4629f831091a3090446848f5855223d23ffc2390ffd220629788808f5717ec3d541ef83b623ea0e6c1cd03dd22ee1e988ba9227152c2fa41d983b2088a488c23f11b1243e0888293063d24361de849492171c1c30546e98fa6125236ec6e90db924262b0849a8ce71bfc33946db8e0a1b6a483c3570a1918f60dc82ca805318f4014490583be0712481c1fd03f609ba480c4c10c1923fe2ea84f08dcf1b9c37486bc8c33186400148fd8ade1e0a47dc12702b923e6096812b059523de38385b491eb005c23780a291e705840cf48f18bda05ac273851291df166c30448ed83820b2a475c34d0a0923a6092815c91cf04ac0c648e586ae1412471c2d30596036c3e148e18af2159a46fc0490bbd237627984f509c20d2246dc4dd0bd2164428948d982fe09ea46bc53710dd235611983050561234e2f5875691a3061414148cf804600842c3431186e61492187c31100560c3a384c7090f55066e25b84b5004d06660cd819907452336011802505e1232e08383129193099c13180e500d9231e14688c584660bd413746f18de2176a3f0c4e50fc121b6230841f10d9230e116822b0ea123062f285e30efd22a60038009115122fe24b849906760f0a45ec4dd09be1e5a31ec7010c7922ee19983c2917308b412848b7844216ea45ac52d09e11ab637f86ac8d931bfc36448b38fa6177a326c6ff0c9922c6458870e8d431bfc35046838d321a0a458c6d50a2122be2fb860a915b011c06048ab846e177a454c2490bbd229e4508692914b1fe430448a385e609ea450c6e90dcd0e062098380913f08f42ef489d85f2182a44cc56f1131226e00280090865226626f84f28c83190401448978d76136a35fc6c10d7d22562ee83bf0f720b2424e48938b221822448c4130b221824384c5b30e0f1c1c38486e0911f16a42b2488d84720b32445c067014922262c584e50a21221e1158250910b029c23d46278c4e1afa441c06104d122062f1813d0c5521a62fb886890ff118c43ec11109a921ee029825490f305a4289487788c2104c269487585fe2084439c26f10e31c3433fc6ff0cfd1fe638686d38dfe1b4a375c5e1027a09443fc87f28d631c44358843a8c4f215431386ea90df08842da486d868a10ea435c29f106d21a62c6860890cf10c40604865903213ca431c29f04fd218616a860690bf0614294485d830a149242dc1110d711a5e389831f0c5318a434b4859853a08dc1314857882616ca42ac4130b75214e17a827090a3127c19f845a909f12a4426c42108461ed230cc7030c3118d631a80288f63007c3d8865a909708ac1384849821a0bf4191484782221362422c2d7063d18ce319801e908704f43f9484180a610fa30bc34509e1185630b8614907f0eac1d387b4907b0be430746a58e021a9241dc33307a60d8a41cc429092d20de0bf81a4906b0f7c1ae483387be0d8a418c8310e6214dc3ba48318a7614d439c482f8f0e14b43c447cf89661f3a416c3730a4120ae2fc882090530584294482783ce009a412c5050c021152411c56d0b6d20862f582ff0c19207e11081948d73104c26c46238c4610f2355c6ab0e0a1ae240ec5e90b3a182240dc29d0be9199631486648cc31bfc33048198fea1b1240bc20f0625205635787f2902712fc308481186b21412407c59109f7137428844f589ea170427d480d82fe148a405c60910131fd435b4807841e00c2311c6ad09b6188c35d48058d1e19c638286708d8f1c14363465f8f5e197a327c6c10c9d19ee33d87090d19194638086509007153c3fd44458c1a0fd4305443d887a170c222463f805202cc31f86538e06194a400c3bf09351ffe17382cc8ddf0d6c0134663846e0a7413e46258c4a198a337c5db0cde1c2437746cb8b0a009a33cc6290cf11ac631386b08d5f110436586e90d5d19de35886c10ced1ff638286aa8ff70a942fa47f98fae19d23fbc153033d1fd638487068cbb0dac28842598dfa1972127c24f0b8a0962351c6270d451b3e11b829d04fd1456115828902d2095428a866f0e121b3a3f9c5e1068a13da315c4dd09e5022611587070e1a18ac311866f0d1a19fc129831f011209c20f7c1ef035d1fc6284850707c20d723f7c4050fcd1fb620280308fd7137c2b785588fd305e42a285248db31c2436c47e7842600c23f2c5dd057e125a3f1c1b3059d1f8613785130fbf1a0436ac6e90da91f760b5816d0f4b1e9400147db822e04223ecc0bf092d1f5e31286ca8fab05a413747b3800604fc3d947d388621f46217800a8f9f12c401347cd85d61eb23e5c2eb0f930ba401347c7848a1f16123800a8f87159c2b581eb0f830f5c01347bf81721eb23dec3b9004d18d631f861b803e186c31a47bb8b16144a30ac61500051ee61df85688f6f01543dac0030f67007c30a87b18e0218ca3d7c7090cf51eb62c0857f004d1eae2f583050c151ea61b787a787760cf23d2c0290c321c0c31f47a38c7e00a23d0c3330ac91e7e0bf85248f3b0514133479b80ce11623ccc0d9004d) (ReplayFast.packedGroup 6 0x4dc11782548bab014c2ea4a1d8b422872357c0fd010117562f18539068a1abc2ea4a4785be04fc1274a318316084451845d5827a17542eb87f2948b085c18e408b8222022a521c5d30c1127a62a289e8948312542038564947f08141114a3d841e062a0fcc1f914790486090811b04a128f60f8831c846b08d421186b28b5f16bc1924a3b85ce09a251cc221146f104c2dc413985be04e41284a3585be09440e8831c946706fc1694a318412159a517c213062928b60e282d092eb17941708974908b0a1c17a8844945716344574a2981ee0212513c5450be9175609e85390ba928960c4852886931a6c316801300a60d22184c5eb061201d41384a238852116a4bbc32b07590bde17b89769027165c40940cf8646033c18e48618ada2182510c5890c21287e15e81c2943b06fc2b34a1b85fe09ba44ec5fb1139286621c8254942f041c08082ce92cf259c32b81408cef068c0d38203044517561a285e50fe609542ea86768df7088437d4a15814a028407b811294271aac26a4a118a860dda507c54f0be91ed61a383430f6915f62ee811301ea15f424b4a0d8b3e24ca505c3ff093515f607d81128a2b07a428a457b8afa15ec0134a09854e281e0338264940b0ce41fb837a94070bb417780268bb71a0c2ed4a018172126a4ffc33106f527f616681dd05a527ee44682d1041624124fcc1530a0d27de29b84df0b1a13c44fac8d705fb1b1c371427384e209cc17e802893e71b2433984f30bae09424f8c83d0e0e235a4f7c29d0d9e09ec01d830d010127b61e383488faf1f5c27847b3826e1eca4f5c29d04f509ce13881f904e527a60bf829f0345279e026823104a5279622b845901d21bba3ddc4e50f7506c620f847a823b04740e781b092c30be44b048998a6e22624f1c7ab0ead276e14889da913304f444c49e190d21e2a33bc6770881277e30488690b221e5a3ebc7d70c711b2e2c186ca93bb0d1c2ba896e93b717ec17c896112ae18324b0c2d712c1276609a874693af0a5c4eac1110645139e0b4893e82c7139c0b1851293a70ccc4e8c3d306bd273e4d3845a933f0be44cf49cd8a7e20424e5c03300ed261621484ad08ad1bce23786f29163141c285854906b92076214894086d716741b588b110390b7614989848567028405180df022504d639a85fb045a0be416b829104420c74348868f0d1a19cc34287f504a622e416e82b10c1a182c22280c9026a03c425d85990b1a0acc3d1470188de1c02496c5fb1259272617c89c785ae25524e2c4dd0c75270e3898629136927062ef8921137f10b400549bd88d2265a4d6c9ad092926ee28589b98d8215a24dbc4310487090c2ef49b1894a26c24dac2f90ae30b5c487440f881e15c42d949b38482177a4d8c0a908f526be34c847e935b040424d49ab89b20f2c26a49a98a421e224d3c0d9007a01aa4d2c0d908b5268e2bc8606930b08b44c249a18466214a4cfc111063d02ce07780390165267626e852f09ed266e236872093330d64286499786b211524cac35308a9264e2118051087d264636a8638931f16443a6498d89c6138430c498b92d221044c4c421084618624c3c12b0385261616b897a9297029c24b41f383e607ec0c9490384e2240c4a5807693070d1427a49818b1a1e2a4bfc58d0f2925f626f878a85bb0b7409c88b889d31084274863a92f7014c487880504a525e60db856692ef0b5c086831e92eb0154129455b8ab20f242ad42b38ca619a40d882b3006a02ca4b9c00f070525c62ba84110b6525be09e84f492db0ffc45d46898d121c4a4b5c6ad067e11024b4c4a9094e186a21bc5d5086e13da4b3c42108461852420c46310812596209858d0b65258e284850503d2055a4b0c2210639257e0b4892e92bb02b43d2495b88261de2352c3af0d4a18ca4acc6bf09a519262c8880b10ed187e30f864892af18a4389495584420a4418e4953880a0dda4a8c53d0a41253e215835306791a2e110868a929b08b4359494b8c8e19024a4c925128f1acc385469f80061a7a4a2c4a7068e10ea4a1c767124d1bfe16b86fe8ecf17ec2fc8766928312ec3c2493f846609ba493c92d124d0fe61fc84030741238e0e088e2927b1044206863492770d6c2854939841a08440984937830614a249ac02f07fe24ce2b586f1038524c61fc8418925f13942f487ba925b0be4306492b8b16155a494c1010181249e4108750924b17ac182860c92471dac3ae8233060a0aba263c4070b5200ac26444c5898e00b426249218856177a48fc1050101247611d85de92370994135823b02b1246648c872d051e1c5248cc297051a1c6248bc45901ce115248ac23d085a177a407c005047a203a360c1270d8123ee296873a901f0184382c26704ca079c0ac470388d21c062a185f48dff08b437ec291027a094237dc2f5051a0c7237cc7530def0904121800a8deb11a4379c5490be91bc62b281df0ad51a2e2f6868a8dbf044414b83248d83076c0ab468b84660bd4146816904de19ee33d831c840314b440741d98402076200fc68b003d000e34580028c431b7c310461f8dbe187a2f3c6fd0bcd187637e861c8cb31bf432c46478dfa191a318c6fd0c611a9e38186a68cd31c0c33446678e02199a32dc7010cb518ee37f863a8d671c1437846998e0a1aca342c7050d0907fe34c81fe8d131a6434446b58d82)) (q (ReplayFast.packedGroup 6 0x2c7200ac0290c5a0052592c0e700d92c8e0d281a303c2088a590c8c900da00840ac480b87ee0dda0e7c14d04cd05c608d81f5039e05c226bc80b09ad2c7e11e823b00152c760bf827e8caf195c24b47bd885220e432bc49501721ef20b8c1710cae050a4c3c56b0de2261a31ec2e90c792c562a78469053e17d252ec299046e29d20eeca6102ee002a0e3c1dd038d27160a3850889eb0be427a48a58b36229449749618b221e2235cc53d0a0913d621487850bfe13d422f8469133625043b881110c1a1c4435f86b889eb258421487850bfe0ab420e85f51282183438687130d9218a427a8747045a297439a854b0a8a1e1c3c485e3138913d62fa852b085a10ac00584290f0a177458a87211412019c50186050c06099c22e8133024e053419f83d30f0e15a427a8b1b8ade1e2a58ac5dd010e2c543ab8a6102ee2c665878734962b0a3c58a899f0e6a0b5458bc14504c52586214878512c21d1c153829d054a1c843ab8735162b20ac589c713162318a4587c22113ad258621482d7050a1e142ff89410c1a1c4c3148961133e1cd415487208cdf1bfc2f184dd0cdd254e29189530a4906f60de8030961b17740a482ed04d12c2e29485230a7e0dda49dcb0b05da0bbc49d4b0b8bba09a4583844d0d96181a584c2d101fe030a583c5dd00d209a2582c53f1059112e285835b08962c0e3e58606874f0e9c31a493b804e1b2c49d4b018186009c07f82e915ff06d41654afd880e00c2526c2d105961f7607f8a4c8847108421187dc95f70b2c16681b915f302e401344ab895e12ac0134acd80ce03840718a070bba115a37ec5cd0b7a1bf24f3c29313cd1ebe0a989f90a120f8453a46cd83d607a413543998a860e741cc846f003119e63d685668ccb10bc01387cf076a1252297c2eb05d20aec01387cf0772126218bc27f0a4a2b342914289851205a42f6852f09ba178c09e84f70d8a1b343d786650cf209bc0c9831704a12bde292852115eb08440c445398bd2164429c88da95e70bfc3084af18382292a0e1c5690aca08340e14aef91362472576c237122f0a74132451586b2265c2828509122e1452575c1e9004d2ba61fe833707812b9e2a2852295cb001c040499181fa2642570c10715c12b8e29f852295c303fc24b4adf81720b4232bc65b0cad2b76272855695b7043449e4ad98352156256bc59b0d052b56508852295a71d04119873e90a70a1c4294ad1850e0a443964991808203021c0c535068a11841c048b589ba22d23dbc421026e1eda444c5fd13222222509c4630222284c420417b82f609ea045c0530526022a567c113022a037c00b80a0959b040c3f74acb802e0692564c211006120a6119882894ff178453f4a89831e27624fbc56f13ed22662f188988b4b17a444445a38b4600bc2d248298bd620a253fc535151123fe2f088fe93e7178c4f949ef847e27ba16ec5e505b929f626f8a7e90f7179443d4a1b8bd6286a09cc2910271277629b89dc886f178421b48418bca21024d8c5ff136124d620389348c2f137c30b4a498b3629f250fc5e31491264e2f28992924b17ec49246ff8bc61bfa46ac5fb11a927b619589ec930f08244c3412f825e287a527c127149d20b641680308d5f01043574ac785421bca562c005029a2322443c287110d2b0e12285de958300140354abf846e232454780051479259629d8964957b0cdc24a4abb85fe299255cc12d03112ade29e85f4956b049c0ac4ab385ce181a558c1c10acd23fe3fe86c711fd2abe0bb827a955b153c1d14aab800a049446448ff91fe10ea554c4e3023613ca553c45d08ae10ac1af46bd800e01aa29cc7f90c2113be29c800f052e0444110841309b21aec35e86610d4222840ca897309de2152552c08114792a8e26e85129543057c0984a9f846e27aa36bc5770c651a0e14685eb05fe137429781690a261b5c36a86830e1e286c2e9860a9217163448588d691d3069c47481a4905712ec4154443867e110a54ec2a10be9296e10d8a5a95370c5409582d2903f10bc2ef47d988621f621fac53b001e0a5c40f43eb87d60fd42d94a99826618aa54bc3bf09292a562a0879e952708841924a91866a177a547c267007623222d6c56d0b5a181c16a831c951b02fc16846178bc214d430b4a8b817e126a544c413068a16cc17e84f0950f23e40c44307808a010c2ef4219860e166410c816503fd2a1605280a300760212541c06708ad27fe1d089ff07452a061738239059529fe2b7855693a31e844e84a3d84fe28f413e4a7d8bd222ba53dc1c10ad129d6133826301ca29d2172c23904c60b8e17182e5004d29e611d8a7784ce098c283850901ca0f8453ac1eb004d29ce2a287fa94e30a94153801894df1ad438846178ade185a1f1c3e301d2009a536c239140d29ae0be852294d3148c2908371030a002a414c3050f5609bc2c4882894cf018403480c2941710a45058838923f011448f4a6584560a1c1374a63821e12a426a4a618bba09ec13f8103010128161d18a05073d297e072806a94bb271c3b2468b8e561d3439f868b0e81139e3c487650bda139a52dc21f0c69262e02981111492291c046898b0c5e005252cc0e901ba0b3a52bc3e106bd29561e983c0943f077450f4a5383c6088a528c0db0181293e0ed81c2949b03740614a4b84ca09a415281588f670d1c1a187b29493) (q (ReplayFast.packedGroup 6 0x24e43e94b2b975200c20a0cb2b02812f762da8bdb84421ce249bc031126e002a5ecc03b00152f5e06081bd080e12625d4c565041a15a205dc02b0b5202ea5bec495077a115c5d48b7d17ab00ac2d44205829e098a080c2051686040422b4bd385fe1d42569c1b70ad102ee05a80bb15a6009a5e8c02700bf017c0054bc5892a040424d4b7d892e1e6401e8ad392f2002a461c8c315a528a61828754820304045b447f98ff2184a486c0a5101e28a405047a185f21da2121c9d306be0f7c24a4205892a2ea401688ba82b7090c4868bc5085e1e845be815b0a022f043e7820506292f365e68bcf8b2216343cb4bcd8c161c3c45085b8840b0ba4102415b848612b44868bc50f4210bc5be824307be0d942a7842f0f9e2f04174831502b608125e5c30d061600c25e2c24307be24345e2850111622f262148bc78f8e177a5e2c24317870f7c256836295fb08e42ef415b8bbe08e40ad4205841608140f64a2d861608fc51647a1866610bc2b48b710f420b1c24e810715f92f0611f85de977f06e42b44bbd862a2df60838b7c977725f43c3415b848a056a5d5c23917552ee65b881b916eb159c2b483bd0b51120e2418565080e16a21c3c42f000e0efc1c3490d921a2dd25d0c8770ec12dd61218b75000e10bc5d04bb78ec604d43a240e981ce03a41344b75848612b45ba4bb585322e4a5bacb750a02090c1ef88b0976704c40054bb1922a002a5bac243095a2dd25d7c14900152e86199838697031bdc2ef4387870e12725bec02d01fe22ec24e4b75848620ec4198007085e0e1c24e890d820e132401783128fcf1cec5ba8792870f037407f80c084870e1c121890d17022dc43f3835316fa2e9c5d0800a975b268c17482eb0572009c1e985688fcf2e042a48bad04862e743f34bab85c609a25c0cb8116fa24345d68baf1742090c1c38bab13a61f9a5d7cb7104852eb64868243070e2a5c5d3c7d900151f9e3f3856493a3150c2d4490d974e2df412189d116e20e1c1a98bad16e224340054ba784862dc41c38ba7020e2eb649a8030974f090c4e88387152e15245b3490d886224340184b8381fe002c218849696cf2e745c2835c93a32e0c1c38243174e2df42148ba90062282c2038b6916ce27425d5c34b001527464e88564975310a424a849713a62da45b34b83870e090c5d38b7d085200bc1098b8313a20e4422b8b69099220e25d3c83b16da2e0c01887d3172b24d424a4b85804a070a5c1c2130ac9090e1c38b9504862e0c1a98b8516852e0e1c38b95048615245ce8b82974b1fe45244ba3847e22ca5cbc7d9172e12525d0c03107fe2a2e2188a8a910708f44414b9f883610225cec3d306660d725cdc5910ed5139e3ab84e70e69090e5cd8387061e0c4c01787d31176181c24d80db048603025cdc02d11762db25ccc22d05ae0ac25cacb81172a2d0c1628b56972f0ccc0054b9597022df45a18b690bde26125c9c23704cd2e464e98494971f01840054b8d86620dda5c5c2a304c92e262fb878a944b15145124b878fa6126c5c2c0bf00152e065c0883b070e2e0e3e9849b058a177a5c0c83b16da0c4c41d83870fa6126c01588df14a2181a5bfc5fb0bee1db25b4c03d16d12dee020808116d202925a8c02b005e13221c3c38716a210a45614387870e2d445be80310416084c2b385ef16f52df608380ff10712dee214800508ae2da45a14b6b86ee24da5a8c38700122dac5a8850116f600c405e8107093222ec1dc81c106ba159c29f85a896f709141078b79837604c25a8cb6b048a0e1c004836310760d840128b51020e00c440381bb0a9e2acc5504b778e721e4c3ca875b14921fe44af4b7593ee1e5a5b7c7830eaa1dfc3c08ad70e652dae1c38b6b0a922dba5b9c9610c152dc6109820b0acd2dbe1c3800906c620ec5b68023000a0304264849896d700241b0835d0a02008c1e98b6b16db041c07f849896d7001401888070182082c24d85dd02612da606c80c096cf0e4422b4b658e761dac4e3874c96c7028405180df00dd2d86272851296bf27643b24b5d8f0622943c04387870e2c5e017802d062514761528b168a370a941314387848a2d5c1c3428984560a221c3c24500120bcc29583870a92140429e835d0a360f4c25c8a7b0c0e0ae409881610f122d6c2c886110e1a1b4c497878a870f091400482f3067e14ac1b1883b06c200941ec8a7b070e150c2a7851d09722acc303815f057204c40b08b5b16ba1e543c985f711492d7629c87810e761e5c3a685e513ed2d6e2f48788917b22f43ca84e50f25147653d85a30811146e280824500120d7428e83d314f612642d182c70a3604c25acc81909e12d5e21485de96ab1dec231872096a71d5c2f6878896a3126415d86068a3b1404122800906ba0f4c1ec849908120b1c1bc851d02612d3e1758026969b08e44d34adf85c62b7a5a5c10301fa0b4a5a4c20f06292d1e07e804101092d16052891300392a5e2178a968f6f1fcc4c9843d0f6e10ea51dc23914752d0e2148a0b1176126a5a0cb1f04d12cfe20f8784967b2c7c2ef4b3b8a822ce60a387f0966f053c1354adb95b60c8a59ac5410a452cce2e485bd027a13ca44cc8990ade27d2598c4a110812cbe2a383710f3d1f9e20381070fcd2cb62d0859f00612cae32c863696530efc0e14ad995b20b2a593c23705322362316c2370532) (ReplayFast.packedGroup 6 0x2dd40aa87cf13452dd60f38579029a280c1dc81c296d3256c2d949cf8dba1c3a3cdc06304d50fce214879a87d70fac1f986e50da6169227eca3109fa06045ba497992f212ac4e74ad78fa6227c0054a8d8ca602ca27ec12b146102ee27e80ba93231834304859115ad25e6255883892bf0cf4005483b858a0eec24e47df82d2257c11587df14351ea61238a8c8a032acc0aa87ce890b10bc1df833d0aca10141444225885e125c24a80b9076a009a0f6c7a9001507262ee82d2837b0eec018415b911a0b4410581c4820306f41ef80bb095a120206ec42f006202f424e40bb820212140de83df01760d941b1842f0a9e20ec24e84b3000e056c2958b5b01ba2644060802d05122d743318b6881bb12140de83df01760d941b1842f0a9e20ec3e7852b177e2f044bc40bb837a121406e80bb020210bc2598333093a0f7c2a58007018200ac1128009005a1f3c2808289039207b45018bb796b62eae3a38ba116bd2be639a87890f161d5c0b48b609163177424489fc912f104c3b740dd8a02121408081bd07be127c295854b0a9222c400e8b9d085e2f0424e80dd017a009c5df81130bde17c45428bf70f121dc43908c010826044444b49e18e6605a43aa4485895a06f2241cbab0472076c57c44818a7a150c1b24101837a121424083df02b614ac3e784ad16a204041b2854f0a862d6c24189e116ba177c11b8b698d162da25aecb5d16f323043a285e10e95278629589fd047e25e2080c1bd0f9e04040048b51095a12e41ef849f0a0214f42a5854916b6120c5e789e116fe072430487110d7e08940f68a030e8e2de45d0c5e50ef52de65db89d9174127860de853d097214ac3e78b510906152c5ad848502b627f411f87c58f12300438689e0820306f4242815b02022de43e289fc97af1d843988777118e1d4a3f1c2e90fc52de612281b505a506f60de8007085e0ccc5bc4bc385422ff25d3c46d15052de6303849b135a177c15f8a5096df101c2d34b2b96b6277a57fc56f09be163453f47c98c0e0d3c3e44af985c60b2a520c8690b3720843af4391885e26b45208b2a837b0e44080859b037a1f942ef41bd82020e442cd81bd12da126c15f85de8b3706f41c8810102b6166c5cb8af9048a2bfa2cdc96d15862e1a248c59b0f1506f61c8810109222dbc3ec8495092e195c3f280bd03ce0ef40de800a96df056c0808b6f07221f142ef44918202056c4768ba702b604044768b8709221f141664b6f94f612444c348ed848a23b2160c2c10ad1261e122898695f3125424b83d315f1274617f875e91ef02f4169457d90d2163447b43958806101c2944391820210a42188b7910760d7c5bc842906c615f41b0854f072a0e44011883b15fa10c42ee815b067e14ac2f88b6f17ce27425b7c06f0226029404089d184fa2dbc4e8883296fb08ac3a34b79885210c40808549173a0d7c21485011162008c57e8549173a152c21885dd020215f40ad852b0bde17c43c58b5b00de2de405e8be7093209f425c878910d230043864b7982262d14040827d0f1230043868a4916ef0bfc3ab4afd8a7a150c1b04ad785fe1d720bac5dd02e92a4e549873c930f070416949798d1620ce3ad82ff16ed15f6419842915fa04020a2c239028a05e42be483392f220cc2a4883482eb00c40ba857c92f32acc080468b8f121cd43c58ad70ead15f65bc803086bf29ec00542898aca2ea42d44101867e02ec5e186070bde17c416a857d119a0d8c1af8429130a04042a78543178a03945be83ff004e12e44bc8b530d160a244ec82f9125a178c3898bf30e710a263b4872f0ed60a243a84979898e13244bc86f7020a28f22bec0bb178617bc3038a0307a6223c05d8bc30c0e0bbc50183d305da056c19f852b06c2150c4c385430a9e14ac2be8b6f16d227462f089d096d31e845bb4987915a198c4f5899102c2126425c84c716b6261c5bf88bd179e277c38686d316d12d764ec8beb0ed21cbc3a0858d113127463c3873513ee1e2a447c429178a115a429c5910d05061e0c3827a8afb150c5d4888f0aca070c2b4843113a200b45eb40bb8a7a152c2a4801d16ba10a4256860706b6177c2f785f105aa280c11484571176039401f8a41004e15f4005806b0176028c1208979092e01c45a9868b0b1212e4429872f0ed61d440b48af305fe21c4532485385f2227438687130cfe18a44298b67938e1cb25aec5490a9614f4280815b067e14ac4588835173a008c0128b670c0e22b42f882d505e2177c1338bf716b610740258b5d0eca2f3c44e870d0e2618a4600873b0df61d72600c6d30f1624bc3ab81690e692d765ad8b7f0cc627ac4c88161093212e45e78b5d0c121c3435686d3088217045b4c5130f1122ee2148bc5168622ec0168b6897ff1cac463873e911f2ea4520888e97fb2f9c0404bfb8be228f25fcc91d171d2fde3b884610ef52fd61348263054e01b2456c5dd093626b44564bf38c52271a463c169118d2fc603e803097df255c44e4bed84f602441414beb8eda04d43a74be98082002a5f3c10501fa126206bc0d711592ece032845694830ef452041bd837a2eca05dc0bb16d10a6611b829904c52d9e5ce835d16ce15942b48ba9004600145eb802d0b512f9606d88ac9767159c5648bb283a716e40e985b297c72a4c39d4be195261cd2273c7650eae0bd42734bdf8bba)))) (q (q (ReplayFast.packedGroup 6 0x98c13585dd1756125a332cc5306562d6c629820107362f3c3b28665004a30140f481e50f0e227438686d30f121a2c46d82a511e519965ad8bcf113a1c4c314866505aa1d063ab8721051e267a332cc5304020e6c30388cf0b0e1d04456866507ba12644338bab005a09941bd85f314e21e241d088fe8e830f5c2c3420187361f3c30087410402024c3d28a6081270a9c30287cf13c208dc2fa826304ca05240498a3c94c31e244f5c2a7180623fe47f852d185923fe4298a9884031d0430087cf073608043d2c1550a0d08063a0849f06561d945e78b5504021dea195c29d14c108065ad8b7f05f22274386870b0cfe1b4c36d8789105e1e2c3ab87210f0e2a8c100856f14fa08cc147816b04e201d4039816d11fe0fbc19587a48e8318043e7839b0e82306c5db47418e820e6c62982a116b617d423789678f1220bc3efc7a10f0d1d063e7860107362d4c629896718362f3c34f8beb13b227ac3a087510e5e2b4429987de8d3f1a7c3b185e50e811a7e5a982f9113a1c34389867f0c522d9434f85e517fd1a7e3a28ad10d3d306e0a8850692cf1d94211cbcf16a62d741548b79117a230c5bf889d0e1a18ec211801712cd108e5e7889d0e2618a45bc870b0db61c34369877b0f1220bc3c587470eae1e1c6118aa318360a1c17b83f10845259e3c487870a5a259a62ac56f14fd314e3b28c5185f20b72375c7950ef21bac39e4c4f8a6214cc3984c4d87ae141253cc14d14f1312e284834d163d31261198756988f2e744dc4c45850e0a3c38b4c43886210bc59c800a988304cc1354c3f829a1fc261ecb9d18772ea45278568987311bc15385f491ab23543ab4c3788de20e261ac2a70de5175615486f2852b0a542ea4c3389ba1e1a616c5310ee9300e23785f4929b25343854a619156232611b8431085e298456988c8975700f406c806c90730aa42fa439b873610a425685ef08ae20e422a80d902021eb445d42dd8e8e1d943bd82dd0e412e863c387470e6a22643c54ac58e9615bc3a7439b873602ee2a58b5b01762eaa55fc9d9090b2e843a340bb8a9602ec2958a5d090a2a665e78b5b185a1c3444e8764890b15e42424a5d81760a744558431085e002c11b814d158a073c28580630d95259e5a987a08f6f1da43a5877f0e4a0be416e439b8f0e259c2a7839b0f122d6c29587a189ba1e845fb85910ef61d1c52e87710aee15d41a287650bf62274386870b0d921eda52ec77b09ba29fc3b8496787362d6c460c967118127ae4ec876a92cf1e845af48c18ed21d2c46081348f43178c2f08744873714ac3d0839b0a9e1e24429c18f03ad0e6e1cd87888f431e843c441d784961e1c5a987650237164426e85fb113a1c34369877b0a261dc42f086c9068a1fcc3ab84f103ae046c11989670c751e861cd854f0f422f3c5ad87870f161d9444e870d0d921dec30b87708f430e6c2a789e1152e0d843c3854f0a561d9426e89e116b608dc2c8889d0e1a1b24369877b0a2617840b086cf13d6040c189802f08321b342b6857f15322972366cc0318090e6e1cd88528aa307a43668c3304c50e6e61a8b5b179e0a745bf852b0eca1e842a8846f046e0a7445e852b113a1c34385870f0da61b6c45085110a260d9c0b086cf0f161cd4295822110de16e42b6840b02020e6c04782650c0a280c1f283a518451e863b28abf02662d6c3d087330e721cf444e85e10ade2c4e38686c90c551e8661b87a10e4a2c4c44e4c3785f222743878713114218a44378b0f0ade1ca261ac5f109fa214e39a878710a61d5a27ec237115610c421784fd001615fc3d6860314ea0994092806314c130ce01f806c8cf719ec5324bd5805a2f525d2c42911552106218842f10811eee367866302c20bcc5d287ba95af08ec56244858a1612140a68ad698632f6438244fd846e13f436789eb020630be5b88312985b1b4c57c4c2b8266012c5c9490d80ce0a9c236890c902b0d141328263009604cc40a4ad3824a002a514ca290ec5121e3e784870b022b4a614c5850296142a613c401078530960888728976b054c5da4c238f0e29f42c587888777233c30340c1805a001c1dd80c1093930864d1849703ce036c0134c1f877215924f0c7cf0c0a053c14c495f880a10044af492b83b61ee2420c14d00151ece272892a8d3f1d8c4f0893f0ea91a5e00383c28b2b238c0054391877e0e420f8c6d51142165455181f10b690db634f836c8ce31a5c52445d988c60a4c36387fd0ce223fc315884113261ecc2ec8974983b06e43d44c1b8ade17dc4ef88a50afa1c340b082170d922a640ce48e78412239a4a6c5fb12993066180893c982f05dc0ce4c1587721f2a484c0b912122b7a5c5c6071716018c3d64c138d9a12aa0eec42f08620772608c1c10261038606f80e104c9301e0ac8127180d303e12282d08f6f1edc27b420b84160b32433c49510ce1262427c2470bbd1ede11681370f6e213c3594c0d88521152477c5f711dd2abe1208aae8f6f0d1436387fd0f6d015621e843b00aa2132594c0091651302e20e84968de30efc3784c09877229ea603cadf077215a256fc23915be009a471c24511c51ef625587bc969f004c0ca43e987d2144257dcafb0c7a2d3a602ca030c0d195e3e7865698070ee41f24ab583b62ad2600c969021e136a4bbc3f112ed2fce02a82e1049d2f9e0308a2296eb) (ReplayFast.packedGroup 6 0x12a425387a30c82296c353896904b215cc2be87b30ab214cc1d6832d035605bc28b45d9909a1c4435f840d0bb21dc4563872116aa211a2ecc5f709ca14c41b545d18952129c372870d109a292426084bf09960c043d18a5b12d215cc2db435f847e15e440f89a3136e30541af45b1893e0c7419182d509a2208c303431985be24f2009c54b002617546218bc083bb27f40e241d785f6086c191405588260152079c23f04f5015652d85b880a7058407940158526044426c85b1064a0c8c16f82e106063062009cbc1053e0772008c7470f0e1dec5ad8b790f12137429685910026104c2308a7f0ada15d42bb80150d92210c00840158d761b942dc821b002a130425f87a31802296a00ac70d0dca1aec18c84d8802311841a284130a5a137436486ad0ce61a843f98381070604dc1b48055093e12a44b486070c6618bc16a861513ce0042009c7890b2214b43bd8b5b16f2014400986910dca1c3400a8ba10e6a0a44110868300a616e43ab856d047e207c2d782f303ae18422d7c63d15f61f3c1a1c3b918122e1a00ac771002a19945aa401596f21dc4009870d068612fc0c786e50d761a443c485910ba2043c25482e109b6199439082930b5e00522e8c4bf09821e24296859112e2296c2dc85b5099e15dc49e866506021c84149832286871e242c88b5b00a21994426860911821844390878b0ba21d5c1798a13047e0a7c57d8aaf093e207c1dc8b8680271e242c8852d16b61b2433086730da627ac2ec8735052204f411089dd02c626740ca834317e6186c319862f0c2a004c118887a8bb31dc40c7854f186e1c845aa88388633184418c85b8802b0a4c29685b30b6a132c10d801481e708fc431405393ea220200ac11100a6176426a864b01160234079801490731ab4326867313151e8610d85b48ccb11bc263c54f107110861df80dc87f3183430482f30b12238a18dc54b13f106362fd8233129102ee0a98a790127069c0d18203031901463c4809309ca137402887470f0e02ec100878a81271e243b28093097201445a88b5b11960c6c3a3829d153e198c17c892d0b22058438685390da61e1c289852b0a6214cc53c87710e6a1f4c0828b5100620ffc1fc89e10d5e126a18dc05116b6024c25c87470eae17ec4c8870d0cfe1b3439a831b105e19941fc885286370a940498b510176054c53c818d033e088c0f289f880a3024c02887890eca2d4427284dd0b92170412584c713b21e1c3c5854b0af205c4527856680a31e245ad876501261dec2f2822d0972092c4ec89fb07f22fdc3b88531082616444b385fb125a25343d082d705f202ec386870f0e2210843a086730da6228435f878b12f6144c20781d314c6136418d812100a10fe623780170a9e0fe4264810501f623d24a6c94d125927ee1258c508cb3201437f414387ba105a028c5e50c6618dc30a865900a2094c12b8291028527ae2bb813f0c55262e2f2898a921715bc485494b8bca252a4d0c5791759031600280c489df119c27748a58bee22924c5c293131501562f2805492f72d6c5e647bb8bd21eea484c909004d25de5ad8b7291131394444490b8bee242a4a5c29312f519ee143867a928b2d4c57c40c5960203121b5c5e906d51c262fd87088d1317ec34441f18a5a07c20adc23902b5248e07e8b7a920f1bcc5a248a58bd2229247fc23913f521e62f6887883db1f4c0f648ef8bc22512241c025090522ee22988ba88cb041c5c1429588ca0a5246dc0091675022e231808a918f002457b48c18bd62bca426c5e911dd0e1e1c38a968d9b17b4463451d8476147234fc41f166113f62f589a0884712b460642bf878e25da0e7c23b039d03d615f8be481af03d406b43e3866629521cdc1eb07c5075e267832282e315e4283411b8e8626d438e40938f1205c4211839b0e8221343b2869f054e046c049823709fa2a5c5c583610c06280c17786cd0772219c016841882371d942c8824b16b6227438686d3023614c40eb878709ba21e43ab411b8b221d4c3ba86830a5a046a34fc17108460e6c3a0884d0d3e1992426cb5b12cd1e8629687a08e8315e42828c3d0a0d108e1cd842318720e6c0b8842304021a7c3b286658cca1e2234fc171053a08dc46484fd13c2125c24a8bab0772280c13246658b2217ec5ad889d0e1a1c3c38986d3114218a43bd8757105e1e1c3a0823311e225c42f084dd05b20b6c426863a884705c45ad839b084615e42838c53186e1b042b38589158e1a7c5af442396b60e6c6298c37118108062bc8b750a0d05c63328201073605c415085f508de108c47f823714f2236c0a98a3d00f6002c21788aa91ff2f3c45e877b0f161e1c3efcc550ee1108e3c4866502e20a841cd85f508de1d1c5e78b5b04022dfc2118765157e1a24621894a8d130be444e86891731108e5ad87710a621f7a0b8c7890cca05c42118c3508460e6c0b8820111b6054c6278a9891b71d7424a8b9d0a111d7621787f088470e6c33289eb02e31d945e78b5b0cca2dfc21182f9113a13ac386870b0ce619fc34288db0f021d343ae85e505ae2a24532888702e2248a46dcbcf16b62274385868505f2230c1008b7f0ef61e2c3a384e50bca2e6435980a718151996332832b18a519963b28b5b0cca08045bf82f916e61c4c314872105ba1d0458782d50e6a054c15288da91e7180c4838a0291b7)) (q (ReplayFast.packedGroup 6 0x1f642cf8a970b2912a629285210422169a0bec371118d03760be83210962014c06e87cb0f8205121c8c5a714490b062c6878283670bfc045417d81ba014c00887d9058205f42a186570bba10bc00581c90b4e06cc5ef82cb05d22a040af41c98a46060c09588f7006105f600882c10fb20374029841902fa1774217837706c2002c24585a7039206cc5ef849309d22a041c8448b8a5224dc09588f682fb177c11c814593022e8206ec4a9002215140a287cf1162177c19087c706e2122c292817d01b90c8625887cb0f9e12cc3d681b90641051600887df095215143ec82c10cae1774217800b02f2148c2d3802b0366081c0a282cb10720b5436c877b0eae1d1c39082ff12950e3e2fa838f0349195e2ef8495092e210c3e342c18cae177457d857f0772181c16084988caf177c32b87e50fc7160430347df853e2442254c0110a8a014c25484b30f9e22c42ef8245048e002c42387df09171f3c19b848b0a421f8c2d347df8022151406e817d0a4616243c3877b0f16137c3ef485396361e1a427c3810ef1211e3d68894895315143ec84a9085e125424b8843866e02f4374c52515921482254c3770fd2002a112c337001507b61bb884f0fe1014e008853d00a600b401780790fe608941b98b0507f612a43ae83990fb20d5c0f687cb11f112a624881790dd1089601782250eba12a23f9c40107fa14823aec4b10f9e1f2c4588bc1150d12a63ec8495085e2b4c3ae40798a4610142924053802214f425487f31086014c03c48438a7a210c3e7864711620d345e34843909602e436585051086181a03cc57902e2211c30286c100f215a23f9c491108e212c05e80b900621b2c3f9850515862e5a423c57913461414421c3570f9512a6008853d1086214c2548053108d214e008853d09621f3c4588bc10c8e0d745c688c689531f6442580b90d96141c28284a9171a213e56985249097126445f83d31899211e2bc8171188e1412421c0110a7a089646d84910fb2002c1128585095120e62a782a9159520ce018817b853e05ea417c4e50ab1208e299886e8fe700ac01787d3028e05d2126c22b128d07b612681ec8f8308e444682cb017202fc55a8bf48f5307a40ae41c98366072424b46ed8012258a36ccb7d0ead06ce3ec81bb0366089400546c58ba617dc3c186eb0e9d1a0e3c588a50f1119ae2db89448c9b191c3e085048c972f3c30546478a1207a428246418862213a210c02b005a1082317c2a91225118e36988788417082c16843d987b21dbc231871c87b31184233871e87430e841cf83d9082d17662a582a501751756181893c8ba30a7c50745b7989e1cec29d87768b5f30944ad84d8899b1e5439287750222104c26645a5892a1024258841a8ab715b43018ad88a2f1de439484ef0e7905ee11f830b02f51406143828d0e5513e639f875f11321cb2274c60707ca1f2a267c2871095133626c8809109912a6282860706a21f2a248c4b30f9e1b2c60d43ad83ce057a1c8c1e902bd0da610381a4864301e45df424d869a002a045c8730c1501460a9851a80231e24126878b09ca12445ad877b00a2004411c82e701161e1c417856f0bc20c843ab868b05fe146c524813310c90c862b782e70bee139411c829d04c604cc27986c50db20c843f582f303522a02126c011049a014212cc13309f10936126805304b10d7e6128a9286871dfc3c1890b0e650c863fa8bcf115e1e2a180c5350eed0b8e3c987390a6620ca15fc2e7057e307400542bf8f9e2acc2bf890884b30704002823905ce2a0428e82d101721eb45fa8bb9180d093611c88b2846b207c00541af80b2002a0d5c23905c60b94132815500c6009a045c23905ce014c04581ab0c0212c425987cf0a022fd41728431017e1ea42f887ff03662ef428641ab85ce2acc36585830b0a02e456f87ff11fe06ec18a8107005a22fa045c05305ce08e414e8a5d14f2098c28086cb017223fa029c5790a02004e28581010a0d00460088b5b0ef61d1c2f2878900a20ab42c8801305fe08ac14380530f1613942fb8a490e1a1c2c38986730cfe13a436d82350c5225d45328a3502da05ac30e866b0c6e06bc2ad40538af2014c30287cf03722efc5dc807989160b3a029c57913460e441a187ca8027004402887890b221d1c3ab825900a606ac3c5801304360c04524870f0e26228431480790ee22b1c390829313a901e62988a3680271dec3ab824d097e13043d186410c8e004c356864d0da6264c03c808b0e422b1c3b885310b4a0da430c81191745004e26086910dca004c39a82910a6608842da85b90ae6133c49e82e117c1093642687110d7e21dc26a877102222b1c39041ab847e15e440f835f0b5e2ee43e740538eae09645ad87890ef60144239849f094e12a41af878b0bee174402984c1097e132c2668a5b03561e8c1808a490e1e1c4c45086290b6e218419041ab893e12e43ec84cd09961ab427285e508e61a9c4b481cb05be15cc11285b700161b8c37681190db618a44c487b3064a18ec15f824d0881014e3bd85d10da6193425484a70eae096442685d900a61c3c3898a5b0356228431483010b620a4414987350e4217543b8853100a909665fb8ac716a9014e181810d109a1c4c31487110d7e13642098771158e1c8400a808b161e24bc03880530e6906ae426870b0db6174436985f709ca) (q (ReplayFast.packedGroup 6 0x181a231c1690c16022c38685d708c519be116866e8d63107c358882a931300840dc8678863321240eb831906491ebe11b87ae92fb254457a852492f70a7c489497988560d4c22d839b0a15259e08780cb064925664ac8710901724845d842db85b6202a4b2cae90ac9256e404882a8d8b1b643f986c4864310bc3e9818512a500ee382803b0641253658e849709360ffc082494b885e10c4005817912a525260048952928f1e1c2f0877a925f0b4416580ff145d24ae17982cb12530be45e94911967e1dea3acc2ff0eb121f635f87d190fa1c823a8c2a7044a03843e841bb90420bfc0dd870c8b37230c2cd870d0e2619fc3148a1b11f1166e520859b0bd61d442c6883c921322745e9860a91f31cfc38c89b50ea106d612281b491ef178c12946d792ae15c2297c46d085a14ba315c5750dad07460aa8026832317bc28241418c5616d455481d1032205023c6c77f09421e32472ca0900ce1814501835508b9237e2a2831691b7289c0bf8b1d0a8a02545914441985611021a1ca29068523663f983c2820b0414264439d86e20d341ce48c1804e1b2c472433d8bba0cf21b9c373082a0e7245fc14d116310ac4df40a580d20a9c2368acd01490b9611c826505ca01a457548af8a7a01e458548a592562ca2434c4df0ade2d6443448958d92185a440c54113f121ee5b3873e81d303a45fa4873866e0dda3cfc5450f3d21963bb8a390e75213e0958188908f1b5443c4573819e2b6a14cc15311e60a6210fc21f0ae616d23edc2370fb5210e0bf8b348fb701f43ed421d8ae608742da483b82221c7241cc17900f120563b086170ed1103e207805490170b6430d480784422d3a401c545090120063b886170f0d1fc6392873917b61b7a3f7c54d13891f9629f86468fbf10a424b89a714451f6e14d827c8fa3007404d414b8296141a3e0c6cb004e181c0f385068f7f237c52883bb12511e9e1a98bc68f2b10a4256845a863f043c18f475d8a6a215a36cc3370a411b161bb85208cfb05fc591467b936e002a32bc2910e29190621489788b4b11b431745958226037c071845686d300c456483688a5f016c22c43f388da10a45418067054e304c23682a707e604042fa451588d21452247c4691005122e4e9856a89130d4c4b144818b4229aa1aec7f112c6055c012835c862f05fc14f831711b1101e3f983370dd10e56008839502010c865908704844b0a9c38041c9854a0e3a070c0e1022506ee33f84ce828b100c203852080a7014c00882250c82051400482450bbe123c0dd802b020e261c2d381c91422122a0a2c6410fa20044320822500a612e45e08481005602f4083800b11a60c842d38489144a14f42a18367066e05144d6432186422002244cbc100a6089424088d300221904005802b0972169c254852306ce0dc419b8189135a12440a2c4b10f96285c0d48b8914821e1c386870b0d421b6c0a2858d0fd505160a2878289031324029439587c212020ddc03103760b4c0d982130a862daa0eec1dd05a5081e10382030a450e46104820d0a4508960298011005e0e5420184070a42151411285df17822ae2112c02f005a17743e9848f030a2a6a037c4df0b1a0d8a029c0530722004412285df044a1074037802f005a0bcc18a818500f214ac2a2853d0a860ff429782c7057612240988607026617c42b681e902be26045fb85950b7a17243bd8787102a1dc22cacbf706861e1c2f085950c161c34364897d09e516562f085cf0bee20543bc452f8a5e12621fec40107fa217a297c24509621f3c3e581b5836a0b421c8c05300de1f4c32085df1076002a0d9c6e9100e1fbc291406f80a6004432081b3001209145e585df11a6089427c83910a8a14f42a1801d06ee24dc29480bd020603e40b0812b05a20b5417582e700dd0e460298011036609142ef822509f2148c40380bd072113e610985a68723004402981b3048a177c1128bcb05e604ac16887cb0962212c24c83a507221e1a1b1c5f706c5121e2c684f88723234c1b2c78b0b1a17dc2b784df06c7155c4e788ae844b091429784870382181c3df82d0836719043e886410366177c5e082c5092e1274259822500160cdc1c88213041e14a2112c847001506ce005842f0bbe06cc16284b3093a211c19b84a8837b020c3ed41b3892a125c05e82250dd10516427879481bb0dd43d3405380a6004406e802f005a05142a1882d0b3e162403c81610fe612cc3e7875d022622c43ef85df093a2d1c114823911ea234c3c585f70eae31140d9405381ba0044017802d028a150c41683fb0b3e162403c81610fe60dcc02987d90b2a12543e3800b083a1b1447c87e905aa0e6419f836307c22acc4698b790f0e13e40de84df0bee0d9411589f70e550d96359867d0a02286a0dec74f13a21cf4110867a828b03740298145002200bc01684b10f9e0d9445885df048a091c3e3895f06ea06f42d2414581ba05142cac02f005a10bc0de8494828b004406e85950fb2014c00583610cae202c1fe84e9028a0b9c28e87c0828b1b642a281448db301e430188f88caf1f64005805300221fa432b82e70f81195e06e87d90022165400587e900a60512037c06f0bde02743c589190b1a1e1c2b786568d8b061442f88d104f610045e146578f0e13e417f86570116182c115870f0e561d0c3a788a112c9195e2e786c48b2b) (ReplayFast.packedGroup 6 0x8c417087b48b27001442e8a69080a169a1f4c52d0b260fa42d94051805a01421a0c6190682186a2edc2330bb624fa316c567080215a22a7c5670ad60f5c1e0424d849a2082293c30b1465064e110853703250e8623682a700ce0282109c46f002e153c5b188f5000e2b3c016837b07410726112854f046e18b4593817f151e040c0a78313147e084c0e485268d871e4c2f0877713a21e4a03bc0530092127c48880770e8e1dec4a0861f94261c8203bc04900ee1d1a30bc785105606c60d88770862b0b4416580ff062917965ad855312821e143b885fd13be06c6404887680ef014c24f8077047e05ec332877b03620aa446d41b192821e143b885f910ee202444940778ef61d5c0298785010e01dc385882a80ef08ac2f2805311a624444a0849f0d320a1c2fc81bb0d6606c423c8875007203bc03b832f0246187a308c6e709a5120e20989c480bf115c4ca805e88670a7453c8153085a08dc552442d846e0a7451e802b0206062c54f43df846e29da1edc1c1181d0b96591802b06d10afe216842b00160d643f74295830624e4291420b8a0e14140aa86ee840b051437441df8a42257c25441db8ece18220ecc031080e28320d5c7210e6a1dc43bd82950f0d06965e28b4d0935065e6248764828304940c44135892a26b426441278a8a04d2030c54d1021014601783148093056409381ab04720b9c024814105e624543c285f912822d54488877b128e12843e886bb0d6e1ab43fa843f0c1a012c48b88d2809306ac39081590f0a2504093823905ce0144030873516aa1dec44f84a100921f4444686c305e62c42030c12704720b9c2168061110609940aa85f302b7066c22b4159824e001c0028053085218443ec8a8b17ce0afc4b64141824e001411c82e70ffe00f42418a4a824f06ac11c82e703b62acc2b6812700a6056c0a0826304ca01b45d588cf05a222342af81c1156a0bcc005815917820ce44f78161032e26a44a085390f0d05660998053034a17bc2ef83390a4205620d2c1330c2e05663c487850eae1e1c4a3852d162620aa0a0c15b024e014c0ed8ab30ada06ac11c82e704960a9414e8a710be217cc0ac826917ea2eac06388cf05a2082c446855f0382062417985df0a46002c20e8335140a20c43c48941028216442e3414196aa1c3438786c90d5a22843c3877b0bc214e447785910281056611c82e703d22ad40ac8a8105a224bc307800901fe008c46783150ad600bc1e0415b84720b9c0ad82650be606920adc1db156616142bc82e70472049c02981ab1756056c00484330bbd06960d582e70472014400c81db156615e4093805304ca28ec14e85f1029a140c00585df06722504469897d073e16dc3e2412783b62acc17381270d96160c03482e5147617cc281845c824f077c0ed8ab304720b9c1ed8127034a076410280270b0e01a4578420583560f841ee8423040a006440785f10745076655981d90b0e0f842118455040a10ac40785f11036254c1ef41d98f5a15fc0348aa6834b08e417382090256241452580690f59049e0ec81ab04720b9c2f985ef08d2098c172801b024e2ad42bf81c5041206921edc1df03b62acc11c82e715020b4407f83db04ca2d5c533468b8e4e216c3bb444d8a5a144a1edc23905a203fc14e8a710be217cc4978315169200bc0a183db085610a429189ff14ce295c22e43db88aa115c1f0879883bf076c55982390042077c5ab860e83b706ac11c82e70c02184452683db0336076c134844d0bbd0f7e34582e287b703a409381db00160f7c07383db04ca17c43acca910a090f7e036802704ca292c1ef85f10a091846256805287b700840738a4a835708e417382a704ca01641318a6d00a6018c30781270016076c01381ab1282234c308802b038a1eb41db85650b120f6c30485c70bf21d6230bca27156e2ad2308c2390186082c18a888c8c1f08e417388fe835708e417382a704ca018c1318a6d00a6016430b81db004e049c005894107b606ac55a817b038a1eb45c583b70aca16243be888d05e6171e30885c70c1d1df63ee87db0185185e11c82e715020b4418680c2835708e417382a704ca01640318a6d00a6098c0d58051029a0554365800b15660d441ea85050a7a2d6c51e807d0186223451682f3144215921edc2a705ce29b4029823904ca250403187110d7e0f6c61a86cb1566127c3bd88770ee10f6e15382e714da014c48889410c2e1e142fc83da8c2f1c3c450870d0d9208e417382a704ca018c5368053093e1e34559856d0f5a27543be87910c2e16343b988d70cca1cda4eac2a705ce29b44ea89dd89421dea4eac5f9097608e417382a704ca012c02989d5122217e425d877b128e224c1128bf70ee210fc355c6ab10ed224e5ad88930f1127464e8887693ab014c48883db8e221afc38586990e1a1ab411c82e7054e0994031804b04c611ec05382d104162ad409381db038a2e2c01383df07b62774269841313c211bc4ea49e1912e1dd42f0843e93bb117c5fb89d5802e2ab2407c23905ce098c132880f156a01a447fcb091501081611c82e7054a1474102826505ca0184034857f11fe030c01580ff038a2a024e8c6ab10d9273e4a983390a4913fe36584ff0f352716088846709b526fe25d892c91fb23f43bf49bb8af226ea2a0c5410a4926760f28222932715fc60f498b8f5a))))) (q (q (q (ReplayFast.packedGroup 6 0x181c02988cd163e177c249848d00460b541d28b890656234c18781bd00620e440c182150b1224243c3870b0e261b6c3148a7d12320d7a037c0b70c0e0b54035801100a6150c2a2853d00de028c3db8b5d0ae22b142e485cd090a15bc37540a380de02dc2f8806b002214f42a285430c0e0b540298b89180a0bbc1da83b100da002c58f82670bbe049446483770a52234c2c4891912121c4c31487f10ade0d7a037c0b70be201ac008853d0a8a150c295860705aa0e940298b890146301417783b5076201b40058b1f04ce177c09288c906ee14a446989290b1224243878713114218a45b4806f0fe102de035801107ae023c2a185450a7a161c46781eb0be21544051c06b00a62d742e581aa811f023c36c88d8811f10042d38c270056101a035cb89085212b4035808f08461e5422f846d0bde11a45e283a50172181c2b680a30d961614034864109722d445b786c5179e2cac38587110db61afc2d78add0d15028e256842900d6023c3ca8bc50172181c1eb842308da02f44d380b7014502f6047842308d211b400d806b0bde12b405c860708521e545e283d70b0e07a42f981e5034e15b41d28be714ea247442c81a511a624a4171806f0f1502e6047842308da10a403587950bde180c048850d017209742ef40b9895a10a45e289a70146233405bca0b0d2d024607281e704c20bc2047c06b095a22ec5a189850bde17cc234809106b6023c06d87c0811f12b45a1808f16b6029c45d86070a0609ac3a38765179e1a22048c06b1176261423484ad168610a44e989ad0f7e1252047c4ad08520d4c1ad89530f82177c09680b7001501ae3c58159095a10a4047846d01221e543ef89a716a2282c2648ae1017201ac52f8021059e2b0c0e240b9895a00140ee40a380d6297c1dd4091811e11a42f7846d08be12b40ac842917120cfc5a180b9017a077c4e9849509722d442648b6f080614845ad8b2b0e1a1c4436486bf0e8e1a2c05f84cc811f12b40ac8429171211544c2833f168602e405e89a70226077c0518747011e2f045a9809111ea274c24a84b916561c343648787017f178c2b78869116a0c02048cb5305c6178c2b784870fce0bfc45a88190c95023e4c28159095a10a422a8b43134e023c04880bd0172044c5e08a84814712b42148455168602e40ef80bd022626140ac89a7017e16345c48ac3172e002c25c834b0f920cc45e0856d040a14ac2f88545003a028c03882470e5610cc3a54247848e1cb40ddc5eb0375091e2c68221113215f42f5875a83bf0d6c3658b02834b002c214879503be0cdc0d241dd885202fc12387d914162d442648ae103b9118e2f6850f0e56263c17f8462835b1d3c3a481ad0e95195e2ee88de8ae315c432b87168ae30a4c14b872a844f15c44e38714842b085409881e1044d19be0bc8ae68cd715e428281710e822e7402489b8875312ec42643a787520e9a317c78f083e1e02313c773083e1dba307c737083e1cca261c461098517963c387650e8e1cd4337878889ff24a43b287210e8e1d5c36b88208987128435844858e8a1ccc3b1871f08ef1bfc40289b4835706ac3a343c38936125c1ff88a907850fc63c385e30e8d0f1e509872680ff01fc00542e7854a09920d6c56f0a6e21bc48585bd0bee1b8c36d8a7d13ee0f1c2e686e10fea171c1f887eb0d0a11cc261847705ce06b415882db85b61e8a173c56f0a6e21bc37286c909be242c2de84f3026617dc37186db0fd606a4219876504720b9c51d82d1007a0364307443391321d1a1efc2f9137e255c4eb43518c4e120a182cbbf131210041f1405980b2251a14cc9591259016602c848481c30a940a98881034e07940a98676813314ec3be405d801230fa02cc099053a08dc02c8ad700ba14f42a5842d147a020402285de80bb026414e805915ae08dc40d847105320f7c00c81550dde008c177826500ba002c1ce8432817712843c2405981320a7405d8a7901c2018c02c86cb00161e342828351004d038614e8a79158e08dc5da8265003a180c03d8a3d0cc6026c07c875080f701ec3ac800a8177026411b829d0a7a152c05d81cf085a03842f789068177012404c829d158e14f400880bb05de1b2c501826100b2142c1a88aef001502ee11b877b04c61ed427f8155029a002c2ef86070ece127c2f2878a81330124494877b0b7a16fc3e2801112ee250438687110cfe1afc04c85490a961d5c3b28bd710ee128439b86cd0f1d02662df8049125225dc38686d3060a0a9c61a8741179e19ac0a9862f01760264135860306351f1618282a7009214f4112878d14f21d043cd897d0f8a12e44a087cf0fa62af459e47c58b7a16fc493870f11421dc43c587350b1a0fea182c75700921d94182872116aa1dec2df87c5002225dc4a087850fbb1c44250887c8f8b01243b283050a7a1f143c5857902e2080428287db98761fcc1f147c5851e04442e285bd0b7e1634515808b0e2605843148b0f06461cd410b82a50fed1e6e0a988810d96180c3cd47a580c61e923dac0590f4b0a6c132479980ba002a3c6c5850f49105e44d8ac287f714ec51c41d183a2098a1cec39d06e2105c1fd89508efb28e4383889c8ecf002419d81c28ddf1524460464d8a7a1932376c5bd0b820d8a374c3e30802159a30dc7a712c5186603c852512a62e3437642318bc2291c12a8a1f049e) (ReplayFast.packedGroup 6 0x8fc293405b965e1bda005c05b001500fe01f800a8087010c005403d807a002a022c0450015001e00380c28107001c0414005800a030a040c005010107162bc862c83671c544e3871a834b1c1c42b4189958e1dc20aec609125a2e6a0acc7890a661cd20a7c41706ba0cd44b14149940a1452098c3070105041e3b5878f0e761c9c082c22107bd03de24080310b3e20b2074c065095e115a042c067054e11b400e80a511160e8407b80e9010a243411e835b140e209c13340e987420a9c236888b01ee14bc04240dd8bf2093206bc9cd06b2030630086cb00ca117205fc2ef123502f62368041095a2614032898a816f041c0d940b58d361a7433380290c2a007c0e684bd084e26c2051c0671429023e29a8770808f151414f804680d7311438c82930e7d017623682a9144d011e4f4883703c20572020c06b00821f3c02e808f05da011c0a782a50a3609ac11e8b24808f01ac02087cf008e023c17680bd0022014c0518543115602d2051c06b00821f3c023808f05da02f400880a30bbd02d646980d6814708ec58f823715ee0dc40514047808212c425987cf00d60044029853d0b0a14140a584910fa6177c05a87d3008e0cc406084a8808f1f4c46c800b008e127205acb51028a2dbc254852306621bdc0c4408f80d6014c3b2805d00d6014c628405d80d6004402087cf00ba02fc17680b7016a014c469808f01af01bc1a140bf8a7a1e32047c06b00ba004405a808f0f36028a05ec5dd085e10c45d780e8816f08dc42c87b5029208d202ec041016a12cc3e7806b0022014c02e80a30a7a16142828321106a0cc425481450181028e3bd806f8f161e1c57f877080bb010405a806b0022014c02e854509221e2c469892914561c34364806f102a1d8a037c92911a628ac38686c9100201ba047c0b500d6014c15482a1054e017649488d300b227640984041808201ac00880b500ba028c4d9808f003a26dc2a2817f00161e7c03c83370269028e0358041016a0174150801100a6177421784310016061413f827b00fa2c5c1bb84f9126d023e02e85df046e01ac0088053014602dc05e808e814701740358011136626dc00585df00820a84029839501ba17bc5b18105092e035c491405d808202d4035805311a624a402e8765037a1c34364806f10021e2a037c76f11fa1dfc29a806e80bb0104035801100ba02d42a2894b0552014c3cd80a30bbe0924023849b017a0f0a02ec8d3008202d4035801100a6016449480bf0a7a04c44ec805d0fa62bdc59e833706ea04d2098c76d0e5e1d842c68a2b0e0e0fea05fc92911a602fc3b6876912161cba05fc83111a602fc4bf81590ee902fe4698343125206f409880bf0e1a225439e40bf906206f4098890b0e1e1c4c3af88a10c520a34110877d0b5a215205ac06b0022014c02c82250e021994150806d91a62d7a020c06b0022014c0368007016a02fc58f80411252069446981c5014e00f40e382d505cd07160358053002201b405a80bf000e2c7c020843109360e940e28786838f06f4385868511aa1d920e2c8d312520d920deca2b0f150696035801100da02d405f8007163e010403580531252234c0d0c7870f16242c39a41598efa1ce2098c7750ef21d4c39885eb121501062188007000a014c14e8131007601044a641318cc61b3c232881681f70a7c51340bf80d6014c62940bd87ae233430340b580da10c4035801100a626dc44f85df008e126c24b83c312da008c326406f912e1d54160870880db01ac008806f00a601b429e80b50d9622b43e086070a0e177c42088cc816b01ac008806d0a7a01bc0298059017e02f400480b5028a01e424c812d030a2b4c06c80db11a609a45af40b580d601bc0368011017a14f402980fb092a212c2ee80b500620a540a68c5281f701bc035801100da02f4004853d03da04c45aa805300b22e2425c84c916a226b407d80b516de164c20e80eb115e234c494877b00962b4c306850912d61c32098c00900d6004429e80db0c0612642838b51024a2dbc45740bd8a7a02f205fc06b002214f405180bd8fa602de4d68495028a1322051c53d00122ce40a3883902f21fa43f78ae70712169c10381a080db01ac008806f00a601b405188cf0c0e036c24c849b123e10bc5a8800b16de232c46888d30cde2d72051c06b00a601b4008806f115a177c0518bfd017a10bc5ae800b11a623445b68312814701ac008854500a622b42ef80bd0fa620e40bc85a715cd01b6037806b00a602dc03688ad014602e411a40b78046233c60240a380de01ac02988ad046a01bc0358053115a01b400c80110bbe2c3401380a30c0e099413483e107ba17c42f9812507462522051c06b00da01bc03580110012014c45685df161a009c0518afd0a8602dc30183e4816f1064498802d10cd028e035801100a622b42ef841d001201640518361065624a405e80b7005a051443340b791a62e2425485a7070a148c2fa8161050a02da05ec02b16a2219a051c603014502de3ab8bbb016d028e035801100a622b42ef841d003201641f2832b1252028c2fa828504be0a540e3813102c21e2c4698b890f0e137c3ab80b78bb61d92051c47107160dcc254406f80d6004402980b70c0e01bc0478023076a2334036800b163e02e41e9864d014502e6152879c814701ac008806f011e0ec41da800b016e)) (q (ReplayFast.packedGroup 6 0x1642de85bf132229041f9857907431e9c28240159282016422f8015133509d64a085bf09fd056602c852b011e16f42df815900320cac2db83a1007e260402082750bea18644a083610c12111c38986290f4e06ce3b282f9136a06ca13ac05900320cac15583f70c3209d42ef409780b211b41ac832b012e117422c819b185222c20acc3e300b2023c0ac80d70ee1023e04783f087fb14dc47d408f80b21e1c1fe8469011d0ff63c3852b0ff614dc39a43f7916206144e743f3871a22c21f5c53b0ee10fa604b801887c714ec39a43e189ea1d921eec82b10e2286a1d0c72b0a761d0a1c6c17912910bbe458814d0a11081602c83070d960bbc102406186b201844dd42058d96016410280690741082e03280ea82ab0164602835b00b20814183845b00d2082c2858155029a009c5c783e5129e0e341fb841887430e84281845a87af13942fb85910bd20fac304870d0e161b4c36d851107de1eca1d0cb0700d20e820f5c041179210a421083bf135a12ac0dc8bbf03d6285a1dec5e904fe09f40b083bc87ab11b4393421380921d1a074c9410f0a1e243bd87470d3e128417f84cf01d21c8430b80710e6a0aa4109431f85c20c7a1e1cc330f110ef617983bc87831e4c39c80e90e950ef63fc8aa287772da43cb85310ef10a2e09e828a856b29ec1ea8128848f09fc123827a81ef151c07b40cb82ca05b439d40b3855e0ad406580b2873f2c7c2ee846b00ce0e7a1dcc2a70f350ed64cc8151033500ae015802d06e60c520f7c1ef0f52159a1d8c23f11bd0e86183845b06b60d4c5018b4084c715340a98c4b04c50e1600e80a282830d2c22a403f8af205c41c2834d0d8205043dc803f00460e421c2c5790a0a05c402482010fb505062bc8171069a1b042b387b90b420e14092867b02810e162bc85050a4a0e1430c439f869611621cecb2d0a510e2e2a587ae84d312e45c887de83b30efc4d681d8828b0cfc22e40b7828a02da10cc353088e2e020c3c1a90256228c15741578c6e18c44034143830e2fc413e412980120e2a009c013114a050c01fc4290bbe04a401f89848287050c236801b0eca004c61d83b9077a229421485f30bde12b45ba8c210bbe1f0430384b916a208a437b8129025e00842b381570b120b940b0806b1252171c2fd8713011618a447c402f96ee182a011c023005e0864134835781761dea10cc549004600bc1a6898104310d360b885790d821414374856884332b1c469802f1282008c5c48a410e1a1b4c3bd87470f0a1cd43c58219052d09a64a089110ef606f630f8746805f008c02c80530eca276417c88d3158e0b72011c5490092008c1008040804715243c686ef05de008c284834d163e09a45778798804715243c686ef004630d400c814d037a0e740178237053a10b45728a3c805f1524024802f186a260448c839e837b01242a4878d005e053437782ef186a1e64576892916aa234c0de87110d7e1dec05d8356873f24a45aa88d3037a1c3c388871311421afc314877b06ae12842d882210e6d0d5e4a087d0805f05c42bc8c3b0a0a0f8c1ab834d005e293c1c5417d846e05f458f41e5810207921cac42b08ae115403287ad0f910e4629e866a84cb019c132400581fe00121c5c5670ad210041e043898b1226044b28520841f0b2c4978315041e148a1b9cbcb0595086623784a10976107c21a805913022e2455b828511a61824386870b0e261a6423d84790eae18a4339822b0c76155410c822b0442259c09c8849074d0a5e0ac8944816b02d44f6408d80320caa007c00f0d2902161128084801f0a5c007853b0222119c209864f0d461afc04689730906012c4284365854202421b0c509024a258a1aec9c3137d029636387fd088213da04ec7910976145a005c46d0b2a002c04e40a3854e11b405280a28687033431a43218bee163453e42678bba1152132c26702aa279422c826506a62c7a133c267064209aa195c3590a9211a41d1839f07ee0402190c979163d06460c8830783360bb41834191840a0644365806905de116c281835316810646102832103221152190c35b18090c1e25b819b0d9605541838269163e0d4c28543078336055425b86cb08a6142a180c72d07f61d4a173c74d0e5614cc17342f181ca0b3a173c74d0e7e140423142e38a8a2032160c23f178228744588a7b03820ff45e580311696234214ac303120103f614a80fd00090a565f480fd000d0a4e2ce865c84c313b450c425f85421c0206bc46d01ad028614e870300ba11b4033801d01420294445807d0225093614e82370499092614e8237030a0922126c27b0d9e040c572424984f61b3c123c103010108f623686bc842b04940ab40558a6a104c52d80550b761664014862a83c714f43a0405b80b6237a0a1c549102104060a1881081d316442998214817b30ec009409188da17d200bc46d01d20aa402080bd095a108c4c2888f0f5a0244178810103c605c40d3801713a508d61f98010842b0a4411582ff02d2078404586810b9e211a09dc5350aee04ec4c14205917e24ea067c537044221240678573005218ac45b41ed80d6166a0e4cb15039107a626e83e883b300240ec408b8bd6022a0f3c4dd089906362f5818c83cb2c7c61841e18bda1f520efc5e110d9077629689ea81d310a407440b9847602e20e6c2370f49071e21488c88187) (q (ReplayFast.packedGroup 6 0x16f42df85910c161c4c3148b18815f00542e285c10b7a16fc386870b0da61a142898511055e0ac41f7832d03ea047c057895c821b2f5418941058dce215a030c041130200ac005801500b217042de85bf12820184595870d0cfe1b4c06b8049091e03d408385130eca16f408687910e52041439e410d82c2043448c84e6821b0a743dd8a9f049a040c0f240f588d20e7c47240d780560fc2030c041130200ac0058787163600542df8941028e2caa015c00b002a0e9402c85bf01ea250408780611302052c595870f114200ac2b6860101ae025e1ac86f5137a1524502845d057e0fa2015c5bf021e002c1d280f500b225040308b2b0e2618a438788a10e1a1b4c0a5811b0c0e127c0cd81cb022617d4086802b0656025c00c410d8b7e002c4a08b2b0e1e228438686d3130200543b885c10b7a16fc20984d70f121e2c149810c822715242a585f10e8e002c4c08015074a01642e085bd10ca1444289873506ce05840b4829104420fec0b3894f060216e437c827b05e615ca030c0f500b2250408d85bd0b7e15e403089a3051215942b48159096e066c0168589080a06dc0dc854b0bde17c40898609129e22c43b2801d0e262e0417c862905ce2a14113410f874a03d408785ef029615e40ac414b80b211a4236845f1282002c2df814b165504be4e48734821f0b541d280f500b2250408d85c50b7a16fc301810f0a9605c45d489bb0aca15a42f8835b0b1206a409786090f96270438587650d0a061c49482ae82e3043c1d280f51282046c00580150a921d1c4c0854b05aa17042de85bf0be22cac386870f0e261b4c450862910ca144c39a816102d20a444e4822106021d9418e82f301e5043e30182d5074a03d402c89410236002c2df815910222cac3a3810f0e2625ec1b2862903661f2c1ad8504821f16fc1d280f51282002c2de89910bea0a140874159975215a40b88407149d043e00589810f121d5c2de80150b821c34369851107de1c3c45082ff0f161dc4338810d821e04342074151834a0ea2015c54d0055023e033819b0c0a0542005c00b0a7a023c1f8415185462cda09ac059095a223a04ec06704ca073c458408f80b216f4024876509ea002c2a18545003a016404e80a30a7a05441d28135009224a42de85bf1282249c3c287650e161a6404783c90ada092c21a85c30bbe2c7c0ac8519067a0d3c5018c05093e066c229847b039609ac054863718762c6c2f341598ada16f42b281a0826b0164214813482a322ac12488b0811f007402c80a3011d02762f8800a811f1c843b880150f0e1e1439a84ef08ea05d2021c7390bc61caa005c00b07e2016402182a70121010e0218151011e05f42ef408f808605442ef8b1f011e08ec57b833100921d9402c80150b7a027422d806904ba181c4c5856d1302051c44e409d8086177c02c809d04b611442fa409d80b212d4501849f074a010c09a800b02a2177c58f808f04762bdc1988049002a116422f85f30c02250413583890f0e056461d856f013905d6110835082b31dc4209861110ad04d60248059095a010424a8135123a24d20a8c04900860e9402c848f071a05640a884ad172a01020a8c059091e012404781510ff5056602c848f0ff601240478043074a054409ac4ad0269054622f85bd1282250c0a5c7110d7e04b6390885b0ee1023e02188ab00160fc2046c047162a006a021c059001616f41f8804907c1002e1d280590b8a16f42df811b01ea02341ac835302aa002c2ee88b1088e273c1f98183025617d40b08125069a0a142838981005e180c389892b062a18a4045887b0ec9002e02c808d06b20d4c0aa835b0bbe023c236800b17661f02005c05906b2169400e8353033618040a5804315ee002c0168b8c811f0164046835906a605541d2811b011e12dc0cd844f0d9617d428381510555023e1d2811b00b202341ac835302aa1e9c2ef80f512a6058409681590af216fc047415980b20d6c3e0802101ea046c2df81c3011f25040f6408d874a03d408d8059002a16f42df85050c8e14242b6857903362604046808f137a250430481478e1e228406bc8570ee1023e458842b028e04944a986f501ae0aaa046c05906ca023c1fb86570119023e02c83650c8e066c08d89bd170226cc00d894f12c6023c1ba829f02fe0b920aac3f71701046e08d8058811f0164458884309122e0200ac08f074a016400a811b860e08140aa4015811e14ac02c8159002a11a415f8997005718041da4015811e056402c85a50b7e005401585790082250408d845f12f613fa08dc0590a5600543b2808f02b216942de802b0af2260444e87130c52046c38886bf0082250400d82750a620a7c345805f90d6081c33e402b802a1d9402c808f02b216941d285bd0b7e03d44a0892d0e221c4c35f8629023613fc02c85a512f6117c298868b04321ae200ac0590a56023c0ac85a5003600540bd829f047e2c8c0bb89c0802b0e94295808f080e260402c815901ea250426285c10b7e00541f1870b0e1e1b6c450805f0bba22c421583f3028e0de42d185090a0e0d6c2b6860308360eec204855902ea06a4015405f80b22b0c1d086cb0c02017a1d0c3a100b1101e02c85790a0a29ec1a9840391622f1a07ac059085212b402089ad0936177c07a89a2802b14ac047815912820f8c38986290e221afc00a874687c7) (ReplayFast.packedGroup 6 0x8fc06289c08003127c046856d0c0e0b542398049000e25045ad8961079e12943b885f904da10d43c486090e1e228420985b903a61c4c314870d0da619cc1f887470f0e0f0c1fd821b0c6618840f3836b0cb600a4321816f060600041178137121e015c12b408d8bf2127c2398005000e2d6c4a0877111221e22003c3b1028d00162fc8473009200140b4860705d61f2c1748981047e0124385870f02821b6c450817b16d216cc4a08a530816001c02e88bd16b61e1c3a385570bc621a41d2833f07c9001e14f801b011a23a45ad813d0f0e1d1c2f785e3028a21a2002c981047e17e42398049119e25040b4870b0e1e050436d88a116d2001404688bd16b61e1c3a3855b0bc621a4179833f02ad00164a08603119e260411f804900ba11b445e8b5b0f0e1d1c2ac855b0bc621a40d4830d067e0b4422e8005000d05a62398941130217e45958ba100ba26044a08b2b011a2e820abc70f114226042da82170e1a1b2400d8b6900160504046829f117a04f43c384f308b604cc60b88b082831c3c4508148827b2b044e040cd8336033209cc58f0f4104861708252806f08dc13f8aab147900ce01b803282030a6c11b8a03039a0742078c56d093e181a06ac60101a9038630380d58ace06e40cd40c5896e0312066c8b102820332069c43b087a012c620843681930b2c16982eb01f9030e11f820d0422030c1658169050500d616b822d0d221a3c339868504a60abc5cc81f701e200d4064863e8197091460840c18a7e14541ac87e5018211a40cd845c81830afc1ac87e50a7e1424069821515c60c442ee88110182032c0328bed0af613e2065c53f057e0d643f2850901a608542248311003204041d140c188920afc1ac853f01a6204406080ca81a70d6417740d18ad2159c5ea840115910336458845508ae0d545e840cb85561c0a05ac3ab016901d60b682fb04dd013661a802b16b600443bb87810f1e118425084bb00921dac2098298803f1e4c026818f07fa04f414885e3093e132c268801f0ada16ac30382d517c61a4434686730fea094437e8a42803f104c26883cb044204f4148818f00ea035416f801f0d3a032c34886e50646235c0fe85d4819704f414885e30d9219cc46e896f087208c203acbe313e61a42026c2210f26063c1fe813d0522127c065804d0cea228431285b9116e07cc2b683cf0aee181c2d682d517c6165c18180d10c690136065807504421e4c0c783fd027a0a442f1849f019a16ec07086e5067e0f3436489f309e6035416f85d709c61384130863704aa18743c0804b009a0f5422e40cd827a0a440c785e3093e15b41e7857701a61b9433081930c0e0b540fc80cc81a7088409e8291031e127c2dc88b7079e15dc06940cd97c6093c09080cd0f6205ca069c56d0c0e16b416a81fd17c6093c2cb83030685032e1108793031e0ff409e82910bc6127c34886930d1a198433988a10fea064c2dc88b703f615b41e785770c0e0b5412886fd049e165c2e980d3052a18d203ac793031e0ff409e85e3093e01d406586910d2619cc450888710c222da065c793031e0ff403a82210522127c42480cb0cea22842dc88b705fe16b2065c793031e0ff403a822b04da088409e85e3093e04e444382d501aa181c2b685bb01c22d4c37083cd05fe032c3fa88130c6901d6110829103ca1a4c45086910ce6127c09e85e300ea221c43088d680eb16ac1f685e3027a0f2c115829104421b2433086730cfe27cc59984f312de06540f9825502720354270837f069224f40ab807504e50796268832501aa0c62065c291027a032c17d81930cbe29920e7c7f310e500ce0198270834f07bc2b2899d034d05360a681cf0a16012c2214117800a0b42041c117175604240418bd8839710d40e1cb550fa106de45a87888313062439040bd8022014c05e41b5806a032405841a589761c5c39f895b10fd02f62bc80bd173a1ae20d1c8a113020fea023c657008d045e06f811682cb1624290408b8b320594045409788d2025a0c3c46f1539060e2f6852d0da21b8c27d88f103d20db20bec5ed0a5a13743598639111219b43eb86d10dc61b740f883290d6a23c40f4821f016905d6104884e817b15e405e4171958614f430d416981b603f20acc48f0ef5052e5d280108017002c37640138af2004a0a4c86f10ae1cc2062c4b5033612b43e580c50369001e003803c816b17f42c587b3105e25c405a85b4828f08fc02482c1138216040c281c1154104d62f5829512ae2122070c8b705fa25ba023c9b3008d023632b89b301190246154809080c3152423480608127054c2a582a50346069c10180e114a62164049412f8a7a0c5c4068a9502fe08fc20282810e8213e208fc33d0f8d046e5b0878a821f12e424c894081af04bc3a340af8482091a04ecb8f085a2b92030c359029100ae23682a70139002e015800b07e2005602c846d01ea019c1c280b9011e22c4541400b8056002c1f8804905f21d92005c5bd01ae0e9400587890b2216fc30587110d7e00540248059085212b409a849508be11a425c812c802b002c015806101ae16f42df87890b22182c38680150b821b4c288832d07de1c3c450870b0d3201243b285530b86250408787230e4a02bc4d8897105b21a92087c05901ae002c2de85bf0f12164430589410e221afc087848f0ee2044e233812c821f)))) (q (q (ReplayFast.packedGroup 6 0x28bc028854e800f0bcc0008757000e1e14024801f03820f6c0148043025229ec5588b710c5a00941e983d10b12234c2fc8941147e16a430986b90e1a1c3c33f88a1001202340b0851f07322aec03bc74307f61caa004c0090fd205e42a28377071e032c23481988087007c3e683da805307041cd82b4803f100c49082c3056e08a44588049000e1e1417980010eae0ab44a0805111a617e4306870b0e1e1c4c34c88a10c5200a400f849f0c02066c5b885670ad20c1401885890b520e9419b80ed0d7211e423e84270e8e1e1c14383dd063e058405885250ca214ac2a285430c56052200fc00111a617e430687110d7e1c3c450870d0cfe19cc4908229064e1d5c4c58607134600842b6820b07e21e1c00f80430ad616243e8845f019a01163ae877080870ccc0a28266805303e42ca846d0229007e06380eb0416012c035878704e21d1c25188f7143e09540ea86370c3a01cc3904007885207ac0008a2f000e126c1df8bc6800f10a425586f1178d0006000823f16ae0112000c045047e00044e040058e6a0fec3b8400180921e142fc8045047e0024062801f0002177c40e8005012e00a400381c1038a01dc47040079302001c3a34029853e1694057400796561c3436987130c521c3c45085b701862194003873505420fec148822102ce09ec3bc85b905e608742b9400782921cd42b683fb0442181c38e82d50dbd0016060853d02a9000602280490002001c56189810cae2e82000c01f008a08fc06287850bf200a458a829f16b6250413d80af01762f2c1b2870b0a561a6400289b30382000420e8885015500160228853000900a600f8045047e03140248785011a12ec014879300861cea046c0cb075a1f8c0af4043930210cc3cb4029803e01243c285f90bd202ec04683ad0196034438586c70e1e228436d869901e60464022843500521cac02187390b22077439e856f14fa0f5c09c8151016a21a2046c70f11421c2c36d8045047e03140248607011a16040af80ca81a308fc17582bb01fa0a0a05dc3f913bd00a600f804900520f6c1d680ca805301243c285f9047e26044ef870b0e1e1c4c36d88a10c52023416a82eb00520b4c1798955035900a60148044811b22f4022823f018a181c467808c803f01243c285f9008a08fc0b08185025605dc2ef841d103a2d6c05d80f3022e0fe4068870b0e1e15b43e68699114223b41ed827904ee029c23d847f074a15ac2c4801f077a2f7200fc74d003e1cea08bc68301e70ff43c985330e71030e5ad85b70236219205dc045047e177c262812b024a061406280090176025c22585a306f2180c2c1837308360f1420440bb808a08fc2bc89c10382034203dc4670e4101de06185a8808b1dec02289811712012403b80530f0a128403d894116b6182408b86490176021c0c48ba081771c4435f84a1038501ee022805302790116029891100921e1403d8045017603cc0c3894116b62d543bd84a10286263c2c883c6828717e43ee860882831c4435f877b09421f42061c30b018502ee03d8053122201243c2894101e6097c05d40f380a603263c2894100ff1e1c3bd89dd0ee21aac0ef404580f608fc03f85df00ee150c00e805311362444024823f0be217bc262804504fa0c3415981aa808b08fc0228339067606ac03e839d165a09e42b281430afe2e7a05dc1410ef501fe03b8053047e177c44d8bfb00a6226c03f85f100ee014c11f80c901e606fc0c5407f80a61e142fc8b5b1282226c022832700ee14ac488823f05e60c34185897700621c34385870f0e261a64450878900fe277423d407f8b220f9c17985f90aa6029c05581a900fe277423c40ab8c5a1f34168407f8da61cd4110816310de0f241d786a90d4e000c05587a302ce07fa03dc04900ee014c11f8417069a177c2bc85f10a7a28c413f804506760cd44dd40778762014c0a7816d0bde08fc03d80bb00ee177c20b857911d6011203bc07b0cca02ec35780770762014c0a7816d0bde1dec024817b053e1e1411f816f05e62abc31e82cd044623a43e587cd07260e5c0ab84e900620edc03f416f8bf225dc0a3c7110d7e051a05dc07b0cca01dc1d880531282053c0b685ef08be1e143bd841f0bf201240bd829f00b208fc13e82f3061a25dc41981150e1a1c2c356869902de055c3d687cd017610fc23d804b014e03aa0abc60705d21f2c52988e9082a0ecc1c984e880f701dc1d880531282053c0b685ef0ef601240bd829f047e11c403d827d02ae05be2bc89a10a0901ee11f8095164605dc13c863d044623a42bc807a82db0ec43bd8053053e244c2e88b5b12821e1425086c302d312842fc86490ee1055e3c2829f10c609f40b082f30f0e128429c86c2829f1e142fc894116561dec38886bf0f0a12840d886650395051e25084bb0cca17440a2c45f0fa104f60248785083e10d409e825f12820506390874713ba284a09ec43500de08fc024853d0bbe0c5c011814e822f260420f85f90e9a1e5c25d84a114261c9c08b8ac716b606c43044117883e128450987270f261b0c44c86650e7500a645e804112822d6c5c489df0e161b6c38788a1005208fc4e0808d05aa1c4c3148981035204ac15c827b050a0a7c15087f10fd60d7a046c9811712010411f86070ada02340d485590f2e208c1dd8b150e79023608b82ca80af115411e845a8053) (ReplayFast.packedGroup 6 0xb6000876505f2002439a82210bf61d5c0cb88d3051a04d4045802d0e420a9c11280510ee20fac02c877b17ee02642c489810b2e078c3d18787068a130c3c28993140600bc34886e50df60b64067402f868a1b24356813b12d2034a016c0010eca17ec3ab828d05f2065c0458221026a234c58783df0d221a3c34686610cfe1a143fa88c509fa1eac515844502c216243d185230ca619a42a180b30ee204741fa400980021d942fd82a514e6151422f806500b21dec021822503921c843ab8197061e044414780450972250425f84c10082080407b8787005a00240eb899f00d61e8c16a8411094e0d1c2ba851d09b6188c04186bb009e09ac364898d04b10026469875700021d94348868d0cfe1fd4462802f105205842c48371001101ae147811103ae0b6c4cf4045851e0444410870d0e221c4c33f86bf0c520c2426c89ab03ae267c20682da808701943bd8a7308be151400087650ee20e34238841307721e1c03783450a6a200c022807f0f0a252c45588b311a62c7c14c849f008501164018545071a0164539845f054a00043b284b91282252c45588b311a62c7c0228a97113a127c302870d0d921ab4069406594e6117c2a28051091e0e3403284b912820104256880b152e2c7a032c0010eca04b435b87f5124a20f43ab858905c5015e32b8237044a0a9c00083910e0a018c0d787ad06761d9c61d82ed10b1014e0e388aa80a3028402e8084809308dc382809d14790116000858902ca073c49940438002076201ec0f50709007e2f4801f139100c62f48591013100a6000876505f22c3a012c00109cd007e2c88bee800f17b43f04001800e000400f40078ef60006022803109d6001c0218981007a14b4012877110ae00043704025809211a42638028800300040038981004a2d4c5c487f5005d011601880071635010e0038981006213ac0248ba0807b00943c44031804a00045a9800717121d5c17f8041009225dc38686ad0cfe03a40128007171200043ab82ff12ee1c4c314870d0da619fc02089410f0a26045a982130456299426782870f121e1c3c5829700ea05ac272831f0b4a1c844878309022201cc16a82df107e24f41b180f109ad009601e853d004a012401881710182273c1b0835b000205d42ee87cb041d00f6003898100922e84018c049006100e626984d5082620ea018c02500ba00040358545000e2e243ab898111a600bc386867f0e8e08ac50d81610052030459a854100f2006c1f98b8d05ca17cc412402980021d5c0358007130201044698b89005e1c3433f87470456286c38986290e161b6c339878507e21e1c115878b0e421fac19082ff146a0c7c18481f5074d009e3c587870ee204b42b78535020900963bd801f803e00043ab85eb000e260402480530f0a107c02c8b89055a0bfc305870f1142128425d80250e5601dc01181ac803f00043ab85eb000e26040248053171200bc4a08357004d001e003805306ae007a013c05312221e1402c80010eae0ab438886bf004a1d140d288770cca1d0a00fc213003e001c02989110f0a01640008757055a234c012c5f904560a1c41081bb01ba21d4386870b024619cc34c847b08f200e4077832f0c3a19540da81210161007e00380531281002656a837a800f000400380090b12007c20e84290f0a22c4476898701b6029c3d688d3103a29ec2fc802f074a26bc385401f978e009400389210592009c2b48333003e29644d2401f804a248416480270ad20ccc1d28ac3003e08e405380570f0a00242c48001093e234c4a085f908fa29bc3044027804a24841648007004e29643d64027924208e4012802708b6115406c823c804f0d2c1a987ad001215742b68589000228043c288d3128217e4304870f114201143c340258012001c012855f0f9a0b3a012c007178e2484014803d004a00c422d4025869e0094013403d978e00a44908239007a1af200fc01f0f7100f6003846d072a00c6302819b03720b3a014c02901ca039c3034029800e00245e380290666158c52c845a805300040038009178e00a42368131158615a400f8921057a2ea42628607089e038c08f81090fd900a6010815a804b1f1c1998bbe8013002401282bd01c2002401282c90f8e001c471801f037e22c400080290062010c19880d50f5a131422d803d01be04c40844043804a1f1c0048561129e010c0dc833d069e009c1a5833f037e00a4018856d059208e400388e3003e1e1445880010eae035408788d3098a17e401e81310036042406f84570be617bc0d388c70782264438686c9036d010e012823907e100f62368394805300a401287c7001206e400388e3116200f4198819b08b500f60048561004a1f1c00388e3003e0cf41a5834f098a2e7a014c0090ac200943e38239000e238c00f81bf037222c4000804b01aa15e43d6857f044613140f7806507e200a419e84090696106a014c75706ce0dbc19883750036115447385f3033a03cc3a387890f0e1cd41e1828a804b001c47189c0803f06fc0dc81eb0f7a12ac01883ff14162e1c164881e8013001c4718009003e248401e82d2803f007c004800711c622c411c87c70ad60ccc22a846d0d7a269c178401f800e007a004c0070012007e52c86788013001c47188b108ae116c23487a70915001e00382c51382001c1638ac308520b1449080ff0002)) (q (ReplayFast.packedGroup 6 0xa1c000876505ae0bd4008800d097612fc0098721121e02240034013801200344a084c1097e12ec002875700021d9417a867f001e0a1c2f580031186002c16b867311ee00cc27e8087002e240c4e5877b0d1219144ba8a8c801b00143ab800f050e000c00088c30cfe286c0b0876509fa01c400585e305ae19cc45c8137027e04cc17a85eb11ee00cc02586a10012004449284ff0e260224154862905ee0c7c422831d03f2272c49e810b042e1994322809f0136067c3b8834108be0034295838280171e1c002875700021d9417a800b124a0054386400b8012000c00089410016004c05e866505b900560028757001e0a1c0018001118619fc50d81610ce61d9416b82f50012004449284ff0e2600543148a44802b152c0008765055216940cf8059026622e2008c0010bf61d92004c00300120fc400187470022004c00a8784802700040098040802b00043b2800511a612ec4ed873480230164004c005000600040364007806a2272002c0070ef600145ad80050f12001c00280110f0a128400087650bfe00244a086488013005404380010eca001c00280110f0a17fc48880030ee2062433285e4800b001c00280030002005415080090a8a05fc07d82e30032011c04a879f050210141bb80b709f20e1c064401981f605fc2a282a1025e01e404a807d06d1002600180010eca035c39a877100121a4c29e803f0345005600380030002314a002c54304be00543c2804100b600fc0024015800e2774003877b04be001c2398911000625040de400f80061d1a003c0030e8e00043b2800f000e005458a8003003202442d2852b16b6005c3c28941125a1c3438786d3114216443b883c30f0e1a241498971015a02a402a4019800e005458a800300021d945ad85fb00321e1402084ad0852004c3b88269005d006600087650bf62d6c25d802f06ba1c7200acb1500ba006c00a400f800e2c54007801b0f12005614f854500bd003e02e8788800f001c00180010eca1e243a3801f0e69001e0018001000e005429e836507ee1d1c39087710e6a003c0d9401580021d9400180098e8e1cd43c38659139100160008003000a1d92003c00300021d9412f80c1000b1d1c390873508ee1e1a001c003000e03d40018005000e199415386f3001222f4000876500b200443c28015083e12ec0c68757022e2d6c0b08a9f05e6068200ac00500221e1400182a7000e19943798009130200043b2877f11fa1ccc25d89f0800f001400380110f0a000c3bd80c912822d6c0b4804c800f000c05180210039000e004800b00062604003877100f6009a003c007054a000c00d854b14f2024a005c0411281001e00a800900820014000800716b6041a003c00900821e140038003000a16dc0c8800a800f00244c08041000600145ad802c8007001c0018549054a098c0a988f2800f0064001832b0045000e0028789000a001c3c28003086a009414e8237005200dc01d8aab015d00a63c2800917120014000894116b6051c0ae40258012001c3c28003130210d402c841f000a22f45c480010eca1d5c11985ed0c761c344f1400780120102001c00302b2001c234881b0a56002e0048981053a001445e8b89000212ec2f4815d0e1a1b4c28981610d9e2a7c08180810091001e00487830e3e1dfc39989810ade235c45380288007056400087650eae08cc0028009117a0df45c48919004a1ce439e82f513020ff42b7800702d6002c0be8425084e000c0c1869d0d8e1b6c27889ed14f9002e2b7800913021d5c000876505ea002a012c75700021d9417a891900021d943ab8233001200140f086810daa22f44c080f310f100260008765000a009400887850bfe00245ad894102ba2d540a04025801200140008025091e0064030802b053a01240578125025606045c9885900d21f0c086866317aa0202015c009004a123c00ac919000a00043b289290bf600544bb4025800a0094004802b00021d942fd8b5b054a0e2c11b8921006200bc3b840318972250440e824317f21e52017c15d0e221afc017402b80021d942fd801b000a1d5c2ec89290ee225dc38787110e26228435f86290f121644298802b005f044c390402b80021d9425f84c10f0e1c844b8806a804b00043b280050ee21cd40188788802b21c40124009802a00142bc831b16b600ac61a80010eca00bc3c08591001100be0008765000a005461a802b0af20c6c05e802f0bf62d6c3c284bb02ba1c4435f870b0d321c3433f86ad00b20a9c2508877029a11e45eb83a5170a0402017c6270c1e00c43174015800a005411a86650192008603380b9011e22c45d34015854e00140008015029600f40108aef0f5a28c42168c2f153d00560008757000a1d9400a803d002224444a083c3031900860108063017d00b63c284bb07b200043b281db0e221afc00484a1007100263b780990e650016004873500021d9417c802d053a08dc00287210492014c587878512821a5435f89c10ef6277443f4005805a00240008765044a014400286e10fea00bc29e8741008226044a0883c805f002401680050dca1a843718225000201445fb877b00b21cd41f58771053a1d943c3806f068a0e041b388ab083a015c052885f0b92162404c40058e6a08941f5877100020144110800510aa16244c0856d03c6159c4558ab500ae216457789931405) (q (ReplayFast.packedGroup 1 0x2400188c3002217ac00585e3000e1a1c348870d055e26d44bb889d03521c840938589130205941548701039e15aa003c00f0016178c00287570bd6) (ReplayFast.packedGroup 0 0x28757001e00043b282d705ea))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1821197 : (runProg 6 (evenMask 217) (s1821197,get4 s1821197 0) p1821197).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  intro h43 h60 h107 h113 h122 h123 h125 h126 h128
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u62 := (R u126 Z3158 126)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3919 u43 43) u107 107)
  have u66 := (R (R Z3920 u43 43) u107 107)
  have u3 := (R (R Z3959 u43 43) u107 107)
  have u67 := (R (R Z3960 u43 43) u107 107)
  have u8 := (R (R Z3995 u43 43) u107 107)
  have u72 := (R (R Z3996 u43 43) u107 107)
  have u124 := (R (R (R Z4129 u43 43) u60 60) u107 107)
  have u127 := (R u128 (R u126 (R u124 Z3291 124) 126) 128)
  have u120 := (R u128 (R u126 (R u124 Z3301 124) 126) 128)
  have u112 := (R u128 (R u126 (R u124 Z3302 124) 126) 128)
  have u96 := (R u128 (R u126 (R u124 Z3303 124) 126) 128)
  have u32 := (R (R (R Z4092 u43 43) u96 96) u107 107)
  have u48 := (R (R (R Z4124 u43 43) u107 107) u112 112)
  have u56 := (R (R (R Z4128 u43 43) u107 107) u120 120)
  have u63 := (R (R (R Z4131 u43 43) u107 107) u127 127)
  have good : Claims4 f s1821197 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u71 Z1139 71),(R u71 Z2000 71),(R u128 (R u126 Z3198 126) 128)⟩,⟨(R (R Z522 u67 67) u107 107),(R Z1373 u123 123),Z2303,Z3577⟩,⟨(R u71 Z727 71),(R u63 (R u32 Z1543 32) 63),Z2583,Z3866⟩,⟨Z935,Z1820,(R u126 Z2788 126),Z4117⟩⟩,⟨⟨(R u70 Z277 70),(R u56 (R u32 Z1181 32) 56),(R u57 Z2072 57),Z3327⟩,⟨Z577,(R u124 Z1411 124),(R u48 Z2330 48),Z3654⟩,⟨(R u1 Z806 1),(R (R u32 Z1611 32) u64 64),(R (R Z2641 u113 113) u123 123),(R (R Z4022 u43 43) u107 107)⟩,⟨Z1000,Z1850,Z2845,Z1000⟩⟩,⟨⟨(R u65 Z405 65),(R u121 Z1257 121),Z2141,Z3385⟩,⟨(R Z627 u69 69),Z1462,(R u63 (R u48 Z2392 48) 63),Z3763⟩,⟨(R Z866 u2 2),Z1699,Z2677,Z4049⟩,⟨Z1048,(R Z1900 u69 69),(R u57 Z2916 57),Z1048⟩⟩,⟨⟨Z457,Z1312,(R u48 Z2234 48),Z3510⟩,⟨(R u70 Z673 70),(R u32 Z1493 32),(R u57 Z2496 57),Z3826⟩,⟨Z898,(R Z1743 u66 66),Z2736,Z4078⟩,⟨(R u70 Z1095 70),(R u70 Z1950 70),(R u57 Z2954 57),(R u70 Z1095 70)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u71 Z1148 71),Z2005,(R (R u63 Z3232 63) u64 64)⟩,⟨Z528,Z1377,Z2309,Z3596⟩,⟨Z735,(R u63 Z1553 63),(R (R Z2591 u113 113) u122 122),Z3881⟩,⟨(R Z945 u67 67),Z1829,Z2806,(R (R Z4126 u43 43) u107 107)⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1216,(R u121 Z2096 121),Z3339⟩,⟨Z590,(R u124 Z1421 124),(R u48 Z2342 48),Z3670⟩,⟨(R u65 Z826 65),(R u1 Z1644 1),(R (R Z2646 u113 113) u123 123),Z4027⟩,⟨Z1004,Z1866,(R (R Z2857 u120 120) u127 127),Z1004⟩⟩,⟨⟨(R u65 Z412 65),Z1263,Z2147,Z3427⟩,⟨(R u6 Z638 6),Z1471,(R (R (R Z2433 u107 107) u112 112) u127 127),Z3778⟩,⟨Z876,(R Z1715 u2 2),(R u124 Z2687 124),Z4054⟩,⟨(R Z1056 u69 69),(R u6 Z1915 6),(R u57 Z2920 57),(R Z1056 u69 69)⟩⟩,⟨⟨Z466,(R Z1320 u122 122),(R u124 Z2263 124),Z3519⟩,⟨(R u70 Z679 70),(R u126 Z1516 126),(R u57 Z2505 57),Z3830⟩,⟨Z907,Z1749,(R (R Z2751 u113 113) u125 125),Z4083⟩,⟨(R u70 Z1102 70),(R u7 Z1965 7),(R u63 (R u57 Z3010 57) 63),(R u70 Z1102 70)⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R u71 Z1155 71),(R u56 (R u48 Z2025 48) 56),(R (R u63 Z3236 63) u64 64)⟩,⟨Z556,(R u32 Z1386 32),Z2317,Z3616⟩,⟨(R u48 (R u32 Z758 32) 48),(R (R Z1583 u96 96) u127 127),Z2615,Z3885⟩,⟨Z952,Z1839,(R u63 (R u56 Z2811 56) 63),Z4135⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u57 Z1226 57),(R u121 Z2109 121),Z3353⟩,⟨(R Z601 u5 5),Z1451,(R u126 Z2363 126),Z3713⟩,⟨(R Z840 u113 113),(R u65 Z1670 65),(R u56 Z2653 56),Z4036⟩,⟨(R Z1027 u5 5),Z1880,(R u56 Z2878 56),(R Z1027 u5 5)⟩⟩,⟨⟨Z431,Z1291,Z2156,Z3441⟩,⟨(R u6 Z648 6),(R Z1479 u125 125),(R u48 Z2450 48),Z3786⟩,⟨Z884,Z1725,(R Z2696 u120 120),Z4063⟩,⟨(R u6 Z1069 6),(R u70 Z1935 70),(R u57 Z2924 57),(R u6 Z1069 6)⟩⟩,⟨⟨Z474,Z1345,(R (R Z2271 u107 107) u112 112),Z3564⟩,⟨(R u7 Z701 7),(R Z1528 u96 96),Z2562,Z3835⟩,⟨(R Z921 u3 3),Z1775,(R u56 Z2756 56),(R (R Z4103 u43 43) u107 107)⟩,⟨(R u7 Z1116 7),(R u7 Z1973 7),(R u128 (R u124 Z3096 124) 128),(R u7 Z1116 7)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R u56 Z1170 56),(R (R (R Z2062 u72 72) u112 112) u120 120),Z3319⟩,⟨Z568,Z1403,(R Z2326 u125 125),Z3620⟩,⟨Z792,(R u32 Z1595 32),Z2626,Z4017⟩,⟨Z991,Z1846,(R u63 (R u56 Z2815 56) 63),Z991⟩⟩,⟨⟨(R u1 Z379 1),(R u121 Z1249 121),Z2135,Z3376⟩,⟨Z616,Z1456,Z2382,Z3759⟩,⟨Z856,(R u65 Z1681 65),Z2663,Z4041⟩,⟨Z1039,Z1886,(R (R u56 Z2884 56) u64 64),Z1039⟩⟩,⟨⟨Z450,Z1295,(R Z2167 u122 122),Z3491⟩,⟨(R u70 Z664 70),(R u32 Z1483 32),(R (R u48 Z2460 48) u64 64),Z3801⟩,⟨(R Z894 u66 66),Z1733,Z2722,Z4068⟩,⟨(R u70 Z1086 70),(R u70 Z1944 70),(R u57 Z2928 57),(R u70 Z1086 70)⟩⟩,⟨⟨(R (R Z500 u3 3) u43 43),Z1365,Z2297,Z3570⟩,⟨(R u71 Z720 71),(R u63 (R u32 Z1538 32) 63),Z2566,Z3841⟩,⟨Z928,(R (R Z1796 u67 67) u107 107),(R u126 Z2784 126),Z4108⟩,⟨(R u7 Z1127 7),(R u71 Z1993 71),(R u63 (R u57 Z3117 57) 63),(R u7 Z1127 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u71 Z1142 71),(R u71 Z2002 71),(R u128 (R u126 Z3199 126) 128)⟩,⟨(R (R Z524 u67 67) u107 107),(R Z1374 u123 123),Z2304,Z3579⟩,⟨(R u71 Z729 71),(R u63 (R u32 Z1544 32) 63),Z2586,Z3868⟩,⟨Z937,Z1825,(R u126 Z2796 126),Z4118⟩⟩,⟨⟨(R u70 Z278 70),(R (R (R Z1213 u72 72) u96 96) u120 120),(R u57 Z2074 57),Z3333⟩,⟨Z578,Z1415,(R u48 Z2331 48),Z3658⟩,⟨(R u1 Z808 1),(R (R u32 Z1612 32) u64 64),(R (R Z2642 u113 113) u123 123),Z4023⟩,⟨Z1001,Z1851,(R (R Z2853 u120 120) u127 127),Z1001⟩⟩,⟨⟨(R u65 Z408 65),(R u121 Z1258 121),Z2142,Z3417⟩,⟨(R Z628 u69 69),Z1465,(R u63 Z2398 63),Z3764⟩,⟨(R Z868 u2 2),Z1701,(R u124 Z2681 124),Z4051⟩,⟨(R Z1051 u69 69),(R Z1901 u69 69),(R u57 Z2917 57),(R Z1051 u69 69)⟩⟩,⟨⟨Z459,(R Z1317 u122 122),(R u48 Z2236 48),Z3512⟩,⟨(R u70 Z674 70),Z1512,(R u57 Z2497 57),Z3827⟩,⟨Z902,(R Z1744 u66 66),Z2742,Z4079⟩,⟨(R u70 Z1097 70),(R u70 Z1951 70),(R u57 Z2955 57),(R u70 Z1097 70)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u71 Z1150 71),Z2011,(R (R u63 Z3233 63) u64 64)⟩,⟨Z550,Z1378,Z2311,Z3613⟩,⟨Z739,Z1571,(R (R Z2592 u113 113) u122 122),Z3882⟩,⟨(R Z947 u67 67),Z1830,(R u56 Z2807 56),(R (R Z4127 u43 43) u107 107)⟩⟩,⟨⟨(R u71 Z311 71),(R u57 Z1220 57),(R u121 Z2098 121),Z3341⟩,⟨Z593,(R Z1422 u96 96),Z2360,Z3708⟩,⟨(R u65 Z830 65),(R u1 Z1647 1),Z2647,Z4032⟩,⟨Z1011,Z1869,(R u56 Z2862 56),Z1011⟩⟩,⟨⟨Z421,Z1269,Z2148,Z3433⟩,⟨(R u6 Z641 6),(R Z1476 u125 125),(R u48 Z2437 48),Z3780⟩,⟨Z878,Z1721,(R u124 Z2688 124),Z4056⟩,⟨Z1057,(R u6 Z1920 6),(R u57 Z2921 57),Z1057⟩⟩,⟨⟨(R Z468 u66 66),(R Z1321 u122 122),Z2264,Z3521⟩,⟨Z682,(R u126 Z1517 126),Z2541,Z3831⟩,⟨Z913,Z1752,(R (R Z2752 u113 113) u125 125),Z4084⟩,⟨(R u70 Z1103 70),(R u7 Z1967 7),(R u63 (R u57 Z3012 57) 63),(R u70 Z1103 70)⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R u71 Z1156 71),(R u56 (R u48 Z2028 48) 56),(R u63 Z3237 63)⟩,⟨Z557,(R u32 Z1387 32),Z2320,Z3617⟩,⟨(R (R (R Z789 u72 72) u96 96) u112 112),(R (R Z1584 u96 96) u127 127),Z2616,Z3886⟩,⟨Z973,Z1840,(R u56 Z2812 56),Z4147⟩⟩,⟨⟨(R u1 Z370 1),(R u57 Z1229 57),(R Z2112 u107 107),Z3372⟩,⟨(R Z602 u5 5),Z1453,(R u126 Z2365 126),Z3735⟩,⟨Z845,(R u65 Z1673 65),(R u56 Z2654 56),Z4037⟩,⟨Z1032,Z1881,(R (R u56 Z2880 56) u64 64),Z1032⟩⟩,⟨⟨Z437,Z1292,Z2161,Z3443⟩,⟨(R u6 Z651 6),(R Z1480 u125 125),(R (R u48 Z2456 48) u64 64),Z3787⟩,⟨Z886,Z1727,Z2700,Z4065⟩,⟨(R u6 Z1073 6),(R u70 Z1938 70),(R u57 Z2925 57),(R u6 Z1073 6)⟩⟩,⟨⟨Z477,Z1346,Z2276,Z3566⟩,⟨(R u7 Z704 7),Z1534,Z2563,Z3837⟩,⟨(R Z924 u3 3),Z1778,(R u56 Z2757 56),Z4104⟩,⟨(R u7 Z1120 7),(R u7 Z1976 7),(R u128 (R u124 Z3097 124) 128),(R u7 Z1120 7)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R u56 (R u32 Z1172 32) 56),(R (R (R Z2063 u72 72) u112 112) u120 120),Z3320⟩,⟨Z574,Z1404,(R Z2327 u125 125),Z3632⟩,⟨(R u1 Z795 1),(R u32 Z1604 32),Z2627,Z4018⟩,⟨Z992,Z1847,(R u63 Z2817 63),Z992⟩⟩,⟨⟨(R u65 Z396 65),(R u121 Z1251 121),Z2138,Z3380⟩,⟨Z619,Z1457,(R u63 (R u48 Z2385 48) 63),Z3760⟩,⟨Z858,(R u65 Z1684 65),(R u56 Z2666 56),Z4042⟩,⟨Z1041,Z1889,(R (R u56 Z2885 56) u64 64),Z1041⟩⟩,⟨⟨Z451,Z1298,(R Z2168 u122 122),Z3498⟩,⟨(R u70 Z667 70),(R u32 Z1484 32),(R (R u48 Z2461 48) u64 64),Z3803⟩,⟨(R Z895 u66 66),Z1736,Z2726,Z4070⟩,⟨(R u70 Z1089 70),(R u70 Z1946 70),(R u57 Z2929 57),(R u70 Z1089 70)⟩⟩,⟨⟨Z503,(R Z1370 u123 123),Z2299,Z3572⟩,⟨(R u71 Z721 71),(R u32 Z1539 32),Z2567,Z3845⟩,⟨Z929,(R (R Z1798 u67 67) u107 107),Z2785,(R (R Z4113 u43 43) u107 107)⟩,⟨(R u7 Z1129 7),(R u71 Z1994 71),(R u63 (R u57 Z3118 57) 63),(R u7 Z1129 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u71 Z1144 71),(R u71 Z2003 71),(R u128 (R u126 Z3200 126) 128)⟩,⟨(R (R Z526 u67 67) u107 107),Z1375,Z2306,Z3591⟩,⟨(R u71 Z730 71),(R u63 Z1547 63),(R (R Z2588 u113 113) u122 122),Z3875⟩,⟨Z939,Z1827,(R u126 Z2797 126),(R (R Z4123 u43 43) u107 107)⟩⟩,⟨⟨(R u70 Z279 70),(R (R (R Z1214 u72 72) u96 96) u120 120),(R u57 Z2081 57),Z3335⟩,⟨Z579,(R u124 Z1416 124),(R u48 Z2333 48),Z3661⟩,⟨(R u65 Z821 65),(R (R u32 Z1613 32) u64 64),(R (R Z2644 u113 113) u123 123),Z4025⟩,⟨Z1002,Z1852,(R (R Z2854 u120 120) u127 127),Z1002⟩⟩,⟨⟨(R u65 Z409 65),(R u121 Z1260 121),Z2143,Z3424⟩,⟨(R Z631 u69 69),Z1466,(R (R (R Z2429 u107 107) u112 112) u127 127),Z3775⟩,⟨Z873,Z1707,(R u124 Z2682 124),Z4052⟩,⟨(R Z1053 u69 69),(R Z1903 u69 69),(R u57 Z2918 57),(R Z1053 u69 69)⟩⟩,⟨⟨Z460,(R Z1318 u122 122),Z2238,Z3515⟩,⟨(R u70 Z676 70),Z1513,(R u57 Z2499 57),Z3828⟩,⟨Z903,(R Z1745 u66 66),(R (R Z2747 u113 113) u125 125),(R (R Z4080 u43 43) u107 107)⟩,⟨(R u70 Z1099 70),Z1952,(R u57 Z2956 57),(R u70 Z1099 70)⟩⟩⟩,⟨⟨⟨Z141,(R u71 Z1152 71),(R u56 (R u48 Z2019 48) 56),(R (R u63 Z3234 63) u64 64)⟩,⟨Z553,(R u32 Z1380 32),Z2313,Z3614⟩,⟨(R u48 (R u32 Z749 32) 48),Z1572,(R Z2593 u122 122),Z3883⟩,⟨(R Z950 u67 67),Z1831,(R u63 (R u56 Z2808 56) 63),Z4133⟩⟩,⟨⟨(R u71 Z312 71),(R u57 Z1223 57),(R u121 Z2100 121),Z3351⟩,⟨Z596,Z1428,(R u126 Z2361 126),Z3710⟩,⟨(R u65 Z832 65),(R u1 Z1653 1),(R u56 Z2648 56),Z4033⟩,⟨Z1019,(R Z1874 u5 5),(R u56 Z2863 56),Z1019⟩⟩,⟨⟨Z424,Z1272,Z2150,Z3434⟩,⟨(R u6 Z644 6),(R Z1477 u125 125),(R u48 Z2439 48),Z3783⟩,⟨Z880,Z1722,Z2689,Z4057⟩,⟨(R u6 Z1060 6),(R u6 Z1923 6),(R u57 Z2922 57),(R u6 Z1060 6)⟩⟩,⟨⟨(R Z469 u66 66),Z1322,(R u124 Z2265 124),Z3543⟩,⟨Z686,(R u126 Z1525 126),Z2551,Z3832⟩,⟨Z916,(R (R Z1768 u3 3) u43 43),Z2753,Z4085⟩,⟨Z1105,(R u7 Z1968 7),(R u57 Z3014 57),Z1105⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z1158,Z2038,Z3317⟩,⟨Z562,Z1389,(R Z2323 u125 125),Z3618⟩,⟨(R (R (R Z790 u72 72) u96 96) u112 112),(R (R Z1585 u96 96) u127 127),Z2618,Z4015⟩,⟨Z977,Z1841,(R u56 Z2813 56),Z4148⟩⟩,⟨⟨(R u1 Z373 1),(R u57 Z1232 57),Z2117,Z3373⟩,⟨Z610,Z1454,(R u126 Z2372 126),Z3739⟩,⟨Z847,(R u65 Z1675 65),(R u56 Z2659 56),(R (R Z4038 u43 43) u107 107)⟩,⟨Z1035,Z1883,(R (R u56 Z2881 56) u64 64),Z1035⟩⟩,⟨⟨Z440,Z1293,(R Z2164 u122 122),Z3445⟩,⟨(R u6 Z653 6),Z1481,(R (R u48 Z2458 48) u64 64),Z3789⟩,⟨Z889,Z1730,Z2719,Z4066⟩,⟨(R u6 Z1074 6),(R u70 Z1940 70),(R u57 Z2926 57),(R u6 Z1074 6)⟩⟩,⟨⟨Z480,Z1350,Z2278,Z3568⟩,⟨(R u71 Z714 71),(R u32 Z1535 32),Z2564,Z3839⟩,⟨Z925,Z1784,(R u56 Z2765 56),Z4106⟩,⟨(R u7 Z1122 7),(R u7 Z1978 7),(R u124 (R (R Z3102 u122 122) u123 123) 124),(R u7 Z1122 7)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R u56 Z1176 56),Z2064,Z3321⟩,⟨Z575,(R u124 Z1405 124),(R Z2328 u125 125),Z3641⟩,⟨(R u1 Z798 1),(R (R u32 Z1609 32) u64 64),Z2630,Z4020⟩,⟨Z998,Z1848,(R u63 Z2823 63),Z998⟩⟩,⟨⟨(R u65 Z399 65),(R u121 Z1252 121),Z2139,Z3382⟩,⟨Z622,Z1459,(R u48 Z2386 48),Z3761⟩,⟨Z860,(R Z1687 u113 113),(R u124 Z2675 124),Z4043⟩,⟨Z1043,Z1892,(R u57 Z2914 57),Z1043⟩⟩,⟨⟨Z453,Z1301,(R Z2169 u122 122),Z3501⟩,⟨(R u70 Z668 70),Z1486,(R u57 Z2490 57),Z3806⟩,⟨(R Z896 u66 66),(R Z1741 u66 66),Z2729,Z4071⟩,⟨(R u70 Z1091 70),(R u70 Z1947 70),(R u121 Z2944 121),(R u70 Z1091 70)⟩⟩,⟨⟨Z506,(R Z1371 u123 123),Z2300,Z3574⟩,⟨(R u71 Z723 71),(R u32 Z1540 32),Z2579,Z3854⟩,⟨Z931,Z1799,Z2786,Z4114⟩,⟨(R u7 Z1130 7),(R u71 Z1997 71),(R u57 Z3122 57),(R u7 Z1130 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u71 Z1146 71),(R u71 Z2004 71),(R u126 (R (R Z3209 u122 122) u125 125) 126)⟩,⟨Z527,(R u32 Z1376 32),Z2307,Z3593⟩,⟨(R u71 Z732 71),(R u63 Z1552 63),(R (R Z2589 u113 113) u122 122),Z3880⟩,⟨Z942,Z1828,(R Z2802 u120 120),(R (R Z4125 u43 43) u107 107)⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R (R Z1215 u72 72) u96 96) u120 120),(R u57 Z2083 57),Z3337⟩,⟨Z580,(R u124 Z1417 124),(R u48 Z2340 48),Z3663⟩,⟨(R u65 Z824 65),Z1640,(R Z2645 u123 123),Z4026⟩,⟨Z1003,Z1860,(R (R Z2856 u120 120) u127 127),Z1003⟩⟩,⟨⟨(R u65 Z411 65),(R u121 Z1261 121),Z2145,Z3425⟩,⟨Z633,Z1468,(R (R (R Z2431 u107 107) u112 112) u127 127),Z3776⟩,⟨Z875,Z1710,Z2683,(R (R Z4053 u43 43) u107 107)⟩,⟨(R Z1054 u69 69),(R u6 Z1912 6),(R u57 Z2919 57),(R Z1054 u69 69)⟩⟩,⟨⟨Z463,(R Z1319 u122 122),(R u48 Z2241 48),Z3517⟩,⟨(R u70 Z677 70),(R u126 Z1514 126),(R u57 Z2503 57),Z3829⟩,⟨Z905,Z1746,(R (R Z2748 u113 113) u125 125),Z4081⟩,⟨(R u70 Z1100 70),Z1958,(R (R Z2972 u60 60) u62 62),(R u70 Z1100 70)⟩⟩⟩,⟨⟨⟨Z161,(R u71 Z1153 71),(R u56 Z2023 56),(R (R u63 Z3235 63) u64 64)⟩,⟨Z555,(R u32 Z1381 32),Z2315,Z3615⟩,⟨(R u48 (R u32 Z755 32) 48),(R (R Z1582 u96 96) u127 127),Z2594,Z3884⟩,⟨Z951,Z1834,(R u56 Z2810 56),Z4134⟩⟩,⟨⟨(R u71 Z313 71),(R u57 Z1225 57),(R u121 Z2107 121),Z3352⟩,⟨Z599,Z1450,Z2362,Z3712⟩,⟨(R u65 Z835 65),(R u1 Z1659 1),Z2651,Z4034⟩,⟨(R Z1025 u5 5),(R Z1875 u5 5),(R u56 Z2875 56),(R Z1025 u5 5)⟩⟩,⟨⟨Z425,Z1290,Z2154,Z3437⟩,⟨(R u6 Z647 6),(R Z1478 u125 125),(R u48 Z2444 48),Z3784⟩,⟨Z882,Z1724,(R u124 Z2693 124),Z4058⟩,⟨(R u6 Z1063 6),(R u6 Z1925 6),(R u57 Z2923 57),(R u6 Z1063 6)⟩⟩,⟨⟨(R Z472 u66 66),Z1344,(R u124 Z2269 124),Z3563⟩,⟨(R u7 Z697 7),(R u126 Z1526 126),Z2560,Z3833⟩,⟨(R Z919 u3 3),Z1773,(R u56 Z2754 56),Z4102⟩,⟨(R u7 Z1113 7),(R u7 Z1971 7),(R u128 (R u124 Z3095 124) 128),(R u7 Z1113 7)⟩⟩⟩,⟨⟨⟨Z187,Z1163,(R (R (R Z2061 u72 72) u112 112) u120 120),Z3318⟩,⟨Z567,(R u32 Z1392 32),(R Z2325 u125 125),Z3619⟩,⟨(R (R (R Z791 u72 72) u96 96) u112 112),(R u32 Z1589 32),Z2620,Z4016⟩,⟨Z981,Z1843,(R u63 (R u56 Z2814 56) 63),Z4153⟩⟩,⟨⟨(R u1 Z376 1),(R u121 Z1246 121),Z2126,Z3375⟩,⟨Z613,Z1455,(R u126 Z2374 126),Z3758⟩,⟨Z854,(R u65 Z1679 65),(R u56 Z2660 56),Z4039⟩,⟨Z1037,Z1884,(R (R u56 Z2883 56) u64 64),Z1037⟩⟩,⟨⟨(R Z443 u2 2),Z1294,(R Z2166 u122 122),Z3488⟩,⟨(R u70 Z661 70),(R u32 Z1482 32),(R (R u48 Z2459 48) u64 64),Z3792⟩,⟨(R Z892 u66 66),Z1731,Z2721,(R (R Z4067 u43 43) u107 107)⟩,⟨(R u6 Z1076 6),(R u70 Z1941 70),(R u57 Z2927 57),(R u6 Z1076 6)⟩⟩,⟨⟨(R (R Z496 u3 3) u43 43),Z1353,Z2291,Z3569⟩,⟨(R u71 Z717 71),(R u32 Z1537 32),Z2565,Z3840⟩,⟨Z926,(R (R Z1794 u67 67) u107 107),(R u56 Z2766 56),Z4107⟩,⟨(R u7 Z1126 7),(R u71 Z1991 71),(R u63 (R u57 Z3116 57) 63),(R u7 Z1126 7)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u56 (R u32 Z1178 32) 56),(R u57 Z2070 57),Z3323⟩,⟨Z576,(R u124 Z1410 124),Z2329,Z3651⟩,⟨(R u1 Z804 1),(R (R u32 Z1610 32) u64 64),Z2639,Z4021⟩,⟨Z999,Z1849,Z2844,Z999⟩⟩,⟨⟨(R u65 Z402 65),(R u121 Z1255 121),Z2140,Z3384⟩,⟨Z625,Z1460,(R u63 (R u48 Z2390 48) 63),Z3762⟩,⟨Z863,Z1693,Z2676,Z4048⟩,⟨Z1045,Z1895,(R u57 Z2915 57),Z1045⟩⟩,⟨⟨Z454,Z1306,Z2223,Z3508⟩,⟨(R u70 Z670 70),(R u32 Z1492 32),(R u57 Z2493 57),Z3823⟩,⟨(R Z897 u66 66),(R Z1742 u66 66),Z2730,Z4072⟩,⟨(R u70 Z1093 70),(R u70 Z1949 70),(R (R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123) u125 125),(R u70 Z1093 70)⟩⟩,⟨⟨Z512,(R Z1372 u123 123),Z2302,Z3575⟩,⟨(R u71 Z726 71),(R u63 (R u32 Z1541 32) 63),Z2580,Z3861⟩,⟨Z933,Z1812,(R u126 Z2787 126),Z4116⟩,⟨Z1132,(R u71 Z1999 71),(R u57 Z3124 57),Z1132⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1821197 ok1821197)
