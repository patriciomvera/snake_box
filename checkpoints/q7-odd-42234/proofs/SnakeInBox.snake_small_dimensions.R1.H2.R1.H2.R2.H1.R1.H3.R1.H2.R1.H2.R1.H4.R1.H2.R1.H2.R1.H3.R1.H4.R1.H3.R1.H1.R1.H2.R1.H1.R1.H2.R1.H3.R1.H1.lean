import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s2223028 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3219847) (lf 286725) (lf 286725)) (node (lf 8412490009117514285188) (lf 15704662122) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 864796144299262110) (lf 1135030266031145116)) (node (node (lf 1433759) (lf 3309867) (lf 1433759) (lf 1433759)) (node (lf 15906218155) (lf 105565599039546) (lf 15906218155) (lf 15906218155)) (lf 118210990497987) (lf 16040927463)) (node (node (lf 7896026205551422750854) (lf 3539287) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 33538661834773) (lf 131956697071716) (lf 33538661834773) (lf 33538661834773)) (lf 5436465227) (lf 132507057873101)) (node (node (lf 6375596059) (lf 12214902838) (lf 6375596059) (lf 6375596059)) (lf 94905178124558541550665770) (lf 48934106488855) (lf 958547))) (node (node (node (lf 303109) (lf 3260685) (lf 303109) (lf 303109)) (node (lf 8486322024707362447494) (lf 123155503644696) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 106115557105825) (lf 6376054863)) (node (node (lf 3422724115) (lf 3473719) (lf 3422724115) (lf 3422724115)) (node (lf 7449468967) (lf 123158187999296) (lf 7449468967) (lf 7449468967)) (lf 99135754527527676485861384) (lf 132506789404841)) (node (node (lf 6789122479188201341064) (lf 3457381) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 846777897163456660) (lf 14966972619) (lf 8855504637150434525356)) (node (node (lf 53330676293663) (lf 16107044869) (lf 53330676293663) (lf 53330676293663)) (lf 33539064504365) (lf 53332287234073) (lf 1892535))) (node (node (node (lf 79790579942186610048679940) (lf 3227927) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8560118009301034107016) (lf 125355600674856) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 6644392003) (lf 12987084341976450662432)) (node (node (lf 83418980732527781374738436) (lf 3178821) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 35737416622121) (lf 117661971955796) (lf 35737416622121) (lf 35737416622121)) (lf 58829174300739) (lf 1925227)) (node (node (lf 120409073885339) (lf 3457393) (lf 120409073885339) (lf 120409073885339)) (lf 35737953558569) (lf 123709085573321) (lf 132507192058031)) (node (node (lf 2885984291) (lf 1884167) (lf 2885984291) (lf 2885984291)) (lf 106115557138589) (lf 9150593986187843240136) (lf 141304224653501))) (node (node (node (lf 1679533) (lf 3457315) (lf 1679533) (lf 1679533)) (node (lf 837765199746654370) (lf 131953475846196) (lf 837765199746654370) (lf 837765199746654370)) (lf 125907840311491) (lf 59930162520101)) (node (node (lf 47830836387863) (lf 3375437) (lf 47830836387863) (lf 47830836387863)) (node (lf 132504104607913) (lf 16913186902) (lf 132504104607913) (lf 132504104607913)) (lf 7315497035) (lf 130857723322538)) (node (node (lf 10805813403) (lf 3383707) (lf 10805813403) (lf 10805813403)) (lf 106115288703129) (lf 6107586627) (lf 141303419363561)) (node (node (lf 55528357437477) (lf 12483436602) (lf 55528357437477) (lf 55528357437477)) (lf 4362592303) (lf 16980386011) (lf 1729453182927241280)))) (node (node (node (node (lf 1335429) (lf 3326211) (lf 1335429) (lf 1335429)) (node (lf 30239321546787) (lf 2031761) (lf 30239321546787) (lf 30239321546787)) (lf 35738356162593) (lf 53332690034775)) (node (node (lf 1187857) (lf 3178801) (lf 1187857) (lf 1187857)) (node (lf 12684992677) (lf 119859250413626) (lf 12684992677) (lf 12684992677)) (lf 127008023060679) (lf 1908841)) (node (node (lf 84628054252200188107210772) (lf 3490139) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 93091568025198314593337380) (lf 16108011632) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 5302214727) (lf 130307900350637)) (node (node (lf 10805829783) (lf 13422862408) (lf 10805829783) (lf 10805829783)) (lf 94905178124557991190806554) (lf 12617969311018801217558) (lf 1007667))) (node (node (node (lf 1351813) (lf 3211535) (lf 1351813) (lf 1351813)) (node (lf 57727112241189) (lf 131951596797976) (lf 57727112241189) (lf 57727112241189)) (lf 7121298999747529801888) (lf 123710025195727)) (node (node (lf 10134659219) (lf 3391803) (lf 10134659219) (lf 10134659219)) (node (lf 11879702695) (lf 131954281152576) (lf 11879702695) (lf 11879702695)) (lf 114912455598217) (lf 132506789388489)) (node (node (lf 7969822190145161576584) (lf 3359083) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 11437260579666835947542) (lf 16040845519) (lf 1957999)) (node (node (lf 87045020344130017658339344) (lf 2064517) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 11658617006051033448476) (lf 136903762043081) (lf 17249018041))) (node (node (node (lf 6198790635083801870468) (lf 3522841) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 58827026554915) (lf 16644374568) (lf 58827026554915) (lf 58827026554915)) (lf 111063963566275) (lf 15101321377)) (node (node (lf 99516339626131) (lf 3162439) (lf 99516339626131) (lf 99516339626131)) (node (lf 62125695672361) (lf 15436775508) (lf 62125695672361) (lf 62125695672361)) (lf 12175328513094859710530) (lf 59930565173323)) (node (node (lf 837756402579759250) (lf 3359091) (lf 837756402579759250) (lf 837756402579759250)) (lf 35737953542169) (lf 132505178579145) (lf 1080995317913796782)) (node (node (lf 6644097059) (lf 2031623) (lf 6644097059) (lf 6644097059)) (lf 139100905971885) (lf 50033349713947) (lf 7449862207))) (node (node (node (lf 647185) (lf 3162407) (lf 647185) (lf 647185)) (node (lf 3288703019) (lf 105565330604086) (lf 3288703019) (lf 3288703019)) (lf 125908377215173) (lf 107598678076773038304280612)) (node (node (lf 47832447049751) (lf 3244369) (lf 47832447049751) (lf 47832447049751)) (node (lf 8855301943827497287824) (lf 128657491050586) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 12249124497688531386436) (lf 1941613)) (node (node (lf 10805813397) (lf 3506559) (lf 10805813397) (lf 10805813397)) (lf 136901614280857) (lf 48933972254741) (lf 132507057660081)) (node (node (lf 88255274378863047984037892) (lf 14228267092) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 4228341791) (lf 14698586269) (lf 141304224686305)))) (node (node (node (node (lf 1597575) (lf 3514795) (lf 1597575) (lf 1597575)) (node (lf 10846928735012479320070) (lf 98966247473176) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 96718788228421268019740704) (lf 53332690001999)) (node (node (lf 663569) (lf 3391797) (lf 663569) (lf 663569)) (node (lf 1433647) (lf 128655343566906) (lf 1433647) (lf 1433647)) (lf 8486466157489704943750) (lf 62129453998121)) (node (node (lf 84122774184073) (lf 3408225) (lf 84122774184073) (lf 84122774184073)) (node (lf 93091568025198314593222676) (lf 16644915306) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 7449731143) (lf 132507057823949)) (node (node (lf 12819095707) (lf 14362386518) (lf 12819095707) (lf 12819095707)) (lf 104466222637210) (lf 48934106603593) (lf 13651140117477859147826))) (node (node (node (lf 319495) (lf 3326223) (lf 319495) (lf 319495)) (node (lf 89464347826474012186542088) (lf 100066832859176) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 9445602264933327044768) (lf 1008928926708973774)) (node (node (lf 1220629) (lf 3309885) (lf 1220629) (lf 1220629)) (node (lf 12819226795) (lf 117661166649416) (lf 12819226795) (lf 12819226795)) (lf 8560262142083443769540) (lf 128108474212521)) (node (node (lf 50029859676187) (lf 3506539) (lf 50029859676187) (lf 50029859676187)) (lf 12819308727) (lf 62128917192783) (lf 7584210991)) (node (node (lf 123705863938201) (lf 12214255623) (lf 123705863938201) (lf 123705863938201)) (lf 106115557187741) (lf 136904298930389) (lf 1153058409375531192))) (node (node (node (lf 368657) (lf 3277083) (lf 368657) (lf 368657)) (node (lf 10994736874783114616866) (lf 109963242962996) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 46734412161093) (lf 7181475939)) (node (node (lf 117110136316053) (lf 3408201) (lf 117110136316053) (lf 117110136316053)) (node (lf 91882494582086001678942224) (lf 16913170516) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 129207314800843) (lf 61030076801067)) (node (node (lf 1286173) (lf 3506547) (lf 1286173) (lf 1286173)) (lf 101717107974313) (lf 8855446076609772716176) (lf 62129856946257)) (node (node (lf 11476967587) (lf 10200743953) (lf 11476967587) (lf 11476967587)) (lf 1564735) (lf 12765696388194831515674) (lf 14093889000143992897598))) (node (node (node (lf 647215) (lf 3375401) (lf 647215) (lf 647215)) (node (lf 4094042157) (lf 119858981978166) (lf 4094042157) (lf 4094042157)) (lf 8412670172895966150788) (lf 107598678076773038304034852)) (node (node (lf 87421443301523) (lf 3424597) (lf 87421443301523) (lf 87421443301523)) (node (lf 3557187603) (lf 125359358771296) (lf 3557187603) (lf 3557187603)) (lf 15906480331) (lf 59930565189709)) (node (node (lf 1548445) (lf 1089543) (lf 1548445) (lf 1548445)) (lf 136901614182553) (lf 102762974708232082422267924) (lf 9445818464107210014928)) (node (node (lf 99517413499043) (lf 14630920282) (lf 99517413499043) (lf 99517413499043)) (lf 106115691405487) (lf 16980386005) (lf 141303956250817)))) (node (node (node (node (lf 873787397950718084) (lf 3211529) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 100617059377319) (lf 109961363914776) (lf 100617059377319) (lf 100617059377319)) (lf 141300197744817) (lf 6510338079)) (node (node (lf 1712273) (lf 3522869) (lf 1712273) (lf 1712273)) (node (lf 3154468903) (lf 109964048269376) (lf 3154468903) (lf 3154468903)) (lf 48933703852103) (lf 128108608659657)) (node (node (lf 101715631349909) (lf 3539297) (lf 101715631349909) (lf 101715631349909)) (node (lf 103366442524836) (lf 2064632) (lf 103366442524836) (lf 103366442524836)) (lf 14027448519) (lf 139104127590605)) (node (node (lf 14966841503) (lf 15301910628) (lf 14966841503) (lf 14966841503)) (lf 1548349) (lf 48934106505241) (lf 2040039))) (node (node (node (lf 1368199) (lf 3277077) (lf 1368199) (lf 1368199)) (node (lf 8560118009301034123428) (lf 116559507521576) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 5033730115) (lf 1004422578034032798)) (node (node (lf 29139004497941) (lf 3440961) (lf 29139004497941) (lf 29139004497941)) (node (lf 16040583343) (lf 128656283091016) (lf 16040583343) (lf 16040583343)) (lf 8560262142083443769480) (lf 136904835670185)) (node (node (lf 10404224882845128286226) (lf 3309935) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1515577) (lf 62128917192777) (lf 132507192090855)) (node (node (lf 8264866511433774596240) (lf 14362001415) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 139100906021045) (lf 136904298930377) (lf 8255266907))) (node (node (node (lf 9887797121271134814212) (lf 3522845) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 129204227498147) (lf 123157382692916) (lf 129204227498147) (lf 129204227498147)) (lf 97926681079912863791333380) (lf 7181459491)) (node (node (lf 7822230220957885309060) (lf 3244363) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 106114751783081) (lf 15436791894) (lf 106114751783081) (lf 106114751783081)) (lf 1053962173263995074) (lf 109412288176133265261412394)) (node (node (lf 2214830101) (lf 3187075) (lf 2214830101) (lf 2214830101)) (lf 106115288719513) (lf 5704933395) (lf 111225898279995991998988336)) (node (node (lf 29139809902627) (lf 12080783412) (lf 29139809902627) (lf 29139809902627)) (lf 4362592315) (lf 14698504347) (lf 8657969249))) (node (node (node (lf 1695889) (lf 3522857) (lf 1695889) (lf 1695889)) (node (lf 90673421238059478307651620) (lf 128655075131446) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 47834058006599) (lf 129757943210148)) (node (node (lf 118209782161559) (lf 3359063) (lf 118209782161559) (lf 118209782161559)) (node (lf 3959840803) (lf 16644833376) (lf 3959840803) (lf 3959840803)) (lf 1679557) (lf 13429720636300764741676)) (node (node (lf 4228128799) (lf 10201636888) (lf 4228128799) (lf 4228128799)) (lf 1531963) (lf 14564368533) (lf 9445818464106941382832)) (node (node (lf 125905692598437) (lf 15302008932) (lf 125905692598437) (lf 125905692598437)) (lf 105015911309487) (lf 16980287693) (lf 1157561459784024256))))) (node (node (node (node (node (lf 286739) (lf 3227907) (lf 286739) (lf 286739)) (node (lf 8412526040113556504708) (lf 16107044881) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 864796144030826654) (lf 1135026967093543068)) (node (node (lf 1695903) (lf 3522861) (lf 1695903) (lf 1695903)) (node (lf 11879686309) (lf 109963645616186) (lf 11879686309) (lf 11879686309)) (lf 127007083520195) (lf 131407143297191)) (node (node (lf 1253401) (lf 3359067) (lf 1253401) (lf 1253401)) (node (lf 33538930286613) (lf 16644866148) (lf 33538930286613) (lf 33538930286613)) (lf 5436465223) (lf 132507057873069)) (node (node (lf 4228112407) (lf 12482723845) (lf 4228112407) (lf 4228112407)) (lf 94905178124558541550665754) (lf 52232641470487) (lf 958515))) (node (node (node (lf 565253) (lf 3293453) (lf 565253) (lf 565253)) (node (lf 8486322024707295297670) (lf 125354526933016) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 141300197728417) (lf 6376054815)) (node (node (lf 5570207763) (lf 3506487) (lf 5570207763) (lf 5570207763)) (node (lf 7449600047) (lf 125357211287616) (lf 7449600047) (lf 7449600047)) (lf 128106595147973) (lf 136904835915977)) (node (node (lf 7969714099905612644488) (lf 3506533) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1499191) (lf 16040714443) (lf 9298240007368015970476)) (node (node (lf 53328528777241) (lf 16107217008) (lf 53328528777241) (lf 53328528777241)) (lf 33539064504349) (lf 119311441764505) (lf 1761463))) (node (node (node (lf 79791760533807327459983364) (lf 3277079) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1400875) (lf 15436415016) (lf 1400875) (lf 1400875)) (lf 13356277955) (lf 12987084341976450596896)) (node (node (lf 86321931657363) (lf 3195205) (lf 86321931657363) (lf 86321931657363)) (node (lf 62125695688745) (lf 119860995244116) (lf 62125695688745) (lf 62125695688745)) (lf 58829979639883) (lf 61030211084387)) (node (node (lf 102815008776339) (lf 3482023) (lf 102815008776339) (lf 102815008776339)) (lf 35737953558553) (lf 132505178595529) (lf 131407411994831)) (node (node (lf 6644080675) (lf 1884295) (lf 6644080675) (lf 6644080675)) (lf 139101174472885) (lf 8265118743802991411352) (lf 17249050813))) (node (node (node (lf 918828892453732484) (lf 3522851) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1053937981860438178) (lf 16644472884) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 125908377182403) (lf 64328745951333)) (node (node (lf 47832447000599) (lf 3457359) (lf 47832447000599) (lf 47832447000599)) (node (lf 7084346957107568115856) (lf 123159932829786) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 5436448837) (lf 1071986469458493610)) (node (node (lf 10537361557) (lf 3408255) (lf 10537361557) (lf 10537361557)) (lf 136902151184565) (lf 6107586579) (lf 141303419347177)) (node (node (lf 55528894308389) (lf 12885426193) (lf 55528894308389) (lf 55528894308389)) (lf 4362592287) (lf 15101288605) (lf 141304224751857)))) (node (node (node (node (lf 1597573) (lf 3350935) (lf 1597573) (lf 1597573)) (node (lf 30239724216359) (lf 2064401) (lf 30239724216359) (lf 30239724216359)) (lf 96718788228421268288241712) (lf 53332690034767)) (node (node (lf 139273) (lf 3244337) (lf 139273) (lf 139273)) (node (lf 15906218149) (lf 123157785346106) (lf 15906218149) (lf 15906218149)) (lf 118211393151171) (lf 62129454227529)) (node (node (lf 84628054252196339615170568) (lf 3277151) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 93091568025198314593337364) (lf 2031846) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 6375989323) (lf 139104127639757)) (node (node (lf 12819112095) (lf 14227767301) (lf 12819112095) (lf 12819112095)) (lf 105016045559979) (lf 999917878962077846) (lf 811091))) (node (node (node (lf 1613957) (lf 3244303) (lf 1613957) (lf 1613957)) (node (lf 57728185999397) (lf 16644243480) (lf 57728185999397) (lf 57728185999397)) (lf 9445602264933595545776) (lf 123710025195679)) (node (node (lf 10403094675) (lf 3440955) (lf 10403094675) (lf 10403094675)) (node (lf 12819243183) (lf 16644571200) (lf 12819243183) (lf 12819243183)) (lf 128107668906181) (lf 132506789388457)) (node (node (lf 7969822190145161560200) (lf 3391851) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 11437233557518980268054) (lf 8781650092566125297862) (lf 7584211051)) (node (node (lf 87046200935750735069642768) (lf 1187975) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 11658630518499183001628) (lf 119311441666201) (lf 16712016057))) (node (node (node (lf 7379382255801213173892) (lf 3162395) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 58827831894059) (lf 100067638165556) (lf 58827831894059) (lf 58827831894059)) (lf 1613893) (lf 15101272273)) (node (node (lf 117110136283283) (lf 3211591) (lf 117110136283283) (lf 117110136283283)) (node (lf 62126769446957) (lf 128657088397396) (lf 62126769446957) (lf 62126769446957)) (lf 129206375243971) (lf 59930565173291)) (node (node (lf 981871590655615122) (lf 3391859) (lf 981871590655615122) (lf 981871590655615122)) (lf 31339638497305) (lf 132506252353737) (lf 1080995317645164718)) (node (node (lf 3422904355) (lf 2031751) (lf 3422904355) (lf 3422904355)) (lf 139100905971869) (lf 12765696389844703002698) (lf 1720445434587889758))) (node (node (node (lf 253959) (lf 3211559) (lf 253959) (lf 253959)) (node (lf 3020251173) (lf 109963377180726) (lf 3020251173) (lf 3020251173)) (lf 125908377247941) (lf 107598382910851810972958756)) (node (node (lf 84022336846697872777953286) (lf 3342673) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3691421747) (lf 131956025983066) (lf 3691421747) (lf 3691421747)) (lf 14027432139) (lf 62129722712165)) (node (node (lf 1319069) (lf 3539327) (lf 1319069) (lf 1319069)) (lf 106115288604825) (lf 12544308436063486623812) (lf 141303419314385)) (node (node (lf 95119098552483) (lf 14362001425) (lf 95119098552483) (lf 95119098552483)) (lf 4228309039) (lf 16980336845) (lf 141304224686273)))) (node (node (node (node (lf 1335443) (lf 3547567) (lf 1335443) (lf 1335443)) (node (lf 96218610196643) (lf 100065759117336) (lf 96218610196643) (lf 96218610196643)) (lf 96718788228420168508112928) (lf 6510338135)) (node (node (lf 1187977) (lf 3424565) (lf 1187977) (lf 1187977)) (node (lf 3288719403) (lf 131953878499386) (lf 3288719403) (lf 3288719403)) (lf 1646665) (lf 1621353596925313064)) (node (node (lf 119307280507029) (lf 3440993) (lf 119307280507029) (lf 119307280507029)) (node (lf 103916265447573) (lf 16913350762) (lf 103916265447573) (lf 103916265447573)) (lf 7449862223) (lf 132507057823917)) (node (node (lf 14966579355) (lf 14630469637) (lf 14966579355) (lf 14966579355)) (lf 855787295844155546) (lf 48934106603545) (lf 7852564565))) (node (node (node (lf 581639) (lf 3178773) (lf 581639) (lf 581639)) (node (lf 89464347826477860678565896) (lf 102265856147496) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 9445602263833815416992) (lf 1008928926708973726)) (node (node (lf 29138736029715) (lf 3350935) (lf 29138736029715) (lf 29138736029715)) (node (lf 16040452267) (lf 123158724870216) (lf 16040452267) (lf 16040452267)) (lf 7969930299079227113608) (lf 136905372803273)) (node (node (lf 50031738724379) (lf 3309933) (lf 50031738724379) (lf 50031738724379)) (lf 105015642742935) (lf 53331750395977) (lf 7449960527)) (node (node (lf 123708011454621) (lf 12482723847) (lf 123708011454621) (lf 123708011454621)) (lf 139101174472891) (lf 136903762026697) (lf 1007723))) (node (node (node (lf 630801) (lf 3326235) (lf 630801) (lf 630801)) (node (lf 102816082665643) (lf 116560312827956) (lf 102816082665643) (lf 102816082665643)) (lf 55530505183301) (lf 6778806339)) (node (node (lf 117110136348821) (lf 3424585) (lf 117110136348821) (lf 117110136348821)) (node (lf 91882494649641645356941328) (lf 119861129461846) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 129207314768067) (lf 109412288176133265261609034)) (node (node (lf 2214830107) (lf 3539315) (lf 2214830107) (lf 2214830107)) (lf 101717107974297) (lf 5839167571) (lf 62129856716849)) (node (node (lf 11476983971) (lf 10201735192) (lf 11476983971) (lf 11476983971)) (lf 35738356244535) (lf 104576584825607806998102042) (lf 1720445433782452286))) (node (node (node (lf 9961593105864873607174) (lf 3408169) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 7315267629) (lf 123157516910646) (lf 7315267629) (lf 7315267629)) (lf 8412670172896167501956) (lf 130307766132933)) (node (node (lf 118207768879251) (lf 3473749) (lf 118207768879251) (lf 118207768879251)) (node (lf 3959873587) (lf 15436873824) (lf 3959873587) (lf 3959873587)) (lf 14027432133) (lf 59930565189677)) (node (node (lf 1302559) (lf 1089553) (lf 1302559) (lf 1302559)) (lf 7084382990303170461848) (lf 12544308434414017740820) (lf 9445818464107210014896)) (node (node (lf 125905692565667) (lf 15033171985) (lf 125905692565667) (lf 125905692565667)) (lf 106115691405471) (lf 15101239453) (lf 141303956119745)))) (node (node (node (node (lf 1089541) (lf 3178765) (lf 1089541) (lf 1089541)) (node (lf 127005338443943) (lf 116558433779736) (lf 127005338443943) (lf 127005338443943)) (lf 141300197744801) (lf 6376087639)) (node (node (lf 1204243) (lf 3359031) (lf 1204243) (lf 1204243)) (node (lf 4228243499) (lf 116561118134336) (lf 4228243499) (lf 4228243499)) (lf 48933703852101) (lf 128108608659625)) (node (node (lf 101715094446217) (lf 3375461) (lf 101715094446217) (lf 101715094446217)) (lf 103366442524820) (lf 14966989007) (lf 139104127590573)) (node (node (lf 8191210140627843104918) (lf 1884165) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 35738222026805) (lf 53332287332425) (lf 2040023))) (node (node (node (lf 1630343) (lf 3326229) (lf 1630343) (lf 1630343)) (node (lf 8560081976655523119240) (lf 117659019165736) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 6644342851) (lf 1843297)) (node (node (lf 46732801155093) (lf 3506497) (lf 46732801155093) (lf 46732801155093)) (node (lf 8781505959783715651750) (lf 131954818023496) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 8560262142083443753096) (lf 9150666052579048063176)) (node (node (lf 10404368998033204142098) (lf 3375473) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 35737953558581) (lf 101553310987325458780586000) (lf 132507192090831)) (node (node (lf 8265006124671624773776) (lf 14630469639) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 139100906021037) (lf 123709622395033) (lf 8255266875))) (node (node (node (lf 1417349) (lf 3178785) (lf 1417349) (lf 1417349)) (node (lf 129205167038635) (lf 125356405981236) (lf 129205167038635) (lf 129205167038635)) (lf 112713432342723) (lf 1876069)) (node (node (lf 1237015) (lf 3260747) (lf 1237015) (lf 1237015)) (node (lf 106114751766697) (lf 128657222615126) (lf 106114751766697) (lf 106114751766697)) (lf 1679437) (lf 109412288167125515646877738)) (node (node (lf 4093911069) (lf 3219847) (lf 4093911069) (lf 4093911069)) (lf 136902151184567) (lf 6107619411) (lf 111225898279995991730552880)) (node (node (lf 55528088969251) (lf 12214255633) (lf 55528088969251) (lf 55528088969251)) (lf 35738356211759) (lf 122060489179290) (lf 8657969217))) (node (node (node (lf 1302663) (lf 3162411) (lf 1302663) (lf 1302663)) (node (lf 11879686315) (lf 131953610063926) (lf 11879686315) (lf 11879686315)) (lf 12027628456416746422278) (lf 127558718357668)) (node (node (lf 100615985488019) (lf 3408215) (lf 100615985488019) (lf 100615985488019)) (node (lf 3959840787) (lf 16913268832) (lf 3959840787) (lf 3959840787)) (lf 15906480325) (lf 13429734148748914294828)) (node (node (lf 6375612447) (lf 12080021509) (lf 6375612447) (lf 6375612447)) (lf 34638710399019) (lf 14295802005) (lf 9445818463007429755056)) (node (node (lf 125906229469349) (lf 1884177) (lf 125906229469349) (lf 125906229469349)) (lf 105015911309471) (lf 16980287645) (lf 3162371))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3260675) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1368103) (lf 16107315312) (lf 1368103) (lf 1368103)) (lf 860289795624386718) (lf 1135030265628426396)) (node (node (lf 1695919) (lf 3457327) (lf 1695919) (lf 1695919)) (node (lf 12685025453) (lf 116560715481146) (lf 12685025453) (lf 12685025453)) (lf 118211393167559) (lf 15503777959)) (node (node (lf 18143619768341) (lf 3391835) (lf 18143619768341) (lf 18143619768341)) (node (lf 31339638464533) (lf 16913301604) (lf 31339638464533) (lf 31339638464533)) (lf 6376005711) (lf 139104127639781)) (node (node (lf 6375858207) (lf 12885426181) (lf 6375858207) (lf 6375858207)) (lf 94905178124558541550600218) (lf 12617996333166656897094) (lf 1007715))) (node (node (node (lf 1122437) (lf 3326221) (lf 1122437) (lf 1122437)) (node (lf 1384489) (lf 15436283928) (lf 1384489) (lf 1384489)) (lf 141300197695665) (lf 105784551419033653416149022)) (node (node (lf 1812127763) (lf 3522871) (lf 1812127763) (lf 1812127763)) (node (lf 91277957943850287122169894) (lf 15436611648) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 119311039013061) (lf 128108608430249)) (node (node (lf 7969822190145161576596) (lf 3539301) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 34638441930775) (lf 14966972615) (lf 9298226494919463764140)) (node (node (lf 53330676293661) (lf 2031621) (lf 53330676293661) (lf 53330676293661)) (lf 35738221977645) (lf 136904298930391) (lf 136354878636214))) (node (node (node (lf 79791760605864921497911300) (lf 3424537) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 32438613270563) (lf 128654135607336) (lf 32438613270563) (lf 32438613270563)) (lf 13624713411) (lf 106390194929471083827036192)) (node (node (lf 99516071190675) (lf 3227973) (lf 99516071190675) (lf 99516071190675)) (node (lf 62126769446959) (lf 123159530176596) (lf 62126769446959) (lf 62126769446959)) (lf 58829979607107) (lf 61030211084363)) (node (node (lf 120409073901723) (lf 3506545) (lf 120409073901723) (lf 120409073901723)) (lf 31339772715033) (lf 132506252353743) (lf 131407411994799)) (node (node (lf 2886000675) (lf 15704342535) (lf 2886000675) (lf 2886000675)) (lf 139101174472877) (lf 1794139) (lf 16980484285))) (node (node (node (lf 253969) (lf 3178789) (lf 253969) (lf 253969)) (node (lf 1053944579064422562) (lf 16912908340) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 117111747322053) (lf 59930162274341)) (node (node (lf 30238650327059) (lf 3178833) (lf 30238650327059) (lf 30238650327059)) (node (lf 8855234388183685070992) (lf 125358956118106) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 7315529805) (lf 129758144315562)) (node (node (lf 12684861595) (lf 3441023) (lf 12684861595) (lf 12684861595)) (lf 101716973658265) (lf 1744981) (lf 132507057856689)) (node (node (lf 55528894341157) (lf 12886089792) (lf 55528894341157) (lf 55528894341157)) (lf 4228341815) (lf 14698586317) (lf 141304224751841)))) (node (node (node (node (lf 1204359) (lf 3449251) (lf 1204359) (lf 1204359)) (node (lf 30239724199971) (lf 2064529) (lf 30239724199971) (lf 30239724199971)) (lf 96718788228421268288241696) (lf 6510338139)) (node (node (lf 270353) (lf 3309873) (lf 270353) (lf 270353)) (node (lf 15906349229) (lf 125356808634426) (lf 15906349229) (lf 15906349229)) (lf 7896134315035445444742) (lf 62129454227497)) (node (node (lf 84628054252200188107194376) (lf 3318163) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 93091568007182266614972436) (lf 2064614) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 7449731147) (lf 139104127639725)) (node (node (lf 14966595743) (lf 14228168788) (lf 14966595743) (lf 14966595743)) (lf 105015911211163) (lf 1777753) (lf 811059))) (node (node (node (lf 73735) (lf 3260687) (lf 73735) (lf 73735)) (node (lf 89462576903014139050622984) (lf 16912678936) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 9445602264933595545760) (lf 122610245099727)) (node (node (lf 10403111059) (lf 3522875) (lf 10403111059) (lf 10403111059)) (node (lf 16040468655) (lf 16913006656) (lf 16040468655) (lf 16040468655)) (lf 128106595131529) (lf 136904835899593)) (node (node (lf 1269787) (lf 3441003) (lf 1269787) (lf 1269787)) (lf 11437260579116744491030) (lf 1712209) (lf 62129856929839)) (node (node (lf 106113677910169) (lf 10200743943) (lf 106113677910169) (lf 106113677910169)) (lf 106115557187765) (lf 136903762043033) (lf 16711884985))) (node (node (node (lf 7379454313395251101828) (lf 3195163) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 58827831861283) (lf 102266661453876) (lf 58827831861283) (lf 58827831861283)) (lf 46734143692867) (lf 15101206689)) (node (node (lf 99516339658901) (lf 3227975) (lf 99516339658901) (lf 99516339658901)) (node (lf 62126769446953) (lf 131955623329876) (lf 62126769446953) (lf 62126769446953)) (lf 129207314784459) (lf 59930564976683)) (node (node (lf 981886983952629915) (lf 3424627) (lf 981886983952629915) (lf 981886983952629915)) (lf 35737953443865) (lf 8265082710607389065360) (lf 1076488969238724782)) (node (node (lf 87650737709102135901454371) (lf 2064391) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 7084401006900703232156) (lf 12765696389844703002650) (lf 1720445434587889726))) (node (node (node (lf 385055) (lf 3227943) (lf 385055) (lf 385055)) (node (lf 4094009387) (lf 116560447045686) (lf 4094009387) (lf 4094009387)) (lf 7822338331541218279556) (lf 107598678058756990325784612)) (node (node (lf 84023517438318590189256710) (lf 3375445) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3959857203) (lf 16644784218) (lf 3959857203) (lf 3959857203)) (lf 13758980293) (lf 62129722712141)) (node (node (lf 12684861589) (lf 3178881) (lf 12684861589) (lf 12684861589)) (lf 136902151184553) (lf 12544182333624451366932) (lf 141303419314353)) (node (node (lf 99517145063587) (lf 14362484822) (lf 99517145063587) (lf 99517145063587)) (lf 4228309023) (lf 16980336797) (lf 141304224555201)))) (node (node (node (node (lf 1597587) (lf 3383707) (lf 1597587) (lf 1597587)) (node (lf 100616656707747) (lf 102264782405656) (lf 100616656707747) (lf 100616656707747)) (lf 106115691389105) (lf 53332690001951)) (node (node (lf 1319057) (lf 3473717) (lf 1319057) (lf 1319057)) (node (lf 3288719399) (lf 16644522042) (lf 3288719399) (lf 3288719399)) (lf 44535120453701) (lf 132506789404901)) (node (node (lf 101715094462601) (lf 3490145) (lf 101715094462601) (lf 101715094462601)) (node (lf 101716973625493) (lf 16644964464) (lf 101716973625493) (lf 101716973625493)) (lf 100949364644900102929465414) (lf 139104396091597)) (node (node (lf 12819095703) (lf 14630821978) (lf 12819095703) (lf 12819095703)) (lf 103366643761306) (lf 53332287348809) (lf 7852564533))) (node (node (node (lf 1122439) (lf 3195157) (lf 1122439) (lf 1122439)) (node (lf 101716168335497) (lf 105564391079976) (lf 101716168335497) (lf 101716168335497)) (lf 1597507) (lf 1008928926708908190)) (node (node (lf 46731190509587) (lf 3375425) (lf 46731190509587) (lf 46731190509587)) (node (lf 12819226791) (lf 125357748158536) (lf 12819226791) (lf 12819226791)) (lf 8560226109437932765320) (lf 136905372803241)) (node (node (lf 50031738740763) (lf 3342701) (lf 50031738740763) (lf 50031738740763)) (lf 12819292311) (lf 62127843418185) (lf 7449960495)) (node (node (lf 123708011454617) (lf 12885426183) (lf 123708011454617) (lf 123708011454617)) (lf 103916399665325) (lf 119311307448473) (lf 1007707))) (node (node (node (lf 368669) (lf 3391773) (lf 368669) (lf 368669)) (node (lf 129204361732267) (lf 117659824472116) (lf 129204361732267) (lf 129204361732267)) (lf 55531042054213) (lf 6778806307)) (node (node (lf 7822122132367603810436) (lf 3490121) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 97318524526761) (lf 123159664394326) (lf 97318524526761) (lf 97318524526761)) (lf 981897982156300482) (lf 109412288176133265261609002)) (node (node (lf 1946378261) (lf 3252619) (lf 1946378261) (lf 1946378261)) (lf 136901614297269) (lf 6107603027) (lf 111225898279995991999184976)) (node (node (lf 93469629776035) (lf 11274616849) (lf 93469629776035) (lf 93469629776035)) (lf 35738356244527) (lf 14967070923) (lf 1720442135247568958))) (node (node (node (lf 1302673) (lf 3424553) (lf 1302673) (lf 1302673)) (node (lf 7315234853) (lf 125356540198966) (lf 7315234853) (lf 7315234853)) (lf 1630279) (lf 128108474179749)) (node (node (lf 100615985504407) (lf 3490133) (lf 100615985504407) (lf 100615985504407)) (node (lf 3691405347) (lf 128657893703776) (lf 3691405347) (lf 3691405347)) (lf 1712333) (lf 62129722662989)) (node (node (lf 2214846491) (lf 1187973) (lf 2214846491) (lf 2214846491)) (lf 9150449853405433594024) (lf 12544308436063486509076) (lf 8892402629997261095088)) (node (node (lf 125906229436579) (lf 15033573472) (lf 125906229436579) (lf 125906229436579)) (lf 106115691372719) (lf 16980385997) (lf 141303419248833)))) (node (node (node (node (lf 73733) (lf 3195149) (lf 73733) (lf 73733)) (node (lf 127005875314855) (lf 117657945423896) (lf 127005875314855) (lf 127005875314855)) (lf 106115557171377) (lf 6376087631)) (node (node (lf 1543675923) (lf 3408183) (lf 1543675923) (lf 1543675923)) (node (lf 7449468971) (lf 117660629778496) (lf 7449468971) (lf 7449468971)) (lf 57730333810761) (lf 136905372803303)) (node (node (lf 119309428007061) (lf 3391845) (lf 119309428007061) (lf 119309428007061)) (lf 101167217803412) (lf 16040730831) (lf 9298240007368016167116)) (node (node (lf 1318945) (lf 1884293) (lf 1318945) (lf 1318945)) (lf 35738222026797) (lf 53332287332377) (lf 2039991))) (node (node (node (lf 1122313) (lf 3162391) (lf 1122313) (lf 1122313)) (node (lf 8560118005452542083208) (lf 119858042454056) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 5033746499) (lf 53332689952801)) (node (node (lf 46732801187861) (lf 3522881) (lf 46732801187861) (lf 46732801187861)) (node (lf 1450033) (lf 16644636744) (lf 1450033) (lf 1450033)) (lf 1663051) (lf 8855486620552901755048)) (node (node (lf 10404369013426501148690) (lf 3408241) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 31339772813353) (lf 101553901283135817486237712) (lf 132507192090799)) (node (node (lf 8265006124671490523280) (lf 15033171975) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 139100906021021) (lf 136904298930329) (lf 8255135803))) (node (node (node (lf 1417373) (lf 3211553) (lf 1417373) (lf 1417373)) (node (lf 129205167055019) (lf 15436513332) (lf 129205167055019) (lf 129205167055019)) (lf 117111478853827) (lf 57731139264581)) (node (node (lf 30238247673875) (lf 3293515) (lf 30238247673875) (lf 30238247673875)) (node (lf 132503030833321) (lf 131955757547606) (lf 132503030833321) (lf 132503030833321)) (lf 5436448843) (lf 109412288176132714901618730)) (node (node (lf 4093878293) (lf 3416479) (lf 4093878293) (lf 4093878293)) (lf 136901614297241) (lf 5839151171) (lf 111225898279994892218925104)) (node (node (lf 55528894275619) (lf 12215001142) (lf 55528894275619) (lf 55528894275619)) (lf 35738356211743) (lf 15101288661) (lf 8657838145))) (node (node (node (lf 1433735) (lf 3195179) (lf 1433735) (lf 1433735)) (node (lf 11611234469) (lf 16644489270) (lf 11611234469) (lf 11611234469)) (lf 12027664488512300269574) (lf 129757741613220)) (node (node (lf 118208171532435) (lf 3424599) (lf 118208171532435) (lf 118208171532435)) (node (lf 1482805) (lf 15436906596) (lf 1482805) (lf 1482805)) (lf 1941709) (lf 132507057873125)) (node (node (lf 2080595991) (lf 12080685108) (lf 2080595991) (lf 2080595991)) (lf 34638710399003) (lf 118761551593620) (lf 1007733)) (node (node (lf 125906229502117) (lf 1884305) (lf 125906229502117) (lf 125906229502117)) (lf 864796144299327662) (lf 1135030266031145164) (lf 3187075))))) (node (node (node (node (node (lf 1204357) (lf 3293443) (lf 1204357) (lf 1204357)) (node (lf 25841275035683) (lf 2031633) (lf 25841275035683) (lf 25841275035683)) (lf 1581121) (lf 1826911)) (node (node (lf 927837191354318982) (lf 3522863) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 15906250925) (lf 117660227125306) (lf 15906250925) (lf 15906250925)) (lf 127007486189767) (lf 1071984270166769830)) (node (node (lf 48929945346069) (lf 3440987) (lf 48929945346069) (lf 48929945346069)) (node (lf 93089501971846011145191444) (lf 15705358442) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 7449747535) (lf 130307900350669)) (node (node (lf 10805829787) (lf 12885991488) (lf 10805829787) (lf 10805829787)) (lf 94905178115550791936065562) (lf 12617996333166656897046) (lf 1007699))) (node (node (node (lf 1220741) (lf 3162383) (lf 1220741) (lf 1220741)) (node (lf 26940786663461) (lf 128653061865496) (lf 26940786663461) (lf 26940786663461)) (lf 141300197630113) (lf 123710025195735)) (node (node (lf 3422740499) (lf 3359035) (lf 3422740499) (lf 3422740499)) (node (lf 11879702699) (lf 128655746220096) (lf 11879702699) (lf 11879702699)) (lf 128107132035269) (lf 136905372803301)) (node (node (lf 7969822186296669536392) (lf 3211625) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 11437260579666835947558) (lf 16040714439) (lf 9298240007367613317292)) (node (node (lf 53330676293657) (lf 2031749) (lf 53330676293657) (lf 53330676293657)) (lf 35738221977629) (lf 123709622509721) (lf 17249018089))) (node (node (node (lf 110512261243017) (lf 3490073) (lf 110512261243017) (lf 110512261243017)) (node (lf 58827831877675) (lf 131952670539816) (lf 58827831877675) (lf 58827831877675)) (lf 13624729795) (lf 12987084341976047943712)) (node (node (lf 117108257235091) (lf 3342661) (lf 117108257235091) (lf 117108257235091)) (node (lf 35737416605737) (lf 125358553464916) (lf 35737416605737) (lf 35737416605737)) (lf 12175256455500821782594) (lf 61030211084331)) (node (node (lf 120409073868947) (lf 3539313) (lf 120409073868947) (lf 120409073868947)) (lf 35737953542185) (lf 123709085556937) (lf 1080995317913796814)) (node (node (lf 3422871587) (lf 16107044871) (lf 3422871587) (lf 3422871587)) (lf 139101174472861) (lf 52232909905995) (lf 140754468831420))) (node (node (node (lf 385041) (lf 3227941) (lf 385041) (lf 385041)) (node (lf 1417261) (lf 102266795671606) (lf 1417261) (lf 1417261)) (lf 125907840344261) (lf 107598678076773038304280644)) (node (node (lf 47832446984211) (lf 3211601) (lf 47832446984211) (lf 47832446984211)) (node (lf 8855301943827497320592) (lf 15436824666) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 7315497029) (lf 130857655943338)) (node (node (lf 1286299) (lf 3473791) (lf 1286299) (lf 1286299)) (lf 136901614280873) (lf 46734814781461) (lf 141303419347153)) (node (node (lf 88253503491431971867082756) (lf 14227767313) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 4228341807) (lf 16980336853) (lf 141304224751809)))) (node (node (node (node (lf 1335431) (lf 3482023) (lf 1335431) (lf 1335431)) (node (lf 10846892702916925472774) (lf 92369177608216) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 96718788228421268288176160) (lf 53332690034719)) (node (node (lf 401425) (lf 3375413) (lf 401425) (lf 401425)) (node (lf 8707709976289488486564) (lf 15436562490) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 8486466157489772093574) (lf 57731139051561)) (node (node (lf 88520954929301) (lf 3375457) (lf 88520954929301) (lf 88520954929301)) (node (lf 93091568025196665124454420) (lf 131957099724906) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 6375989319) (lf 139104396091621)) (node (node (lf 10671579287) (lf 14362001413) (lf 10671579287) (lf 10671579287)) (lf 104466222637226) (lf 53332287348821) (lf 679987))) (node (node (node (lf 188423) (lf 3293455) (lf 188423) (lf 188423)) (node (lf 89464347826477860678582308) (lf 98967321215016) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 9445602264933595480224) (lf 122610245099679)) (node (node (lf 84672462880915) (lf 3277117) (lf 84672462880915) (lf 84672462880915)) (node (lf 11745452199) (lf 116561655005256) (lf 11745452199) (lf 11745452199)) (lf 119311039013001) (lf 136904835899561)) (node (node (lf 32437673631771) (lf 3457387) (lf 32437673631771) (lf 32437673631771)) (lf 105015777091735) (lf 62127843434569) (lf 7584211023)) (node (node (lf 106113677893785) (lf 12080021511) (lf 106113677893785) (lf 106113677893785)) (lf 106115557187757) (lf 123709622493385) (lf 141303956185273))) (node (node (node (lf 237585) (lf 3244315) (lf 237585) (lf 237585)) (node (lf 10994520702001000833058) (lf 105565196386356) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 55531042021443) (lf 9445746397715736690848)) (node (node (lf 117108525703317) (lf 3342663) (lf 117108525703317) (lf 117108525703317)) (node (lf 91880723694654925561987088) (lf 16644735060) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 129206509461699) (lf 61030076801099)) (node (node (lf 981886983818403986) (lf 3473779) (lf 981886983818403986) (lf 981886983818403986)) (lf 106115288719541) (lf 8855446076609906966672) (lf 1974385)) (node (node (lf 11208532131) (lf 2064519) (lf 11208532131) (lf 11208532131)) (lf 9298023808194401632412) (lf 12765696389844702937114) (lf 1720445434587758654))) (node (node (node (lf 647199) (lf 3309863) (lf 647199) (lf 647199)) (node (lf 3288703013) (lf 117659958689846) (lf 3288703013) (lf 3288703013)) (lf 8412634141899923931268) (lf 107598678076771388835266596)) (node (node (lf 84023517546408279781031942) (lf 3391829) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3557187619) (lf 16913219674) (lf 3557187619) (lf 3557187619)) (lf 1679563) (lf 62129722712109)) (node (node (lf 1286293) (lf 3211649) (lf 1286293) (lf 1286293)) (lf 136902151184537) (lf 12544308436063486623764) (lf 141303419117745)) (node (node (lf 125905424130211) (lf 14630469649) (lf 125905424130211) (lf 125905424130211)) (lf 106115691405495) (lf 15101239501) (lf 141303956250849)))) (node (node (node (node (lf 1597603) (lf 3178761) (lf 1597603) (lf 1597603)) (node (lf 127004935774371) (lf 105563317338136) (lf 127004935774371) (lf 127004935774371)) (lf 141300197744825) (lf 6510338127)) (node (node (lf 1450129) (lf 3506485) (lf 1450129) (lf 1450129)) (node (lf 4228259887) (lf 16912957498) (lf 4228259887) (lf 4228259887)) (lf 57729259987013) (lf 136904835916005)) (node (node (lf 88520954912905) (lf 3514795) (lf 88520954912905) (lf 88520954912905)) (node (lf 103915996881045) (lf 16913399920) (lf 103915996881045) (lf 103915996881045)) (lf 14027448523) (lf 139104396091565)) (node (node (lf 14966579351) (lf 15033475168) (lf 14966579351) (lf 14966579351)) (lf 104466155389082) (lf 53332287348761) (lf 7852433461))) (node (node (node (lf 1237127) (lf 3227925) (lf 1237127) (lf 1237127)) (node (lf 6789194545579406164104) (lf 109962437656616) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 4765294659) (lf 1008928926440472734)) (node (node (lf 46732801122323) (lf 3408193) (lf 46732801122323) (lf 46732801122323)) (node (lf 16040452263) (lf 15436677192) (lf 16040452263) (lf 16040452263)) (lf 8560262138234951729288) (lf 132506789159081)) (node (node (lf 50031738707987) (lf 3285391) (lf 50031738707987) (lf 50031738707987)) (lf 855785096552431766) (lf 62128917192781) (lf 13503521126143666798638)) (node (node (lf 7084274890716363292816) (lf 14227767303) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 103916399665309) (lf 136903762026649) (lf 1007675))) (node (node (node (lf 630813) (lf 3440925) (lf 630813) (lf 630813)) (node (lf 102815948431523) (lf 119858847760436) (lf 102815948431523) (lf 102815948431523)) (lf 55531042086981) (lf 7181459523)) (node (node (lf 7822230220957683957892) (lf 3195211) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 106114751783085) (lf 125358687682646) (lf 106114751783085) (lf 106114751783085)) (lf 1053955576194228418) (lf 109411845445267746617638954)) (node (node (lf 4093878299) (lf 3449251) (lf 4093878299) (lf 4093878299)) (lf 106115288719529) (lf 5704933443) (lf 111225898279995991999184944)) (node (node (lf 1351717) (lf 12080021521) (lf 1351717) (lf 1351717)) (lf 35738356244511) (lf 14967070875) (lf 2105473))) (node (node (node (lf 1433745) (lf 3457321) (lf 1433745) (lf 1433745)) (node (lf 7315365933) (lf 15436529718) (lf 7315365933) (lf 7315365933)) (lf 47833655337027) (lf 129757943210180)) (node (node (lf 118208171548823) (lf 3539285) (lf 118208171548823) (lf 118208171548823)) (node (lf 3691405331) (lf 131956428636256) (lf 3691405331) (lf 3691405331)) (lf 15906513101) (lf 62129722662957)) (node (node (lf 2214846487) (lf 10200743941) (lf 2214846487) (lf 2214846487)) (lf 9150449853405433495704) (lf 14564368581) (lf 9445818464107209818288)) (node (node (lf 99517413531813) (lf 15301640209) (lf 99517413531813) (lf 99517413531813)) (lf 106115691372703) (lf 16980385949) (lf 1157563659344281824)))) (node (node (node (node (lf 172037) (lf 3244301) (lf 172037) (lf 172037)) (node (lf 8486322021408760414342) (lf 119856968712216) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 141300197728441) (lf 6376087583)) (node (node (lf 1812111379) (lf 3424567) (lf 1812111379) (lf 1812111379)) (node (lf 4228243495) (lf 119859653066816) (lf 4228243495) (lf 4228243495)) (lf 99135754527527676485877828) (lf 132506789404873)) (node (node (lf 101715631349897) (lf 3424613) (lf 101715631349897) (lf 101715631349897)) (lf 103366241058964) (lf 13893198023) (lf 9298240007368016167084)) (node (node (lf 53328528793625) (lf 15704563818) (lf 53328528793625) (lf 53328528793625)) (lf 35738222026781) (lf 48933972287513) (lf 1892567))) (node (node (node (lf 40134926082057) (lf 3211543) (lf 40134926082057) (lf 40134926082057)) (node (lf 8560118009301034123400) (lf 123156577386536) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 6644359235) (lf 12987084341976450662480)) (node (node (lf 83417800140907063963435012) (lf 3547567) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 26941189365801) (lf 16913072200) (lf 26941189365801) (lf 26941189365801)) (lf 58829979623499) (lf 9150666052579047833768)) (node (node (lf 120407194837147) (lf 3441009) (lf 120407194837147) (lf 120407194837147)) (lf 31339772813337) (lf 114912858317001) (lf 132507192058063)) (node (node (lf 2617548835) (lf 15301640199) (lf 2617548835) (lf 2617548835)) (lf 106115557138605) (lf 136903761928345) (lf 17249050861))) (node (node (node (lf 1679517) (lf 3277089) (lf 1679517) (lf 1679517)) (node (lf 129205167022243) (lf 128654940913716) (lf 129205167022243) (lf 129205167022243)) (lf 125907571876035) (lf 59930162520133)) (node (node (lf 47830433718291) (lf 3342667) (lf 47830433718291) (lf 47830433718291)) (node (lf 132504104607917) (lf 16644751446) (lf 132504104607917) (lf 132504104607917)) (lf 5167996997) (lf 130857723322570)) (node (node (lf 10478020867438799962132) (lf 3359103) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 106115288703145) (lf 5839151123) (lf 132507192107185)) (node (node (lf 29140078370853) (lf 12482723857) (lf 29140078370853) (lf 29140078370853)) (lf 4362592311) (lf 15101288653) (lf 70926084087873))) (node (node (node (lf 1695879) (lf 3260715) (lf 1695879) (lf 1695879)) (node (lf 12684992683) (lf 16912924726) (lf 12684992683) (lf 12684992683)) (lf 113812943986883) (lf 1062977070777794724)) (node (node (lf 7896026205551489900678) (lf 3490135) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 31339638579221) (lf 128658162139236) (lf 31339638579221) (lf 31339638579221)) (lf 1695823) (lf 139104396091627)) (node (node (lf 4228112411) (lf 12214255621) (lf 4228112411) (lf 4228112411)) (lf 34638576115739) (lf 1761367) (lf 958563)) (node (node (lf 6641602578041397330052) (lf 15704342545) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 864796144299327646) (lf 1008926177527169180) (lf 3195139))))))
set_option maxRecDepth 524288 in
private def p2223028 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x320e1f68c818c461f3a63fcc3d165131f651f8af715160b341ec840a891b123428c85270ee931ee2fd85f900c531e62fa85f700c5184630886450a06161263bc05f00c20f3263ac58f18212d465a88c73805619ea5f7c5550b362fba4a5c94b0f2131c60f78678972b00e45ca4c6f804e00ac2be4c6d950a2a0c5458a891827166c2aa8c1298d70bb41758a6698d31e5c3ca8ac698cf272c0434c658ca22c1a413c959104d318e22284d698371e4460d858498c301cc075882d126e210a62fc2ed061124862b589210cd923c64ab88f0923f255c48f484592ae211262ec2cd0821234e4ab88d2914b22fc4524c5b8f661f32606c36b0851278604b809507a227846068430985f1ca461789fc93c3025c04a89e0984f16546134c598e5630f460749419286250224fc539093d315e3d387c698ab1e643a54c5389aa1b925b8c1fb0d3619ea47ac8f516e20c2a628c3d90f99313e3758c4a97672ecc3e54c4d81c60d0c60b83df183a0ca2625c6510cd1312634d8676905720ac0394c478d2a19da622ca090f3227f2621cb970c81245648b8914981300540a38c089883069c60b8641187f2ebc4874c3d8eaa257e4af8961127530ee04a809301f20d740944c3985d60c2261bc12d0b9930d61cc86e90f8d30ce065831e98630dd40688376985f026404b87e30d3a1de2607c7b3181d2d8e5b18072985b1674615c1a70c8130a62cd8c278a7218fa03ac0750f362822612c7db07be2ed4611c3271843259444fc957113d28363c981e306122db45ac407981f20d64094407580f201d45064c1f82b2190260ec8ff122e228a60dc8fb12ba252a506c6370c7217845064bb19762302a60cc79717e5305e0718586902b23b4071881511f2161a60ac2cd0ead304e22a856a9823154c2b54c0f8e561f2a5dbc7dd176d2e8632886eb0e561f645d08668981b0d6c4ee4c0b8aa615ba604c4d70bb52df61ec8b7c917b1e6c4f64813902622f203bc097012a01dc03a8431180f1e742024c0585e60ca2601c5390ea930063ef85390eb927861e883e5085e0ecc4f04bff87be0ca25fec475096a170a3ffc95b0ffd2fee0d28b39967201ca5fcc2eb06512fde0d083dd082102e605c830a9037206c02c4bf583c62d625f9c5530ffb02ec2b747fb8ffa1fea5f8c0bb06152fbe33389210ad52fb6123824d0b9a172c0998137098a12fc5994beb96da19a23e8c7db07b21f425f4c44509da11c25f3c7eb17ca17e45bc4be58f8e17ec3384be38ca22c2c39c8b10843b0d5c10e823e96f30f1c5bc44f789ee13cc33b4be18bea2e0c3e385f716f12f7e27784d497bb13f403185f70e492f6e27c846c97b32bc42d28ad697972f2c55985a515612f2e2d485b915a9290627c8470946f2f2c5208a370d1a2ad2520c6910d1629025ebc095013227b44fa85a50c9d2f2e5e58b0097ab2f345e9c71b167d2f4633d8998979f2f3438b8b3e979b1f1c1e28b3e97972aec3478a4692532adc3478a428b8f205449489490da6171c3c84bc986d606d40944bc787860c6a5e2c16b0ce12f0e3da8bb497831dec1568770977f084c11e4bbd87ca2e6a5ddc28900c52ee63df8676975b2eb44d24bb78c262ed61ef87ce97672d942c248fd92ae23f25d8cb410b092ebe4b088f8975b1e644cd4bab833a04a25d4c1fb174f1aac33c483d907a256442d45078a0a141a5d2c57b063d2dee1af8b7a90630eb418c480b80e6202c4184ba1973e1f2a406c80d0ad923be477895d122125fe4bf8ba113492e8e388806290f3204c43c4ba18f36263a43ac95710e92e7e436891a973b11a433b4b918e2a1dea338c715172119ae335877f0ce12e6e30987ce92ff038c4bf879d13492e663e58b9790da243a5cac2b5010d20364788647101a244a59ecb3d12bd2e4e44888b68a0f141c3e5489192ba224248ec95d12392e4638b8062908f245c423489b91362e3e4b088b49097256442545758d3a266a289c7cf0a261f322b6c56d0f0215d2414c073027620a4426c95b10992e361d983909717161428887ca97131cbc3e54b8787860d3c2164b8587720e4243bc023003e154c2b8480f901e21da5c1c71b00c52e06436888e96c3008c00f8b6096ff2cbc4474b7d8c1a1f3a5bdc2e108652266409889896f30f140314811902223d25bbc571124324844a188f296eb0c345b9c8f516e3245c44b4b6f92ba23ba5b6cb45112921b64b0895e862325544364307860e1e0c1884b6b8702229e40a88a691ab204446a4b698e0a1f1a5b3c7d516cb23f44ab896496c720ac466c95511992d862aa857096bf0f0c3e34b5d90a221fe49b887e96b713e40314b598f2611543364b5781a20da43e1831a96ab0efc0314b538cf619e427d871300c52d4633d867909f611b25a7c6510dd61b525a6c96112512d2e32886dc9693094c1c94b25964a00125a3c0b10add2d1640789209687038c1944b41967a23e259fc5eb0bda018a400c801016e1ffc0024b3d902a23b259dc67d0cee1abc0ff4b31800a079459844f18dc21b9c14684f100c52ce6414881d80b2200440e4b378ffa02dc3fdc7fb00092cd626986e496670014598c0590ff6256440d4b2f92c2226a596c70d0e16018a595c3ad07212ca61f287cc964f11545594b2580e61ffc4ad8828964720a40394b21888a1b7a58fc0d10af92c760fd867a96372b3c56f858f15f1) (ReplayFast.packedGroup 6 0x78c3e787cb07d20f9c679834b0a0e244c48888f111fa218445f856f0b0a194c32a85cd013e144459245078aaa18fc32085071042217c0d4815302b217342b788f1120d33ce3e78cfb1226244444988bf19e6317a67dc7cf07ce0fa4176863f0c82141c0ce8b23085a235c1cc8b7918be136c44788ad10b2172c329865109912e061ec894917021f3a67cc84d164533de46b84c899eb156c2c34cf386fa17324a4c39b129133c63db87b5151133be3db89c299db33b4571861b15a933b6306861315a533ae179832699d3146c29284b8991b097c646419f934a2be44e48a07162a28ac320863f0346067c66ac5370a622ce2069c0d307820c6a653ca7d12ea2a52642c25f198a1b82639ccc50dbd148604285210dce245c13040ff832e03fa5f0c1a70c85273e29284909387273c4e14b8d87b20f9453449cf8f9e25d464249cb92ea29ec6078a7893872a045da8a669357194433349a9805231ca4bac3e50f9d18ce04086368c6318cc041863092c301fc03d863692bb1d843b186de92b72be451585a11579024e3468b02809b024c02648a1839a22824acc95914620d0c5074959869a0d045094957934e28240314955943e038c538495382de15f24a7c0750bca253a4a6c0131299254657c8adf0b2e28aa486c1d11219253e2ea85e9122e018a4a6c0cb12970c7418d828904012526176834703c60c224a1c3d30682102a49bc4d30891245e36f82810dcd243613e81fe83cf0bac0f349098fd63352482c7ed17c100664d4801891ff269c47f48e3933a238a481c3ef171922ce4ba88b2806b009401a40978052329a043c2a7012d0136012804c80930094024404b804a012a021c08b008501060458040808b022c0224043805a010a020c02d00810116016804480230044043400f801e021a006c00d010d00664e7801891ff272c00c48e393860062459c9ab003101f603e801880f701ec00c403b8076006201cc039003100d601a801880ff01fc00c4037806e006202cc8b300b100164598004907722cc41d48539166214a039c90d00e5201e486880691bb243446e4821926e2082404c9371011201649b880491b724dc46d480392aa200a433c95510cd21064aa8840906f255441b48d792b6235a43ec95b10f920d64ad883490f7256443d486992b221a2430c95710c123864ae894a82bf25740af48bf92ba2412454c95d115121664b08858915b25844814855917e215213cc8bf04f120be45f882e905b22fc4164887917e22b2424c8bf1091221648b89089107245c47f451592861452152c943054907364a181cc8f23254c3c8486392a21e42430c94d0f2121664a4879090af253c3c8451591c61452274c8e109d10a9644282a490ab221c1524279910609e20e6c861039920be43181cc82bf21540af482d90b2057a412c85702bd01ce4178072904320b40394059904a016240fc81f00b120264108058800b20240024807900e0012402c8050009200e401800499cf13f403141e78f06079a5f6c7bb17d92e863d98ba0941b1a3c50649218f2624825e2c0951789123601d848c979f1fac5e747d18f6e1f425dec7b7177932ae1b88caa99430dc465040ed805e03b2168c08f05a10b4e04782d2835302340d441ab811a06aa060c01f01812ca63db8b28859f023c16741e9804207a2077c02f01dd03ae01780ea841f00c410742118062084223ec03308f911ee019847a88b3008c22c453b812214ea021c01d0085010600e80408a7b024429e4045803a011205fc01f017d329e13e8ca699cb1f9c6564c3b86c620c204bc09719c92f6e2d68c3a948300ac5ed455180562902248c03b0921123e01d848e809b00d4026454f813215422a6c0990a99035604c854e804f009c06a40d7804e035a172c09705c90b8e04b82e285d3025c17441b7812a06da024c035009106f604a81bc809700d402541b9812a06e207fc03701fd088601c8220820300dc080446d805611b206cc02701b10b9e04b82e6837702540dd421f8072087a111c039044511c6015847088df00ac2374473805611ca101c02904050806014820083ff00a40ff4c95812a3252631c4ed18c52fa60158be883cf1e3417a81e70cd1339613d82e699c7069c1a4840c99c3336c5674cdf808e04a266ec4d10dc9336e3cc8ac899b3257c3e64cd78dfe1f1a66ac3b3178a10ca669c1af08653346294851b0ef1333e3b9851d0ef5333619f8b42925f250c4974ccb90da1f2a664c0470255224e4ab8892925725744954cc783260e425e2cbc50f8d3316380870300c5330e12d838e904f209c0394cc18502098a150c2a305420c9a65fc3ed197b18643e7482380b224344114cbb8c3632e62ad8584996f1e2c3334cb590321ffe3ff8004918b25544624cb3852e0a541934cb184ba0e3a657c78f182d230e473895b118532b61d987c699571ae4654c5bf0f61329e0e88202994b011c0904ca392be1d5a650c0470b7e04a264fc0e3143532765b28c16993709f41c74c9983ae090264bc25f071d32560c381610371324e26784489923156c5614c8f88ce19da646c397071e05942784ba38dd21b8238fc71317451c7638e80610e3d23264ac88c899171a3460a4c8985e60f941c14c8796521f34642c3d914d12e3e02f805d0e410ffe2f386410c12295a1fec3ff01020ff247cc343034e305c2068b8f11f1)) (q (ReplayFast.packedGroup 6 0x41c682cb03135f1e6457e437f85861d6a083c37906fe041c58c8adf14c633b43db89af1a0a2bb2687c3e907ce2ce2682c2ed0ab62384681c96318df1f3c1ec8aab1412269c1ff8c0f17ce2c524ecc2ed0ab623844b187cf07b2218c442888310b2223c4878d29183526be67687b714922e04555865107ff269c5048cf31621041e2b28ced0f6e0ffc4c88ae11476263c4f689b915a6295456a8b8103c60bb454e8cf315b619444c9896512d2224c44f8861122a158c2b0879d14de0f9419e83270652317c186820907461fec41980c1020a041c320499392ea25ee3ce8a6e87ff15943db83ff132626ec4ca8a3d13e2295c5778b8103c60bb454f8cf315d2194468289651126227c430855d0abe1e7453883e5067a0c9c1948c5f061a082407183a310730304402883887ff0ffc68c897b12fb1e6452e497b8b1a156c68d82ed0f6e2e043ce897b12ca21844be89978f322a924becc450f3231bc687497b8f6e25d441ec79914ed0ffe2ad87b707fe265a229c79d07f90ffe2ad87b708a629941ff897b1736259443082f3107925ee1f2883c87ff275c4d789d912f625f42ad86530caa194452f8cf3149e0f645cd896312d222fc48a83ff18f6172c31f85cd034a099c26e8cfb826e2cca229cd1b05da156c3db81e31a062e6c4b288610ca21954329855b12ca258c48f88fd117e16142e685cb00662eb409b8cfb08a534ae4b187ce9a07078c176855b0f6e340c42c886311c2306c487888f110622144b189491a530df42c34d27906e207a1bec18313ea00cc1f387cb0a22208442f85cd0c8204cc1be4d039a0634663cc8b0c9a0719443ce83e5171a340c53c437d86fa06a41a58c5e9a1f33cc6324d03930227746794b6380660f9c3e5851116c611ea4fac091011a19124cbcafb132e27d451f8a5917020bb45508cf315ea19444708d0e99e717ec2fc8507965a2de43e3437f86fe0f442834c6d917e173469485ca936724542c285098a1218fa460c459000a231a284c43f0a0615ac24a84e31181141e67685070f6e142458d87cf12ca258c47888fd15da2c0c56f855b0b0a161c56788bf16c215bc2e58cf30ad5260e17688e08a0f33b45458a85130626cc5468a4d15122a1c2c78cf10f9e141c2aa896516de22fc47e8c6d18ea302c2e685cb0926113c05e80b71a51142666d8ced1a121edc2a9850915c62b944c989bb13de28f452b87cf0b1e078c4b18d031a0114262a9850915e2296c2c782ed0f9e25944b1896911e223f443088bf122a15ac2c2843f0b9618fc26f84951a41142668c85530a1225ec3e7896512c623c447e88bf0ad6302c2c285870b9633ce22a844f013a349a284c7cf05da154c4b2896311e223f443088bf16c216142e585091a150dfe1bf8cf293bf22b45a68bed0da90dfe676837f15162a144c189b313be2a345268a89150e33c42aa858f0a0e2dbc45f8c6d0ad6302c2e685cb0926113c05e80b71a52220c5d78969121e1f3c3e5864102f214341518cf9027134a62c285871a4a05f4470813905de200c4274507950a2a2c2c78a890aaa33c44ef89b311f624444b185850b0e18fc32087cf0f96140c0bb82a31016208446788511a46173448388f10a0d348e0bb80a502a604e2283ca8515121554636856b0926113c23d437f8f6e33b42838a5314b2296c4bd89af13ae295c52a85550b1e348c5b788bf0ad617342e58455089e04d409b8d270b0a220c4b487cf0f960f9c1bf850d1646238432a87fe9a4f349447082f91a19349632a8d0c9a47258c683c975107b1e7452545078a0e336a229c5091a1a1324347845309c219aa283c2ed19da20f44df89f715e22b5c572855b0b1e341c5b788bf11c215ac60585cd0b9610ec05d80b7026a137c28385851a3e348628488c188b22304464847a8a0f220c5d78969121e1f3c1f383d90a0d347e2c285870a12125431f890f10da1f3c4ba83e718c13476420882a9a0f258c4ba879d14e920f6683883d1a371e64521483d907a342468cc58f19f9345e4ba8d1591c2258a41ecced1a1220f467e4d0f92c625d43ce8a7299fb1e64579483d8aaa0bb468788fb122216142c3863f0c82140c5d6817719fa0cf41a3834b107a173448388f11a16218241ec177026604dc0d4883d01d533f604885030066078c2aa8d150ca6195468588ed11ee22b444c85cd0b96317c099813709ba33f2685c6550ca600cc2b58c0b08aa02dc6854d158122078c2aa82ed10c2218c3c88907102222642e685cb1816252462f813309ba02ec1d08d1383523446404885e9a1f15541768b6f112222fc4708b610ad6302c4a485cd0b96194c32a865108aa115c05e80bb016e04d46868585175e243c31f86410a0206a426488db10bd343601985091a1711ec00288ce9a131e6456c4d0799da2b8c51e8ad31a0e340e19e8d029a0f154c0f1858f13de26ec4c98d0112c634164ba8d038f3a29c2680c2ed16de2244470830d18be194c32a80bd016e0e843fd881b19ff115c2b54cfb90062362679cb1b19da33c456789a515f229244e48b0315da2a5458c8adf14c615541768b8119e625944b1896911e2218445f891519f6302a679ca9517022aac17681e3140e272450489a7134a329c679833906b228ac05d830d16e6302a67ec3a1166533ee32986550b9a190404f815501761fec09a885b035133ce5c082ed0aaa) (ReplayFast.packedGroup 6 0x1f1c2f68d131b12364a6cac1e31b271e746c14d918f8e0f146c7cb3f1b1b1e744c04d858f3a2e325e8c5c51a361f2c4b28963115225ac40982c711262f441cc8c5f03c636341e283c7188a2cfc0f181d7005626646c2867c9b1b0bb42848d8b8f362a725e8c5c51a361f2c4b28963115225ac40982c7112635bc176837d123e1f1c62285ed1afa361418680bb1a261a246c48d8b005200ac5e84d8b8d1219c45ea8a3714460dbc6544d898d1a36045e78d878f3226726c0c7991611344e05d86e912d224544b2891f1b0219ac2b4845713ea344c3204d8592ca224c6b782ed06fa227c0f18d81045308a43ce8ceb1b0729d44c08bd49b031ba44b4891512ce25046c0802500562664284870f0b5326444d18c290eaa262429686ad0b5212ea6c0c6e90ce22f544df89f7160235fe3ab8755058633526bec6e90bda261c59f8b2d0ce21c6c5538aa9154619440f1868d0cd10b1e4498d6f05da0df444f83d90736102c62f830b07060e0416082c7044e076405b813b19d6213c428887f04a235ec401879d136135ee2ab865710c135e64a088f29aef02ec6718b93061535d612c86e09ae7154c2c34d71873606842064d6f85da0e8c6b1c0bd061533e64b5881312c622a44b2889305da0f641cd838307020c2c205809f02760a4c67c48378f6e041c41b8d63163135b6008800d007135ae426887d04a20e1c04f813a9ad321f45914d678e1219f26b2c6950cf1358e2f38ace9743078c3354837820e34642f38837147120a614e8828906f20dc309879b158127a61ad842a906f26344f482ed0b8a2e845638bd515360f641cd8347106e1f3a5d0c98d13d2078c5c08a9b179e2b343468ba11596141e2f585ed0a0d358659687c69abf1cac5944d5d910e25aa6adc1e31a0135661868b758f16159c33648df86960afe05d8b750ff909e62208963117e25ac5f68659097e130c36487ff0ff6206c59183a103be0afc13c400588822e0432886550ffe001442e88df0352190c26e85010991355e2ab85590ff535563478b589aa72a8c34b8aa49aa314e42d0863e8ffb16743fe45638ac6200a62cc6eb0a7231626a7c5390e561d526a6c9fb13822ce25efc6570ac22382083cbdf1a0e041a299c5330c7d352e33d8677051607fa27bc4f70a9935165248d391629347e166840a9a0f1e7c5854bdf8f36041a1ffcc7b0e361f1c144827f0cfa1b8437284630a462f7a1bec01f00420c32083c7b719da041c32d837d07fe2b4457d8a6515c20bb4284897514fe26ce3ce8b188a13163c2a9896512d223c447e89b310c10ffe1ff8adf07fe298c67683ff16362bb457c82ed0cb61edc28487b706f22c2c3d08ca68a13156c4b2896911e223f443089150b0a142456748c7962a1cac588483b9156241c5f6838087ff342432d8ced0f6e0ffc6a28d1f14be294c52c8a570aa6163c683896512c625a447888fd117e24542b7856b0b0a161c2e585cd0c7e190404e8437097e04cc24a810508b202fc41d88c69a3f347c3cc8ac91a93163c5794d1f9a06347c67e4d478f3a29e26a2c7050f8e19dc27c8d4382e217fa68fcced0f6e347a6a0c8051085347e68f888312d21e646a04d1f8ab6196c2c2879905da2b2468f8d4192ea34d63ce8a7687ff1ab469f83ff1a6934fe69f8ac50b222aca69fc58f0b2a2aba1ffc69707fe2b9a69ecb650f950ffe34b83ff15e5347e4b2896911e2218448a850887ff156c34b86a7159234cc58489fb138230a4489891111e223f445f856f0ad617342e580bb016e04d468f437d820e0ffc1be8d189a772e6c6718d37902625aa1bec37d12f934d634b8a5c86fb33f41be8d090b1a16542cb87b71a6a265c1ec8b9b12ca25ac449889f102634da69cc2cd068e102a69bc39b05da34cc3d883390f321e742058c5f148629dc11383269a6b34cc3d8836f0f322892699c6970d5a2ada698c36f0f610df66768d090f6e0df4681483792ca258c4b588931152204c185838319c610340a9809f02ea04ec0608837109d34b61f283289a071e64573437d86fa346a4fec9630f950df62ad82ed0aca0df41ec834707362e6c4b2896312d6224c47e88611152204c62f830b0b0a161c1c18ce30042076404e8033087e04cc41c437d9a5a1e641be45d3982e29ea1bec37d133a27f455285d317ce2c222e9c9fd0ab6303c395896512c6259c4b488fd117e250448a858508ea34c42e98ab70b6611a468145d39336270432c86570ab61a442e94d319336270432c86570ab61a243568ab70ba714e423c875518de1b2409b85d29a5b1e646964d038f6212dc1b7804886fb156c1768c1b11c2216443188fb1222258c44788850b0e1f3c1be81d70f32340c696c99d13fa2a946798b069a07303c584870f0d4e19e21ffc10716320ffc5314c6f800a233c613847a87ff2b7c5248ced1a5a1edc6378af915da25ac4098d03115222441768565134a27241ff83d9068e0e6c671830b07060e0462f840b026604dc0e081df05820304419887b0ff6195c12843ff9412269c3c58aab07fe195c32c8b0b1a62165455e84690d3219ec33b828b18f534c65858aab140e272450489a7134a25a448a896511fa227c17685871a621e845f38a7d162a0cf407480e7064e200c105882b0a6218fa698c3e51a5f1e8453e4c6f8f6e31ba696c2ed0f6e340c470855b15d934a63d08b0a820f))) (q (q (ReplayFast.packedGroup 6 0x8ca4c9c407017a02ec0d4864092af255c53e48df94fa068e309851081df02ec41588410382237c0d1855901de04224abca071412269c4d282ed1ade344c62f830d10360e6405d84db14560d64216842b035e255c1438bcc917b159445e8d07163522f63e48567173621fe6838ade90531154347856b0f162d622b3c569140e272450489a7134a0bb44b28963123e224c6ad830d0f16159c33786e917991f260f18568811325cc0448bd513ed15a64d38a0917aa2c0a0e0c8271036115c2b6406b804a2aac2e280251492070430c86170c260f6403587cd0f920bb41cd8d7705da27245038569111e2cbc4538329105202941c1456985da35bc18580b71392281c4148569113920a619482a11a3a03b23e4c51114f915a6454838310520e02288c7a315bd08ae225867c8383171403587cf00ef0f64555406b955625944498d131ade0bb41be896b1026258c45483d9073635c420583830702317c18582c1038202dc09d89c900b7213c428880310fe35ec12840259a36016c19e834706962f442f6802500d6184c1158d9d179e1f245e6406b86720de403b82ed1a36009419e806b1b2227e4114891b12462ebc4368811122a1f3c1f483e70ad2163c2a988770b0a27d442c80330a2210fc32a8b2316c61ffc22a80b70ae115a63cd899280d70cf46ca402586960cf419c806b004a184c1158d9303c608a448d886d0f9a0f446ce82c78f8a2cfc143842a845727744e98bdb13d900963e58969122a259c4a0896511e2247c19e806b188a00946c982298dd217b46c486690ca236345968d46804b31140f1822b060a00942c78c0a80d71f1c1e28c451b1d016e68d805b00d60b1c2b48613045222f46ce85ed179e1f265968aff0e5616a63cd8ada8ad316a44fc8c450ad119ae3ce89ca8ad3346c2d485690f9e0f444ba82ed0f8a19ac2c7855311be27fc216842b033a0a1c3208b3f1222006c4b889731ab519ae4ba866b1b3a1f143e783d10bda2cfc596828713d2272a335cd8d179d15a637485ed05da25944b18969123e224c48a837d061a3624334866b0f1619442b489f51a0225c459689c48b531f1c1cc83c5188a317c59f888f10da25d46c642c79a36016c0358c45058e181c30987c913ca268c45c85ed0b520e6c5028d870ce127961bc872905da1f1c1cc8c770bda317c1e6888f11220a1413f88a7116e0e0c09689e50e522814554872b0dc22a9a502c40b059a2bfa4f2c7730eee1acc2a685170bb50b1e6228d1b00d60b1c68d89a312ca28024c3c4550cd516a64c38671165a16a24d1c91f1126317c1cd8d7c858f0de43e3839918be223c436835a80d7075c0f1806b13f21f1c1e28c45167e00ac4cc867f0d2e2672035c2c703c62804622861900d6268c5e989a30bda19c44f2406b83c6075c1bc87c70bda0f34502806b154528163e3828507321f2430981e30e5230bc44888b70816366c1668a0515fd30be3e382850732077c0ec81e30e520bb42e28d6f061602dc6cd8a0515fe0b343958731081622dc454838307022d7609d8b5d04a12bfe3cd8adc940b1a9c3b94a0186f20d6e3ce89c2858f078c176835b058e0fa46cc435b93f208a4309835a93f3268c57f89f9185e1c14502872b1401268e4cc87050e1e267c39589a295ff17b45ea8bcf13cb2cb4580872b15fd0d6e2848228858f17144b5881312c622a44b281e3058e2a8c1ad87050e1e16a6553872b15510d6e0f18aa303ae01ae6a9867880b7346c03586190c2e184c02d85a90f9a2ca41e883e713ca2784176822919f2225c4238d8d06b608a24edc65115b50d6e3e28b3f050e10ac217835b13fe06744d889db0b3a02ec46f81091042156442180ee99f30bb462f830d073202ec4ff842b050e363a4ffc36f06b6284a2d4c965123e224c62f839907361f1c6228d7d1b3e25944498c5f07321f1c374839b188a247c6be85ed05da0c346898d6f06fa259c4a089631b1219a432889ff12e225cc2d449ff8dd22f3c5968b0f138a27fc6bf405b9a36078c02d87cd165227944f08d9293cb1e74643405b9a36078c03586130c2e186402d8d9d188a2f546cd42298f8e0f146228d9d167d016e4b288931ade258c454891f03be076401082ed0b8a016c1f383d913ca278c4da882b164635f43e38399061602dc6b58d7b1005016e4b288931ade247c0f185c500b608a44f28d7c845325ac409839b081a102c04682cd19f226fc38789c680b725944498d6f12c622a444f81e305da17141bc87c7073231142f6830b07060f3405b80bb0276016c427884d108203b4194822917a31e74534422992d6204c0eb840d0816023416682c1164626fc4e089c70d2e2d4a035cd1b05da1f2c4b2896312d6247c449881306fa344c5e8806500d60fa46b8822918be0c341cc87c7188a1ba46be85a90a12367e6cd8bd51b3b1e6c4c84d9b8f362b5a2d4cd890cd219ac3c585691a0108a61f487cb1b32366c0f182ed0f9625944b4891512ce250444f8c450a1208a4012c6e9135e2f543878025005616a26cdc3e912c622a44b2889f05da1f1c1cc8c450706365c6c84d9992d6204c6b88965123e27946be896b102635c44b188a912ca227c17687c70f3a0e6453483831b2f05f41944d138742077c62f4bd18b8a346c3e5896512c622a44b58813058e224c6b782ed06fa2f441f28d8513c2365462f830d0732) (ReplayFast.packedGroup 6 0x35ac59140058f6e0bb454d8a9f130a278c4da860d0aaa18644b2896312d223c443088bf122a1ff468385cb0b9a30a425e8137026a2a6413c8005154e2a8c38286ad048a1b9230cc60d0f6e2802083c7b705da2b3457589c71342280c55489d90c1a15541ec839b12c62e0445488bf16020e045f685cb04862c3c25e87050dc9016e2e2861912ca258c4b588a91026016c60f8a9b18ce3614083833d17a1237e6148a98820f26d44f189850f6e0bb4552879f153a154c083850880b7224c3db82ed159a271c4d08aa907b20e6c1a38d7108160c2c62f83830702344c160809f03b2016c46f46198b8a1edc1768c6f19f218643098d8b07b20e6c1a382cd0f9a102c398872b117222dc44988a91a260c2c62f83830702027c0aa81d916b933e63db83790f9e270c1ec810498df1edc55483d917362bfa633c6131b1508be3cd8ad8816701bc11780b31a3121ee456890e86b70d2c05c8d13103902ce2b2806f004a1f9c3f180b306b625944b1896b1126204c43d8bb9183f0f645edc39b1a712ee63f3899690f722a43db82ed15d6271c4d08aa907b20e6c1a3840d08160c2c62f83830702344c0d282c1013e0764060883310f61fec5ef825086b701bc3db835b07b21f3c5bec79b19d90d6e012806f0fce1edc1bc8a9f0c1a0d6a4ecc7b715d62df4554480187b21f3a059c02500de1f9c059896b1026351c4cb45198a320352059c34b0fc61f9c6c287b705da1f3c3e685130c1a18644dd89ef153e2bac1cd8d4718ce1cc445c88211126214405c830b016604ea117c06f0347179c68c41058f422a92037caf917b600940828a49163208bc19c833d068e0d2c53e8aab0fd6068c58a806f16150e1e33e890d0dc901be5678a07139226945248969122a258c45f87b705da01bc576855511c2341c2e585cd185212f409b8135157a09e40028b1116061c143728699048b243433c406f8b8a1e7c58d8adf159e2594478806f017a302a037ca2b159e281c4e489a5149225a448a89631152259447e889305da2b7c2a985851ae6238421f80db13b201bc4268b63033e0e840ef8387061e091440049d9892614e402685c11756191243fc699161508be5ed810510fe08bc58549938a6e18fa117c22f0f3e2c6a117cacf045e2922465cc29157908be3db8a07139226944b182ed0f3e2b7c2a98d5b0a1101be42e88cb00de11ea082ccf917b634a458c8b0b1492259444987b7004a04143f58aab07360d1c5c08c5f1606075c103c6950e1e19e2082c105149200943fc8b151a4e2bb42ad8407040e16541178abc8c232c443288b02845f1edc4b182ed11c227244d28969122a22fc2e685cb026604dc09a800516061a642348bb8840f281c4d28207067a34ba103c96511fa156c2c38969122a224c6898c1f033d01be4b4891512ca23f40378992833f190431f8177035214dc688410592d6204c0128d4715561fac5858b1514922bb43db81050f3e2c544b288930696344c08189c9134a25a448a88fd10ea258c1768adf12a2156c2c388e10b0a037c21f819f00e20b0c63781d9040e08ba0cfc10312d224540cf41058696040c57689c9134a25a448a896511fa224c4b187b705da1a243488093157a11a43cf86770cf62b7c4a8870503ae156c58889d9061a161c2c28bdf0cb202cc082861118dd351e1ec8d2d8736338a694c5e71631349e3cf8ade983f25a448a896511260bb41d18c1f0615347629a86ed0ea9342e12183809a0f04cc2e64d018352217e410885e99f3183458c8ca78bce2bb2633c2ed0736338c1c188a9116d2f6e5ed8af8985f21f41284bdb8f6e0de46948ca710ff184c43f4bd38e0a19f205cc2ed074602e2077c2ed01dd0dfe398837e87d30fa41f38b2297170bcc6964b6b8cb21fea5b1c17d014a04ea502c00f11fd27fe3ce879b14dd27e669380c093d302742af858692ff007c00e897f02152796234867e93bb317c68989c583b22cca4d1c55f014a161a4c9c1a90c21255e425881a92732dac44748e5817a0c3a46fc2ed1ade0c2c05b813a917b156405b856e908318845c54025804a20de4be8a62901f2f4c3e347c98caa194c3ff47538c2635ca012c0250e6f33f457c456995ee1cac57a4025804a08422b3c7fd09ff155c2ac87fe858f074c13042119a322c62083c7b70b1e2e6c6ad8962804b20dc08387b7004903be1cd8d7680d723d4605405790b2246c3344025804a292402b8339004a0cf41a3834b14fa2aac16380ef14fa068c28887cf12ca23f44788569134a0bb42a9858710c21614108806b00de342a108c55300e2342a035c56912ca218432988f1140e27245048a7d00d608441fa83f709fe319a163c3d100d503be2b280ee8423202c41588cf108203ac05b847b08aa15c2035ca09134e0b1c5e64057804a01ac02b8a488117022c047823280af159445e83d107d20f941f38a7d00ae03be3d18b1a80af28244d387c90ace237c3e580570e5e2f3c58a40578f92159c46f87cb1412269c5ea8569140e27244d282ed0b8a209c4ab8895111e225c5a2880f175e2044423891500ae154c2c28d0b10b1015e4538a0713922c8c4268073127221bc413885b10562694176899300ae01541d080ef0aae156409d8803048a0e1a077c57110b2194432a865d04221cdc164822e80af209c4728817038203bc414863f00ae010c29e80930ea6)) (q (ReplayFast.packedGroup 6 0x16c60fd86788b53322c2d2c91d1279160e3ca8651141225c228ac78d061111de3c984550aaa0f9e504866686f71954177886086b70774598429d8caa0bbc470425186c220c2118c329053e0caa114c0d316a907660078011006d070e2358c468217186c56b40df85be1dda05cc72f08f22eca044c1c303d101de4248900803701dc00d8d1a80eb2044431402b86922fc200dc0770f6e0bb44de801b005601d44e68a0b162e2ab41ec839b068e0a7203ac0750bc2022406f80b9112222dc6c583d91405037e19e89fe81730224681861f0c3a344c3db82ed0f3217c456485551b160f641cd8a0318be22e445b88b503b22184454886d07020f9c3e686d104a227044fd8d6881131edc17686230c42186c54f89bb13de0f641cd8347140622e445b88b5112622a44368c5f0616344c1c183e70f9a07640aa8b230e5635aa03ac5e115d6186c57f402b8056346201fc4a3088611ba015c7f30c0e0bb431d8d8100ea16f42d885a50b7200ac51b803f17ae2f6450e8ac11322078c1a580bb01320c3456d8895168a25c201fc02b00ea16e42d885bd0b1a1fcc3db82ed0c46188430d899f007e0d2c19e8a2312f2286c50f81e30132154c5e68a2704521944504403f88ee00fc44a8897168a20444b88a2317e62b1a01fc7b705da0df40448965123e21d44b882310116288c563803f15690226176837d0e561edc1f387cd0112078c4b88c5f12360dec5a68b4e811326fc4fb8a23158e2ad4591835b007e24fc68e402b80ea16942d885bd0fe60bb431d8c2f01be0d2c015832307ca2eb40448bcb158227ac4dc89ed15b6187430f872b16522594449889f0c4a082c67540898c36267c05c808912c9037e4e98a1d12f2186c5ea8a1e805701d42d2897b0cb61fcc30d899f0f3a00aa03ac7f30f6e0bb43ce80df02160cf43f9879d01be14542c18965123e01d46cd85a78d1a25c22c1c2ed0fe61e743db80df02161454594872b00eb1fcc03a85a91b3a0262085c075130229d408580990d1a29e439586510dd625c42e3891a8a2b01d43db82ed0c46188430d810b07ca2eb428a8965113e0ca4675802f0b06039c105820910c211dc328865713ee2c9228ac61b16521cac23bc4770bc22ba223bc9950131042e2f08a7081bf1fcc3cc85f700ea26744824089913e196c3db86230c42186c044851500560f941948ceb005e160c073820b041220ac23b88608173196c28a872b165200ae6c18a70803701dc00d802a807f00fc2a980bb06960bb44788845112621842b8810b061a02e468984510876037c4e2402b8056265c1a38a9880571edc55483d907360d1c3e7896512d6224c44f881318be102c1138ceb1705006e03b89bd1b0234645e8802b146e006c3358965123e006c2d389af12e3078c62745a78f322c1a00dcbd10fe627844b2801b188a026200dc9891332078c4b989710036224c48f879d131a260437a8b59067a169a4f0c7f30f6e1f3c4ba89e11b1a02625b9cb730ae100ae617866b0bc21e64117896512c6259c3cc889f185e2f443ce87b705da2c1c3958a7707ca0cf41948ceb175a2adc4fd89c115ce039c074820b04122f7c0158b248cd71edc3354c2f8fe600a6622802897a31fcc2dc879900ea26a457e81e30d1a267404c8bd118ca259448f86690dd62c1a5e8cc0f160d26a63f985b900ea1ab44d485f712092e0e3ce8a7a80ef01dc52440998bee0262485cb9f181d01de48589e30f6e0bb403b429d853a280a504cb4510ad18962cf8b230d22344c6b7835b0c4a35e468e4231805a00c44df81e304610246048808f0eb50f9e3db83e713e31cc43e649a78e322e0a045c08b03c627da4cfc5e113e114560148ae9133e2f5204ac5550b9500ae297847909861452014cbd10e0a00a4015867c80eb01d404a498d8be226322d3c6530caa30ba03cc1b50b4e01e2485c90b0f6e0bb44de8b15134e282458c85f718ce2c0c04981e30bc22bb42f88acf0aaa026458886510dd6015a633c5f71412269c48240999ac20f1463c4095812a026432749958bc226524f6c99113da2f545694089811227ba29dc53b00b223aa472c2ed07462392617c2ed1a2635bc1868b37966e206a37ac4570dea2e825e8cb69078e2412587c5550b992c0632889d98dd6199a485c7b705da26f44ec89e300ef2c0403b8b148c4b2084591890b0c4a155440e84510ad52c064f18b1515562a663db83d9140634dc3e749e3868e2aaa03bc0771392281c55589e307360a7645c88b7116a224c454886d1a26317c1c1829d0701280e1cd8d1e940302ec2b849e395560e6c6a249d98fda2c624dec00512fa26f24e3c34d034e10424dec00514c509163828699048a1b824d0c44509da11ba4c2c69917392466409891888ef195c401406f88ee09e2012c1a50c810016012806f000a261457d485f90be06aa4c2ca3f13e626f43db82ed06f21f9c3f18aa115ee0f641cd834718fa22e445b88b5112622a44368d1318be0e0c1c087cf053b144c3e681d903020a74591872b185d186633c867d0d5a11b213cc55d0b09041e0488cd481df1e6469a400580de001468d40b3869203ba002c06f004a02cc0028d1880b7154c2c240058f6e0bb43f387e300b6041c00283d907360d1c166840b117222dc45a8893115221b41858c5f1a260e0c3e787cd0a2605540ec81810c1a1cc439589bb13de) (ReplayFast.packedGroup 6 0x34962208d2497bf1ee45ef45218a52148268fc7951a3d22f63cb88bc9adf1e5c6b749758f6e25d24a4c795129132263db8c8894030d5c50042c7855e0b1a4c4c1d11311238e622800f001a00444714b95988a2e52662c00f1989212642488f69bab0f946754c39867630e25fdc1a117f5374e486838e9ba3184c6074d4f8d22353a6e7c0bb067e0c2a6e6c0d106ca0c726e5c35f063137261ef8d7696db0cf40f18ba116da317a1d4c1d10401002600483a89b8f034418f4cb796de247465b4c0587a630126e2c3650b6a03446644cb5808202dc65a4cb7996e15aa195c2eb0655370e45f85ca9b8319540df8668999b0bac666441384e609dc2094dbf89ca191a3a9c58f0ea533663ca89bc99171cac66c8c8a97871f743068bc29b7b23f44b28bb69b77088c11b4db98f9e060e0c1858692e30b144b840e181c2188c2c34841975e21b44204db787be2d0a6dac2cd08252cbe4368b2f0f9e1e245a14db3828e0e526d8c8e70a7936be29c84550eaa16943334dad91c222745a148558ab6345467342c387d61cc4161820b10a936ae0958129015204026d4c4b90cd612ea6d3c2e10ee536961e3856697d71a3c0f18beb1291368e1dc838e9b431bac3694d9f82de29046cec015004d366e12f86e49b270c7418c816d1b25366618c83b7876a0edc0314d95863a0c6433c867b02da13ec6c9c28d00c50a5e14b89f09b230e441cb817104fe018a6c7c36706d2012260cc593183136365878d8b910a25a26c4c4fd02e2018a2b1c5610ac505fe45f87930f6a172c58787cf0a1a05fc04f8155054620844158b2310a2200c3e4813905f223826c3c5f718f219c46c2c3bb0f8d360e3bf877d0dda12fc36949df8f72277a6bec7eb05c21dea28ac6610a2935e62c78797017a00944778c0a91b7132446d88509aef0bac19d83269ae314dc28745158efe14526b6cc4518f535ae56c832901c628926b4c4ab148125c61658b3884f310dc13c4007800e25c2114c007045125ce003897283b3001c0ec49a7800e269a383c0070e0d35860038d6099e7001c6794901800e2402407c007101d141e0038506979b001c5e64cc5800e35b21ffc00707fd32160038c84991b001c646407d800e01f24b0c00712c131ce0038c72929f001c4a7407b800e01ea01bc007006d01fe003807e8073001c01c403b800e00ea5e2c00717892426003890898f7001c63d471f800e1c7a63cc00718f12f9e0038cc497cb001c5f24bdd800e2f72338c0070ce12f560038be6979f001c5ea4905800e24125bcc00716f12d4e0038bce967f001c59f4b3b800e2d4a596c0071675018e003806289e3001c2784567800e2cb2022c0bb034e347c0868567103201126b1c7b50c361f2a6a9c5b5024523fe27684d482cb05940a448b391661f9c47f457982de17fc2bd85790965262613e82609167358c6a983c3000e22cc18c831b050605bc63d8989004d354e00383c31ac622cc6b48d611aa61f1c4d384fd0e420a2c18c4d69878605ac6b184329aa7354c6b1c36311fd356e0b3814a9aa71fac1e18d5305c20b7c3e3870f04020c626a9c0070fd60f0c5e284329a8b05bc69cc31b063e0d9c1004d3582de0c6a693c4171709026600380988b13188c1f187d28a1f184c31f435b88ae113c1ad417b8b12143c2c3410981c2161c0bd810881331fb404c41e183c2076c5994a098aa615c40f18d1f089e0c34183878d05e22824334880304ee207a68fc1dd05de0c3268ec0bb13992dde30d8c0e939b1e54347845516ee273268dc3a503ca0c1a689c55b1a2527360f189cd0f1a2d62689c61b0b0d34460d3810899f31ca43704ce78f6a186c3e74cd58ab618242c34c7d8aa61622637c5290dbd314614f8c5098cf071c0df830898a30a54205488b85ee156447043118622222a282c6470a0a14f2627c89d16de3042625c3b9063d30be2c98c1697e70b3429c875a83bf0e940ef830897e30e94184826f08152f662d1857c97af0ae420143dd85d60cec1ee80e906512f463cb83a71ac52f2e31084790b092eee3958c5a9767113c40148f58176164c47a8bf2902b15543cb859317e6186c40a4b838fe21acc3d849cd83c61a3c4e64b7f8e66209a457c09f0271002e30687b50f9e17341e8812d0721002640488ae800f002c00480071b0e23fa5b9c79911c52d6e1948b5596fe0c2a598c439098d2bfe07485868b071a342c14ac787660e3a55ac3ad071d0f5e1eb8d70953315542b74a3799661d6a0adc41102b6102a505c4e318210566504840d02b2302a504c15d18150a8616282a10ead02e631080b8940718244c04a0184320fd419b49ff87be0c9a4fbc7b718a1197e5b788e10cbe15aa4f7c19903260e4a4f0c0db033a04824e9c6530caa1fea4e6c4550f2e2d64186878b16e527163298655166526fe16689429377164c626499f8f6a30920c4c12b024e06240dd499d8dfe1b7a28cc4b70a3212ea4ccc8ef0c81265622b844f166526462c78553182e2d043fe4919923210324c6c7dd0c2633ba4c4c31b06321f1c066828b19cd26063ef8c268e13079462547078e121c1c031497b81a20c6a392c05f00ba1c924bcc6b3097525ce1e483cb00c525c63e383c907962d6a480c7c70cf205c45dd4897914a1e4244ac5530b262802368c54b097119ae22184908c4b0e4413f83968b8f0e441ca82b11981)))) (q (q (q (ReplayFast.packedGroup 6 0x1dda4eccea90f9e259448f8b031622276458a4ea98f262c0a753c7b70f662a42752c7a30c6d3a4e0558e929d471acc58c4b17962e1f6457d4ea1894e13cc2394e9f962e1f6c5564e9d8f2a19b2589ce7f1cde2bf43e78965123e199c58986eb162d3a6e4de8a949d3339d43e74e9785720ac43704e958036298a66cc6b916312c16582879315a12a5e54b8b0519b22992749c16302913a4655e8adf0b2a2be2747ca43151e2a945ed8a5c9d1b049c094816901ad3a2e5798a8f154a29746968a249d132a4c5548a6115ee02cc5144e87959a154c56e4e85877e3a0e1a783189d032a1c2a98a849cff1ecc5894e7d86c225ea73dc965123e19b45814e2386ce388a73cc367063139de570861315f539d6579861315b139ce56e861315ed39c65528af315b2290c5838a250e9234dc7124e6f98ca2bf2736cadf0c262be2735c2db051d2e7e5cf86669cd30c6418f8365004d399e7338e691436165c5624e698b1e164c5104e6795aa2b042ce8a1c9ccb00345024e6389fa1b7a639c063099a31ca730c6e10e022f9c432c3b710c90ad615a84029cbf1aa45ce49058bee241272ec2e10d4208fa0dccb3f078a17b42f0890307de0514215842f06b206e272dc3c90e2e1f1a72ccc110ad615545694e5780c60efc3b64df383da37ca72ac4ef1b3516be2d78e4e9ca707dc1904cfb826633ea728cbe90969393e34c818e8b53169c37585a89c9b0b6411b4e4b81662892724c3ef0721391e15587769c8b12f42e54e438ef21dc414382e29c83219c40f4e3f9bea0e3a71ec00d007538ee0b7802685cf08fc11e828305cd38e614182e4854312142c5426b837e0a6413582a097332e643214e3589fa1f9c71a842f02d6018c71bc281071d38d627e828700c6059c1c84e3386da10ac21682db02d6018a5bfc73516fd38c63508d7c8edb033418d47638eda1d8c14743bf87820efc03142a1841e0a840f44e2f88162e4c1844cc38776330a544c7bb0f722a22710cbe51c4238b63e38e2b8bf225ca714c3c306321f1c14584fd0e4138963ef8e249c4f1f9c6794e25859a271a711c1ed0631388638a89729c3f0e540c8814a87630ec41d780629c3b0ef41dd80629c3712fc59c4c31863230c418f4d878fd2361a70cc34105ea08244ff4e178296018c0c883bb04ae0e3a6d2c73b0e7a0032622cc451b4936266228d889b1f31146c74d91988a36426cccc451b31361e6228d869b2b31146ca4099988a0262003cc45000d25ce6228972934f31144d34707988a1c1a6b0cc451ac133ce6228cf292033114480480f988a203a283cc450a0d2f366228bcc87ff31141ff4c85988a3212646cc45191931ce6228c72801f3114007400d988a0032008cc450021242662289088e3f311438f4c79988a31e25f3cc4517cd2f966228be497bb31145ee4671988a19c25eacc4517a92f3e6228bce920b31144824b79988a2de25a9cc4516a52cfe6228b3e9677311459d4049988a0122025cc450095018e622806289e331142784567988a159a6adc395071e06446ad4e15988a17a42f2806284530d4c06882289057207c097882a9c2731144b987c71c230a2c18f4a05988a00445024e0f8ffe207417781de98f7311463d87229b2731140fd85b10cf613ec6c94bff87be2aa21e7c78317fd0ede62283b6845331144bd831d04520a240b883ce9c1b03341b0831a9c17311435184b5096216fc0244e09988a159c3704cc78332331a2f9c015002611c403082028bdf31142f785f300c5381e1ef87d29c071e243c3861318992bbe3da8aee9c0331144578e030e0a1f142b3870d02ce05bc700839504be34e43da8aec9c0b1b9436f82b304c1380e3e383b91c0322bc6784835906a20fa4a9c2b104c122be62285eb0bda25cc6b0451f988a1f9c283418f988a11a433b867b12a613f4145806281fb147c22384d481f7036c07e80fb14aa292c3a98b65165102b60c780ac90cb05041ca45d18d6e3762150c86910c9079e40d881f104e219c0f382a0830317442e58181115d37fe16f84329bfb31143b982df18f137ee0ca80ae9bf30dc46644df787ca0bcc1964df584861b526f9c217047937c61f28def91c237b64b187d49bd71acc2dc84b09bd329341798a4a8c13163c304863e9bcf0cec1a38a309bcb017430240ad815a052224fc68b08aa166c24f41d9988a00340ec44eb8a2e13ac06a4de397d2176c0b384f90c0937860ce8ca0933316740d389990ff9344605d83491a212d565aa8b429bbf12446eec4b7097213cc2384ddb808e09026ecc047047d374615b8cc5988a3312636c79518d902563de80949b5f1e4c6d7401b844a006a5c0c79517012636203898c800b0bf40024db7868636da3a4c7d91ba11c2637987088b4f1e542d34747988a058c03146018e8e02143a445fd8bfa017c3004c6d8ab631b20cfc9f5033d36be3458dae8cbf1e4c32f4b818f6e2e0247cc59711f12db63ca8b6c83c300840f0435b80420d6a6ebc2fd00350afe3cb82be90531e4c41449cb8f6e272a65bc793196d23d63cb88f493231e5c4c840b38f2e02ca680c08d1a0135364cd8d4c99df0de46774c878f6e321a6d0c6511b4120063db880083bf0d1c0ef437b8f2a0dea0e1c71103851bd634686f48e131e54384429d8f2a0a725bac79316e9351e3ee8d468ffb1e5c3fe4d078f7a341a686c43d1a19) (ReplayFast.packedGroup 6 0x2b0275ec31f06320da401345818aa616042b549cb93963af45484ed39526375c5304ed19522375c52f4ecf951e0f645524ec787be2a0275ecc0f15253a8616b828e98df13446374e9b86a20c62749cad9182e28926f4cadb182e289a6dacadf159e164c5154d5d954a36d452149f393ea27ca627c2f314f902a6054803685671b7c15986e498772a3c4ba8a76980f07dc18c4b139d5a298a1c2cb8d19de1edc6ae838495c32c0c3ca8a62957f2a041ef8a6694cb35741c04a2d9d260c7a326cc6b1bd111be56d8af508de2e6a325caf914561674567446f95220f64553438d8bce1542197c5dd0aa1068e1e98aa2807f112c1e884f9007e3a6c237844508860cbc60381a30cea117c23186a70d2e1abc3ce8601009a2c4c02e8ea10022100c67283af1876181475e86290bb614ac1c6864b0c9a0a3c20a879b1b562b4455f8a7f15c229945168591189e3332751cb090e562c1a750cec707762c32589cb3f1619068e58981a31d352c4e01f846f065e111474d84f9089611cc35986a30d122c4c5868c578776315a589c3d1167e018c58281410bc6176c58b8607162511be27c8e9b08de19d4751446f89f23a6c238846f0bce3b3a74dc03f07a2253c222832f1d4219d422f846316322cfc2f083bb101e1f5c76887f908320a3c1c685db0c0e3a6c5ed4ed19d423b2e34a8b0a9d8f0ac4155828e9d4300fc4a7832f1a523a82197c4450dca3a5c590838d0bb606641974ea19d423b1c4a78443088a00fc2258689180e2c642f08ed10c023b2c76983f1002218b42954ed3967e0eec2f087f90f8d3b463448ecd8f3e3b2e58d8b01959e3aa47698b0316222c0458a4ec79a523b1a764c25b0dc93b1e27c8ec388e61a7c5854ec18a560042752c403180f066460349db93b62b5a4a7cd290aa221fc52044019d2e096c37086e509a21d2a056c07f0e9500fe27c803f0cea02b474b8401129e3a8e34b86191aeb179c5864401802e10042908199002135a659f8b18929f02b474b8d690bba3a8c0cc894f080a14a47524d69815a00fc74b8a410d321aa475f8d751ad13afe2ea86df0a521d2a751c0ad007e3a5c6948d698cea13e45208d6909461a6435886a91c8e39ec20281950b161e9273dc4ab0669391e3eb8b19179e2532255ce8512c21fe42554d758bc22c62255c8af0c09100600a84d31d9102b601f84ab015a1a5c3cd840119bb178458644018d2e066431b808508022c34541c7e7179d25364a68af70fb62a824a6c7d90fba2aa2313ca8b18522a0a056c03f015a005c25581990cea13e43138b19167e178431b8085080209945e78b7908320a3a313cea7007e02b4231845f09560664303867507a218b431380111d620ac41558b19167e0a3c3e1894d17b6318e58a87d915f12f6e5678abd162a2be43e78b97185127662f18062815b00fc05685e70fe234a4056c4ab033200fc33a84f907a2290430c86990d621aa458c8b3f0bc22f6c4ec87a3066a02b43eb8bce93b30ff42028bcf16f210644ec4bdb92e6001c3fc8e85083210144ecc2b1051d12ae73d84aa93672a146eb8a5293430c7c18c8353004d25860b78171063d12ae01f84ab0bce34a43f8c697161912b60418ec6895700fc33a84f907a229046b4861909461a6435886a9163217842f68c63015a2f3c5bc87d7082e114e18c8335959e0cd474a40ad9d4e1fe405680071d3225ac4098a9514922c545558bdb14c50cd63cb8a62815b2be458a87df155500fe19a80ad03321754760803f16420cbe2948010807f0cd405685d51d8206642298e150956179c2bd85dd0bae00fc27c846f095a3a8c31b84050802258458b85290dc602bc4c4827b065e0ccc75f8237152d114e2a880170a420042056c3351d963b342bd85e71c2a11744d98d2908a6020c040819503223b0c6ba80ac8957096466e800e815b02bc03d403f866a00fc0cc85d51d821e8c202403f866a13e401f80ad09561e8c2c5819508a73a5c20240ad89f211cc4d085e90aee02b219ac3350bba114c0cc87f113b21e6c3f8494d8572391a229c3351c2a179c2bd85dd09f21fc4765845d0d661ae458b8a9708a60d8c1df894d064207c400c4ecb89f22684765846e95f72bec3ee8aac8fe334a419a40df8fe2037a631c0ad0f46162c63181951d8f021420240ad8b1602b42ed4e7b802a11147644c078106064463185da866b13e42258be91d4215442398015095612b47638ed10bc2176c0cc83350f36276631b8085180d0cd60cc86070bda178459f80151cf6004420084050a522de475a89d90f8e0d3c18d841b004e0cd40944eb585be3aaa73dc1990bc22cfc34480850c6e39ec3eb87a3179a0ff273dc607159e3aa40cc80850c6e1e7c73782ab05623a9c1e88eb507fa2de414781d71cf61f3a75ac1991d693b4e4918811159e304456f4ed189f211cc58c8ecf8d462c32766cbe90aa23b2e00a8ec98bb63b1e0b3819102913b161db831e9d871acc351874a9d830ae436f4ebf877e30ca75ecad10f2e299275dca5d1bae2a3a74aca951d2a2922276c4ed088a11b275cc3bf063d25fe54a8a6305da0e0a4bbc97f12ed3ade176839b07053ad60428ea49d670d9418d4eb1894e13cc2a64eaf8b362b52756ca7d06762aaa74dc7b31621276675383d10d122b3c74d86a51cde3ab44ec4e9b9d363ab63eb8bcc9d373aa474d4eab8fd6)) (q (ReplayFast.packedGroup 6 0x3340d88cc8945b07dc03142138426393211bc097046d028e05180c091cf1c044734a05840207443b549d985620e424dfc2ed10b126ce5a6891a934324744488d5911c11d8e0098026851f1c0c3b141eb83d60964147494f80821282485c36b036a10ca473c4cd1b3521960b780628fe30aec6fd800c8ed71dac26686e48ed721940314763876a0b7412d81f7051d1a5e47386968d470fc41f98e648d2f2c8c29e81a10c85023e1db8696811b023404784108d2f0e441c7814104b6018a1d4c27d075119262858b308c670e9c206462b8bd625ca314c92f12cd178e2da8b1e8643033419045df915625941c087cd048633e22d4c3b11c91153e76b87ce875f0ebc71b451b967e100431444ab83f22cfa230c1fd167d07fe0ff82891ba5114e26984490dbe149c51942bb828e18941c885db1c2a0aec0b884ef0c090cd61b08e5685d33a5c65842bb8bbe2762132c4d10e761b7a0c3c0611bc905264b089a0827f0e441ca82b104c500fe1328799007d037e00881450bb500fe58c85e108a6099458c85e709f204fc23986a50d3e3aa42f082bb129e17b406f84450bb600540a4879f1636061c59f803f08961a245808335166a001c4b9827b04fa39ec3fc842906720d847368b2e827f2c642f385e104ca0aec4a780df088a176c00a84f90cea1a5434d8e47066a001c09f87f885772c642f385e1167e099427c844b0d120aec5f484731d921a7c76642bb96322cfc1dd85e70bc217b413280df09f21a5434c880f0a9e13b423687f90bb6110c230814500221a042954265961a2c2c31380df1aea13e4132847308e21ae428d8be90bb617842f680150bc60aec0a48083146616a215dcb0b161a315c59f4265961a17846ba82bb0fe2037c58585ed088a176c27c851b0c4e1abc00a814901020ba400b8083167e19d42f18a3304ca0a3c1cc879d0955129e4b9811c857735d406f84f905761ab427685db02ce018c58683bb0f4e203a251c3b71d791096142838e85770aec33a8d7501be13e401f8b19167e17b42f083bb101e1fe451686330946129c3148601084a117c604862a8c6713b4236854f1d92110c30085db0a5605140084425884a14aa315ca05028a3a8403d42bb8d4e19d46ba80df09f21aa4276846d0886176c0b3814500c62c641dd880f0ed61d8415d87628c533b24212c5d90c490aee1298ec0843f00ec01b858a81bf13e421280df043e1a5c3518472843f13e421280df0a360aec01f85e30c5211cc23886b9043d18a621282bb09f2037c28d85e3007e19d4357821f0c31178e58b86271299087e00b87d70baa17842f186290c9218ac74f80631466180410f451b8d4e1acc23940df857610942f385dd0a361e6c06f451b8d3a2c5a06fc5dd0bce385415d87d7084a175401f8afb162e18cc16f851b1d6218dc06f818d0e9a10bc2ebc27f0dc90aee212879b05750c765668a610f2e3b4a16bc3b107250aee18e84250bae13e401f82bb167e17842f3863305ae11cc35c86a31d7e189431385a98b521e9c00345a98b5218b66348a530f26296a313c7e717990b5e15d85e1167e253c00b86330bce0c74212860709f219d434b86af0d5a3afc75182d71d4e09943e58969122a2a0c174828f12e6297458486270f2e2b22313c9b3137a189a255c9bf151d0b5e15d8b3f0bae00fc31242bb9a32109210fc2d70f3a10bc10f827f05750c7621286a709f21acc23985dd0bce38542bd86b50bae00fc312831d152d109658c85e108a612ac212803f0bae2c6459f894f0c5a2d245ed85e11a52181c22586891ad2181c754890a9ad33a9c22f879f15f22b3c58a8abd18522e5c76d44259632178421284538fae2f347704425963217846948b1b17b612ac225868916022c642f08d2917b613e401f8ee5084a1fe400383350d362c2a212c4ab17b62c642f08633007e13e44a780171a523b941328675167e2de45e7828f05b610942294b4987762d225edcd2909f23b2c76144ab929e005c2ea860709f200fc59a8c6f056618ac3168011031a34a46b48e051312017413f827b0c0a3b9c5198bdb08e61a9475484ab0fae10bc77044ab9636181c27c844b066a001c25587f908520ce41b08b2e9d533aa45674b2f959e2b7c54a8a7d1456154c2b583e5165e23b25edc45f16d2391c34d87f9066a3a1454a8a7d0f6e0f945ed4ee792ba1f1a6b4c25b1ad13b962eb8d909d43095c1cb462f86c60c62316c62d0c5e0042315c6290c560042230c67508c228b61d88ea100c505962c88593143104fe1df8165063e0c6409f8361004d05960b28a2c8347068c5464ee3962a1f6c5554ee195561f7457c4edf94a6078c51c490b96222c0c58a86eb16222c0c58a890b13553b763e78edd181e2ffa750c2531d413b467688a7c8eef244c320451b8a3614a43bb4edd954e2ed453c4edb9d461f2a651cc0f0e56328a76cc2eb14f6169c5184e7196123b5c7384bff97fe29ea76bcaa507be29da64dc3b719363b1276ac3ad1cf93b461ef8aaa823b0c7c08e831894671b7c159874a929f1fc41c68d19129d16a64de8ed11da62a345198a4d15021cac2d44633810a18ca18ec7ab063a0a2418d47f18fe2179c76a49bf9d46321c4b588131612290c55289bf14ed1fc63f8894e863b1eac18e4ed5929e1ab4520494995fa290c552894914b93abe55283d314ed34fe69f8ab11d5e) (ReplayFast.packedGroup 6 0x2932110cb8d190e25ac4098e8e81f71e6c5478ea30c5a39bc3268ea7190e259443080fb159104560fc8678806b2c342f0879d161a079c2f585ed006a269c4804035961a17ac01581e7006a04541b487a7094e1ec208ac62d044204545798ebb046b1f6458442218c5a19347378ea7129a1e6c5648ea3151e321c4b2886101f7154c56c4035961a17ac01580350f4e25cc73c8e490f3639c201ac02b161a079c01a81150f362bcc31680fb1d761f645494115967e189c143828b0bd62de41b682af0a0e08e207dc62d15e629744de87d9159a2b745148a7b1ce6264201ac62d1cde3a9c015879b006902ce3758dae806b14544a6864d113634dc5c680b30aa623844b18e9880572c340f387e300563b343ce803481b31f744cc40358dfe1f8c3e38b3f04fe2cd42f08b5b0f360a1466784910ee61cf4144838d01b232ac2df82210f6212dc08a811b0dca07542ec80af006903663f186ff0f8e2cfc13f8b35071a38dc316864d0bc22d6c3cd8285199e124414483990bda2d4c06c889b171a1b942ec80fb137a212c47a8de7101d03ee3b987290ef62cd425783390f5a12dc11a81d5006a369405788f501b60d6c2ef80fb14b1177e3db85df13a223c444f878b065234a2257c7b1095e0902015cb0d0bc21e7401548f59c9a212c4f087dd153a23d450b402b961a2d4c71b87e303ce00ac5ad8ecd11f22a3a5adc5eb0bda2cfc33887c7050a1eea47cc62d195626f457987dd154900ae3cd802a8f771dec667854c80572c3471b864d1d4e2d4c3f181e711362e347668b531c6e1f8c2f68b3f0ce21f1c14282890f761dcc667874d056e08e419c88f91c9a00ac2a98b55953a1f7456a48f996a634dc3168e6f16a617b459f867105ba1f1c3b98ccf07320a24394874d056e08e419c89d114aa29645088a4f1496154c30988f893a31f344b2889310c20c2c2a980bb1439226e5428a8b150e3a045408a1514ce184c4dd47bb8c5a26f44258b8d0f75212e52c87dd149d1eee31689bd1c9a203c6f3802b0fba154c56a435b86b629b2059c0b314a90d6e5628ac11536294c50d8d2d11363332015c62d1cde0d6c5368a691496284c53c839b00550d6e3168e6f10961eec1ad8a9d1d96285a3ddca551422297c3dd8b4286b739bc1cd835b07362b6c50e802b937e223c015435b96aa2d6c51089d1135a289c51189bf11da223c6b78c5f06b631d2425cac114a6286c4258aca9d9b17ac38789009d972a9c425cccd0f771eec44b413b909604ea64fcc9f15813b0e6ca81fb048208f416c82229d3707ec74d4d9583ea3652760c4f90ced2d5605d833f16a937e62df8df89d6316f47444ea183f60d9c6ca4e9f8b7a0da43d84e8986e21ec273dc7290eb52d460fa8b509c2b13b46b4c2b313121b9269bcac515822a6c5298a1b07b2351c69b8b9a9a6b1fcc2de8d3096bb0bcc1a18b5c9a3b11d429684b098cb1dec3bc87030e990d2e1a58d1c97ff2adc2df8a2497cf02ac0b18026968f1e3c5a3831a970313f45c0460597ce18145c0c4f50ef52a361e08d3483cf2c342f381e681672a1c5608ad5153a02cc50e49e195aa23d4510480f95462a745348a9b146a2a8450b81e30aa60cf415f40b38fbe02ca3d3c5eb167e25cc14587c683cf2c342f08b0d1616079c54186a7129a1abc3d3831d159229743cb8c688f4f1e9c31546bd9ad218ae315880e83cf2c342f08b0b0f36079a28ac94d159a2ffc7444507886612b40c58b9483cf38544f0864d161a2c2c34486bd044a1ae435a8d3f16122a3c4cd89c113f62b2457e8a7714ba2bcc56c8ab70f6e0f943c987d90aa62ef428380b912ca259c4b58aa5123e23c4449889f10c22504409839b067633fc0ac8bf107ba14540f346bd93c22c2c35e86b316122a346328c688d7b278458686bd16a62a3c57e8a4314ba2bcc73a8aa50fba2e02731cd371a8d00f647888d311fa24542b8803d0941141e3ec874f0c4e1f9c28386e91cde3a8c6d74c69951e2bcc3ec89bc951b1d3c5468a5b15e231a43ec8dd69caf01d42b54e4d958a1f7454d4c658f2a1e4c52949e1961a2c2c34485e11c2a393463286b906ce37ec69f8a8f15922bf45798a77156e2b643db87931cea1f641f284550a72154c5cd896512d223c446988fd122a15c42508e93007b1d4c32280b1007a2782632ce4d1c2a2c2c58685e11c6e1a2435e8493151e2b2457e8a7714861edc17983e51bf62bcc3ec879313f627044cd8ad91cea3a642a9858f12ca25a4478887511fa218448a8cff0ea6305c63286530caa039c28f87ff154a20641668341004a010c0f082329c9b2c2c5868e371611392671b87e71c8f0d8c7144e378fc6396c59f4dbb83ba05d204bc09704aa021c6dd472789fa1c9a70ac79d161537ee3cd8b0a9bcb220c4314039839e00e26e9c33d14c535d62b78b49817a2d225adc0e7016e2d6a6b4cb3f0f7e07f433e4d598a46135a0b0c16103752d761e98b4282eb102c206829302ea2d72694ca7314da292c3fe8a1299f3062c0ca8128996313347314c5785b610a2604cb3f0e2e36125edcbe704c926fe3dd89be88630dac2184bcd819a3aca079c0f3006d2d2605b835a966305dc0d54b2f8bee159a58fc4eb01aa147436f4b1784b636ca157cb3f0f7e0b6c21541d3855e074c11149838f6e260a16ac70d010e0b5470486e50a461d2a54bc5bb06ca))) (q (q (ReplayFast.packedGroup 6 0x8041d4828b051204221c5c02b06ce07dc22980190e4e1dac15d8c6f0c6e28cc66384cd076d0aee0a382bb0bb60e2c26688650635114e39384d308a60acc75f8de28ea30ee4457875110531ea418c47518e220804145840119851c460fb8b3e8def1c44647467f80be0174391462d876e018c0a0813e8c4b1c447604253808a00ac1298b0c8a371abc7504437876e366418d81fd019a018a1edc6ad1951094e31583b907b61e743df85eb0bda2cfc2308ebd1b32051c6d987af170a094c752867e87b71c14230867d007e19e2022c04515b1042676484010bb20e4a022c04515922974552802b07b6042428d8b0c82132bcc5868d11161203bc3098d790f2e163c4fd89c11336154c08483df05d60cec4b2896912d623c4449889f11fa245440983dd1aee0ca42c289d117e2039c40f8625041a200c21b8c748c4b266c4e081070c7d162617788c08a37344475187050a351026312826287b72bec688894c83830f6c1628410812f14e404b41098c26381a04bc9710eb501de73b8e06808b297457e8aa515b22b24604894d161a18b46fe899b13822bcc2c786131af2011452182cd0d1a01dc0848913127e025c4e88c010e621cbc2c4410983c6247c478882880ef290c34682cd03c60d1c3098d790b1e27ec4e0899b0aa601dc45c891312ca274404b87310e5e10242c486691236248c4928baf1022211c43c889904661bdc02180bb0212346c0e046f794860d1c4fd89c11336205c40c8827103a06841d28d5c8b131bdc3a88d4d03421912204c7850f3a153a04bc965127e1a3416686130b121f4c3ad8c1507c21bdc08340778d1a0b340f183470aa6247c4788875112623f437a8a090466161405b80bb0086205c40c89d31c1e10dc74e404595e6184c6bc858f1382266c3168225008a14e43458077122624fc4b289d10c8a068404b87310e5e353416586f71801025e3e984090eb501de22a8553123e23c446988fd112a15c4250806f016e010440b89d30ff607745ac404595e6184c55b804512ca1d245838097144a01dc07180ee808b2adc35c82250c26163c4e0899b0aa623f402287530b0a289406d8475008e0dc42df8ddd002a3a3203bc58f11f201dc6b94dfd98122c2204bc6b9012d01164788845112601126f5c2c50ead30260158b0d0fc63022646c7cf0f960f443948c8c96932d241844d178f6e0bcc68b4de78d62364a6edc241047a0aa41114dcf961a2a0c28f8e489b4b38dc5864d9f92ca23f43a94d89982e30745ae4d7f906602fa6b8c36d0d721ec26a7c6b51d1134de3d8879d06e52f063f786b30a962f025c1ccab156d065e1b785bf170506362df80470d7233a431b8197031a328241cc33b18720c2c0ee88389a5b1f745104d118fc61a9c7664cb585b607e416a4c9b8f2e373a645c92f10ad219e233806283d31e5c40d881f0ff6219c05b830b061e0d1c0f4402b80562c2a5c8c5491721321e3cb80bd0add31fe58c8221160501163cb804482ff15540bf4a098f2e28225adc6eb16b5053e009814e90ab1ed442a47c58f8a33921e0c3c11c1927463ec89d0983f1f6c60f4c7b8e1a3b2244ac79711290ffe2f383fe98d31fa472d8c7897d717d45bc4045869201120bfc01f02fd282643b8a088a131e5c2844091812235fa41dc7b9107526863ca89a08fe3051c3f84b5b8f66322a5a3c783168d01ae3cb806a829f385c0a74b358f6e31fa4ddc55313751f163e28e3495271f646a74a8180c2384a4f0c79517d527462c78d7080370bf400d498d8f2633fa47fc06119350d2e2cf834a91f3167468848f58fea37f2472c5971c05226e1bc898c90971e5c472480f8e2e3ad2324c5550ff9177e27e8c7a8ba7152c6f5451589be1922283c34f178d12be2bd8d9e80531fb401444ab888a23fa18ec28d1b110b561b58dda83cf1c1433c40ad8c2a00f60d08640806b0b44207402b961a17843cd8b0d006a147c01581e7129a02b469f822105aa2c245478ac915e62b647678e75156e2bf43db831d0a72154c74c868b0f2611541b48965007a25a218ec02b161a00d428f879d06390b5669f894d0c5a0b540818b0915b22a3c4cd89c115922bcc52e8ecf1cea2adc57e87b70aa6006c74c853908aa1a2c4b288f111a623f41bd8571094201bc65a42218e0a19dc70a8678815b00d40158b0d044222bc2558369167e1f0c3df831b0632031413e81f1166a1b8403e80ac89572c3401a851f00561e74547831d9cce25343db8b8d1d322b2456c8e7514ee25942a988fd1d25088658680350a3e00ac4a681e709561c1433c84af012e0c7448686e10e521e7411044af8a3e253425787b71a6e2a9452e83d91c962bca257ca8515162a1c7408a81142a2934309899889572c3401a851f005625340f3862d0956025c634831c89572c3401a851f00560b563ce894d0c9a226c3db8b8d1d3225ac4098e8a812f025c38284ab0cf1025e1b885bf0f3a011c655851f0bd617b459f87c30f7e0b540f58b1f012e12ec5f486e4894f1e5c4c1438d9cce3a1c56e8a291ce6174a1adce9314ed03ee5608a9b14362d745364035961a00d43f387d70056079c59f87bf01f61e743cd82af151e3a8c7378ea7190e25945648afd15b229dc3c9855305e62182157c1fd0cf103ee3ce8b0d167e00d43df87e50fce1f5c01581e701f6045418e8ea3044331a41108a850f2e) (ReplayFast.packedGroup 6 0x44c1b580470d4a086c07881d9090e32c406287a10f3e0402078c6a506d6011c6f9811301e206540d6807b1992120c06684b9096e13cc1df8cdf98ae018a10dc21b05b208fa66ec4870a7e12d24e3c36b178d044e08985bf06d6271a199ccdd047e10a4199822299bb021404082d9047e2e542144cb186d6011c66484b9096e06bc27983bf1ca6018a01bc037020207b410a823c938f2f1c58c442399620dac18d8423178e271a658c36b178e37e458c49c799562c621eac0f1035a3292160c2c107aa271a294c6990ced147628e85290c9d2cce050815d166530fe61f858699531ab42d9818e99370b8c15382ab071d27363f18006938b0f0c3f387c692431f943e383118bea25ca137c1e31242273405b80bd138906fe0df829504de083c18882ce8e0f1c1c33e81fd03ea38140bcc4ef00c50446088858a82ef05e40bb832898fb0b340ad8c0c98e70d946f347858d361e125cfc6510dd62e7c6074c6f868628aa630c69b0b61308e3658380981b06ac208485f859a082c42f8410886306b42184c09912630e2600c9611d791c4e389877497f32a9455b8bf314852d265b78891169215aa5d8c2d5039f073c1114231903e206c4018bb101ce08c25edc27d04c50b2e16586ef0ead00ce019802f18fa26e25d9c6ef05921d5a5d8c8270ff6039c0bd4ba58162312a5accb150127024c5244a7f94fe2af25a9cacf164f2af422a8b0295e32b145938af095ff2cec0fc80628c2b185457f439d89d63942046c08d12e220741ce840a962f0e7440e4a5b805e31824ebc70503ce19cc33e49d5941e36245184119885e0464215408b93ae022c4ea41a38346296a582c31d1c212bde34c84528db30dac66f46d78dae1b62494c4830891068e53a81a31251107e20f84231b552b460fe8d6695771e3c1c14ab985ba07dc120404b809608ea556c04d024107ce0f986788f0b0d946c946d78f0a1b5a542cabd162a29fe3458b028ce719cc01f4a15835a3032504c1a508190ed676283b504fa0e52129cdab02d606ea084c2531ba20422502c31d05162e924a4c949151d27665438a851d02299c6178a148ea31d4454d40b38ca202ca06ac4f501a9252e44f818688e713e4239440987520e521cbc409072d24de3cc848e92532b5c53a8ccd144523e608f804891cf11545588c1914311c0e12d87030dc122e63418774915f095c1ca46298f6618a243cc72b0f661bac32886298da618a462d4865890e382a423cab115662aec3a48ab88fe31ae41b88dd88f571fbc35a8eb08ed70bac68a4751953a29a450b87238aa630ba388c92915f91096171827b0849189e0b484328c0b096c38386e48b3b223c61c451f85d6326a251cea30f99123e66e800c88a719ec1458676880313f439143b7844608fa10cc219047d0e2e4ec8394862f13d4156c77b0ee20ab417143138406376a15dc2bb155e167450c42bb8b36168450d428f897212dc27980d484bb0ca45c58ec684a73314173400d8f36003211acb0914861a4455b41b98dd21f0471f418d86760d04517418786762fe2047ced7011d0426156823e80ef13ec239400d801a2b6203acc230f9900ae03a87fc801b00340158b53161900ae0158dcf001900ae5868af31592003401587e70c4e2cfc14381b90212163c2a98613030e0dbc3e283d1031a1f6403b896511fa0d6a0c6ca6114f6264451441878b1e1f9c1d9842b08660f440ce82350c26310c03b4109801a147c58640ff85d61422006c00d15b1011647888610ad60bdc17a8bb2801b01146d2800c81bf0bdc401400d961a003401580450772004c2f68b3f03e23af2006c00d161901de309808e80332bc457b8af516b628fa006c02b008a0ee40068019028e36cc09f85c704fa20a43e34019805601141dc894d001a094c00c8ac900ee050475e83a90402368c14583d10f8e2bf43c98af30b1e1ea44a580b10c26302c476886d011f3a8c3e94077827e0e54030805d0752128a00cc02b07721c4473c400d80560114084800d04be0974730873b001e05141ca88e7076d003602281091c6e094c015879d04ba063400c8147001a0e2c041840101fe032403b87a906261eac58b82e30c0901de12e800d0106051c20080ff019202c47338b051b320184639872900ee2b2200cc18d00560114084825d0f3a38dc1298b050032134c0478083030e037c10082e30c0e331c4b083b709f224dc23a848f0d6618143d4894b01622b246a482658aa62ec20c6c02b008a042412e879d1c6e094c5828367051e06340a3800d0106100415d8e6701fe39e4058816d18e61ca45688077981623b44368076801b051c201800d07220c7413242bb828e020c20080ff062e36cc66382ba81ff051c05780ff0fe1100606280f1015d06360158045021209743ce8e37003206342a98ad084bb1cf412e8e60831b134c02281091c6e00ac047808301be181c66383b7196213e4394893708ea123c0c68e670b0a23f44b2807795f62ab403b8a7e811f00442018bdb00be023a189c147076e0c4c26680af01fe176a1c5c3a904020a246d94109805601141298109161a097c00983b91b46388c1ca81410ace3af42008a04821300ac022879d0ea204241c58319063e0da45f383950722096c12e840308a6020c03d874b019232c4031438b876e0ed426684530032051c39385db18de28ca084c02b0716)) (q (ReplayFast.packedGroup 6 0x132c1dc8bb908460f4400c4423804e004c1dc8b85015623fc69c401999da026c3eb837900320d563ce81d91cce0d545718a2114e63274673435583b220a450f8ac30f4a29c200cc01500261f5c0658c33063634e41b3835500c20a2c13e83b5084604b40a18403010a13543718019150228f45758a29119a29ea51ec7b30e92258c4b588bf10262ae451e855b0b992ae65ad8e2514452a065138ae914f223362cb855b188120a63da8ce712ca258c4b488fd117e24542c28587087a327c56487a114d910f60128609015a17342e586410a0604e421e81a7109e28a44668a0308f51ebe3d78a248f531ea450047af95b22b2453b87a515e5009e50084cb07721efc5598d5b004e35b413e8828804f30040e8827d004e05bc3d4831a804f009c031831b1a7213e43d7867694032a045008ab38bce24da540c3b90f8e13f409f801314ce358403185c701562a02533c05d1a8928061dc87c709fa04fc6ad82811ada018c600816f03a234e2265c3b906d225ec18c831b126e033406289c704fa018c26584fd0f8d132e1dc8369063603344bd8937018a271c18c81d104fa1f9c3ce8a010102098c2b38b7300c6020c3f184cb18aa1b7a500c14b0716100c1c849c78772271a471c8e31851271e70f8da2933f21b4456800a9297244448788bf10da002a471c8ef182504fe1dc87c716d2269c38d816712c207d409f48b986c6265a459c60d0c7d191e0d385a10c8d226e306880090cf0f243e343878e0a0e1a424cb2f04251fde689861b1a791fc62f3848e8f4b038c4728dbd0ea5073e3598799039d1e162aa856b090a23b2368c5b90da11dbe732879911c51d9e30d899e8da31acc368471f80ba096c70445b78fd6335a129c55d0cae23820e7c5b7008e32ac1b88253010602046d4876f0ba2073c12046f582e2180a1a3c347059a078c1ef8bb505d630944b28e2f0412247c4498861074a0e9c37a830d0ca62cda0bfc7b502fe1f2a351c3c30e1e1fac3e3463789f20c7c4b0857b0bfd17ce4b287d48baf2b642eb8a250b262b222ebc2f3189a28920dbcda9010633a4327816b036d15263f985b91ae114fe18e81710cfa13e422285d700c513ce1cf8b16890f2a845398a2116ba2a2a242c86d1785120e4b2889f11fa116a23fc965113e2e2a22dccaf1b6d08665628af1043215aa218c1a70fba310c44d44278c262e6c5b2805a88470e541c7819117ad10661e8838f083d076620c81d91581107e5c68abe883307646484405943a2b546158a9c87ab2a6c0d38a1a821b212408643b7976a0f7c4a58964873b29cc5258a1314d2351c53342d98f661ed457442bb980e018a150c79506150a3e071859719a9087e0fe8062843b1c3c72f421985762acc2cf8a2084271f1c1dd8c7884071964470416d92f6035e18e8e2c807732d44334039808e0dac10d803b0b6a16ec01c403b897233e42418e3c8073003c01c804706d6086c01d8cc5032a06b40908191033200dc342839d096a176c0b784f90bfd00ee11f823d05b6080a01cccb50f4200e465586a3007232ac023816d06d6086c20281ad032a048403d80c302262c6201cc037008e0dac10d800f0fae106420d821d047e0b546628cf9032a0fcc0cc81910b1a16fc2dd85b50b5604844c487f701ae080c089803b007205b6241845f0969044e03189a7191d035e058806100ba07e406b80150be612d43418e0909ae176c676811312c6272a089cea916de08645674037808e0dac10d819705c2397416a8cc5035a00dc14484330fd62c6201bc047001e0b841b58e5d05aa085c01b81ad00c6080c01d80390906117c25a8113086210cc0ca816d0241044e3b3852880770dac06183d4806f017c03085490406119c38f88b90969003e00785bf163200dc089806300760dac02386a51be613d44e380c51166120c22d84b4822700ec35283b68077003c2df8b0a806f00dc1b580cd035e3292008c36b008e2ec411f400f806e0dac02381271792108c36c80c5035a044c10982a1001e087c01d828f00760a8401b86d9035a011c1b5812701a21a943c2821b00223772147ccd91b5212dc14784f31572018a01dc0370db2011c1b58127018a044c15081ad001e00ec2418b0c843f162c240821e8543084c01b82a105b2108c02386a5090e12e429f8063076f07dc16d82d485b3021401b86d9035a0dac02382d90d721e74655841f084e388c1db42d982262c62109c113008e084c66c8ce88427011c01b86d9035a2f2416c400f83da084c00742d98c6e04663cf8dfa8227121401b804706d6049c06280d10846044c45986d9035a11fc0088a0105b212042418119172a1fc43d24119806e1b64023836b024e03140688423022622cc0d6847f0022280416c848109060f0c08c87e70f491216023836b006e049c06280d10846044c45983c3090a018c0fb8e68890b116c27a84b281e313f42ff403781e200dc35c8b0a88470dac0668333835e332210cc56f03b315542a98ad2822707b41e18e68806f03c4089836b008e00dc04180f701ea06b47618dc503b2005c6ef41d982260dac01b81ad1992033407b80f101ea011c0418da91bb607dc27a8062806f108c078811306d6011c06880c5019a043c01b80a9066612dc23f848103b2040416c8218806f005c0f68d95177e003c01b84851bb90cce054845b077e018c16d833281e3) (q (ReplayFast.packedGroup 6 0x22c635181fd03f629245558c6916221e8453e8ed1167e0d046708af91392269450387830f021df4576860d178625944b1889f117e38644ff83290b962c3c105817d014a13142618b2485c71a8c3878b210dbe290459f84ab010a150c171877487d31c3c1f489cd1aca2c2a1f4c70f0cf90eae40e83e9104622c43c1877d07560e0c09a88de91c71dfc3be86ef048e1b5246fc7830efa206c4118d0f104e22c412583ab0701236e1a78319112f07f463c4877819a0d4c18d4707827e1c145b4800702e21c1a371c6e30f8d0abe38d82ae907b2f9c18d48158d222fca3d2c69118291db610f83188ed70da43b6473d885a10cc15582e48e770d9c18d461986c62a3229fc70516d205c403182890a7e186235cc4ef09f20e1a324c9190c8d17f630685cb1b1601fa23cc4ab0a461b8221ec73b0e7a1dba1b8c6ad02250db65148a7b15ba038c2c9815c8137020c04d431385e6225c67543118dc2148c372429d8ed62ed20c8c5f91c39036657e879301b10416188835481ab1e6c06a40d996122adc4718afc81ab24dc2fe86490f861f8c3eb836d003233b40ec80d51cce0a7406c8a9b158a2b0c0c88a1a81b333b440a8cfd01b22a744cc8a1c81b31ed41bc80d912ca258c4b488f111fa22fc48a8c19117a161421e8a1681b3339c06c832307be29c206cc0d9020a29a206cc99901b21e84512429d9cce07645088a5914ae293c0c8c1a71296190206ac93703b217f43248ced0fc61f5c1b6801901aa294c5308a5914ae293c52a858f03222f0c52587a114b906464b2896911fa24542c389810c82036c6f08a5081ab1e643ce829d126e17f432487c30fc61f5c1b68379159233f406a8ced1a7e2a94189899b13822b9c5788a7682c30e541c78191080503561b886b9008e16fc06a8083010a100c6d581610721035606a8da886271b046768ad315aa2ac43dc8edb172e2b3a14ec79d06e224dc0ec85fd0c9233b43df87e30fae0db400c829d15362b145618acd14da2b0456587b517860edc4b1896901b622fc48a85cb130212f45578d9b18f61e6435c80470b7e3284189812702d2044a14ec83d126e340c49b836d0c921f5c2fe87e303b233f40818ced053a23ec488896308f2163c2c3864101b606746508bc311be2aa223ccbc315390a761758797126e17f432481d919da1f8c3eb836d117e0a744c789b915ba2a7419d87b5076e238458785cb184a02940be80ed088207246a0429d917e2dbc1758379126e0db432487d70bfa076467e879719da1f0c3df80190b1e21dc63a88bd190e112c23c89b5154e1ed458785cb025a12f426f86df1d92097c3948b2d0fee2a8c0748455053911e61bc89370c921f5c0ec8cfd19da1ed419d8b6f0b1e321c45e879718ea21dc45f82eb11c22c3c2e5843b09be1e94489889f11fa0f74017858502720a7423c88da8f4b02b431f81390a02236a324ccfd19b624dc2fe801906da19243cd879d12ae29c406c89370bfa006453881d90f4a295450e8b5513311e9649b85fd003226b43d28a10935b24dc733837913222eb450f89ad15e30bac3cb87dd0f6a2f0c3c28d79076e25944b18509089e039c47e845518d929c654e8a4f14d2264450b495799b624dc2fe801906da19243cd81d906f232ac3cc8d3f154a03bc57387dd0f6a2f0c4b2896312d225ac4788893117e24544098b0f0b9627cc012863f0c82137452e87b507be1e5c175833b076e2d845f889571a4503665388a4b1426155406c4acf95ba2a743ef8c28918b2e3c3e3429d917e1e5c4708b0f087604e442788c510060a7422c4abf94b22b545108c19168230ba40aca57153e2b8c4cc8a1e8c8f1f7c29c86468c9324dc5be436d926e17f400c8ce106da0ecc67287e709fa38cc3cc85ff07a205ac21982e115e62b9c52e8b090c1a1ed43ec87cf12ca25a447889150c9230a45c18a24875f0e441d7816700c50b9e2478ac9102a2b9a12fc25f0729042617380810211166656f8a2b0b322af255cc79f1b692a0614582008b3f28ac567859f157928ee1f9838e92a71d0c3a2876e8563254c15889f987e61dba03ec07d150228ec4fc856695030f0c3f5867102d62dea51dc7bf147528f656f87f715d928ee1af80c903f638a2064c3c31b9501f61e1835f0f7e01f45e38319019207ec2b386711c5101f61e1835f063601f471d407f99e21f2a03ec4fd00fd01ee03d807c877f1e6458c40d392ca2ef203fc35f01a60efc15d407d80fe01f43b74a0194562bb453e8a9515be186c2ad8c9d12e927e602f897317991d063a0873f0edd26c66358ced13622d54726879913f229cc3ee8a6893f32a944dd8d2c936333b467889c312ca23f43a887990f5d265e5478aa514ee2d7451248cd943a28ec5588ac106962b5a0d4c27b05c9067e5bb8969122a186c2ad8963117e341c495872b01d2039c2e58641033e13140d486ef10b62dac36a432b8e1e2ea20aecce716ca344a018c1dd0f2a000c68f830902ba27e2017c02f00620cac4d842a38f960a8c3e748298d622e723d4c2130dc717dc4d344cb8e0a108e33b84f912010d562fb8d608137021420140198f3600646844027921e21b43e7401994021f9c00c80270136265a013c027077230cc0fe8d6c81370ee42658a010fca009c5598ced01361f8c3eb83790f520c6c5f3839107a20d5200cca010fca2acc01387e30fce) (ReplayFast.packedGroup 6 0x18dc33e422d834e0d0c32441b9833e2c6475481b9134e067c7548ce10f2e298c1718b19029206cc3a7867d0ff2001a0dcc19f19c21e5c53181b312c102b61b28320811b0d041e982cd121e21c445a8609015a14c429b808d10322c8c021820b045906ce0d9819f1d5233843cb8a6303ea07f40a48af916320b8c3c0877d0fb206e4394872b16162c4438284611ad21b8457684bd04c218342e58085117e12ac4888529119506e6171819f19c2052457c87d903661e5c5318b191d521e043be81b916221c142308d6915da12f42fe41b9833e06cc54a81b919c2067c0a48af913922694503879714c62c6475482e30e9e1e0c3c0877f0efa2aac3fc83d9116218ac4b18aed115222fc495860d17da1b5461a83808373067c67081b30f2e298c75481fd1632101c03f8b3f15d901fe171819f19c2052457c87d9152a27244d28a070f2e1e043be85c50c1a246403f41b3833e3aa4670879714c607d40fe814915f22c64171874f0f021dfc3be813f077206cc38287190b8e2c443168747025a2bb418d87f9082e183439581b90b9a221449841b3833e33843cb8a631d522c6409f82e3029206cc3a787f883673384171819f1d522c643cb8a63029204fc0fe8b3f15da1f5c1dc8af90efa18340d98b8507a2105c3e7831b12d205bc48a8063185213e455e887f0ced06ce0cf8ce102922be458c879714c62cfc576860d1d5204fc3eb82e30f021df409681670b9a018c45f84ef12c61f2c60787290dbe2c420a4c19f19c22c643cb8a631d5206cc54a813f0fda2aac3eb83b905c61be4588872b134a281c1d585e118f22bb413381fd055e19f418f8319067212bc52482cd08da258c4b5892b1026360c0a4840b02b600220a4c3b9063e0f447688b8501560522236cce10f2e067c5318b1903662a5475485e115da04fc3f687d70df22c441718bbb16ee144476843ab833e2c647548ce10f2e298c0d98a950f7e04fa0d9c46d19c2067c3cb8a6316323aa40d988970cf906ce0cf8ce10f2e298c58c8ea9134e19ec1d583d107b20f945558a7d0fda06cc5c343ab99c2067c3cb8a631d5207ec5248b19134e054438c89730dd2255c171819f0df22c44395863b134a281c3bf8bbb0c52258c4b388a91256250447183ab182a0b34348853b0eb10eae0cf8ce10df22c443cb8b191d5227244d28a0715561fb45e78aed098612fc1d5467b833e2c6475486e908da0b8c670879714c61be4588872b0cf61a2446d898116e229244c78bbb12ce250460a8932931f067c6708ea90f2e298c58c871912e6255a4c0c19f1615255e3eb86e291b70f641f28aab14fa0f0c46d4933920a2aaa236c19f163211b463c453b89ba140429d446d99c21e5c0cf8a6316323aa438d82af08da00fc57644af8d620d94257446d99c21e5c0cf8a6316323aa415783c903fa017403082e30df22c443958905155622c44b28963113e22fc4958d83131e21fc670819f14921e5c5318b1907923aa40fe806104ce27244d28a0705c61d3c3c0877d08da1afc00a843502921e7c53e8adf1c32186c67d85cc8df333840cf879714c62c6475486c10e0a1c1c04c87d71556255c2f085f718f217d4576826703fa0abc6b38689130224cc54a86f91492263e358846d002a39a2499cec90e3e148c25546f985c60b34670819f134a281c3c987830efa0f64458896312ce22a44a08c150eb6139437c893310460e7c099838293031ca448b8b0b0d3213b24abc19f19c22c643cb8a631d521f0c38340f181e21f1a462c3cb118925563f38619878618646b0419f99c2067c3c989ae92970d5418e892091bf038c1a28c17183a2e2a35ccd9f0e91175e3f28eb08a7f1ae429f419f833e1e64670879714b9067e3cc8b0d0f36067a28dcd8b0b99121e00b8b50846b362c2e5419f8f3a067c11a836907860c6c06689a7138910c63568430846b006420f867505c61d3c4a68ce10efa1e642478e9919da25a448a82350d5a2bcc6148ab6846b19d4171874f129a1df400c841f1d32259c4a0819f086208845798ea30a360b8c3a7823517f110c6157837107961daa0cfc79911be0b8c00c86751cce067c24386130f021df43a7894d083e2e6c4b288fd13b21d4421885d71425121e20f874f129a1df4243889f12ca1e6474c419f91be19d4733801905c61d3c3c0877d0fce2a0c3838ced033e15a45108a7315160f945b38c16833f33b42038e6705c61d3c67087970f021f644e5896512c625a447e88a9117e24ac48a80330ea627644e889f3175a255468386090a621e64751819f14f2238c1d5419f8fb21e043be8c171bd22fb40cf48df8cea00641718ce10f2e1e043be89b913d6263c56a8a8714de1f6446f84070fce2a0c38389ed19da2b6c607872b1233258c45488bf1256341c2e588e31b06130c1d548df80322a1c1f282e30cea2b543ec8e670efa1e642478e9919da25a448a84048f8307ec63089a70f820c82458c7db13ed19d63f289210dc60f2c4d342e385c60fa66c08b1485c70b8c1f44627878619c43b2862706350fa667083178f263412171c21105c60c5a1ddcd430f8d0c5e670879714c61a9c3f1870f0f8e0c5c7608b78862f1c3c3f187c70d4e0fa46c383bb1c3a035418b43e98e1e1f8c3538c7712010b8e38782e30d4e273433b42e38e1e0b8c6238b0a85c70fa40fe81fb0cea2c2c458873905c5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe644fd8a8f148622f40198c87131a15ac4c1833d08762772080ce6f00962382057c46d000e1a7457e402b8f36001c34e846d15fa001c34e8ad9015e00ac32680070d3a022c35a846d14ba2a3c5738aa512923abc3ca855b0f7a0e6c44788a7115a21641c08e6f04861bfc72286e4815f001c34e8ac9000e1acc34e8ab7000e1a742368afd015e001c3598d871a7e022c0ec803f0d3a115472c88ed11e623dc5d78b45113200cc53b89fb007e001c2ba845501161a7435a86890fc629745528a4305d62e840ef818d0dd209bc26d83ba815f107c003869d08da2bf423680070d6a1a740458cf10d662adc56481cf12ca1f5439488ab0d1229dc52e864d151e2a94521818d0736342c22a8a0d16da2e8c737408b800e1a743f840778b2a2ada015c7e303222f92006c0af00f5001e00680070ce205bc38b8d6d167e11b437f8bdd063a1e6c01582e10f3a035402581d9007e11b43cc873b1cde0d6a015c46d000e1bfc38b8bdd167e1e6c6b6800d0ed21d7c338816f02d6059c18e87150dd21f8c3cc879d050a39bc67681d9007e068c08087b100560ce4025807711c2215c4318d3f14ba1c4457e8873113a2d14408802f07ce19a40458d751591040656c8e6f03b20b6452e8afd007e2b2443188110b1a306472b845517fd00ae737863119da076401f8d9119360e2c1ca841507e6098c3d8876f0026005c2c6810109b20aa429585bf08ea0b6460d803f14aa2b0456a8a1d13b600aa15cce6f007e2bf472b821988aa2ada091c2d90e2239bc01f88631022086457e803f10ae2d1433481231dbd08ee5aa8404824708ec52f8a2f14ae048c528423b847629145078651005508ee0f182bf143e289c50c81238ca21a3c23b404b95122a443de8ae8801b001c338816f0e2e35b423686ff17ba0c743cc879d0f360a143f1800d0ef21ca400387171ada2cfc3cd81d908da1bfc5ee8ced0f3a1e64338816b02ce0c7438a804b024608ec03b80850a4e0e441ca809b04c610cc00b87ad08e212c2091c79b03b21e64737879d007e0b9c3a682b9071610bc1b3404b83b233b42368e6f007e0354753864d10c225943ea8a7707ca2a3a006c0070e2e35b459f879b03b211b437f8bdd0f3239bc3ce803f0ce205bc0b58167063a1c543f1800d0096153414282e701aa3a9c32684ad10c210bc4b2812285cf1e6c0ec87991cde1e7401f82e708660dca173c7990f3629740ec8e6f0f3a00fc173836f06e7026c6c883679d4e0d6e3268d1502450b9e3cd8799119a03bc158c2e714490a163b5831b0f5e22e2025c0070e2e35b459f879b03b211b437f8bdd19da1e64737879d0ce205bc0b3831d0fc6150c025823b14ce1dac18d801700921eb424884b684771e6c0ec8ced0f3a1e6401f807707220e2c3b783f305b21e64737812312ca21840d1c79914ba0bac07741238f322a940778af317862b9a03bce6f007e3a9c326886310b2220c4478077032e252203bce6706b5012e01f80d519563a9c733873b0c9a218c441835a801b1e6c0ec8bdd0f3239bc3ce816f02d6059c18e844b00ee154425285430952005400b87b114ce012c00680d51a9e399c4d883ae809700fc21781970562399c1ca864d1d4e395c564400d9cde00fc1b98123020206546c8864d1d4e21644478948800f11b43f187c7073205c43cc879d0f36003400384f900c62de470e827f05120a14326841f0ef61dcc66787290096179c2bb85f10af633b425581a30f621eec372833909523a9c3a687d5047602044b283730376224c44f8d53095e036c12e404b89f211cc247854b0bfd00363f187c7001a01845c085f50bd617e427a87710096271415683670f6216343ce89c50032107c39485f9007e1e6c2f581d90bea33b43cc846d19e21f544b2896311e223f445f899b154a2b2456c80ef15e62bf45478ae70fba016c2c380e71826172c6928d1680971f8c3b887290f360764676839908da012c672841d05c21ec4678858d0f3a193401f879b0f3229745648ad901de2bf44fd89c114862a3c19e806b07ca2d246f642a9955a170a025c171055a03541e6400d8f361e743cc87e30f8e05c41cc846d00c625cc5bc8e1d04fe0a24142841f0ef61dcc6678729001a17842a58cf10346012c0e789650faa088e56c861b15cd042e0858ae4839f224c4a4404b8f56012a0d1c2a904461d3400b8c52801b1f8c3b987290f3a193420f879b0f3211b43dd800d0bfe33b42d987b10afa0ce40588cf10faa25944b58893113e204c4a481cf03460e741508a11149e36dc52a44af949629d451881e30f2a0c22006c7990bce0032236c70f0d4e1f8c21143af9422293c52b8a4d14aa292c30d8d8885530adc154877287571f6c5ad43438772312c1ca80ab02c6271a182c50b049e220446e80730c3e1452171c1b50fea10ca0dcc6a90ded06ce27e831d075d067e63c83c51bfd05261828570807f067c58c81b31d5200fc38c867d033e3aa458c83ab19c21e5c53181b9078606cc0a486730c6d00fe0cf8b1919c21e5c53181b9078606cc0a48ea91d720c641b08be700fe11b401f407f97a6275c31b403f99c21e5c0cf8a6303662c647548b1106860eac0dc840719c21e5c0cf8a6316323aa4171872b00fe2bb401f86bc875733840cf8ea916321e5c53181b3075511b6693813e875719e41a1c961134d0c863958b3484c3) (ReplayFast.packedGroup 6 0x47e18e804901fe15042dc808f0f3234dc3cd811f096e12440c9845307761b8c2004193802e0c745338a81063e36742f88b0c823f1e6418e85470326047c30083bb06aa11c4502872683270c7400b845f08ba299c5408d9d063d047e3cc811f0be219d42a8411f8a82151c08f8ca90776123c33f8602823f1c74393832f09aa245a07fc5b901fe1e6458685b90f623a7c3cd808f06ba06c418e8c790bc217dc6b086e3050217f40db8161010a02040c98639023e193a0dbc18d044611920d8c5b90f6206dc0d8864f11f212ec25c84430f322c342f889010aa106c62dc87b10362363c3cc808f1b022c3410985f1095e00fc52e82ad9bae09ee3ed8aa4836316e40d841b78bea34620d8cce9032716e43cc879b1b51023e35987ef0a96023c0c9806109f60ab20c9c08f04f616e435987ef0f6206dc1ae8e9f0a96001c3cc879b091e1bd4301805d03620ab432781930dfa16b4721851d0e99064e02e82ad15de11c43928193002e14840428cd1013610920c9c6070c7202046638e430e521192047c5d30fde152c2dc86b30f6206dc4bc811f0c9e1494303827b06ba3a7c00387990f36123c4e78aef0c72005c04081990326352c72187290e9a119404787011b21119620f81cf0be509ee0db85b90d661fbc3d8854b04f615f408d897884f71fbc359879b0f3206dc2dc87b10a96117423285270da2047c2ee85ef0c9e09ec2d6c085010218e213dce430a3a1354632874d0ebe09ec37245278cd602142938e42836f152c3f786b30b7203fe02487990f3606da047c54b0fde2f04212877a805f2acc681879d005e1f5c3f38cfd0bfa06343cc860d0aaa023c4b2896312d6224c45f88130b96159401f899b13f6270453b8ed7154a0bac19e8075059a082c5fb8bf117a200aa017ccfd1a661f645598d030c1a00bc476886d181d00be3ce87d90cb617f40c685550c1a03fc3cc87b10f360ce43e5896512c6227c45f802f0b9a172c25f84c515b21f642b2803f0d72163c63a84150a1202942c440ff8c1a06342df85ad108e29ac07f8ab08c43036c096800c8c27398c0a5460991da2ebc68945fd8f323a8a2e1c7e5109115a65398569165116c639c86e08b3b1ecc3958da085570f0c1558318879335b41e48d6d03fa167418f45a588c619f22cecd6d03fa17ec4d3857b0cf909860918d6d0bce1efc0fe82608b2f247c4308ed905d629e22cacc150aeb257c6b1454d87c632f229fc35312f50b4616884108a771d045ca86868a5730845de45158e521fda101c2f50405144627a854c8a171d043ba43f78c4636e21fac3f507ee1dba27ec1f1063d136e31f864109ca2fea26cc4af152912c630f83e30f9d12be3cc8a8e895b18845c440d781ae0b62241c8e5176e165c30984828953164449188111821098e54a826319e1116622c88c30a791296170854b0d6e1dec37f870f0e2e2f7224cc0b1001912261f18c8088ef21bc1074473892a12642b5410d821a15ba046c7df011911be1a0885e812f1f7c04b446d8f2a20e2022c79300890b9e00382e685531e5415440578f2a015a213c58f084d08b63ef822c8843007c599426f8f2609ba20ec7931825052e3ee889a81971f7c40a407b819601ea0a1c14300f5030e061807a818f031c03d40c5818a01ea0a3c14700f502ae055807a802b00540a540138026052a20ac01f0aa6159401f80230ae1012e0258ac8880b256450b8a35068a29a21e6ca8b14e62a845108d8915a90eee3828b0c855710cc155842c86db2b341b68aea875f16d40c7439d82de35b42f380cb04fa271a1b9c3c30f8e05bc3d389a70516159c27e8bdd0bbe17fa1b3c3c300fa1f1a155c2ab1c710d6e34d807d0b610d2e0c68e010a7d0b9e4aa8e288323064416cc5fb1ac10afe3da829c85730f2c18d42a985d6078c42c859c80af0bac0f18056850b122425b426f88aa1a3c5f742638bba24da117cab31a3108665dd846e833f163431d8bfd084d063616c8ab31cfd048e6b6871b1b0904063f287a8815f1694334408b943e286423b8a228097289457987fd14b900ae2618e1a800f1e7401580070d3a1f8c0258e211591012e080808b000e1a7452e8a770f36088c025402b8202001c359869d0d6a11b409180af031a00ac3f181b506de067a0c6c123000e1a743ce810101161e6c6768a7700962972091c00700561f8c09140af95fa063455b402b800e1acc015869d156d00ae04580070d3a2b9c01580af0032001c34e8aa518d22bcc2b2803f18261f74476886d11362a3a0c6ca5d14860d2c512402b8f3a022c003869d00562b9c3cd861b15b1048e1b183c30c4e1f1a035c06b15b1040604580070d3a08bc035c55b15cd012e0158bd5000e1a7417580af0f2a00ac04586b30d6a1a24236812300d60264737804b10ae2d1455b8a4317ea2b22035c46d000e1ad434e86b301160bac01581231a7e086408087e3151e1edc0c683bb09ea2b241f2806b067a290a035c5b707320bac00386b30d6a013434e8ad9065201ac06d80b11ad60dbc0908421035a10f475542198dfe012c0c6c2b91591048e04580070d661a7435a846d1b0e339437486ff0eca242419c836f024504060578795000e1acc34e889d16de04046c38d3f159208642b54101815e1e54003889d0aea228c441889116de1a74175802b01161acc35a846d020202642db8d3f1592)) (q (ReplayFast.packedGroup 6 0x218c408888315920404046808b11ce02ec2b941018fe60dbc0da890b0831022e045808d0d162862047c4bb08c100be080879b045e0db40ec80ef0f3a1e645648aa51dae04a4512808f1b0234643f28cab005e290c57e83bb075629744a58b0682531e6c117879904462b640778593025104063cd822f06da0764077879902022b641118ac9154a28940b28129937636240d184af00322c32080c1010f5636043cd822f06da1e743cc8ad915ce2adc5528ed70fb6339c4b288f102522bf435785d7161904a65648591007e115460841018b7a0db411780ef0f361e743cc810106d210e4094419789461182094cd81009a2b645738223156e2b245528ed7148616443da87db06820b340ae854f01b625ac0948813033a1042080c36d007e08bc077879b0f32065c6c08a5d0ba22a9452187db00362c3408084ae8ba32bf41ddc1d9007e266c573822315922a9452187b50fb60d1a1b6c5f11a3101a61dd8068809f013c1b64089809e02220c0c3bb009e060207fc3bb01fd136e1dd804f09b500ae02783bb00550c161dd804f060913ce02784f28063013c01844218776013c210417f8776013c0bf45c38776013c4ca4347809e0eec1a342318776013c118446f809e0eec23745bf809e296a0f4c3bb009e07a204bc3bb009e025a236c3bb08d916e61dd88c0808b0eec02245ad8776013c4b845978776013c34b45898776013c67d45758776274a2b1c3bb009e2dfa2a3c04f077620aa004c04f001115061dd804f13bd14b61dd856283c30eec02781e089ff0eec27f45278776355a292c3bb0f9102461dd80908a430eec68041078776041a28ec3bb100d14161dd880489e30eec3ff44df809e0eec41d44c98776200a25dc3bb0ff512ae1dd804f1645128e02783bb104d12461dd804f1015123e1dd804f104101ce1dd804f00e511fe027880888f3013c4114059809e0162238c04f103d1196027881c88c3013c40d44438776013c5f6443b92d224546138b08832f1e6421c408f8f56065c0474439800e2c32218cc4f152910960d680f702490a9e062831a83530a9c0d4441f87020e240ab8b62883310cc143873c882b344c1928ce687770eec4e444058f760b7c6b643bb8f322702084c9e501bf07e46b6406985ea037a033c081010606c40b0406580ca1bfc3f587c70e721bfc36f84ef16f101960038b0a80a71adc6d34051917a039c304402d8d06042200ec04f003a00b459c404f80ca019c0288069009e014c1dd8d4c88030b841b585d083670ecc0d987c684271fb40d9821287f31ecc3e743f387863a0a1eac3c30c5d0f3637e85b08503079c23082af0e0a19dc6b482811ada13b21e5c27f18f10eee3cc8a06871b0a5c16743718a0a19021b6c9c9134a2c92044c2751c8202221aec33f08fe25d21a5c6a11b4d02263308088865f1fb467942e78876172c02d84df1a4a3482156c5310c1618fa11dc78f0b99086621c84c8807b183c01e419f9a4a172a0c0c809103e214440184390301042e063857c81f7005c08f408d8216288c53a872315ad01260178d1906c61f9c173403381c61ae2017cd190f361ab40198937047617f40c680fb011a073c02480fb011a073c3568033126e08ec0c6879d19da3b744b5881312c622fc4b2889f112636042498219033e2bd451f802f14b108ee0f38705121a19dc23c86e484331e746c085bf126e03ec676808d039e00cc356803f031a3b744b2896312d225ac4788893113e23f445f89151026067c6848c750b1e112c31f8d1d00b5067e0ec803f153629b44f38acb131626dc51c8a5315822b0c1ef833d05d635dc1ee82cd0b96077c105815b005503fe4b4891512ca23f44788c750b1e10544e88279117a1624284404999da076402480ff15c62b145108ad514b2358c59e8c1881ff1f2c59e8e67007e1f2c4b2896911fa245411d86410c7e16142968475096a112c2b583d4811b023407d893700661ab43f38ce50f8a0ecc265834b0f3a1e6c38d89a707a20fc41f9816b0bfa076467687d50ede1cf44b2896906de23c444f88fd122a399c694838d01fe1f6431f852d033e294c5608ccd1435067e3ec8049007e396422584bb10ca067c56c40ff957e2b12046c0fb126e00cc01f84af011a1e744de879b03b233b473380ff0fb229cc51f8a2111be2b5207fca47145229ec46f8adc81f71ab43f289a901fd023635685bf011a34d43f280fe811b26f43eb8d31039d00ce55986ad055e0dc44b086ad055e0dc41e5815103ae02343ce86750d5a0064140843109261e6c019408d86c61f9c1b9831a806712bc0e78405083e1edc1b68e6703b233b410c83cd12ca25a44368845113e23f448a897701f61d440198ced13ea190411d81a713aa284c0468a1e8503079c3828d690cee12ac233845f010a262408f41cf95f6001c4a641b785d21d2a08fc6e10dca148c26a40ff811e03fc2a3811f0f321e743cd8d19042624843f889010f8e12bc20f8b0918f217dc2f887b714ba06dc13f803f039e13c46eb8ad912ca1ca43ed87d50c362a7a13dc5750eb5047e047811f0b721ec41ae8e9f01fe151c3cc82ad161a1e6c6c087f1065e170c70e818d1cde1c842f88a5d050200fc0ec841904f6128c57e859712c90cbe0db831d06a906de3cd85fd036d0ab60478d81195200fc68c8a5d02020ab425741b1871e064e1fd83f90edd) (ReplayFast.packedGroup 6 0x5f437283b51622035454a40f195f22bb453e8adf007e1df45ea8e7d162a28ac4a887d901c628040ae8a3d07a2330c07740c9800e1e8453e879f15be00fc0648a49042203c45708143025200fc71680d1007e35b43e184fc8287001c570803f028603440cec03f160a35b20a1c00715c229f456f803f025328ac0948b150be228ac56f803f0f021df457c81a312a21f6460b88df11fa2a544b28c8d0e922c42078c211007e03c42fd89a681e3084401f81f31ad903260038b19000e1e843cf8adf007e03c457081ed1b9a28ac0648007007e29f41098aaa825331a45ea8af909062aaa078c217000e1e7c56f803f0efe1df40f781e7040e19e40ea8b11162a03bc37482430daa24bc4b3874903b101ee03d80f10422269c2fd803e81e30844344807b0846001c0a18a95007e08442f88af90bce2bb46b6812914c601ec34484bd173a19e455e8d6903f22c445248691162a2f54555839b01e1050e01f868900f608446b681f3000e179c57687c30be217ec0948a63173a19e433b8abd03f209f423185770af629240268395071e1a440a183d116162c543d08bd514fa0dd40dd812b009103c60038a95134a1e0c3c0877d07b2052c3068963115222fc078412980f605b4108407b80f6024e0038ae080f70844003811915be2c0c4d2803f0f0206cc55581cf1492024c3478b0b157a17e42f38d6d0be22bb41338af91dc239b4094807b152a20044b1896912d622fc48a88131a0e06742f18a2a833b0b040ce407b95da25cc25e87810efa01ec09685cd117e258c5db8d2e80f700fc45783b5125201ea094c1190422001c01f85f11cda06cc7708af91ada099c0e78093162a17ec33885e715da2c0c2fc897316162aac56f8663134a1e043be857b0c6e0ea42d88b11097e04a454a8da3076a0f44096851b173504a63c0877f0efa20044b188bf1256341c2e68443025211820e7c211007e38ac0e7421f98d208420e7c00703662aac08c803f039e2b7c1088a2b007e17c457c848314fa0d446038d6c8427120c0ecc5f115f1073e0688eb283670844003811915be12f401f877d078606cc0ec8aed039e019416c8099162a2c2c3eb80930f42003c03e8a7d1456254436f80e30a2907662f3803e839f00fc00385c5039e024c5ea8b14839f00fc00381b315be1df40078a2b06ce1f5c3f587ed161603bc4a887a1147a038c53e41b397aa2a120d1caf90c1a329a0cfc7810efa244c48888fd117e161c31085cc833b069c5f0864109ba14042d084650b2d063610f8e8482db0f2401f41658bf22de209dc46910520e1a094c1350ac61b52080c1a10b5903c6221838081df17f446340df8ede0fec1cb40d98a121f3a06acd07005501ae5248dd314f90126515879f15be038c66688a311060a3c6898af90b5e1662017c1f504a1006609d8460800f3464077800705e612bc00c81a2800f08bc3cc80070f6a2b9a003c79b045e00bc676879d0f3201240e7854f12ca01ac01f81d910c21e6c3cc8ad9000e00bc0e7822f0f3a36043cd81d9007e33b43cc854f12d224544b188bf12ca23f4077899b15e62b9c5648aa50b1e1d4c3c280e714060b9a035c79d00921e6c117802f19da1e640e7854f12ca227c035801901aa265c56c40d596ae0da40b6406b805e1e6457980490f322a943ce879b045e00bc0038d81009201ac06a8ced0f32073c2a78969122a2b9c52e879515fa32a45018ab681ab1e6c684407781be19e2035c0490f361e6456c879d0f323b5c3ce879b045e00bc6768799039e153c4b2806b12d6204c4b18af312fa2eb443088fd113e224c01781cf0f3608bc67680ef0f3203545738aa51b92061c0e480e70aea12ec57e843f195201dc65d40d581aa0cec55240d5999a159445f83270652072407480e7154a20cc02580c106160e6c57385cd0b9604e4220808d8a0a2142025c3a7141101263cd822f0f32012c035804880971f9c3cc803f009602343f3804b1c4e001c723408d95fa1e5452e404981b21f9c003802f045e03bc3cd8799011a1ca42fe8e27009203541d980190f8a1c7c1f880f114ba0b940b5843306de0ac456c4049800e00bc3cd822f19da03bc3cc84af0092345c0808d80809308bc017800701b202342fe8e270f3633b43ce8799025204045648049187504a60038b0882031f6457940498f321e6c117802f01b22b6467680ef12ca012447e872281b31f9c07783d107ca06cc257408d8f3608bc0178ced01de1e646f787d512ca23f404680490e462b62046c799011a39bc7138ac8811b1f9c3cc8ac9009717e46b68b790e361f1a024c0071b0225a448a87e70f3608bc0178ced0092012c56a8a1d0fb230a41b783db1561012e025865b000e36043cd822f005e33b43cc8af314ba1f6421d80fe80971f9c1b18b5f151a269a024c7e7000e1e6c117802f19da03bc3cc8e6f15b218642b2896511e229740248af315ce012c3ec8cab01b1022e3ec80fe8093290c4b188bf12ca227c449833d06fa0ca45798ae715fa039c3ec843b033e109a017c22f0f361e641b6803f03b200bc68c8007013224140c685fd1cde012404582231bdd022e68c802f01de0f441f28213095d012668c800706da00bc04585490092068a045c799005e346448280991cde063400387f30f3608bc1b681d9007e03bc3ce8c79078a1f1c374828b050e2c241ea8a5d05d6))) (q (q (ReplayFast.packedGroup 6 0x9a67008210838b176c0ce41758f6e1f3a052c64d08d213641f48737106e0df411187b719de0e6c1db8c2512c625ac454881307b60e04025840b014a09a40e28174843b0e6c5324007800e0872234c007162501ae003806a88bb001c5ac4453800e39b20d1c007034510c60038430809f001c0274447800e3b8a222c0070c2111060038a84887f001c55c443b800e167a21cc0070c9510ae0038b52884b001c5934423800e29fa20dc00718fd10660038ed0880b001c77043fb800e3ab21f8c00716010f6e003897e87ab001c63143cf800e36d21e6c00718610efe0038e948777001c74843ab800e278a1cec00712b50e5e00389508727001c5f14387800e17021bbc00706ed0dfe0038a4886fb001c5554375800e1fe21b7c00716210db6003837486d3001c55e4363800e2b7a1a1c00716350cee0038a2a8667001c35f42a3854616fa197ccf50ab6029c4d18863110a1732194c00716150c9e329865504610c2e0038a7d18de2aaa174c0990421023e178808e85cb001c4d28a95162204dc099808e837f089c0df40af815e300a171c7d918510b662c485ce8203069408041098daa042436942c183a22f6a07bc0f7049d0afe175846c851720d407641398f6a0bac19d8bb5076e0afc612896512c62eb40e48893117e17342e580a502fa1104264884f013e0a2c09c42bb83221f0c6b6825b07250ae62ad8de50b0d0ace3c080490b9506f60de8ce6856306841f1840c811f131425f808e83630ba437286e102c2148c0d842a58e5a37aa145c3a70615067e2328db0814302840cf428992e621dc15d428786a625cc43b876c836f06dc263423d871e096c6b641a9885a10a43f581a884730eb418f831b06be080211ac563165108be1e185b6829f17ec0a7422d87e227e2090c2e105c5030e1b580c30241063e34c8b9d045a1c140c7422d88d21a6457b8b9d045a177a0c7c18f0b662c62116c699173a1c3c1df418b85c210ac5bd8da703161d02111c00714f908761b28cc9194a16342d580db19aa2b7a10bc7d71c4102b60fd89a712e602b2109c0cd1675082e25f85ca83e70dac66941ef901e31e20f6c2e1121507561788138837b2d9465d41b7899223620cfc09d0651066622a868f135505fe4568b0e81ff25a448a8c29156203fc528409f813e055409c4169909a12aa0a6c169037904962288535097e13a208fc8fb11fa2dbc4b28c110ade113c0bf411792c622fc4b288f10ade05542e641118aaa3044476886d175e22b425882a31a26173405285be821f1cc410580748217158c23040fd8a562e2a07dc4450ced03de43e84aa816f02dc05e808e81e7147423b40f199e6179c6b6825b19860d0c20b839d178d031e7138b0a801b33cc3eb8e270b461efc0638d6d0bf2179c3e180f1001a03dc74a40f184b63b2438f811f099e1e7c0db40c799e6168c3df832f01fa0ecc6b685f90bce03ec12d80f1018e03cc1c7841b082e0492078c5a308ba120408b8bd9163e03c408884b281fb168c0858e27152903de7138ae101aa1afc0f6400d86d6179c1978cf31c4e17ec6b685f901f61f0c16d800d0af6031c08b80f70ede18d474b82b318ae03f4087858a81ef03dc50a81990b1604ee3cf819e822f122c649400d85b60dac5ec8425029a003423184450f461b946b4879f0d76074c11c400d81e60032085c5e7065e042c1b58047019e159c2fc80fb163e045c5ec812708ba03ca08bc0c7090215e2085ce2719e61f5c19789bd15c21c1409d84691c9e17ec6b680fb0f8619f4275857d0216067c141890d099e12cc704811b022e1d2c74b8428819f033c0ea41ed8e0a079c33b846b08c6179c0a9811e83b31f5c3e3414f8bf235b42f38e1d029e22ba07dc5f91ada179c12c80fa83ab0dac19941cf847a0a0c11f41c78e5e12aa0ddc86d176d06ce1f589f0833f111c2458a32833b001c576416d82de0ae20b2c1c703960a9206ac5f10bce0ffc0b287e715f22bb430680d482cb17c40038b1907fe1fe410383cd02a709f46b64129843a04a206ac0490f021df40a98a9516321c1406a87a114fa08d44ba41539632012401f87810efa1c1406a8d6d0b961c7c45f872913f9050e5bc8e6a82531c3c3f581c30d2a17c420241098496091c0154049800e0122078c9ef0c6903563eb803f01e217c477040c98d6217ec4d3810880930124585407b81a235b43e180d4809300fc0038b19194e0324003804915c21a6434d869502861f5c58a8abd007e2c642f88af90a7235b41338129162229244d2807b0f061e043be87a114fa01ac07781a317321f2c4b2896312ce227c45f894102ee17341bf81530055050e01f8b190be22be457085fb134e35b458a804d157a048c07887c7152a2aac1cc82890cfa15dc2bd87a114fa0dd41e98189045a28aa094c007009203245708b19097a1c1434086de81e300fc0b287c681ab0d9472940c9842205b406a4049800e2c6400380c901aa05b453187a114fa1e7c56f803f0bf2179c2fd8d6d0be22bb44d3845315f2068c4c286791202118c2bb857b157a3a440fc87d7033e309c0268b1517aa3b441ba81890091035600387a114fa1e7c56f89a5097a00fc3c187810efa2b842fc85e71ada17c44b98aed04ce2be40d180f11556120c5e18a2b12ca258c068897b113e22fc759819d063e0ce44ff85cd14920ea41e7820b025a) (ReplayFast.packedGroup 6 0x1bcc3288bad06c60d0c60d82b910c2238442c87911cae241c4b288fb11da199422a85cb161e0cbc2b786c50d9a34340be81550faa20bc14f802a8217196c00083170aca0dbc3d9850504221bcc37886510e6e2eb4374879f06c6114c1a1855310c2244c4b2812f080a0df4244802502161f2a11dc37d106e1ecc5d687cd0a26087439a813108c20e34319421d8f6612942b187cc842b0924718873f0a21000e001818b8652054e3cf845280070dbc32d82110a0a00040a983290f42000a097c7eb01db1f1c2688b788007196c18b87b30de61bc43288bad0dd2088c1f2818b106e000c10a824b0d8e37bc3ea85590aa613fc293896512c620fc43584611126227c45483a31ade322428f833d025e083c076832c842b000c41b822307ca196c18b87b30ca22eb400c82150faa1ca4399873504920dfc03581e3043a0e8c49c884a843b119423084ab0a4e21843c888ab114a365c1c4421592ca258c6bd88a9111612ec1c083a308c1006611183e506f210141be821d1385000e41b822307ca0de432d83170f6619445d68003049a077410a8555003208ec124840506fa270c1cd8c0912c909263f5834a8477088c1bf806b0412228467540198e521d043ea817312ca258c44988a9109600641c4421587ca1e4468b8def105e1f5c202872904120d2c1bf418b8446196c18b87b30de61bc432886e9042a09340ea8d1704761f5c20281db031508ee3c88d17105e1f5c202820903170f0c0c5837e842b088c1f286e9042a1ccc39a86c70476068468b423b975a15642ab8527099211840d0819f0a8e0df41cf8384842b1ecc6f781d58aa614aa0d0c7d716be10120a9c1530651067e3f58b5e832f1e8c229415386f203d63d0843081bf0df417688370f1e1cdc5d687c712e61344306814b0a2a258a000c65b0a0a08446708bd50001023e45f82b280030844670800109a501b63d08222806b20dc111846905d60a82000c40506fa08441b787b30de61bc43758737175a183416c854d006a01c41f087d312ca258c4b4896b113e22fc48a881300da065c148876f0c1a0df41f087d312c622fc67082b312d6204c4958965112613641b787b30ca20cec00081a10772371c6b6827d00cd000619d82910ede0acc26c837d19c20dbc5d6819303aa03d441b800106720eac3d1833706fe0d8c10a855b186e037a036c7370c1a10141be83e10fa6258c45f82b312d6204c4b4891512ca227c44984d90f6619440cf815300971e84194400191261944000804b08fe11c4428852d011e01b20eac3b90a7d054e19d8ce1013606841dc8dc702a6368a0d0c2230c1a0df45d6883708d20a74000804b0a5a11c20cfc071080a0df439b8bad032f040c0d38be10c8216841cb819f0f46088c185840d0822055c11d8cb2811f023c430406d80da1b74124852d0b9e075443040358a9a084467082d90e6e10141b78651006a13641b784c30c1a1ecc3e58963117e24ac2e786dd025a090c2fc8e1d072900d62a68ce1006a0ca2098c1a50342065a039c7a306c500d610882d909b21cdc202836f0f661bcc37886eb0ca20b442a7837d0e6e06943068405175a1f4c4b2896312d225ac48f88bf122a204c15984db0c8604c40398491111a23ac29e8493093612741ce866d03ae158441b83a703c600d2098c7370c1a04c42a485cc85a318341be8bad08f2119444684ab07c606843e9896512c625a44b5891f117e245440982b309b6165c32185a10936127419d866d03ae0b442b0c3b91b8d0b461be8837071a078c168454d86de1b1419487b30a9a153e3d084188a9b1cdc30684050f9e258c45f85cb0a93156c295c79f06c50b963d083fa85b31cdc1be852b06fa0f641bc87370c1a0dbc3d986f30de219445d688a9117e152416c80490d9a15342e682e51bdd0b6639b860d175a0dbc37886f30a9224ac45f87b30ca20b622a4c8bf0c1a15222a6c78f0b920e2216cc6dd0b9609342b082d88a931ecc39987350d8a173c09a8133032d14d645f88a91a0e04cc55d452387b21ecc291852b92c6052a291c2ed115222fc1c08eb7088609342b0858885cb136417c82e48a2b1ee445f8515098a172a28ac8bf11c22c3c17c85888a0b0dbc1f486eb1a09138e4778c2c871b1e84234421989c6068431e84ab0b96235c10c434184460d041bf411f8f16047a088c7b50221022e3cb808a8213186c08442d3871a0b4a000c2ef0001062e350818a84171ee4105405d80ba181226ac5c50bfd004e2e28012802b171400a419d8b8a13520a3c147033914062ea819c89fb17940ce44eb8bd20672274c5ed033913762ec819c828305040ce4145828a0672269c5e7033913462f5819c899f17840ce44cd89a20672263c4d303390c9e266819c8303240c108411f8f1a0c9a088c61b0221007e00f81808213156c08f40318f720422000c0010061062e1af818a821f0fac08744bf8fba34ea259c7db0b2900e63528038822f155408b44b187aa15a2257c6ab15fd0ac63ee82b088b3138c22c420b8aaa082a0ccc793033104963768124828701840a140b7803e02da033ca3b00cd12963ee854c84c30ee4130448b86ca1f0201dc6b1007500de35280368047008c2e143b580c20ed2144c0230b7107661a98288819f16d406740d583b20842044c0d5007d0086010808888ef1fb4252446d8d6232d2159c77d0565)) (q (ReplayFast.packedGroup 6 0xdbc374811d07d20dd410886ef0dda016208ec0011a0a00cc21c8ce100060df419d84050dd20ca434a867708961e3c3c1873702a6138c2b540778006000468286e90422047403b84d905da04be1e4883680ef048c1ba86ab00ed047600180330f1e047441b82eb025e088a098c4e9034904be41b8ce1067610141be8737032e266208ec0011a0a1ba4085cc61065103fe13080eb87720c6c18c8be7049100ce025803319c20004682822308620bac41b8261042100ce019856503a100ce08c803281bf112c623832880b304fc06f84d8803f0844202878f0f061e2439b8bad0dd20bb417782f1003e1d3c085802b12ca23c4643401f89b210141f4837517761f1c4b289631c3a23c445f84d1190e15bc00f856a806701a441b800104220d8c001837d0f12341439b836f006625945db874904460fa419482870d2a1892019c21108a60d8c081840506fa1e3c3c187891a0a1cdc47e8587014e00cc075850f121e06ec02c4033814e036c39b8783080a0d8c019821108a61594081837d0f1a341437484d908620bcc1ec880106a60a1c02c896b004a204c07f874f0dde0dd406f40ff842210141be8d05175a0fa4015832b037209cc13b8387009a2eac20740eb91fa161428188f1027e0dd42b584730e9e09e422c406985d6012c111405986c61e3c3c48913121e23f4436884107ee01a2019c4e509ce143c4778c74805f1bbc37684608057016449a86fa800700046828003006600ac017821080d31e3c3c4836308a60a8c2c3402f88621364176883706b20be417982fb19c2040c5d683c30a0e0fcc14380b103ea0a9c21a84f10f4620fc1b18453068613443c787830f12302c4768baf115a35cc2e6817d01d500ae00180011a0a00ac11182eb106e09441d68361005e10dc153805f042204340b48248805700cc670800300021cdc1b786e90f46114c01582110f460d8c3c187891a0a0ecc3e387d70fd613441f48287181e20dc07f8493011500ae39b86e904220ecc48187c7025a1f5c3f580ef005500ce00180011a0a1ba401984d309fa047476a883700d20bac111411d89b210c411482ed106d00ce0008d0500661364176811b106d00ce0018ed5106e0bac111818100063b5441b82eb04461e8c22983630f1e1e240008d0506de04b42e688bf12c6084409187d716ee2f541f4400380023414001822305d620dc019811b87920842055c695065100ce670833b0006088c17588370e6e0dbc3748211033e0fa4194879f00660d8a001c003042101a61f784fd09d60ec42d48063071e09f412b85a5028d000e0008d050dd2000c26c82ed106e0d3c1e187890e6e06840cf80ef079205b46708439031a2d1c26888ed0c1a332a001c33b0e6e0ecc1f789030f8e0e3c0968167192a1f5c3f580ef0056000c2688cdf0351000e1d987c70fd6240c0b3812d07de0e3c1a78357106e24340018257028e1e8433e867908be0cca015c78f0f12183428d87ca80071e3c3c48d6d00c6338426887fd0c1a05fc47640018dd2196c10885050006136400087eb19590006015878f000600041b782110de61bc439b8bad080a0df4055806905d60bc4111810b12ca25ac47888fd1026046c18082ff017a02ec158847f108603ac3a982848237196c18b856502aa15ba085c2fd06fa1ecc5d68c5b094a144c3e7821d02160ca439a81310c1a1184426823b017a0e9c09e815f116d01a61b786f10de6196c10885050002000c01580ab06fa1594202878f09b20c5c3d986eb0e6e20dc0ec8069189602c408d84390ade23b443682908237312c05883b90f1e15943d9865b0e6e0d4c08e811b04460bd417b812f002e1544127896505232e6c142c52b0651093e32d83170aca23c42b7857306861094194869f050904be058865b062e159439b8bad018a10d4278810b12ca23c40e8856e82171ecc62d8735025d01a619c84d9106e0ee42b2865b06de1ecc3288315021a092403483530662042a034c24f02ce04b41be8737044601a403184d10c1a36345e1406986fa101447f81f708060a44034424f82ce004c0f881a589a2018a034c22305ee0bd41bf816703ae1e3c32d83170aca1cdc5d6820100c2135426e8147086a01a427888e908e204bc0d2896512d225ac48f88f1122a204c6aa840d06d20dc421083430ae61204225844883b3000c26c821107720dbc37886f3000200ac055856506320c6c0b6810d04922f9c02581d900c6134400a8013018909261ca838b0581076611182f705ea0c6c18c837d0aca10143d98737175a09f40f88161018a0a4421a84f1025e25944788b4703a304641a1412f894a144c255410d81020b0403340ab89b2196c1b783d108320434097883707720d4c6d18b8502ce0c6418d83a9058207440ec8081015605a600a84d0825f0df42b284050f1e1cdc5d682ef05e204bc0aac7a3068504be1f183e1025e04c4251848f08c2214464380bd074e2dbc4788825122204f43068024825f1ecc39986170f9625944b188f11256321c23c8461110212ec12784c1169504361be83d10aca10143c784d90cb60c5c39b833b0872042c41b82f1003b0f8c1f08999003a183430b81690279007605d8349034e0f8c1f089990ffa043430b88f7003a0e9c416410b8772368c5c28be706360c7c1a883a880570ca4000836f02161e7c39b85550c1a196c18b85650f66) (ReplayFast.packedGroup 6 0xf541f488370126159c0678ce109d2062439b849305d62eb437485550c1a0ca43cf8363068605b40288cb7021222fc17388e082ff08441ea83e906521e7c0bf818103131ecc3da836f09d2159a0c0c06b01b20ca43cf845306c61cdc111883705d63414049846902da2dbc47084450cba159c0678ce1068630420bfc3630aa6156c0bec4d319c105b647d8963181e2e6c1b783250ace1d4c0678ce082c31fb4094cc7905b60a3448540d982c2088c0358469067204a431d83d5106e0bac19f833b02da0da435883af19c2084438289a706de1ecc3df81af078e196c21683d102de03642d58cc882db05b4382821082db04a40b08223106e0cfc234833906de03bc10887b307d214e419d863b07aa1ba44d383c7035e05b43e6896712821d6415e87bf086505b64d383c707a21efc21641298e6e04a42344169878e07ca0b0c70f042104ce1e883e508520ec426c40c3899a1b7a008c4010d6e0b8415b80110e7e00da042c6b705c202142a1850b002100ee023845f018600ea064c0c90421042e30d810a8043012c01041158aca00fc54c84ce821715543d983d90faa258c45f820b0a2903962aa8bad117e145458784d901bb04b41ca40b7816e000410880dd0fea2f1206ec001042231e416f8021016e1fd421783f5065200042a2873f03de084205bc00117d60842017c657026500860108001099e0842010c10b022a338401f8223000218ec1b78bad0dd21554108816106fa05a428283e90f521f5c20c8bbb12ca23c4010883718f217d40fe8ec5016208ac2b94021977625ac40985550f72258c1018965113e224c37686ef05d60fec6e4818711c22f7c5e880b7005e119418684bb10ba008411380e501ba30320b4c10b0422361c00041618216084400086e907661fb43e3410b821608420abc33f0675042e085800102c21fd421884d91d4e0454670803f04460dbc374816d1a0a111407683e50aaa21844b28791110e1bcc378874f080e18ec5d6816907120e040ab813508c211944b787e1046905a63a784070c761b1c4308def12ca187c30e816882db0004482810a82d31b1c1258b29094625b43f041618216000409485048267196405b410b88621364753811519c200fc111836f175a0df41e9810b106e11a41cd81330a0a0fa432d86ef0dda111c0778bbb00ea25944498d7b1ade319c0f441338422000426781330651057e5d38d048267057c112811519c2155426c837d021620dc1cd846904460f4c2188ea7007e0dbc5d68161130626fc430831312c6223c4558c39070209d413586f10265058626c837d021620dc1cd822307a610c47538115007e0dbc22286cb040e0e040eb8c091155057e08a8ce10aaa13641be810b106e0e6c11183d308623a9c01f836f02aa0ca410381d71872223c4538c23137d05561bf8ce10aaa13641be839b1d4e088c68284450551042e000810b042231a4282413387060e0409a81330d8e092c23087d50c3a128a085c001043e088c26c837d07a610c4753811519c200fc000863b06de1ba41f486ef0dda111c5dd896512d6227c6bd88130216088c26c837d07a610c45d6837f06820b3470c825d1286056c20884f308c2217425d80dd166104a64828210822b00042f88210803b1cdc1be84051859000e18d831f03f60dda000c00100060dbc00e8ce10652341409e803f02aa0fa41ea81530f3e1cdc3748363022a154c094844b121e14a4614836882ab0004001836f003a338419486e91a0a04f401f86950cee112c0a9879f022b1ecc37483630aa6304472b88ed0d9222b409485cb022a101209ec79f068504be1dc82490c4a059c26a41298f6621b442c86c30f95030e0d780c282370f9426c40d98e6e0d8c22980d881f71aac07d81410cee13e425740fb8d56071427484d101f6135c6ac80630a2e0b7438941158fae03b4108410d8f8e03de2688e1c803b0074108408f84862ad203bc29b01ed01be2318676803b00740008d0506de1ecc03781230fd6134c1f480ef06521cdc30681230fae063c1b485390f9625a448a863f0f3e0eea037c4d9003a0004682836f0e6e134c3068d6d078a0f2441b86e9065204a41f480d500560dfc607801b011e258a015c69b02290076194801d067608440008d0506de1ba40c7802b02461e841ba820703861a5470e867708c635b43cf828304fa0584086838f091a021429d402b879220dc0c7837d0e6e2eb437484d9073635b42fc84d30bf6099c30685230dda0fa434a84af0cee01342bd857703121e841b6401f86d21cdc5d68363077601bc2998588803b08440008d05025e0df439b840500ee007408d8ce2803b08441b780011a0a00ac1be8737034e10143d98bad003e0074269811d8ab60a1203bc36f00023414108802b06fa1cdc0d38103080a2eb445d8915023601dc194801f031e0e746df411b8096106203bc7b3097e0a12015c37d0e6e1d3c1ba812309b2351c45d89150652191c0c78368800700046828003023600aa034c36900b3063c194403385d601b2015c069106d007e1d283a70055007627284e10422134c306864310f6172a001c0330676000c1be807706fe0d3439b81a7080a1e0c000836f19c210e402c8837137a02ec00f801d09ca139c406401f84ea09dc2098b93060d007639b837d05e210143c78783003a007a02ccce100061e343c180011a0a)))) (q (q (q (ReplayFast.packedGroup 6 0x1d244b2803380662182013c4d30c1a1ed40138d5080d70eb418f831b06be102202ac02106de0da46828ce1085612a40cc404187261b82008c141007232140a3400d80d611a4006804100aa0ce410887eb002202145f58120810b0ca4234806b0082003410a82108073131c36f400d8422021402a806b0252011c2348339007235b416d800d04fa05b435282d4801b11a40358055008204a406c803907aa35b406780851a0a05a411183390286075c00681ad0116111470489530651022e234806b00aa036439b803909a618343da83d5010a024c1f48223106e0bac08c83630ab62154430817d1a2e0f4448384d9186e0aea006c73709a618343da8d6d05b616d40498b79008e315c09986d9025606543e7857b1b56259428c800d123e1a2401084450cd100e6234806b00aa03641ea8ce1010a3414049846902d201ac02a812901b20ce4045811908d201ac0b484e900c60b6c042809316f20154020812901b20fa419c836308a6154c0be81eb00720ca206ac311029100e602386a50436020c58f876f00722852045c73709aa06bc0b78329199232943cf858d01b60d8c0848cd4810b11a40b48b7900d60154020812901b21cdc24983e9106e040c11184070672196c23686b1075e03540318ce102a206bc274816f0f6a18346648ca50b1a16ac06d836319aa022c47e80850eed05f6111883705d60dbc2228c0f0f6634520b6c1d3046d05a623481690fae01ac02a812901b217e426884f509f20ca439b860d19c200fc02a806b008e0104352879f0a5212d41b183431a0a11d4084805a82d311a403580550252036439b804704460ce42fc84f509f200fc67083290d4a1e7c10d84b519ba0d8c229834308ea1dbc13281ad016232940ca842d07660f5426c83e50f6e109a094c05500d611a410881290e6e03665f580d8825308440948ce107d20da429c87d90c760ca40208055044601ac2348d6d09a600ac3068d050846055c1b7800d06c60eec2878913121e23f4436841482af1f6462c412987d21f64194821106d220dc020822300d61e5c08e84e909a2018c094836f01de02cc0158d04825311a4035822306d220dc3cb811d09d21344031859b0aca0bac0208083029213641f287b702ae090c094802b085605a2094c4690082088c1b488370f2e047426884e900c6020c0a484d90fb204a4594416992ca258c47888a90ada0c0c1c041578f6e0da42cd85650a721f64111883705d601040358469028638240eb81f90e523414211842b16522cd44b28963123e23c432f8b750ad9052612d8ec9045a137416b412984460da441b8797023a134427480630fb218ec394871f09b2054c4ba411d8b361f643da860d0aaa0b8c4898911121e23c445f886d0ad6172c60787cb01861144226850d19ed030e0d98cbf038e1f2a042c1b3197e1f2c397852081071d0c061405380a61b7a01bc0370106021206cc7ed12160b6c63c40af8dbe1c0c029c32700c500460088052808311a4035805500820844051c2e10ce21fac0b440558446055c41b404181b2341404986e9044601ac234883707d204741b4844100aa01041b7871d01de11140b687b301461cdc29c80ae80ab04a41ea40418082015406c811d06d201ac234814902fa1cda0a4c59b19c20034108404180aa15fc06c811d08820da41f481031a0a024c374806b044a11a40a4878b042205fc1ea87370a7206040068ce10856155c6d786670e5e248c46a849f094211f402088c9102d060608e836907d211a403580d9042205fc39b85390446341422083d5014605243c58787106e024c374836f01de02be1908c03015e24fc49e893b03ba079448f892b10da199c36a859d060a303a0bfcb2f02d90526108811d06d20fa4234806b04460364682805502fa1cdc29c83d50882040c37482250312028c0a488d1127a258c6018cbf0e5e03bc251800d102e10ac4a7414988d2062402a80d9023a11041b48223106e0bac68280930dd22384222800d19c210ac0a441298fae04a4108405580d611a410880550fae04a41ea4149923a2dbc0a4898682c303a4073804e80ab11a4203806b044a088c06c80931a0a20dc08e836304220624220836905d60fa45d686e90672028c0bf805507da188c64180e912ca259c48f8893113e23f44a0832d1b820604077820f0ace31144358869035e0584444875d059e0af40df8271086619a418787ed0a4a0eec4f4418181b20fa408e844104221ba40b0875482ff14bc3978c3d0959028e0c486e90e6206cc4b189671256250460187570e6e0af414987ed169e242c622836e80ab11a4203806b044a088c06c80931a0a20dc08e83630422062422082eb07d22eb408186e9094612ac419888902c205fc0c085530aba157c27881dd0cd2246c492891d10da226449e875d05a609c402a80a3061d060642b8861168a25044b286690eba0794169417f820612ac1b18bad080e1e2c22285250ace1c3407381510a4231e41b1873708a60eec61f864482c311a408e836907d201ac29c81610e6d047603580d908d204740bec2e902db058438e411d87d220dc06c8d0501261ba411183d5042205fc0c4816d06de03bc2228181023a05f40c6c5530509060617588e110b2215c1f3893d12c6246c4978757181e2ca433487090daa167414b81dd060905b60bf846900d6088c06c8d050422) (ReplayFast.packedGroup 6 0xdf426c88b112d6204c4b3894112ca227c43a83d9175a10c4111807510c209746db81c90ca6039c292881910ba010c07a80f30d1a0b3460a8661046503d616281c102b62cc2070c3631a0a0fa40198059002a000c394872f0e620ca4070896501ea1e8417288370672227c00b8ce10aa613641be8059007e10c4111830b0682037443080470d4a382432a8653010e058411f82051bed03d61b1801719c2154c682803f0f4202b644f84310446218412e8655015903861be84d907b2111c67384ce81bb0c2c54b8340815b194c0b0409b8392083a019c32906c600cc41b801719c2154c1f4837d06f2111c01f84cf0c361e8409c822280df1e842a9837d175a106411181871aee0d1c14e80e701b900ce056801582320ca400a8ea7088e005c01f837d19c203bc222836309b2154c4fb896501ea218200ac119002a005c194803f06de33842228363106e1ecc019896500dd00ce2a9803280df0fa4223854f177500561dc8447002e00fc2678c7904ce0dbc1f48ce101de341422283630f662ddc30d8963117e24ac1058b4f04860392009c3b918f2133c5828013002a031400f400380060ca201ac3b90135000e3cf800300de0df422380170a9e33841b483630b220fa401f803504421a6c1df84cf19ce06f40ae896511e216042258ad118f100d62c884cf19ce06f40ae896512ce23c44a080350b021c142258497092a2f4c624890d06fe1b841668e7a80df01bc19440ad87722cbc04dcc7904b606c2037c79f06fa000c03783d107b213646618c7880df005c2238ce1084a005c01f836919c20d8c2c884cf19ce25944788c1080b31edc13140538aaa33fa015c56700a5000e1b78119000601641f4872b1d4e111c00b837d00420da426c8ce106c627dc2a9859112ce02e44a0802b0f4a0dfa015c36906c60ca400b8ce10b221e8434d872b06fa13644fb8965113e005c670803f0862088c0158db7163a318419d84fb015901660018447002e00fc22083e906fa008426c8ce1084a34141ec89ab123621b45dd40038232005c01f8447000600841b7836307d233841b485910f66154c05c804b0057154c39587b3106e0df45d6800d0832088c3e682eb12ca258c4b3896b04a623c4449889f11fa080c4a0881302b22fc41ee8187046205845058cb30eb1000e01587a9088e005c1dc837d06d20d8c1f480ef00b21a24348848706520dfc2458e9b18c2000c4d381630b8d0166194836919c2154c1b787b30b2202e40108bad0f5200fc2678d630c3612cc4b2886d022e328c1bf88fd024a16b424580e1067500d663c811503fa2e92015c01708820da41b18ce1085616441f8401f8ec62f9c2e34017802e17c42024017806a01642f88737002e20dc1be8035003e1c141ff837500561364176839b0f6e0f64269814b12c622a41c082430dca1b84188876100de19dc235819c805717c401a801f00560ffa00fc3290f3e0df404d84d907b2005c41b839b05da0dbc3d985f10e6e0d8c2298b9b12ca258c4b488fd115224541ed8381048e093400f84d2813717c401a812300570dd419480350d2a1c3c03782070386063c00b87a11c3a35b40a7802b050609f43cf81ff00ce123404d853a81bb194c079408186c6088c1758c1a806b02042f880170aca341439b80dd0afe134c3d1800d0069037600b883706fa020426c839b07b21edc17685f10e6e34145d680930aca114c1b18801097e25944b1889311520f6c26988550a6a04dc3298329057e01b206bc7cf01a30f4411e4081823217c41b184530102134c3da855b01a2258c45f81911ada1f0c2e6825b01b903460c884d30f6a1f3c1e887c3047902760a0839080e721b40a540358c1a0df426c83d9106e0e6c3da89c3044600d4309896512c625ac1db889f0a6a204c04e807307ae0a2a040c4d30be2005c04987b506fa20dc1b1844508a6156c0408328806b0df401a8223090a223a008c011028a10f2040c29d00d9005e068810b01f1004e12b88af00ce004a00ac0170b8e00540408cc100cd034602585f1024203441ba80d68243034406b81211ada17ec3e1807b06521ce4704827d079904862f8873704460df419d8483050903462f8836f0f66088c1be83df0792111439b84d31ada2f0c3068963117e0acc08c83630906156c42a833b0b9a10c4068812d0769042e634844681f3085c4a640c186820df2050c185030501e60158d6c80e702840604055844613642188df0809b1b0401084cf0be200fc67085550652361c26c81210252341422280730d421a7c1bf804d06d210ac02a819906c6248c40885730ad602c42c6843b00f203e41be812713c20d4c41b40738d8204a422281211b0e136426785f119c2155463c8717007e1fa40108bad0216152c039836908560dfc3d182dd06c61dcc30d85910e521504476856a82171b0409484450242361c26c8c790e2e099c2f88ce1007e133c3f4877b0ee20b7c394837d0f462eb4085836280e717c401f854b00aa01ca094c32918f21c5c2fa87e9025104861948c790e2e17d43f4812102531a5448041219b0e0ca426785f118f21c5c3f487b3024200fc670855508621b042228859111e21844968d05044613640108bad05fa04a40068d6f02561ca43a08173006104ae38b87e90ee623d416e815482531a24350805706fd0486433883681170f0c73e408587d2)) (q (ReplayFast.packedGroup 6 0x34143d085550c1a1ecc1be8bad0832088c1fc8d1712ca258c4b488f1008a22fc48a856f109e2c3c01e809e804b0ca400b8003027a005c67081d5000600041b7844501661e7c682801719c2000c39b8405007e00943d08034804b0d8c3d98d05002e3384001837d080a00fc017896512c6247c47e88611256016c3d0847500061cdc00b8ce10ea6029c3d98bad000e088c218872305ea0ee419d802506fe06641b48d0d0d3e1b6c36982430e52368c03382b50d0d00d641b87b306fa1064111800d05d6238442c88b712c623b44478bf1131a08ea017c7b300d900961dc83651d660c6406684d11459007645f856f013e2c3a00ac4bb1afe15c2003c329000e0fa4001873706fa00bc1ba8405002e007438384cb027a20dc34c869b06d20dfc29c80cb128a251c48a8813002a307c26c401d8f3e000c5d6837d0e6e0fa40038d0501ba259447e8967128200743c3802f015a254c0b9801706860d8c6708969122a02cc202802511e2263402987b50f6e13643a980db00de1064449896b1026027441b803f0f1200345f880351192088c073889f1b92016c0a2805900e20834628847b00460e6421a857104be126202cc003080a02cc1be873707d2005c06e8969122a2eb41a1802f003a1ed43db84d9015a25940378419112625ac409809d106e00fc3c4800d17e200944a98173020e18fa029c68b1796025a00ec0dd1a0a001c00b83e900060df401786c1080a014c059809d000600bc3608375003a021c1be840509b20f643d180a4803b02cc06e896b102625a448a896511fa227c4498963013a20dc682801719c20fa4001873706fa00bc202803f06860d8c01285530ea627441bd801d00b210641ec806f09b101664a981730aa622a441b8bad00b201bc26c8eb7094e268c5b18653011901be4a98743028a064c0704059906e2eb4111800d05d60a745f8811e803b00bc1be805907a20f6400e84d880b3000c017801719c2027405f80b301ba25ac4098965106e34141f4837d080a00fc03782c508160e6c02c40b38006054a003c02f00060dd439480b3000d0376017800707d20df4001840501ba1f4c3e883d109b21f2c3da80ad0e8a1d0c3b7814501c303dc1c840dd805e001c001873706ea101430680e10f9a1edc06e40e180061cdc306837d005e0dd41ec80dd810e136204ec0071a0a005c1f4800306fa00bc3608375080a09a4021809d00a71e7c67085550e6e18344b188bf0b962c3c4b288f1083a25a448a88fd12ce2eb401f834306c6045c029803d116632ec320856b055a268c2d68d250432343443083e102c902760018375005e010c2028d630a55001e68283e900061ca43988007031602744b28003005e0ca40568837002e33841f48405007e1e7c037c89f06520d8c2a9837b00dd02fe19487a100190276001802f0e5202b40c5809c815b1ed43db805980b2136204ec00306520df4202806d976a01b200ec71f00560ef404e4007805e0fa400183290e621cbc3948d05002e338439b837d06ea00fc13480430aaa183405f896512c625a447888fd117e245420e85cb003a0da425e833b0dbe1b9c2b3870b063a05bc0b58877000e0ea4762879f06c6030405640bf80860ca45e1806c81671c145b481710dc21b7c13f8178810f13a42688e1d1ac1016638f84e90055010e27484d112e63582017c02f065100d6012899308c100be3cf802f12d224544b3894112ca23f444988f112c600d432d800306de1ecc0778021002e33841f4873706fa2eb4202803f06860d8c22985530d722744012858500860164036855312561ecc5d6848301ce080c68686d30f1a195c27884c9051212ec49384710ae220cc34981df017d01664b4891512ce250429c80b90eb204043224043975a0b2c1528755020e1e8430a8222802b22cc00a403580060dbc3d980ef0042005c67083e90e6e10142228d05016600bc4b2896311fa24ac36986d50f3e1ecc6708737175a00fc1a1836308a6154c35c858511c2029c0e58d0c805f000c1b7840501de1e8420c8c5a805b0ee43e34015821a13a44d340098aaa2dbc44888bf094e15c462f820b074200ba001c003002a0ca437f873900121b8200ac003009a0dba004c7e907960d52001c3290f3e012c00a8003001200341858c730181002600a865b0006111c31d8017007e0df41f48ce106c61064111800909b210c402c802d06de133c673876712ca258c44988a9006620dc1cd801b18be09ac1c0403385021a64194402d8aa62eb45dd802d12ca258c4b58837113e35ec1018813180a2d7407480e7067612ec639885b18fa0dfa004c01719c2154c11183e906fa0054223803f06f2002438284cf006a186c09c883680130de41118419002e33841f4837d175a005400184470c7600fc010836f01de1ecc5dd896512c625ac44f88fd117e24ac409802d106e133c30d820b0e460cec639837f059a056c2058411001209b436a86d70f1a130c3b3817708dd00b65dd896b1026154c3d989630406259444f889305d60f740c38dc9199a094c5e880e70976147442d886f01ea06ac62e820e802b0ca43cf8015000600cc021804b06720df400b800d06160d0406e85bb008e159c19486a5010e1b843728be9096e0c440164087810e08fc12081f7058d010e1f4803301c20d8c00b8ce10aa6341402c80030926111c31d803f0096) (ReplayFast.packedGroup 6 0x1c1439b845307aa0ca434d87a1189231c4111801d0ea61c8c06d833b00760da420d811d00790046007811900e203241b784d300220d8c30d836907d21cdc1ea874912d22454613400f801e0ca200ac03f044620dc0068076801f1e846828015004e005c010836f088a003c35282230e6e04641b183e900021d244b28963123e23f4495859d009200ac1b580470bf216d4067851900c6112c16d8c990cdd00ae08c873706c60cec14784d2801f088c08c8363000233842a9803f0e6e0fa43d986b9010a038c41b800f0675005e01386a50446005400083d5002e00ac1b580470bf216d4067856700c62c7c0e78685097100ae08c8363072e0cec07184d302320d8c0ae83d107ca00e426c4017802a0f5401384930446046422987371a0a0d8c5d68001007e33841a18553003a1d4c391858501ce0cec0078837001a0bac005803d09b21edc5de83e51a2e25944b186550ca6149444f88a9099221ac6ea884f002e0a6420f400b975a0fa400087b50056218468b890712ca13641d9800a80571ed469285250b96362c061401d82320d0c670803f08a61cdc1b183e911f623f44b28bbd09b2007401e40278232005422987371a0a0fa42208369004e055c1b740278446005400083d5004e040c01585f900ce2de400684d3020600ac033883705d6024c39b83e906d2046422983630ab61ed401a88e11222309a01ac3e902320d8c220873706d214e4081802b00ce20dc17580750776156c3da80b91a0a1954329803509b20584068815c80eb1ed41f5873104f60a5403a4035977a03f44b2896702c2227c4a08731146d00ae39b83e906d214e408c83bb0882114c6828363175a089401f8ce1085600ac2a9811d01ce00f426c8bbd1a2e25942ba88d3102e253a013c01507aa0da4111873702320d8c19d80e3005600d41f4800101e2046c01340358002088c1b483d502320d8c19d80e300560eec229883709a60d740ae84d907a200d2015c73702320d8c1f4803f19c204743a9803d11fa034c26c40158f4200ac1118079001a024c41b8d0502320054010836f088a03bc2f880778f660d8c19d80e305d633841e780bb0aa623843c88dad000e23ec44c80a107ca05ec68f82a104da01da045c0010fd61c3c66784f6811303b438b8130810f1834269407980021fb41b3405d877e017408e836900f20ca2041c3bf01120ca203dc00106c2134421b405d8e0a000409884d100b901e63828699048a14a40f3874308ce117c486819d0dc901ce00083c3027e03ac20b839117ce23fc098405d8292133402e402f87aa00ba038c705000201e406340618752031410080610dca1354263406f80020fbc563406d81160002033c00100f633ca00ec7b5197e030c426801c80b715544cf40598f662eec39583d1011e2d3a022c0010766325c022405380020ecc02184e909a2018c12d8cc3072a105c41e404580022cac6618be70471010609d8448807b000427484d10ace018c12d80d4805f272c306802e8073000401ac3b3047900be2588a8a80570364000402580021fb421f8361036a0aaa00dc35b000100663678094802f006c04d8dd4802b026400040138bee000404c87ed002600b2008c9050001001e64586d4800b0ee4016867112c2059c124400180960002001c4bd1b8500060008005000e000c00b837d0e6e3384111860d17861ed42aa8963117e172c25e899d0e720ca2002c001002a001c0018405002e00fc0088019106e136400286ab03ce07e409840198e0e0a04354895d064e13b45688024802b012c682801719c20df400380010dfe1b040018405007e10641118015106e0034175802b002213643db839b02ea00644b2896312d6090c44988a91026010461c8bd117e232244458dba802313440008011000d00ae001818a80231bfc008802a802b0054194402b9c3a0e5412d802589d2018a00ac00700021bfc00187390106267401c86e1064e25cc274850109ba00ac057825904fa09541fe831f0ede0314054814d03350006001801703a20ca40018737002e338400a84050aaa18341be8007000200fc3878025005e20dc4cc832306de1ecc623844b0ad623b445685cb09860444295402f865233842aa87370e1e00fc1038695188e04bc22584d90ad601cc476402586fa088c06f8784802b012c1be800700021c3c32d8003080a005c01f803d12ca224c01284d90862005441b800d137a0e6c18481d702bd00561b787b3002e338401e8965007e00942188d7b09b20004003822312d6204c47e889f11e21064001837d175a1c3c20282fd17520dfc06083291c323014623879f08960d8c229815908b6154c0738014804b0004003836f044600f44b288f112c61ecc00b8ce1007e009441b82eb065200bc0ea88e0804b0004003803d015625a448a801719c2000c39b837d080a00d419d80ff185a0ddc3038024807b088c1b787b300061cdc1be8bb7050900762aa8b6f003900d627484d100c607f41098c4a805f1e2c3878c47089615aa012c70f01f5000600180170e6e3384000836f088a009401783430b361e8c0018737002e33842aa860d0f660df45d680070e9e101401f841904460fe468b829d12c625a426c8837117e24ac4458203122a0ee41058b0f0b9604b426284c3072a13c412185970e6a1b52017c02506de11141948017007e000c202873719c2))) (q (q (ReplayFast.packedGroup 5 0xc846af88790a6214dc4b28963002a35ec44581db036d002e007845d007e00041e1800b03ae094418c831f17ce2e1420b88c5003e00b2005c0150cd226cc02c4009800a0fa43d98ce10e6e003c1bf803f0002000c1e1860d181e328c5cf89630592115c4958df501c900163d98ce10e6e003c1bf804b04462eb401f8003002e00142aa860d0862136402a886110ae1cd439989070416341c22185cb0b9a131409b8135009e078410481cc800b000411787eb0009000e0048737001e0004005800d00ca1c1426983d5023218341b1855b0006020a006c00b00121cdc007837f00420dbc00883e907aa00340438c0e801b259c4a08a9300d1002e004800f0002024c005806519e60f5408c83bf06c6114c269855b0f7e000e26987b500020ecc06b8d6d12c6000c764400b906e003c1bf8d0503c6002439b802106de111400883e908ba00543a48284801307440058ce1007e012c1118737001e0004004806507d20f5402e40098016338401f88370096088c1758737001a003c1b787b3003a13644de83e507aa1c3c00b85550c1a0ca41038c4703ae112c72b856b001223b44b188ad00321f5200ec36f001620dc02582230036046400e401b80021fac387801a80173414670803f106e1cdc007804b04460004011806502320fa41ea836308a60efc01e855305d604740848051001632e2011cd0519c200fc41b804b04461cdc007837f175a00341b784450052009c26c801707ca1ecc17585550c1a395c43188610626137c408820907460e8445e802280530dbc3d9844500420dfc68281e305d61cdc5d683e908ba0f54077810f0b06169c00a89a1197e1f2c2ac8557124a24f430b804f11322ecc68f80bd0121009e0258d0506de11140108737002e0de41118ce1106e003c1bf83290f6600fc17585550c1a09bc72b8863089e204444188850ade172c2e684c30f3e0d8c040861508f6027c42988ce803732b4000401592ca258c48f892b0cd201242ce400f800200544828001001e005438786ab1afa1fac170808b17222de43e3401780021fac04440158002003c3f5811906c60194682836f088a1ecc00b803f19c2154c0258223002a11dc03c842b106e0bac4318811112a0cec5f581ec802b0ca4111811906c6338400780010fd61cdc22980150e520d2c051807d0676264441b40158232114c194836319c2154c01f800f000201941b787b3016e1fac02a8005002a028c01b8214802f003c008cbd50001003e00781190002004400b836f0096088c194801b106e241400ec2eb0f660d8c670865b07d21cdc22983d50a121d2200bc01119c200fc007865b02320d8c1f480010052) (ReplayFast.packedGroup 4 0x88c01f811d06d200cc01f8ce10096088c39b8003000a0004004806507d204741b4855507860f54382899f00fe23b40fa81fd001610e41a18361066a0a9c27784f90081002e2b5844b0a520ca2004c003000a338439b800f06fe012c111800100420dbc00484d90016005c1f483d51abe259c4a08a9306520da434c82af02261e7c02f836308a60d0c19a855311be0cea005cce10aaa1cdc0048ea709b20dbc007837f0096088c5d6803f0c1a00341f483d5005e002c68b896312d604dc09a86570cb222fc2e5844309860b0c027400d800a0004351800280130dbc0028ce10e6e000c09f801b0fae0fa4004812d001601ec039400b8f6618345878d8b181d002600083c3170a092420b8830800b0ca43cf84530686012c0018ce1000a000403283d50012136401f8223001e0634194897512ca23c400583610ade02c45e3400b86fe088c19d879f11be0d8a004c0050006003c00080090086014c3df813109d20d8412881f100c22f1a004c0030002001403283c307aa338439b803f001e155402d88ed001202c42b78439078209442b384d51caa0182004c0010c1a1ed4670806b178e04b41b08b0f008a22fc1e88d2a800b11141b780211a0a338439b800f06fe012c1118bad007e000c3d9800507d211741ea80ef0012002c21884d907ca)) (q (ReplayFast.packedGroup 3 0x2e0018005001200043f6850706e60fca004c00318d2001600185f10002000c04c80051a0a338441b800f08ba024c22283e9001e0dfc1b785a712362d3401080030f6603bc5a78243001215542674009801e0dfc2d3891b00ae26fc111806f09b10016000806506de0134001c003000a01b419d81a300060014000800917aa0f5407884d90096088c4ba8965113e003c19483e506fe10c41a28b430a55002600284d306de1cdc0258223000a000400183c30c1a00241f483d5181e39f44b2833b11fa0a3c142400980220016000800307860014004800b026207f403f400b8002000c002800900ca0fa467087370096) (q (ReplayFast.packedGroup 1 0x133c1b787b9088a00846828bad007e004c67084d90aaa002c218805510b221841f380070c3e187419488ed125a113c126824b0062009402780b50add) (ReplayFast.packedGroup 0 0x10880010006241400185f10012000400187ed000a0414077800f08ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2223028 : (runProg 6 (evenMask 217) (s2223028,get4 s2223028 0) p2223028).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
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
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1816 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h51 h60 h62 h63 h110 h122 h123
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2223028 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3320,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z894,Z4006,Z894,Z894⟩,(R Z1584 u127 127),(R u110 Z2378 110)⟩,⟨⟨(R u71 Z311 71),Z3524,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1093 70),Z4077,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1774,(R u123 Z2625 123)⟩,⟨⟨Z526,Z3724,Z526,Z526⟩,⟨Z1275,Z4149,Z1275,Z1275⟩,(R u7 Z1962 7),Z2782⟩,⟨⟨(R u7 Z701 7),Z3910,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1450,Z2179,(R u57 Z2917 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3376,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z949,Z4024,Z949,Z949⟩,Z1627,(R u63 Z2399 63)⟩,⟨⟨(R u1 Z376 1),Z3577,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1129 7),Z4094,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1825,Z2680⟩,⟨⟨Z574,Z3780,Z574,Z574⟩,(R Z1321 u122 122),(R u71 Z1999 71),Z2802⟩,⟨⟨Z749,Z3931,Z749,Z749⟩,Z1486,Z2241,(R u123 (R u121 Z3040 121) 123)⟩⟩,⟨⟨⟨Z162,Z3425,Z162,Z162⟩,⟨Z1003,Z4041,Z1003,Z1003⟩,(R u1 Z1659 1),(R Z2458 u46 46)⟩,⟨⟨Z443,Z3632,Z443,Z443⟩,⟨Z1168,Z4113,Z1168,Z1168⟩,Z1864,Z2700⟩,⟨⟨Z616,Z3829,Z616,Z616⟩,Z1380,Z2042,Z2839⟩,⟨⟨(R u1 Z798 1),(R Z3967 u51 51),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1519,Z2270,Z3199⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3483,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1051 u69 69),Z4059,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1725,Z2548⟩,⟨⟨Z481,Z3671,Z481,Z481⟩,⟨Z1207,(R Z4130 u62 62),Z1207,Z1207⟩,(R u6 Z1915 6),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u70 Z661 70),Z3881,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1413,(R u57 Z2081 57),Z2890⟩,⟨⟨Z858,Z3988,Z858,Z858⟩,(R u63 Z1543 63),(R u110 Z2358 110),(R (R Z3290 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3327,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z900,(R Z4010 u60 60),Z900,Z900⟩,Z1595,Z2383⟩,⟨⟨Z315,Z3545,Z315,Z315⟩,⟨(R u70 Z1100 70),Z4081,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1780,Z2647⟩,⟨⟨Z550,Z3739,Z550,Z550⟩,⟨Z1291,(R Z4154 u51 51),Z1291,Z1291⟩,(R u7 Z1971 7),Z2786⟩,⟨⟨(R u71 Z717 71),Z3916,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1454,(R Z2194 u59 59),(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3384,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z955,Z4028,Z955,Z955⟩,Z1634,Z2410⟩,⟨⟨(R u65 Z396 65),Z3591,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1142 71),Z4098,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1838,Z2685⟩,⟨⟨Z578,Z3801,Z578,Z578⟩,(R Z1345 u59 59),(R u71 Z2004 71),Z2806⟩,⟨⟨Z760,(R Z3936 u62 62),Z760,Z760⟩,(R Z1506 u62 62),Z2257,(R u123 Z3085 123)⟩⟩,⟨⟨⟨Z188,Z3439,Z188,Z188⟩,⟨Z1017,(R Z4045 u60 60),Z1017,Z1017⟩,(R (R Z1687 u105 105) u113 113),(R u110 Z2465 110)⟩,⟨⟨Z453,Z3642,Z453,Z453⟩,⟨Z1176,(R Z4117 u51 51),Z1176,Z1176⟩,(R Z1875 u5 5),Z2706⟩,⟨⟨(R Z627 u69 69),Z3833,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1387,Z2049,(R Z2854 u127 127)⟩,⟨⟨(R u1 Z808 1),(R Z3973 u60 60),(R u1 Z808 1),(R u1 Z808 1)⟩,Z1525,Z2294,(R u63 Z3231 63)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3498,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u6 Z1060 6),Z4064,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1733,Z2563⟩,⟨⟨Z493,Z3691,Z493,Z493⟩,⟨Z1214,Z4135,Z1214,Z1214⟩,(R Z1926 u46 46),Z2753⟩,⟨⟨(R u70 Z670 70),Z3885,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1417,Z2132,Z2901⟩,⟨⟨Z868,Z3994,Z868,Z868⟩,(R u63 Z1550 63),(R u110 Z2362 110),Z3304⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3337,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z924 u51 51),Z4016,(R Z924 u51 51),(R Z924 u51 51)⟩,Z1612,Z2387⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3564,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1110,Z4085,Z1110,Z1110⟩,Z1798,Z2666⟩,⟨⟨Z555,Z3759,Z555,Z555⟩,⟨Z1295,(R Z4159 u60 60),Z1295,Z1295⟩,(R u7 Z1977 7),Z2791⟩,⟨⟨(R u71 Z726 71),Z3920,(R u71 Z726 71),(R u71 Z726 71)⟩,(R (R Z1477 u89 89) u125 125),Z2225,(R (R u57 Z2929 57) u59 59)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3390,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z975,Z4033,Z975,Z975⟩,Z1638,(R Z2429 u127 127)⟩,⟨⟨Z421,Z3603,Z421,Z421⟩,⟨(R u71 Z1150 71),Z4103,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1846,Z2689⟩,⟨⟨Z584,Z3808,Z584,Z584⟩,(R u123 Z1355 123),Z2019,(R u63 Z2815 63)⟩,⟨⟨Z778,Z3949,Z778,Z778⟩,Z1510,Z2261,(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3446,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z1027 u5 5),Z4051,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1704,(R u57 Z2493 57)⟩,⟨⟨Z463,Z3653,Z463,Z463⟩,⟨Z1186,(R Z4121 u62 62),Z1186,Z1186⟩,Z1892,Z2713⟩,⟨⟨Z633,Z3840,Z633,Z633⟩,Z1403,Z2063,Z2862⟩,⟨⟨(R u65 Z824 65),Z3979,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1534,(R Z2301 u46 46),(R u63 Z3235 63)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3508,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u6 Z1071 6),Z4068,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1744,Z2567⟩,⟨⟨Z501,Z3710,Z501,Z501⟩,⟨(R u57 Z1226 57),Z4140,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u70 Z1941 70),Z2759⟩,⟨⟨(R u110 (R u70 Z679 70) 110),Z3897,(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,Z1421,Z2141,Z2906⟩,⟨⟨Z876,Z3998,Z876,Z876⟩,Z1562,(R u110 Z2367 110),Z3308⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3352,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z929,Z4020,Z929,Z929⟩,Z1622,(R u63 Z2392 63)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3570,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1122 7),Z4090,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1804,Z2676⟩,⟨⟨Z565,Z3764,Z565,Z565⟩,⟨(R (R Z1317 u89 89) u122 122),(R (R Z4165 u60 60) u62 62),(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u71 Z1991 71),Z2796⟩,⟨⟨(R u71 Z732 71),Z3926,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1481,Z2232,(R u123 (R u121 Z3027 121) 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3417,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z999,Z4037,Z999,Z999⟩,(R u1 Z1647 1),(R Z2434 u127 127)⟩,⟨⟨Z433,Z3616,Z433,Z433⟩,⟨(R u71 Z1156 71),Z4108,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1850,Z2693⟩,⟨⟨(R Z601 u5 5),Z3824,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1375,Z2028,Z2833⟩,⟨⟨Z787,Z3959,Z787,Z787⟩,Z1514,Z2266,(R u57 Z3122 57)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3458,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1037,Z4055,Z1037,Z1037⟩,Z1716,(R u57 Z2506 57)⟩,⟨⟨Z473,Z3665,Z473,Z473⟩,⟨Z1194,(R Z4126 u51 51),Z1194,Z1194⟩,(R Z1903 u69 69),Z2724⟩,⟨⟨(R u6 Z644 6),Z3866,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1407,(R u57 Z2074 57),Z2883⟩,⟨⟨Z847,Z3984,Z847,Z847⟩,(R u63 Z1538 63),(R u110 Z2311 110),(R u63 Z3272 63)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3515,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1079,Z4072,Z1079,Z1079⟩,Z1751,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z510,Z3716,Z510,Z510⟩,⟨(R u57 Z1234 57),(R Z4144 u60 60),(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u110 (R u70 Z1949 70) 110),(R Z2778 u62 62)⟩,⟨⟨(R u7 Z694 7),Z3904,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1428,(R u110 Z2156 110),Z2910⟩,⟨⟨Z884,Z4002,Z884,Z884⟩,Z1571,(R u110 Z2372 110),(R Z3315 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3321,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z896,Z4007,Z896,Z896⟩,(R Z1585 u127 127),(R u110 Z2380 110)⟩,⟨⟨(R u71 Z312 71),Z3534,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1095 70),Z4078,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1775,Z2639⟩,⟨⟨Z527,Z3733,Z527,Z527⟩,⟨Z1281,(R Z4150 u60 60),Z1281,Z1281⟩,(R u7 Z1965 7),Z2783⟩,⟨⟨(R u7 Z703 7),Z3911,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1451,Z2183,(R u57 Z2918 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3378,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z950,Z4025,Z950,Z950⟩,Z1629,(R u63 Z2401 63)⟩,⟨⟨(R u1 Z377 1),Z3578,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u7 Z1130 7),Z4095,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1828,Z2681⟩,⟨⟨Z575,Z3782,Z575,Z575⟩,Z1322,(R u71 Z2000 71),Z2803⟩,⟨⟨Z752,Z3932,Z752,Z752⟩,Z1487,Z2253,(R u123 (R u121 Z3041 121) 123)⟩⟩,⟨⟨⟨Z163,Z3427,Z163,Z163⟩,⟨Z1004,(R Z4042 u51 51),Z1004,Z1004⟩,(R u65 Z1670 65),(R Z2459 u46 46)⟩,⟨⟨Z448,Z3633,Z448,Z448⟩,⟨Z1170,Z4114,Z1170,Z1170⟩,Z1866,Z2701⟩,⟨⟨Z618,Z3830,Z618,Z618⟩,Z1381,Z2043,Z2844⟩,⟨⟨(R u1 Z802 1),(R Z3968 u51 51),(R u1 Z802 1),(R u1 Z802 1)⟩,Z1520,Z2271,(R u110 Z3200 110)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3486,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1053 u69 69),(R Z4060 u60 60),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1727,Z2552⟩,⟨⟨Z484,Z3684,Z484,Z484⟩,⟨Z1210,Z4132,Z1210,Z1210⟩,(R u6 Z1918 6),(R Z2750 u125 125)⟩,⟨⟨(R u70 Z664 70),Z3882,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1414,(R u57 Z2083 57),Z2896⟩,⟨⟨Z860,Z3989,Z860,Z860⟩,(R u63 Z1544 63),(R u110 Z2359 110),Z3301⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3328,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z903,(R Z4011 u62 62),Z903,Z903⟩,Z1609,Z2384⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3547,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1102 70),Z4082,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1783,Z2659⟩,⟨⟨Z551,Z3754,Z551,Z551⟩,⟨Z1292,(R (R Z4155 u51 51) u60 60),Z1292,Z1292⟩,(R u7 Z1973 7),Z2787⟩,⟨⟨(R u71 Z720 71),Z3917,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1456,(R Z2218 u105 105),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3385,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z966,(R Z4029 u60 60),Z966,Z966⟩,Z1635,Z2412⟩,⟨⟨(R u65 Z399 65),Z3593,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1144 71),(R Z4099 u60 60),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1839,Z2686⟩,⟨⟨Z579,Z3803,Z579,Z579⟩,(R Z1346 u59 59),Z2005,(R u63 Z2808 63)⟩,⟨⟨Z761,Z3942,Z761,Z761⟩,(R Z1507 u62 62),Z2258,(R u123 Z3087 123)⟩⟩,⟨⟨⟨Z189,Z3441,Z189,Z189⟩,⟨Z1019,Z4048,Z1019,Z1019⟩,Z1693,(R u110 Z2472 110)⟩,⟨⟨Z457,Z3644,Z457,Z457⟩,⟨Z1178,Z4118,Z1178,Z1178⟩,Z1884,Z2707⟩,⟨⟨(R Z628 u69 69),Z3835,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1389,Z2054,(R Z2857 u127 127)⟩,⟨⟨(R u1 Z809 1),(R Z3974 u60 60),(R u1 Z809 1),(R u1 Z809 1)⟩,Z1526,(R Z2297 u46 46),(R u63 (R Z3232 u59 59) 63)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3500,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R u6 Z1063 6),Z4065,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1736,Z2564⟩,⟨⟨Z495,Z3696,Z495,Z495⟩,⟨(R u57 Z1220 57),Z4136,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u70 Z1935 70),Z2754⟩,⟨⟨(R u110 (R u70 Z674 70) 110),Z3886,(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,Z1418,(R Z2138 u46 46),Z2902⟩,⟨⟨Z872,Z3995,Z872,Z872⟩,(R u63 Z1552 63),(R u110 Z2363 110),Z3305⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3339,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z925,Z4017,Z925,Z925⟩,Z1613,(R u63 Z2388 63)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3566,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u7 Z1113 7),Z4086,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1799,(R (R Z2671 u51 51) u60 60)⟩,⟨⟨Z557,Z3760,Z557,Z557⟩,⟨Z1307,(R Z4160 u62 62),Z1307,Z1307⟩,(R u7 Z1978 7),Z2792⟩,⟨⟨(R u71 Z727 71),Z3921,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1478 u125 125),Z2227,(R u57 Z2954 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3412,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z977,Z4034,Z977,Z977⟩,Z1639,(R Z2431 u127 127)⟩,⟨⟨Z424,Z3613,Z424,Z424⟩,⟨(R u71 Z1152 71),Z4105,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1847,Z2690⟩,⟨⟨Z590,Z3816,Z590,Z590⟩,Z1365,Z2022,(R u63 Z2820 63)⟩,⟨⟨Z781,Z3951,Z781,Z781⟩,Z1511,Z2263,(R u63 (R u57 Z3116 57) 63)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3449,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1032,Z4052,Z1032,Z1032⟩,Z1705,(R u57 Z2496 57)⟩,⟨⟨Z466,Z3654,Z466,Z466⟩,⟨Z1189,Z4123,Z1189,Z1189⟩,Z1895,Z2721⟩,⟨⟨(R u6 Z635 6),Z3841,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1404,(R u57 Z2067 57),Z2869⟩,⟨⟨(R u65 Z830 65),Z3980,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1535,Z2302,(R u63 (R Z3236 u59 59) 63)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3509,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1073 6),Z4069,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1745,Z2579⟩,⟨⟨Z504,Z3712,Z504,Z504⟩,⟨(R u57 Z1229 57),(R Z4141 u51 51),(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u70 Z1944 70),Z2760⟩,⟨⟨Z686,Z3901,Z686,Z686⟩,Z1422,(R Z2142 u46 46),Z2907⟩,⟨⟨Z878,Z3999,Z878,Z878⟩,Z1563,(R u110 Z2368 110),Z3309⟩⟩⟩,⟨⟨⟨⟨Z35,Z3372,Z35,Z35⟩,⟨Z931,Z4021,Z931,Z931⟩,Z1623,(R u63 Z2394 63)⟩,⟨⟨Z368,Z3572,Z368,Z368⟩,⟨(R u7 Z1124 7),Z4091,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1810,Z2677⟩,⟨⟨Z567,Z3775,Z567,Z567⟩,(R (R Z1318 u89 89) u122 122),(R u71 Z1993 71),Z2797⟩,⟨⟨Z735,(R Z3927 u51 51),Z735,Z735⟩,Z1482,Z2234,(R u123 (R u121 Z3028 121) 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3420,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1000,Z4038,Z1000,Z1000⟩,(R u1 Z1650 1),Z2435⟩,⟨⟨Z437,Z3618,Z437,Z437⟩,⟨Z1158,Z4109,Z1158,Z1158⟩,Z1851,Z2694⟩,⟨⟨(R Z602 u5 5),Z3826,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1376,Z2033,Z2835⟩,⟨⟨Z789,Z3961,Z789,Z789⟩,Z1516,Z2267,(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3469,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1039,Z4056,Z1039,Z1039⟩,Z1720,Z2541⟩,⟨⟨Z474,Z3666,Z474,Z474⟩,⟨Z1200,Z4127,Z1200,Z1200⟩,Z1905,Z2725⟩,⟨⟨(R u6 Z647 6),Z3868,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1408,(R u57 Z2076 57),Z2884⟩,⟨⟨Z849,Z3985,Z849,Z849⟩,Z1539,(R (R Z2328 u105 105) u125 125),(R u63 Z3273 63)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3517,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1086 70),Z4073,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1769 u51 51),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z512,Z3718,Z512,Z512⟩,⟨(R u57 Z1235 57),(R Z4145 u62 62),(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u70 Z1950 70),(R Z2779 u62 62)⟩,⟨⟨(R u7 Z695 7),Z3907,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1430,(R u110 Z2161 110),Z2911⟩,⟨⟨Z886,(R Z4003 u51 51),Z886,Z886⟩,Z1572,(R u110 Z2374 110),Z3317⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3323,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z898,Z4008,Z898,Z898⟩,(R Z1586 u127 127),(R u110 Z2381 110)⟩,⟨⟨(R u71 Z313 71),Z3540,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1097 70),Z4079,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1777,(R u123 Z2640 123)⟩,⟨⟨Z528,Z3735,Z528,Z528⟩,⟨Z1283,(R Z4151 u62 62),Z1283,Z1283⟩,(R u7 Z1967 7),Z2784⟩,⟨⟨(R u7 Z706 7),Z3913,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1452,(R Z2191 u59 59),(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3380,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z951,(R Z4026 u51 51),Z951,Z951⟩,Z1631,Z2404⟩,⟨⟨(R u1 Z379 1),Z3579,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1132,(R Z4096 u51 51),Z1132,Z1132⟩,Z1836,Z2683⟩,⟨⟨Z576,Z3783,Z576,Z576⟩,Z1328,(R u71 Z2002 71),Z2804⟩,⟨⟨Z755,(R Z3933 u60 60),Z755,Z755⟩,Z1492,Z2255,(R (R u123 Z3050 123) u127 127)⟩⟩,⟨⟨⟨Z164,Z3434,Z164,Z164⟩,⟨Z1009,Z4043,Z1009,Z1009⟩,(R u65 Z1673 65),Z2460⟩,⟨⟨Z450,Z3635,Z450,Z450⟩,⟨Z1172,Z4115,Z1172,Z1172⟩,Z1869,Z2703⟩,⟨⟨Z622,Z3831,Z622,Z622⟩,Z1383,Z2045,Z2845⟩,⟨⟨(R u1 Z804 1),Z3969,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1522,Z2276,(R u110 Z3204 110)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3488,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1056 u69 69),(R Z4061 u62 62),(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1730,Z2560⟩,⟨⟨Z486,Z3689,Z486,Z486⟩,⟨Z1212,Z4133,Z1212,Z1212⟩,(R u6 Z1921 6),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u70 Z667 70),Z3883,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1415,Z2117,Z2898⟩,⟨⟨Z863,Z3990,Z863,Z863⟩,(R u63 Z1547 63),(R u110 Z2360 110),Z3302⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3333,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z909,(R Z4012 u62 62),Z909,Z909⟩,Z1610,(R u63 Z2385 63)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3550,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1103 70),Z4083,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1794,Z2660⟩,⟨⟨Z553,Z3756,Z553,Z553⟩,⟨Z1293,(R (R Z4156 u51 51) u62 62),Z1293,Z1293⟩,(R u7 Z1974 7),Z2788⟩,⟨⟨(R u71 Z721 71),Z3918,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1468,Z2223,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3386,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z972,(R Z4030 u62 62),Z972,Z972⟩,Z1636,Z2419⟩,⟨⟨(R u65 Z405 65),Z3596,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1146 71),(R Z4100 u62 62),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1841,Z2687⟩,⟨⟨Z580,Z3805,Z580,Z580⟩,(R Z1348 u59 59),Z2011,Z2810⟩,⟨⟨Z771,Z3943,Z771,Z771⟩,Z1508,Z2259,(R u123 Z3088 123)⟩⟩,⟨⟨⟨Z190,Z3443,Z190,Z190⟩,⟨Z1022,Z4049,Z1022,Z1022⟩,Z1695,(R u110 Z2476 110)⟩,⟨⟨Z459,Z3645,Z459,Z459⟩,⟨Z1181,Z4119,Z1181,Z1181⟩,Z1886,Z2710⟩,⟨⟨(R Z630 u69 69),Z3837,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1392,Z2059,(R Z2858 u127 127)⟩,⟨⟨Z814,(R Z3975 u62 62),Z814,Z814⟩,Z1528,(R Z2299 u46 46),(R u63 (R Z3233 u59 59) 63)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3501,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1065 6),Z4066,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1741,Z2565⟩,⟨⟨Z496,Z3707,Z496,Z496⟩,⟨(R u57 Z1223 57),(R Z4137 u60 60),(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u70 Z1938 70),Z2756⟩,⟨⟨(R u70 Z676 70),Z3887,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1419,(R Z2139 u46 46),Z2903⟩,⟨⟨Z873,Z3996,Z873,Z873⟩,(R u63 Z1553 63),(R u110 Z2365 110),Z3306⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3341,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z926,Z4018,Z926,Z926⟩,Z1618,Z2389⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3568,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1116 7),(R Z4087 u60 60),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1800,Z2674⟩,⟨⟨Z561,Z3762,Z561,Z561⟩,⟨Z1309,(R Z4162 u60 60),Z1309,Z1309⟩,Z1979,Z2793⟩,⟨⟨(R u71 Z729 71),Z3922,(R u71 Z729 71),(R u71 Z729 71)⟩,(R (R Z1479 u89 89) u125 125),Z2228,(R u57 Z2955 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3413,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z985,Z4035,Z985,Z985⟩,Z1640,(R Z2432 u127 127)⟩,⟨⟨Z428,Z3614,Z428,Z428⟩,⟨(R u71 Z1153 71),Z4106,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1848,Z2691⟩,⟨⟨Z596,Z3817,Z596,Z596⟩,(R u123 Z1367 123),Z2023,(R u63 Z2821 63)⟩,⟨⟨Z784,Z3953,Z784,Z784⟩,Z1512,Z2264,(R u63 (R u57 Z3117 57) 63)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3452,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1034,Z4053,Z1034,Z1034⟩,Z1707,(R u57 Z2497 57)⟩,⟨⟨Z469,Z3658,Z469,Z469⟩,⟨Z1190,Z4124,Z1190,Z1190⟩,(R Z1900 u69 69),Z2722⟩,⟨⟨(R u6 Z638 6),Z3854,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1405,(R u57 Z2070 57),Z2880⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3981,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1536,(R u110 Z2304 110),(R u63 (R Z3237 u59 59) 63)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3510,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1076 6),Z4070,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1746,Z2583⟩,⟨⟨Z506,Z3713,Z506,Z506⟩,⟨(R u57 Z1231 57),Z4142,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u110 (R u70 Z1946 70) 110),Z2765⟩,⟨⟨(R u7 Z688 7),Z3902,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1423,(R Z2143 u46 46),Z2908⟩,⟨⟨Z880,Z4000,Z880,Z880⟩,Z1565,(R u110 Z2369 110),Z3310⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3373,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z933,Z4022,Z933,Z933⟩,Z1624,(R u63 Z2396 63)⟩,⟨⟨(R u1 Z370 1),Z3574,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1126 7),Z4092,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1816,Z2678⟩,⟨⟨Z569,Z3776,Z569,Z569⟩,(R (R Z1319 u89 89) u122 122),(R u71 Z1994 71),Z2800⟩,⟨⟨Z739,(R Z3928 u51 51),Z739,Z739⟩,Z1483,Z2236,(R u123 (R u121 Z3029 121) 123)⟩⟩,⟨⟨⟨Z141,Z3422,Z141,Z141⟩,⟨Z1001,Z4039,Z1001,Z1001⟩,(R u1 Z1653 1),Z2444⟩,⟨⟨Z440,Z3619,Z440,Z440⟩,⟨Z1163,(R Z4110 u60 60),Z1163,Z1163⟩,Z1852,Z2696⟩,⟨⟨(R Z606 u5 5),Z3827,(R Z606 u5 5),(R Z606 u5 5)⟩,Z1377,Z2034,Z2836⟩,⟨⟨Z791,Z3963,Z791,Z791⟩,Z1517,Z2268,(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3470,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1045,(R Z4057 u51 51),Z1045,Z1045⟩,Z1721,Z2544⟩,⟨⟨Z477,Z3668,Z477,Z477⟩,⟨Z1202,Z4128,Z1202,Z1202⟩,(R u6 Z1909 6),Z2726⟩,⟨⟨(R u6 Z650 6),Z3875,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1411,(R u57 Z2078 57),Z2885⟩,⟨⟨Z854,Z3986,Z854,Z854⟩,Z1540,(R u110 Z2356 110),(R u63 Z3274 63)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3519,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1089 70),(R Z4074 u60 60),(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1772 u51 51),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z513,Z3719,Z513,Z513⟩,⟨Z1269,(R Z4147 u51 51),Z1269,Z1269⟩,(R u110 (R u70 Z1951 70) 110),Z2780⟩,⟨⟨(R u7 Z697 7),Z3908,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1431,(R (R Z2167 u105 105) u122 122),(R u57 Z2915 57)⟩,⟨⟨Z889,(R Z4004 u51 51),Z889,Z889⟩,(R Z1582 u127 127),(R u110 Z2376 110),Z3318⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3325,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z899,(R Z4009 u60 60),Z899,Z899⟩,Z1587,Z2382⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3543,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1099 70),Z4080,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1778,(R Z2643 u113 113)⟩,⟨⟨Z531,Z3737,Z531,Z531⟩,⟨Z1290,(R Z4153 u51 51),Z1290,Z1290⟩,(R u7 Z1968 7),Z2785⟩,⟨⟨(R u71 Z714 71),Z3914,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1453,(R Z2193 u59 59),(R u57 Z2924 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3382,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z952,Z4027,Z952,Z952⟩,Z1633,Z2409⟩,⟨⟨(R u1 Z382 1),Z3589,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u71 Z1139 71),Z4097,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1837,Z2684⟩,⟨⟨Z577,Z3794,Z577,Z577⟩,(R Z1344 u59 59),(R u71 Z2003 71),Z2805⟩,⟨⟨Z758,(R Z3934 u60 60),Z758,Z758⟩,Z1493,Z2256,(R u123 Z3083 123)⟩⟩,⟨⟨⟨Z187,Z3437,Z187,Z187⟩,⟨Z1013,Z4044,Z1013,Z1013⟩,(R u65 Z1679 65),(R Z2461 u46 46)⟩,⟨⟨Z451,Z3641,Z451,Z451⟩,⟨Z1174,Z4116,Z1174,Z1174⟩,(R Z1874 u5 5),Z2704⟩,⟨⟨Z625,Z3832,Z625,Z625⟩,Z1386,Z2048,(R Z2853 u127 127)⟩,⟨⟨(R u1 Z806 1),Z3971,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1523,Z2287,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3491,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1057,Z4063,Z1057,Z1057⟩,Z1731,Z2562⟩,⟨⟨Z490,Z3690,Z490,Z490⟩,⟨Z1213,(R Z4134 u51 51),Z1213,Z1213⟩,(R u6 Z1924 6),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u110 (R u70 Z668 70) 110),Z3884,(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,Z1416,Z2126,Z2899⟩,⟨⟨Z866,Z3993,Z866,Z866⟩,(R u63 Z1549 63),(R u110 Z2361 110),Z3303⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3335,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z921 u51 51),Z4015,(R Z921 u51 51),(R Z921 u51 51)⟩,Z1611,Z2386⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3563,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1105,(R Z4084 u51 51),Z1105,Z1105⟩,Z1797,Z2663⟩,⟨⟨Z554,Z3758,Z554,Z554⟩,⟨Z1294,Z4158,Z1294,Z1294⟩,(R u7 Z1976 7),Z2790⟩,⟨⟨(R u71 Z723 71),Z3919,(R u71 Z723 71),(R u71 Z723 71)⟩,(R (R Z1476 u89 89) u125 125),Z2224,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3388,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z973,Z4032,Z973,Z973⟩,Z1637,Z2421⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3602,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u71 Z1148 71),Z4102,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1843,Z2688⟩,⟨⟨Z583,Z3806,Z583,Z583⟩,Z1354,Z2017,(R u63 Z2814 63)⟩,⟨⟨Z777,Z3947,Z777,Z777⟩,Z1509,Z2260,Z3096⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3445,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z1025 u5 5),Z4050,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1701,Z2486⟩,⟨⟨Z460,Z3651,Z460,Z460⟩,⟨Z1184,(R Z4120 u60 60),Z1184,Z1184⟩,Z1890,Z2712⟩,⟨⟨(R Z631 u69 69),Z3839,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1402,Z2061,Z2859⟩,⟨⟨(R u65 Z821 65),(R Z3976 u62 62),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1531,(R Z2300 u46 46),(R u63 (R Z3234 u59 59) 63)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3505,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u6 Z1069 6),Z4067,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1742,Z2566⟩,⟨⟨Z500,Z3708,Z500,Z500⟩,⟨(R u57 Z1225 57),(R Z4138 u62 62),(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u110 (R u70 Z1940 70) 110),Z2757⟩,⟨⟨(R u110 (R u70 Z677 70) 110),Z3888,(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,Z1420,(R Z2140 u46 46),Z2905⟩,⟨⟨Z875,Z3997,Z875,Z875⟩,Z1561,(R u110 Z2366 110),Z3307⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3351,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z928,Z4019,Z928,Z928⟩,Z1620,(R u63 Z2390 63)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3569,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1118 7),(R Z4088 u62 62),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1802,Z2675⟩,⟨⟨Z564,Z3763,Z564,Z564⟩,⟨Z1312,(R Z4163 u62 62),Z1312,Z1312⟩,(R u71 Z1988 71),Z2794⟩,⟨⟨(R u71 Z730 71),Z3924,(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R Z1480 u89 89) u125 125),Z2230,(R u57 Z2956 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3415,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z998,Z4036,Z998,Z998⟩,(R u1 Z1644 1),(R Z2433 u127 127)⟩,⟨⟨Z431,Z3615,Z431,Z431⟩,⟨(R u71 Z1155 71),(R Z4107 u51 51),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1849,Z2692⟩,⟨⟨Z599,Z3823,Z599,Z599⟩,(R Z1369 u89 89),Z2025,(R Z2829 u51 51)⟩,⟨⟨Z786,Z3957,Z786,Z786⟩,Z1513,Z2265,(R u63 (R u57 Z3118 57) 63)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3454,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1035,Z4054,Z1035,Z1035⟩,Z1710,(R u57 Z2505 57)⟩,⟨⟨Z472,Z3663,Z472,Z472⟩,⟨Z1191,Z4125,Z1191,Z1191⟩,(R Z1901 u69 69),Z2723⟩,⟨⟨(R u6 Z641 6),Z3861,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1406,(R u57 Z2072 57),Z2881⟩,⟨⟨Z845,Z3983,Z845,Z845⟩,Z1537,(R u110 Z2306 110),Z3264⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3512,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1077 6),(R Z4071 u51 51),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1748,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z507,Z3715,Z507,Z507⟩,⟨(R u57 Z1232 57),Z4143,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u70 Z1947 70),Z2766⟩,⟨⟨(R u7 Z691 7),Z3903,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1426,(R u110 Z2154 110),Z2909⟩,⟨⟨Z882,Z4001,Z882,Z882⟩,Z1566,(R u110 Z2371 110),(R Z3311 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3375,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z948,Z4023,Z948,Z948⟩,Z1626,(R u63 Z2398 63)⟩,⟨⟨(R u1 Z373 1),Z3575,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1127 7),Z4093,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1820,Z2679⟩,⟨⟨Z570,Z3778,Z570,Z570⟩,(R (R Z1320 u89 89) u122 122),(R u71 Z1997 71),Z2801⟩,⟨⟨Z746,Z3930,Z746,Z746⟩,Z1484,Z2238,(R u123 (R u121 Z3039 121) 123)⟩⟩,⟨⟨⟨Z161,Z3424,Z161,Z161⟩,⟨Z1002,Z4040,Z1002,Z1002⟩,(R u1 Z1656 1),(R Z2456 u46 46)⟩,⟨⟨Z442,Z3620,Z442,Z442⟩,⟨Z1164,(R Z4111 u62 62),Z1164,Z1164⟩,Z1860,Z2698⟩,⟨⟨Z610,Z3828,Z610,Z610⟩,Z1378,Z2038,Z2838⟩,⟨⟨(R u1 Z795 1),Z3965,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1518,Z2269,(R u110 Z3198 110)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3472,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1048,Z4058,Z1048,Z1048⟩,Z1722,Z2547⟩,⟨⟨Z478,Z3670,Z478,Z478⟩,⟨Z1204,(R Z4129 u60 60),Z1204,Z1204⟩,(R u6 Z1912 6),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R Z656 u46 46),Z3880,(R Z656 u46 46),(R Z656 u46 46)⟩,Z1412,(R u57 Z2080 57),Z2889⟩,⟨⟨Z856,Z3987,Z856,Z856⟩,(R u63 Z1541 63),(R u110 Z2357 110),Z3284⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3522,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1091 70),(R Z4075 u62 62),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1773,(R Z2593 u122 122)⟩,⟨⟨Z525,Z3722,Z525,Z525⟩,⟨Z1272,Z4148,Z1272,Z1272⟩,Z1958,Z2781⟩,⟨⟨(R u7 Z700 7),Z3909,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1440,Z2170,(R u57 Z2916 57)⟩,⟨⟨Z892,Z4005,Z892,Z892⟩,(R Z1583 u127 127),(R u110 Z2377 110),Z3319⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2223028 ok2223028)
