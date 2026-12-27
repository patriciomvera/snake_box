import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2438095 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 8855504637150434525356) (lf 548869) (lf 548869)) (node (lf 8412526040113556504708) (lf 3408215) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 139100906021021) (lf 131957099724906) (lf 139100906021021) (lf 139100906021021)) (lf 122610110881943)) (node (node (lf 927837191354318982) (lf 2023669) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129205167055019) (lf 1187845) (lf 129205167055019) (lf 129205167055019)) (lf 869298094524989600) (lf 139103053766861)) (node (node (lf 118207768879251) (lf 139104597278908) (lf 118207768879251) (lf 118207768879251)) (node (lf 3959840803) (lf 10201735192) (lf 3959840803) (lf 3959840803)) (lf 15638143185) (lf 15369789603)) (node (node (lf 8117414157133615939732) (lf 3277089) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 4362543157) (lf 128654940913716) (lf 4362543157) (lf 4362543157)) (lf 14027448525) (lf 128108608659625))) (node (node (node (lf 303109) (lf 132507192090831) (lf 303109) (lf 303109)) (node (lf 127005875314855) (lf 3424613) (lf 127005875314855) (lf 127005875314855)) (lf 69823350956087) (lf 14564384981)) (node (node (lf 3422740499) (lf 16443416757) (lf 3422740499) (lf 3422740499)) (node (lf 15906218155) (lf 14630821978) (lf 15906218155) (lf 15906218155)) (lf 15235375299) (lf 69825364418639)) (node (node (lf 84626873552489231146975240) (lf 1148553160883421374) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 11363446580124630417428) (lf 14630920282) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 129206375243971) (lf 13134568226422339960868)) (node (node (lf 14966841503) (lf 3178801) (lf 14966841503) (lf 14966841503)) (node (lf 106115288604825) (lf 116560715481146) (lf 106115288604825) (lf 106115288604825)) (lf 5839151123) (lf 109412288176133265261609002))) (node (node (node (lf 9740061023700435124228) (lf 8855513644349823500462) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 89464347790445215167578120) (lf 3285391) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 140200686117023) (lf 104576584816600607743361050)) (node (node (lf 29139004497941) (lf 16577781975) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879702695) (lf 1187975) (lf 11879702695) (lf 11879702695)) (lf 15369674949) (lf 140202699612319)) (node (node (lf 1269787) (lf 3326211) (lf 1269787) (lf 1269787)) (node (lf 1499191) (lf 102264782405656) (lf 1499191) (lf 1499191)) (lf 6241755205) (lf 1892455)) (node (node (lf 6644080675) (lf 3359035) (lf 6644080675) (lf 6644080675)) (node (lf 105016045559979) (lf 138551351017536) (lf 105016045559979) (lf 105016045559979)) (lf 51132995624981) (lf 62129722712165))) (node (node (node (lf 918828892453732484) (lf 132506789224625) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560118005452542083208) (lf 3391869) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 96716463925156082222497824) (lf 51133398294605)) (node (node (lf 7822122132367603810436) (lf 8523833403) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 132503030849705) (lf 14362402902) (lf 132503030849705) (lf 132503030849705)) (lf 127008023044291) (lf 122060556337312)) (node (node (lf 981886983952629915) (lf 3326221) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 9076626847213796245654) (lf 117659019165736) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 6375989323) (lf 9076843046387410583718)) (node (node (lf 55528894308389) (lf 3342661) (lf 55528894308389) (lf 55528894308389)) (node (lf 68723570860077) (lf 139652339056726) (lf 68723570860077) (lf 68723570860077)) (lf 9003002018649834406084) (lf 132507057873101)))) (node (node (node (node (lf 1335429) (lf 1957999) (lf 1335429) (lf 1335429)) (node (lf 56627600613411) (lf 3539287) (lf 56627600613411) (lf 56627600613411)) (node (lf 139101174472877) (lf 139654083887216) (lf 139101174472877) (lf 139101174472877)) (lf 9076798002144061571270)) (node (node (lf 401425) (lf 2023651) (lf 401425) (lf 401425)) (node (lf 1053944579064430763) (lf 11274616837) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 5570601027) (lf 14832803997)) (node (node (lf 100615985488019) (lf 8523735103) (lf 100615985488019) (lf 100615985488019)) (node (lf 12148170915) (lf 12080783412) (lf 12148170915) (lf 12148170915)) (lf 1044953874094915720) (lf 15772442819)) (node (node (lf 6375596059) (lf 3178789) (lf 6375596059) (lf 6375596059)) (node (lf 4362543145) (lf 102266795671606) (lf 4362543145) (lf 4362543145)) (lf 16174948559) (lf 16175145189))) (node (node (node (lf 1351813) (lf 132507192058031) (lf 1351813) (lf 1351813)) (node (lf 127005875364007) (lf 3359079) (lf 127005875364007) (lf 127005875364007)) (lf 69823216705583) (lf 14564384921)) (node (node (lf 12013707411) (lf 974951) (lf 12013707411) (lf 12013707411)) (node (lf 12684992677) (lf 15436128358) (lf 12684992677) (lf 12684992677)) (lf 55531042021443) (lf 14967070927)) (node (node (lf 84628054252200188107194376) (lf 1040497) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 103915996995733) (lf 15436226662) (lf 103915996995733) (lf 103915996995733)) (lf 129207314800843) (lf 130307766132933)) (node (node (lf 10805829789) (lf 3375413) (lf 10805829789) (lf 10805829789)) (node (lf 864792845495894168) (lf 126456320278586) (lf 864792845495894168) (lf 864792845495894168)) (lf 14698586323) (lf 109412288176132714901618730))) (node (node (node (lf 368657) (lf 1974385) (lf 368657) (lf 368657)) (node (lf 97318121824421) (lf 3482023) (lf 97318121824421) (lf 97318121824421)) (lf 140200551866543) (lf 122610379350171)) (node (node (lf 83417800140907063963435012) (lf 974953) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12819226795) (lf 11275395112) (lf 12819226795) (lf 12819226795)) (lf 56630687883331) (lf 14967087321)) (node (node (lf 10404224882845128286226) (lf 3482023) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 93696104730989123407757334) (lf 119856968712216) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 13758980293) (lf 108203214782563847118798886)) (node (node (lf 11476967587) (lf 3178813) (lf 11476967587) (lf 11476967587)) (node (lf 105015911276699) (lf 125358553464916) (lf 105015911276699) (lf 105015911276699)) (lf 12544200349672429731860) (lf 59930565189677))) (node (node (node (lf 253959) (lf 1085498367919390896) (lf 253959) (lf 253959)) (node (lf 58827831877675) (lf 3359103) (lf 58827831877675) (lf 58827831877675)) (lf 106115691389105) (lf 68725718605853)) (node (node (lf 1237015) (lf 2072701) (lf 1237015) (lf 1237015)) (node (lf 132504104607917) (lf 15301927012) (lf 132504104607917) (lf 132504104607917)) (lf 14564253893) (lf 6913040483)) (node (node (lf 4093878293) (lf 3260687) (lf 4093878293) (lf 4093878293)) (node (lf 35737953558581) (lf 128654135607336) (lf 35737953558581) (lf 35737953558581)) (lf 14027448523) (lf 62129454243941)) (node (node (lf 99517145063587) (lf 3162443) (lf 99517145063587) (lf 99517145063587)) (node (lf 68723839311925) (lf 131956025983066) (lf 68723839311925) (lf 68723839311925)) (lf 9003002017000365523092) (lf 130307900350637)))) (node (node (node (node (lf 1597575) (lf 62129856897071) (lf 1597575) (lf 1597575)) (node (lf 56628540137507) (lf 3490139) (lf 56628540137507) (lf 56628540137507)) (lf 7084401006900703232156) (lf 9076798002144061472918)) (node (node (lf 1450129) (lf 1859763) (lf 1450129) (lf 1450129)) (node (lf 3288703013) (lf 12214902838) (lf 3288703013) (lf 3288703013)) (lf 97322144410151951708749891) (lf 139103053717661)) (node (node (lf 6715326495144419672198) (lf 140204310388927) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12282388627) (lf 12483436602) (lf 12282388627) (lf 12282388627)) (lf 50033081294923) (lf 57731139264549)) (node (node (lf 10805829783) (lf 3375401) (lf 10805829783) (lf 10805829783)) (node (lf 101717107974313) (lf 119858981978166) (lf 101717107974313) (lf 101717107974313)) (lf 1974481) (lf 1080992019110461608))) (node (node (node (lf 188423) (lf 131407411994831) (lf 188423) (lf 188423)) (node (lf 8486322024707362447494) (lf 3506535) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 106115691405495) (lf 1777817)) (node (node (lf 14161207443) (lf 8523800663) (lf 14161207443) (lf 14161207443)) (node (lf 1433647) (lf 16107217008) (lf 1433647) (lf 1433647)) (lf 13758931139) (lf 17114587351)) (node (node (lf 88520954912905) (lf 925761) (lf 88520954912905) (lf 88520954912905)) (node (lf 101716973625493) (lf 16107315312) (lf 101716973625493) (lf 101716973625493)) (lf 1053962173398221003) (lf 130307497435301)) (node (node (lf 106113677893785) (lf 3506485) (lf 106113677893785) (lf 106113677893785)) (node (lf 33539064487963) (lf 139650460008506) (lf 33539064487963) (lf 33539064487963)) (lf 14430134467) (lf 131407411962027))) (node (node (node (lf 1417361) (lf 132507192107217) (lf 1417361) (lf 1417361)) (node (lf 128105521160359) (lf 3473779) (lf 128105521160359) (lf 128105521160359)) (lf 7084410014100092207262) (lf 122610245066907)) (node (node (lf 99516339626131) (lf 729145) (lf 99516339626131) (lf 99516339626131)) (node (lf 16040583343) (lf 12214919222) (lf 16040583343) (lf 16040583343)) (lf 13893165251) (lf 14967054497)) (node (node (lf 120407194837147) (lf 3211529) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015777091735) (lf 131951596797976) (lf 105015777091735) (lf 105015777091735)) (lf 14832771277) (lf 135805726957799)) (node (node (lf 15235113123) (lf 3277119) (lf 15235113123) (lf 15235113123)) (node (lf 855787295844155546) (lf 138552693194836) (lf 855787295844155546) (lf 855787295844155546)) (lf 121510330785941) (lf 62129722662957))) (node (node (node (lf 1433745) (lf 974947) (lf 1433745) (lf 1433745)) (node (lf 10994736874783114616866) (lf 3473791) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 106115557171361) (lf 12839492372788972978204)) (node (node (lf 47832447000599) (lf 8389369917) (lf 47832447000599) (lf 47832447000599)) (node (lf 8855301943827497320592) (lf 15704580202) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 15638077639) (lf 7181492323)) (node (node (lf 12684861595) (lf 3211543) (lf 12684861595) (lf 12684861595)) (node (lf 35737953558569) (lf 100067638165556) (lf 35737953558569) (lf 35737953558569)) (lf 13893198023) (lf 62129454243881)) (node (node (lf 125906229436579) (lf 3178833) (lf 125906229436579) (lf 125906229436579)) (node (lf 106115557187765) (lf 128658162139236) (lf 106115557187765) (lf 106115557187765)) (lf 52232775721031) (lf 132507057823949)))) (node (node (node (node (lf 873787397950718084) (lf 69826438324303) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 100616656707747) (lf 3342687) (lf 100616656707747) (lf 100616656707747)) (lf 1564735) (lf 48934106603545)) (node (node (lf 1812111379) (lf 16980549845) (lf 1812111379) (lf 1812111379)) (node (lf 7315365933) (lf 14227767301) (lf 7315365933) (lf 7315365933)) (lf 13624729795) (lf 69825364451415)) (node (node (lf 7896026205551422750854) (lf 140204243271870) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1482805) (lf 14228267092) (lf 1482805) (lf 1482805)) (lf 12175256455500821782594) (lf 13134568226422340206660)) (node (node (lf 12819095707) (lf 3522857) (lf 12819095707) (lf 12819095707)) (node (lf 101717107875993) (lf 131953610063926) (lf 101717107875993) (lf 101717107875993)) (lf 5704933443) (lf 59930565173291))) (node (node (node (lf 1237127) (lf 140203773452495) (lf 1237127) (lf 1237127)) (node (lf 57727112241189) (lf 3441003) (lf 57727112241189) (lf 57727112241189)) (lf 106115691372719) (lf 52232909905947)) (node (node (lf 1220629) (lf 7986667575) (lf 1220629) (lf 1220629)) (node (lf 4228243499) (lf 17046741118) (lf 4228243499) (lf 4228243499)) (lf 125907840311491) (lf 122610245099727)) (node (node (lf 7969822190145161576596) (lf 3195139) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 9002857885867424759956) (lf 17046839422) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 5167996997) (lf 8707908163813707907236)) (node (node (lf 7084274890716363292816) (lf 3424567) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 94905178124558541550600218) (lf 125357211287616) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 8043744303020015894674) (lf 1071986469458493610))) (node (node (node (lf 1679493) (lf 132507191877809) (lf 1679493) (lf 1679493)) (node (lf 128105521160357) (lf 3449251) (lf 128105521160357) (lf 128105521160357)) (lf 1581121) (lf 999920078253801626)) (node (node (lf 117108525703317) (lf 8389615707) (lf 117108525703317) (lf 117108525703317)) (node (lf 91882494649641645491191824) (lf 12886007872) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 15503843527) (lf 14832771233)) (node (node (lf 120409073901723) (lf 3195149) (lf 120409073901723) (lf 120409073901723)) (node (lf 135802505322647) (lf 100066832859176) (lf 135802505322647) (lf 135802505322647)) (lf 15906611405) (lf 131407143297191)) (node (node (lf 55528088969251) (lf 3547567) (lf 55528088969251) (lf 55528088969251)) (node (lf 35738222026805) (lf 126458199326806) (lf 35738222026805) (lf 35738222026805)) (lf 121510599237781) (lf 110016824881924623630434348))) (node (node (node (lf 1695879) (lf 811091) (lf 1695879) (lf 1695879)) (node (lf 129204227498147) (lf 1105925) (lf 129204227498147) (lf 129204227498147)) (lf 869299194305118384) (lf 14832853149)) (node (node (lf 84022336846697872777953286) (lf 139104664395965) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3557187619) (lf 16912539772) (lf 3557187619) (lf 3557187619)) (lf 14564335813) (lf 7181459491)) (node (node (lf 14832378013) (lf 3490073) (lf 14832378013) (lf 14832378013)) (node (lf 3825655849) (lf 117659824472116) (lf 3825655849) (lf 3825655849)) (lf 16040714439) (lf 7047258153)) (node (node (lf 125906229502117) (lf 3473749) (lf 125906229502117) (lf 125906229502117)) (node (lf 103916399665325) (lf 128658296356966) (lf 103916399665325) (lf 103916399665325)) (lf 103367511432038939215151126) (lf 139104127590605))))) (node (node (node (node (node (lf 548899) (lf 9298240007368015970476) (lf 548899) (lf 548899)) (node (lf 8412526040113757855876) (lf 3424599) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 106115557138605) (lf 138554169589866) (lf 106115557138605) (lf 106115557138605)) (lf 122609976631447)) (node (node (lf 1187857) (lf 2007267) (lf 1187857) (lf 1187857)) (node (lf 129205167022243) (lf 1089553) (lf 129205167022243) (lf 129205167022243)) (lf 1597507) (lf 139103053766813)) (node (node (lf 100615985504407) (lf 139104060407996) (lf 100615985504407) (lf 100615985504407)) (node (lf 3959840787) (lf 11274616849) (lf 3959840787) (lf 3959840787)) (lf 1044953874766020804) (lf 15772475619)) (node (node (lf 1302559) (lf 3359011) (lf 1302559) (lf 1302559)) (node (lf 31339638497305) (lf 131953475846196) (lf 31339638497305) (lf 31339638497305)) (lf 14027448525) (lf 16175145191))) (node (node (node (lf 565253) (lf 132507192090799) (lf 565253) (lf 565253)) (node (lf 100617059360931) (lf 3457381) (lf 100617059360931) (lf 100617059360931)) (lf 34638576148527) (lf 119311441764505)) (node (node (lf 82814444134824463330082835) (lf 1135041811574325428) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11879686309) (lf 15301640197) (lf 11879686309) (lf 11879686309)) (lf 8338874188302428700867) (lf 69825364418591)) (node (node (lf 84628054252200188107210772) (lf 1040509) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 11363464594523139899412) (lf 15301640209) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 129207314784459) (lf 130307766132963)) (node (node (lf 8191210140627843104918) (lf 3211569) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 864792845495992488) (lf 117660227125306) (lf 864792845495992488) (lf 864792845495992488)) (lf 6107586627) (lf 109411845445267746617638954))) (node (node (node (lf 11342651529) (lf 9372026984762365821102) (lf 11342651529) (lf 11342651529)) (node (lf 89464347826474012186542088) (lf 3408241) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 105015911309487) (lf 104576584825607806998102042)) (node (node (lf 46731190542357) (lf 16577781943) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819243183) (lf 10200743943) (lf 12819243183) (lf 12819243183)) (lf 125908377247941) (lf 140202699579599)) (node (node (lf 50031738724379) (lf 3350935) (lf 50031738724379) (lf 50031738724379)) (node (lf 93696104730989123407855654) (lf 105563317338136) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 7315497029) (lf 57731273482311)) (node (node (lf 3422871587) (lf 3391803) (lf 3422871587) (lf 3422871587)) (node (lf 105016045559963) (lf 139650862661696) (lf 105016045559963) (lf 105016045559963)) (lf 46734814781461) (lf 68727060930667))) (node (node (node (lf 253969) (lf 1085498367919587536) (lf 253969) (lf 253969)) (node (lf 8560118009301034123400) (lf 3416479) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 106115691421881) (lf 68725718605909)) (node (node (lf 7822230218758660702340) (lf 8255266907) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 132504104607919) (lf 14630469639) (lf 132504104607919) (lf 132504104607919)) (lf 127008023109831) (lf 122060287901856)) (node (node (lf 981886983952621714) (lf 3162383) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 9076653869361651826838) (lf 119858042454056) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 6375989319) (lf 9076870068535266164902)) (node (node (lf 55528894341157) (lf 3211591) (lf 55528894341157) (lf 55528894341157)) (node (lf 68723570860061) (lf 125358956118106) (lf 68723570860061) (lf 68723570860061)) (lf 8117540287063797563540) (lf 132507057873069)))) (node (node (node (node (lf 1597573) (lf 62129856929895) (lf 1597573) (lf 1597573)) (node (lf 30239724216359) (lf 3359067) (lf 30239724216359) (lf 30239724216359)) (node (lf 139101174472861) (lf 139654889193596) (lf 139101174472861) (lf 139101174472861)) (lf 8191327264458147414166)) (node (node (lf 663569) (lf 2023635) (lf 663569) (lf 663569)) (node (lf 1053944579064422562) (lf 11275378728) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 6644342851) (lf 16980353229)) (node (node (lf 118208171532435) (lf 8523604031) (lf 118208171532435) (lf 118208171532435)) (node (lf 12148170899) (lf 12214255633) (lf 12148170899) (lf 12148170899)) (lf 1044953874766020744) (lf 15772442787)) (node (node (lf 4228112407) (lf 3195173) (lf 4228112407) (lf 4228112407)) (node (lf 4362543129) (lf 105565330604086) (lf 4362543129) (lf 4362543129)) (lf 1712333) (lf 132506789388457))) (node (node (node (lf 1613957) (lf 140203907735759) (lf 1613957) (lf 1613957)) (node (lf 6715398561535624495238) (lf 3408231) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 69823216705567) (lf 1777877)) (node (node (lf 14161191059) (lf 974935) (lf 14161191059) (lf 14161191059)) (node (lf 15906218149) (lf 15704342533) (lf 15906218149) (lf 15906218149)) (lf 55531042086981) (lf 17114587355)) (node (node (lf 88520954929301) (lf 1040449) (lf 88520954929301) (lf 88520954929301)) (node (lf 99517816152213) (lf 15704342545) (lf 99517816152213) (lf 99517816152213)) (lf 129207314768067) (lf 130307766132901)) (node (node (lf 106113677910169) (lf 3391797) (lf 106113677910169) (lf 106113677910169)) (node (lf 864792845361676440) (lf 128655343566906) (lf 864792845361676440) (lf 864792845361676440)) (lf 14295916739) (lf 131407546245323))) (node (node (node (lf 630801) (lf 7584210993) (lf 630801) (lf 630801)) (node (lf 101716168335525) (lf 3359091) (lf 101716168335525) (lf 101716168335525)) (lf 140200551866527) (lf 121510733439179)) (node (node (lf 86321931657363) (lf 974937) (lf 86321931657363) (lf 86321931657363)) (node (lf 16040452267) (lf 12080021511) (lf 16040452267) (lf 16040452267)) (lf 56630687948871) (lf 14967087313)) (node (node (lf 10404368998033204142098) (lf 3514795) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 93696104730988573316399126) (lf 125354526933016) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 14832738507) (lf 108203214755541699262988326)) (node (node (lf 12013838499) (lf 3277117) (lf 12013838499) (lf 12013838499)) (node (lf 105015911211163) (lf 126458065109076) (lf 105015911211163) (lf 105015911211163)) (lf 12544182333624451366932) (lf 68726792478797))) (node (node (node (lf 385031) (lf 1085498367650955440) (lf 385031) (lf 385031)) (node (lf 58827831894059) (lf 3383707) (lf 58827831894059) (lf 58827831894059)) (lf 106115691389089) (lf 68725718556749)) (node (node (lf 47830433718291) (lf 8389615725) (lf 47830433718291) (lf 47830433718291)) (node (lf 132504104607913) (lf 15435874311) (lf 132504104607913) (lf 132504104607913)) (lf 15637995717) (lf 7181475939)) (node (node (lf 6241361941) (lf 3326223) (lf 6241361941) (lf 6241361941)) (node (lf 31339772813353) (lf 131952670539816) (lf 31339772813353) (lf 31339772813353)) (lf 14027448519) (lf 7047274597)) (node (node (lf 125905424130211) (lf 3244363) (lf 125905424130211) (lf 125905424130211)) (node (lf 68723570810925) (lf 138553095848026) (lf 68723570810925) (lf 68723570810925)) (lf 9003002018649834291348) (lf 139104127639757)))) (node (node (node (node (lf 1335443) (lf 69826438324327) (lf 1335443) (lf 1335443)) (node (lf 56628540203047) (lf 3277149) (lf 56628540203047) (lf 56628540203047)) (lf 9298023808194401632412) (lf 9076798001593970114710)) (node (node (lf 1712273) (lf 1728691) (lf 1712273) (lf 1712273)) (node (lf 4094042157) (lf 12483338298) (lf 4094042157) (lf 4094042157)) (lf 13356277955) (lf 9298154428528259072156)) (node (node (lf 7895918115861830975622) (lf 140204310257855) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12550824099) (lf 12885426193) (lf 12550824099) (lf 12550824099)) (lf 58829979623499) (lf 59930162520133)) (node (node (lf 12819112095) (lf 3408169) (lf 12819112095) (lf 12819112095)) (node (lf 101717107974297) (lf 125356540198966) (lf 101717107974297) (lf 101717107974297)) (lf 1728595) (lf 1925227))) (node (node (node (lf 319495) (lf 131407411994799) (lf 319495) (lf 319495)) (node (lf 8486322024707295297670) (lf 3539303) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 106115691405487) (lf 1794139)) (node (node (lf 12013756563) (lf 8523800631) (lf 12013756563) (lf 12013756563)) (node (lf 3288719399) (lf 16912449541) (lf 3288719399) (lf 3288719399)) (lf 14295802051) (lf 14967038111)) (node (node (lf 101715631349909) (lf 1729451534465237056) (lf 101715631349909) (lf 101715631349909)) (node (lf 103915996881045) (lf 16912449553) (lf 103915996881045) (lf 103915996881045)) (lf 1053962173263995074) (lf 134705543946405)) (node (node (lf 10805813401) (lf 3522869) (lf 10805813401) (lf 10805813401)) (node (lf 34638576115755) (lf 116561118134336) (lf 34638576115755) (lf 34638576115755)) (lf 14430134419) (lf 131407411765419))) (node (node (node (lf 1679505) (lf 132507192107185) (lf 1679505) (lf 1679505)) (node (lf 97318121808009) (lf 3506547) (lf 97318121808009) (lf 97318121808009)) (lf 9371810785588751483038) (lf 122610245001371)) (node (node (lf 117108525670547) (lf 64878166081592) (lf 117108525670547) (lf 117108525670547)) (node (lf 8781505959783715651750) (lf 12482723847) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14430036163) (lf 14966988961)) (node (node (lf 102814874558611) (lf 3293449) (lf 102814874558611) (lf 102814874558611)) (node (lf 101717107859607) (lf 138548666662936) (lf 101717107859607) (lf 101717107859607)) (lf 15906513101) (lf 131407277777063)) (node (node (lf 8338730055520019054755) (lf 3350935) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 846779546229620890) (lf 139652204838996) (lf 846779546229620890) (lf 846779546229620890)) (lf 117112149942421) (lf 68726792429645))) (node (node (node (lf 1695889) (lf 974899) (lf 1695889) (lf 1695889)) (node (lf 102816082665643) (lf 3178881) (lf 102816082665643) (lf 102816082665643)) (lf 106115557105825) (lf 14832853205)) (node (node (lf 30238650327059) (lf 14020088513050138345532) (lf 30238650327059) (lf 30238650327059)) (node (lf 1466419) (lf 16107044871) (lf 1466419) (lf 1466419)) (lf 14027382921) (lf 6913024067)) (node (node (lf 14832345243) (lf 3277079) (lf 14832345243) (lf 14832345243)) (node (lf 35737953558553) (lf 102266661453876) (lf 35737953558553) (lf 35737953558553)) (lf 14966972619) (lf 7047274537)) (node (node (lf 99517413531813) (lf 3375445) (lf 99517413531813) (lf 99517413531813)) (node (lf 106115557187757) (lf 131956697071716) (lf 106115557187757) (lf 106115557187757)) (lf 48934106488855) (lf 132507057823917)))) (node (node (node (node (lf 1089541) (lf 69826438291503) (lf 1089541) (lf 1089541)) (node (lf 127004935774371) (lf 3514795) (lf 127004935774371) (lf 127004935774371)) (lf 35738356244535) (lf 5973401625)) (node (node (lf 3422724115) (lf 16980549813) (lf 3422724115) (lf 3422724115)) (node (lf 11879686315) (lf 14228168788) (lf 11879686315) (lf 11879686315)) (lf 14161600707) (lf 52232909938719)) (node (node (lf 1253401) (lf 140204243140798) (lf 1253401) (lf 1253401)) (node (lf 31339638464533) (lf 14362001425) (lf 31339638464533) (lf 31339638464533)) (lf 120410416455883) (lf 13134568226422340206628)) (node (node (lf 14966579355) (lf 3162411) (lf 14966579355) (lf 14966579355)) (node (lf 106115288703145) (lf 138550679928886) (lf 106115288703145) (lf 106115288703145)) (lf 5704933395) (lf 59930564976683))) (node (node (node (lf 1368199) (lf 140203773452463) (lf 1368199) (lf 1368199)) (node (lf 57727112241161) (lf 3457387) (lf 57727112241161) (lf 57727112241161)) (lf 106115691372703) (lf 50033349713947)) (node (node (lf 29138736029715) (lf 17114783975) (lf 29138736029715) (lf 29138736029715)) (node (lf 4228243495) (lf 139271) (lf 4228243495) (lf 4228243495)) (lf 125908377182403) (lf 140202699612375)) (node (node (lf 7969822186296669536392) (lf 3219847) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 9002839869819446395028) (lf 92369177608216) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 6241755211) (lf 9003056068993060733092)) (node (node (lf 1335331) (lf 3473719) (lf 1335331) (lf 1335331)) (node (lf 94905178115550791936065562) (lf 126456722931776) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 1744981) (lf 1062978719843958954))) (node (node (node (lf 1417373) (lf 132507057856721) (lf 1417373) (lf 1417373)) (node (lf 6789194545579406164104) (lf 3187075) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 35738356260913) (lf 990912328639266970)) (node (node (lf 117110136316053) (lf 8389615675) (lf 117110136316053) (lf 117110136316053)) (node (lf 106114751783085) (lf 14227767303) (lf 106114751783085) (lf 106114751783085)) (lf 15503909063) (lf 122060556402896)) (node (node (lf 120409073868947) (lf 3244301) (lf 120409073868947) (lf 120409073868947)) (node (lf 7010591510958326464662) (lf 102265856147496) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 8707854109071898132676) (lf 9076870068535266394310)) (node (node (lf 55528894275619) (lf 3457347) (lf 55528894275619) (lf 55528894275619)) (node (lf 33539064504365) (lf 128657222615126) (lf 33539064504365) (lf 33539064504365)) (lf 134704738771141) (lf 110016824881924623227781164))) (node (node (node (lf 1433759) (lf 811059) (lf 1433759) (lf 1433759)) (node (lf 129205167038635) (lf 1089543) (lf 129205167038635) (lf 129205167038635)) (lf 869299194305118368) (lf 121510733455565)) (node (node (lf 84023517438318590189256710) (lf 139104127525053) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3557187603) (lf 17046683655) (lf 3557187603) (lf 3557187603)) (lf 15638077637) (lf 15504023779)) (node (node (lf 12684861589) (lf 3522841) (lf 12684861589) (lf 12684861589)) (node (lf 3825655833) (lf 119858847760436) (lf 3825655833) (lf 3825655833)) (lf 16040845519) (lf 7584161833)) (node (node (lf 6641602578041397330052) (lf 3490133) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 103916399665309) (lf 131956831289446) (lf 103916399665309) (lf 103916399665309)) (lf 103367511405016791359471638) (lf 139104127590573))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 9298226494919463764140) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1368103) (lf 3473751) (lf 1368103) (lf 1368103)) (node (lf 106115557138589) (lf 139653681234026) (lf 106115557138589) (lf 106115557138589)) (lf 118211661586583)) (node (node (lf 139273) (lf 2007251) (lf 139273) (lf 139273)) (node (lf 837765199746654370) (lf 1187973) (lf 837765199746654370) (lf 837765199746654370)) (lf 4765294659) (lf 14832804045)) (node (node (lf 118208171548823) (lf 1139544861982818492) (lf 118208171548823) (lf 118208171548823)) (node (lf 12282405043) (lf 11275477032) (lf 12282405043) (lf 12282405043)) (lf 972891882010476680) (lf 15504007363)) (node (node (lf 6375612447) (lf 3391779) (lf 6375612447) (lf 6375612447)) (node (lf 3825639465) (lf 138550545711156) (lf 3825639465) (lf 3825639465)) (lf 1712335) (lf 132506789404841))) (node (node (node (lf 1122437) (lf 140203907735783) (lf 1122437) (lf 1122437)) (node (lf 127005338427555) (lf 3506533) (lf 127005338427555) (lf 127005338427555)) (lf 34638576148511) (lf 1777879)) (node (node (lf 10134659219) (lf 2023543) (lf 10134659219) (lf 10134659219)) (node (lf 12685025453) (lf 15301910628) (lf 12685025453) (lf 12685025453)) (lf 1613893) (lf 12913288357382577569822)) (node (node (lf 84628054252196339615170568) (lf 8523849841) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 11363464596172608667668) (lf 15302008932) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 120410416439491) (lf 128108474425541)) (node (node (lf 1318945) (lf 3244337) (lf 1318945) (lf 1318945)) (node (lf 864792845495992472) (lf 119859250413626) (lf 864792845495992472) (lf 864792845495992472)) (lf 6107586579) (lf 109412288176133265261412394))) (node (node (node (lf 6198790635083801870468) (lf 9372026984762097385646) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 89464347826477860678582280) (lf 3441009) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 105015911309471) (lf 122610379350227)) (node (node (lf 46732801155093) (lf 16577650871) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040468655) (lf 10201653272) (lf 16040468655) (lf 16040468655)) (lf 8412670172895966150788) (lf 140202699579551)) (node (node (lf 50031738740763) (lf 3416479) (lf 50031738740763) (lf 50031738740763)) (node (lf 93696104730989123407855638) (lf 116558433779736) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 7315628109) (lf 57731273252903)) (node (node (lf 87650737709102135901454371) (lf 3440955) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 103916399583387) (lf 117661971955796) (lf 103916399583387) (lf 103916399583387)) (lf 48933972254741) (lf 68726792478821))) (node (node (node (lf 385041) (lf 1085498367919587504) (lf 385041) (lf 385041)) (node (lf 8560118009301034107016) (lf 3441021) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 106115691421873) (lf 51133398294557)) (node (node (lf 7822230220957683957892) (lf 8255266875) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 106114751766697) (lf 14630838362) (lf 106114751766697) (lf 106114751766697)) (lf 8486466157489704943750) (lf 120960776274080)) (node (node (lf 1286173) (lf 3211535) (lf 1286173) (lf 1286173)) (node (lf 9076653868811560468630) (lf 125355600674856) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 7449731143) (lf 9076870067985174806694)) (node (node (lf 88255274378863047984037892) (lf 3227975) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 35738221977645) (lf 126458467762266) (lf 35738221977645) (lf 35738221977645)) (lf 9003002018649834406036) (lf 139104127639781)))) (node (node (node (node (lf 1204359) (lf 69826572574827) (lf 1204359) (lf 1204359)) (node (lf 56628003282983) (lf 3391835) (lf 56628003282983) (lf 56628003282983)) (lf 139100905971885) (lf 9076798002144061571222)) (node (node (lf 1187977) (lf 2023603) (lf 1187977) (lf 1187977)) (node (lf 1417261) (lf 12080021509) (lf 1417261) (lf 1417261)) (lf 5033746499) (lf 16980353181)) (node (node (lf 118209782145171) (lf 115457101795695841518534718) (lf 118209782145171) (lf 118209782145171)) (node (lf 12550856883) (lf 12215001142) (lf 12550856883) (lf 12550856883)) (lf 1044953874766004360) (lf 8634112179769926238370)) (node (node (lf 6375858207) (lf 3227941) (lf 6375858207) (lf 6375858207)) (node (lf 3825541145) (lf 116560447045686) (lf 3825541145) (lf 3825541145)) (lf 16174948557) (lf 15638241449))) (node (node (node (lf 1105927) (lf 140203907735727) (lf 1105927) (lf 1105927)) (node (lf 8486285992611741450374) (lf 3424615) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 69823216672799) (lf 14564368537)) (node (node (lf 10403111059) (lf 974903) (lf 10403111059) (lf 10403111059)) (node (lf 15906349229) (lf 15704563818) (lf 15906349229) (lf 15906349229)) (lf 11953868503918561476612) (lf 14967070879)) (node (node (lf 101715094462613) (lf 1024113) (lf 101715094462613) (lf 101715094462613)) (node (lf 103916265447589) (lf 15704662122) (lf 103916265447589) (lf 103916265447589)) (lf 981897982156300482) (lf 134705812644037)) (node (node (lf 10805829785) (lf 3424565) (lf 10805829785) (lf 10805829785)) (node (lf 1531963) (lf 131953878499386) (lf 1531963) (lf 1531963)) (lf 14295916691) (lf 131407546245291))) (node (node (node (lf 9887797121271134814212) (lf 111225344864161882050265136) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 92919941079177) (lf 3391859) (lf 92919941079177) (lf 92919941079177)) (lf 140200551833775) (lf 121510733373595)) (node (node (lf 99516071190675) (lf 974905) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819226791) (lf 12080701492) (lf 12819226791) (lf 12819226791)) (lf 12027664488512300269574) (lf 14967087265)) (node (node (lf 87421711769747) (lf 3547567) (lf 87421711769747) (lf 87421711769747)) (node (lf 105015777091763) (lf 126454038577176) (lf 105015777091763) (lf 105015777091763)) (lf 15906480331) (lf 108203214782563847118569510)) (node (node (lf 11476983971) (lf 3162431) (lf 11476983971) (lf 11476983971)) (node (lf 855787295844221098) (lf 128657088397396) (lf 855787295844221098) (lf 855787295844221098)) (lf 12544200349672429617172) (lf 68726792478765))) (node (node (node (lf 9961593105864873607174) (lf 1085497268139327664) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 58827831861283) (lf 3408255) (lf 58827831861283) (lf 58827831861283)) (lf 106115691323553) (lf 68725718556701)) (node (node (lf 30238650343447) (lf 8389501021) (lf 30238650343447) (lf 30238650343447)) (node (lf 7084346957107568115856) (lf 15436144742) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 13356277897) (lf 6778806339)) (node (node (lf 10805813403) (lf 3490067) (lf 10805813403) (lf 10805813403)) (node (lf 31339772813337) (lf 138549740404776) (lf 31339772813337) (lf 31339772813337)) (lf 14966989007) (lf 57731273498665)) (node (node (lf 99517413499043) (lf 3342667) (lf 99517413499043) (lf 99517413499043)) (node (lf 68723570810909) (lf 139652607492186) (lf 68723570810909) (lf 68723570810909)) (lf 1761367) (lf 139104127639725)))) (node (node (node (node (lf 1597587) (lf 61030076833871) (lf 1597587) (lf 1597587)) (node (lf 88859811084653856798556166) (lf 3342685) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 9298010295745849426076) (lf 1777753)) (node (node (lf 1204243) (lf 1108019663920054450) (lf 1204243) (lf 1204243)) (node (lf 4094009381) (lf 12885426181) (lf 4094009381) (lf 4094009381)) (lf 13624713411) (lf 1826911)) (node (node (lf 7896026202252887867526) (lf 140203773386943) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12550824083) (lf 12886089792) (lf 12550824083) (lf 12550824083)) (lf 58829979639883) (lf 59930162520101)) (node (node (lf 14966595743) (lf 3457321) (lf 14966595743) (lf 14966595743)) (node (lf 106115288719529) (lf 126456051843126) (lf 106115288719529) (lf 106115288719529)) (lf 5839167571) (lf 61030211084331))) (node (node (node (lf 581639) (lf 140203773485263) (lf 581639) (lf 581639)) (node (lf 1384489) (lf 3359083) (lf 1384489) (lf 1384489)) (lf 106115691405471) (lf 51133398278171)) (node (node (lf 14161240211) (lf 7986798679) (lf 14161240211) (lf 14161240211)) (node (lf 4228259887) (lf 16912523388) (lf 4228259887) (lf 4228259887)) (lf 15369543875) (lf 17114587343)) (node (node (lf 6789122479188201341064) (lf 3162371) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 6936804533563976614036) (lf 16912621692) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1053962173398212802) (lf 9003074085041039229124)) (node (node (lf 12953329821) (lf 3359031) (lf 12953329821) (lf 12953329821)) (node (lf 94905178124558541550665770) (lf 117660629778496) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 14698569923) (lf 1071986469458690250))) (node (node (node (lf 1286277) (lf 132507192074449) (lf 1286277) (lf 1286277)) (node (lf 128104984289445) (lf 3539315) (lf 128104984289445) (lf 128104984289445)) (lf 9371810785588483047582) (lf 999920078253867210)) (node (node (lf 117110136283283) (lf 8523849851) (lf 117110136283283) (lf 117110136283283)) (node (lf 1450033) (lf 12483354682) (lf 1450033) (lf 1450033)) (lf 15503777987) (lf 14832836817)) (node (node (lf 120409073885339) (lf 3326217) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015642841239) (lf 139648178307096) (lf 105015642841239) (lf 105015642841239)) (lf 14832738501) (lf 131407143526599)) (node (node (lf 1351717) (lf 3375425) (lf 1351717) (lf 1351717)) (node (lf 855786745484361882) (lf 119861129461846) (lf 855786745484361882) (lf 855786745484361882)) (lf 121510599237829) (lf 68726792429613))) (node (node (node (lf 1302663) (lf 1007715) (lf 1302663) (lf 1302663)) (node (lf 129204361732267) (lf 3309953) (lf 129204361732267) (lf 129204361732267)) (lf 106115288670369) (lf 14832853197)) (node (node (lf 47832446984211) (lf 139104664527069) (lf 47832446984211) (lf 47832446984211)) (node (lf 3691421747) (lf 16107233392) (lf 3691421747) (lf 3691421747)) (lf 15638143175) (lf 6913024035)) (node (node (lf 10805813397) (lf 3375385) (lf 10805813397) (lf 10805813397)) (node (lf 4362543159) (lf 105565196386356) (lf 4362543159) (lf 4362543159)) (lf 16040714443) (lf 7584161893)) (node (node (lf 125905692598437) (lf 3391829) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115557187741) (lf 138553766936676) (lf 106115557187741) (lf 106115557187741)) (lf 47834326425623) (lf 139104396091597)))) (node (node (node (node (lf 73733) (lf 132507192090855) (lf 73733) (lf 73733)) (node (lf 100617059377319) (lf 3375461) (lf 100617059377319) (lf 100617059377319)) (lf 35738356244511) (lf 5973385241)) (node (node (lf 5570207763) (lf 16443547861) (lf 5570207763) (lf 5570207763)) (node (lf 11611234469) (lf 14362001413) (lf 11611234469) (lf 11611234469)) (lf 15235342531) (lf 69825364451407)) (node (node (lf 48929945346057) (lf 140203706269886) (lf 48929945346057) (lf 48929945346057)) (node (lf 11363464596172608782372) (lf 14362484822) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 129206509478091) (lf 13134550210374361710628)) (node (node (lf 12819095703) (lf 3195179) (lf 12819095703) (lf 12819095703)) (node (lf 106115288703129) (lf 139650191573046) (lf 106115288703129) (lf 106115288703129)) (lf 6107619411) (lf 58830516477995))) (node (node (node (lf 1630343) (lf 9372026984762366017742) (lf 1630343) (lf 1630343)) (node (lf 57727112224777) (lf 3309933) (lf 57727112224777) (lf 57727112224777)) (lf 140200686117047) (lf 104576584825608357357961290)) (node (node (lf 46730922074131) (lf 17114783959) (lf 46730922074131) (lf 46730922074131)) (node (lf 7449468967) (lf 1187847) (lf 7449468967) (lf 7449468967)) (lf 14295867589) (lf 122610245099679)) (node (node (lf 7969822190145161576584) (lf 3227907) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 9002857884217955877012) (lf 98966247473176) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 7315497035) (lf 9003074083391570215076)) (node (node (lf 2617548835) (lf 3506487) (lf 2617548835) (lf 2617548835)) (node (lf 94905178124557991190806554) (lf 128655746220096) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 48933972369477) (lf 1071985919098699946))) (node (node (node (lf 1679517) (lf 132507057856689) (lf 1679517) (lf 1679517)) (node (lf 8560118009301034123428) (lf 3219847) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 4362592317) (lf 999919527894007962)) (node (node (lf 117110136348821) (lf 8523833451) (lf 117110136348821) (lf 117110136348821)) (node (lf 132503030849709) (lf 14228185172) (lf 132503030849709) (lf 132503030849709)) (lf 118211393151171) (lf 999920078052524192)) (node (node (lf 837756402579759250) (lf 3260685) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 9076653869361651925158) (lf 105564391079976) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1695823) (lf 9076870068535266394278)) (node (node (lf 29140078370853) (lf 3490115) (lf 29140078370853) (lf 29140078370853)) (node (lf 33539064504349) (lf 131955757547606) (lf 33539064504349) (lf 33539064504349)) (lf 134705007206597) (lf 132507057873125))) (node (node (node (lf 1695903) (lf 679987) (lf 1695903) (lf 1695903)) (node (lf 102816082649251) (lf 1106053) (lf 102816082649251) (lf 102816082649251)) (lf 869299194305052832) (lf 139103053766869)) (node (node (lf 87421443301523) (lf 139104597410012) (lf 87421443301523) (lf 87421443301523)) (node (lf 3959873587) (lf 17046757502) (lf 3959873587) (lf 3959873587)) (lf 15638143173) (lf 15772459235)) (node (node (lf 14832345237) (lf 3244315) (lf 14832345237) (lf 14832345237)) (node (lf 35737953542185) (lf 125356405981236) (lf 35737953542185) (lf 35737953542185)) (lf 8781650092566125297862) (lf 132506789404901)) (node (node (lf 8412490009117514285188) (lf 3539285) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 139100906021045) (lf 138553901154406) (lf 139100906021045) (lf 139100906021045)) (lf 103367511432038389123694614) (lf 9298240007368016167116))))) (node (node (node (node (node (lf 1204357) (lf 9298240007367613317292) (lf 1204357) (lf 1204357)) (node (lf 30239321546787) (lf 3490135) (lf 30239321546787) (lf 30239321546787)) (node (lf 139101174472885) (lf 138554572243056) (lf 139101174472885) (lf 139101174472885)) (lf 122609976533143)) (node (node (lf 270353) (lf 2007219) (lf 270353) (lf 270353)) (node (lf 1053937981860438178) (lf 10201636888) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 5033730115) (lf 16980353237)) (node (node (lf 118209782161559) (lf 2089087) (lf 118209782161559) (lf 118209782161559)) (node (lf 12550840499) (lf 12080021521) (lf 12550840499) (lf 12550840499)) (lf 1044949476048404616) (lf 15504007331)) (node (node (lf 2080595991) (lf 3522851) (lf 2080595991) (lf 2080595991)) (node (lf 3825639449) (lf 139650057355316) (lf 3825639449) (lf 3825639449)) (lf 16174948559) (lf 15638257833))) (node (node (node (lf 1220741) (lf 132507192058063) (lf 1220741) (lf 1220741)) (node (lf 127005875298467) (lf 3539301) (lf 127005875298467) (lf 127005875298467)) (lf 69823216705591) (lf 14564384921)) (node (node (lf 10403094675) (lf 1040503) (lf 10403094675) (lf 10403094675)) (node (lf 15906250925) (lf 15435874309) (lf 15906250925) (lf 15906250925)) (lf 46734412128323) (lf 14967070935)) (node (node (lf 84628054252200188107210760) (lf 8523849793) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 103916265447603) (lf 15435874321) (lf 103916265447603) (lf 103916265447603)) (lf 129206509461699) (lf 125909316706469)) (node (node (lf 10625612834976808796176) (lf 3326257) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 833265998702641304) (lf 125356808634426) (lf 833265998702641304) (lf 833265998702641304)) (lf 14430150867) (lf 109412288167125515646877738))) (node (node (node (lf 237585) (lf 9372022478413690945710) (lf 237585) (lf 237585)) (node (lf 89464347826477860678565896) (lf 3457393) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 140200551866551) (lf 122610379350219)) (node (node (lf 46732801187861) (lf 1144050110474928310) (lf 46732801187861) (lf 46732801187861)) (node (lf 11745452199) (lf 11274616839) (lf 11745452199) (lf 11745452199)) (lf 1630279) (lf 9371950412022486253726)) (node (node (lf 50031738707987) (lf 3449251) (lf 50031738707987) (lf 50031738707987)) (node (lf 93696104703966975552176150) (lf 117657945423896) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 14027432139) (lf 108203214782563847118798918)) (node (node (lf 11208532131) (lf 3522875) (lf 11208532131) (lf 11208532131)) (node (lf 105015911276715) (lf 119860995244116) (lf 105015911276715) (lf 105015911276715)) (lf 12544200349672429731908) (lf 59930565189709))) (node (node (node (lf 647185) (lf 8892402629997261095088) (lf 647185) (lf 647185)) (node (lf 1400875) (lf 3506557) (lf 1400875) (lf 1400875)) (lf 106115691421857) (lf 68725718605901)) (node (node (lf 7822230220957885309060) (lf 8255135803) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 132503030833321) (lf 15301640199) (lf 132503030833321) (lf 132503030833321)) (lf 14027382981) (lf 1859683)) (node (node (lf 1946378261) (lf 3244303) (lf 1946378261) (lf 1946378261)) (node (lf 1515577) (lf 126455112319016) (lf 1515577) (lf 1515577)) (lf 100949364644900102929465414) (lf 1908841)) (node (node (lf 95119098552483) (lf 3342663) (lf 95119098552483) (lf 95119098552483)) (node (lf 35738221977629) (lf 128657491050586) (lf 35738221977629) (lf 35738221977629)) (lf 9002984002601856041108) (lf 130307900350669)))) (node (node (node (node (lf 1335431) (lf 69826572574823) (lf 1335431) (lf 1335431)) (node (lf 56628540153895) (lf 3440987) (lf 56628540153895) (lf 56628540153895)) (lf 139100905971869) (lf 9076770979996205891734)) (node (node (lf 1319057) (lf 1859795) (lf 1319057) (lf 1319057)) (node (lf 3020251173) (lf 12080685108) (lf 3020251173) (lf 3020251173)) (lf 6644359235) (lf 139103053717709)) (node (node (lf 118209782210711) (lf 140204310388959) (lf 118209782210711) (lf 118209782210711)) (node (lf 12282388643) (lf 12482723857) (lf 12282388643) (lf 12282388643)) (lf 1663051) (lf 1876069)) (node (node (lf 10805829787) (lf 3227943) (lf 10805829787) (lf 10805829787)) (node (lf 106115288719541) (lf 117659958689846) (lf 106115288719541) (lf 106115288719541)) (lf 16174948557) (lf 16175145129))) (node (node (node (lf 73735) (lf 140203773485287) (lf 73735) (lf 73735)) (node (lf 8486322021408760414342) (lf 3457383) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 96114251527134608856825886) (lf 14564368537)) (node (node (lf 12013723795) (lf 8523800679) (lf 12013723795) (lf 12013723795)) (node (lf 8707709976289488486564) (lf 16107044869) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 11953940561512599404548) (lf 14967038159)) (node (node (lf 101715631349911) (lf 1024065) (lf 101715631349911) (lf 101715631349911)) (node (lf 103916265447573) (lf 16107044881) (lf 103916265447573) (lf 103916265447573)) (lf 1053955576194228418) (lf 128108474179749)) (node (node (lf 12953329823) (lf 3473717) (lf 12953329823) (lf 12953329823)) (node (lf 34638710399003) (lf 138550948364346) (lf 34638710399003) (lf 34638710399003)) (lf 14698602707) (lf 130307900137643))) (node (node (node (lf 1286289) (lf 132507192107241) (lf 1286289) (lf 1286289)) (node (lf 101716168335497) (lf 3424627) (lf 101716168335497) (lf 101716168335497)) (lf 140200551833759) (lf 122610245066955)) (node (node (lf 117108257235091) (lf 860249) (lf 117108257235091) (lf 117108257235091)) (node (lf 16040452263) (lf 12214255623) (lf 16040452263) (lf 16040452263)) (lf 12027736546106338197510) (lf 14967054545)) (node (node (lf 102815008792731) (lf 3383707) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015777091751) (lf 128653061865496) (lf 105015777091751) (lf 105015777091751)) (lf 14027432133) (lf 108203214782563297027211302)) (node (node (lf 12013854883) (lf 3244351) (lf 12013854883) (lf 12013854883)) (node (lf 855787295844221082) (lf 131955623329876) (lf 855787295844221082) (lf 855787295844221082)) (lf 119311307530389) (lf 68727060930661))) (node (node (node (lf 1302673) (lf 1007735) (lf 1302673) (lf 1302673)) (node (lf 10994520702001000833058) (lf 3441023) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 106115557171377) (lf 12839352759550854397980)) (node (node (lf 47830836387863) (lf 8389500989) (lf 47830836387863) (lf 47830836387863)) (node (lf 8855234388183685070992) (lf 15704342535) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 14564335815) (lf 6778806307)) (node (node (lf 10537361557) (lf 3277077) (lf 10537361557) (lf 10537361557)) (node (lf 3825655861) (lf 139649252048936) (lf 3825655861) (lf 3825655861)) (lf 16040730831) (lf 7584161895)) (node (node (lf 125905692565667) (lf 3408207) (lf 125905692565667) (lf 125905692565667)) (node (lf 95509714830349899919622172) (lf 126459138850916) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 48934106587207) (lf 139104396091621)))) (node (node (node (node (lf 1597603) (lf 61030076833839) (lf 1597603) (lf 1597603)) (node (lf 96218610196643) (lf 3318163) (lf 96218610196643) (lf 96218610196643)) (lf 9298023808193998979228) (lf 5973401685)) (node (node (lf 1543675923) (lf 16980549861) (lf 1543675923) (lf 1543675923)) (node (lf 7315234853) (lf 12885991488) (lf 7315234853) (lf 7315234853)) (lf 15235326147) (lf 52232909938767)) (node (node (lf 7896026205551489900678) (lf 140204243271902) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 6863008549520194945170) (lf 14227767313) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 58829979607107) (lf 57731139018789)) (node (node (lf 10671579287) (lf 3506473) (lf 10671579287) (lf 10671579287)) (node (lf 106115288719513) (lf 128655075131446) (lf 106115288719513) (lf 106115288719513)) (lf 6107603027) (lf 59930565173323))) (node (node (node (lf 1122439) (lf 140203773485231) (lf 1122439) (lf 1122439)) (node (lf 31338833174565) (lf 3391851) (lf 31338833174565) (lf 31338833174565)) (lf 140200686117051) (lf 51133398212635)) (node (node (lf 7748434236364146507923) (lf 7986798647) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7449485359) (lf 17046683653) (lf 7449485359) (lf 7449485359)) (lf 117111747289283) (lf 17114587295)) (node (node (lf 7969714099905612644488) (lf 3187075) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 9002857885867424759972) (lf 17046683665) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1679437) (lf 9003074085041039229092)) (node (node (lf 12953329817) (lf 3408183) (lf 12953329817) (lf 12953329817)) (node (lf 94905178124558541550665754) (lf 119859653066816) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 14698569875) (lf 1071986469458690218))) (node (node (node (lf 1417349) (lf 132507192074417) (lf 1417349) (lf 1417349)) (node (lf 101716168319113) (lf 3252619) (lf 101716168319113) (lf 101716168319113)) (lf 9371806279240076607646) (lf 999920078253867162)) (node (node (lf 99516339658901) (lf 8389615723) (lf 99516339658901) (lf 99516339658901)) (node (lf 91880723694654925561987088) (lf 12885426183) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 14430101703) (lf 14832836769)) (node (node (lf 102815008776339) (lf 3178765) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015642742935) (lf 98967321215016) (lf 105015642742935) (lf 105015642742935)) (lf 15906480325) (lf 127008828350631)) (node (node (lf 29139809902627) (lf 3522881) (lf 29139809902627) (lf 29139809902627)) (node (lf 1548349) (lf 125358687682646) (lf 1548349) (lf 1548349)) (lf 134705007239381) (lf 110016382146554406048989228))) (node (node (node (lf 1433735) (lf 1007667) (lf 1433735) (lf 1433735)) (node (lf 102815948431523) (lf 3342721) (lf 102815948431523) (lf 102815948431523)) (lf 7121298999747529801888) (lf 16980353243)) (node (node (lf 47832447049751) (lf 139104664527037) (lf 47832447049751) (lf 47832447049751)) (node (lf 3959857203) (lf 16912449543) (lf 3959857203) (lf 3959857203)) (lf 14564253833) (lf 7181459523)) (node (node (lf 12684894365) (lf 3408153) (lf 12684894365) (lf 12684894365)) (node (lf 31339772715033) (lf 116560312827956) (lf 31339772715033) (lf 31339772715033)) (lf 14966972615) (lf 62129454227497)) (node (node (lf 125906229469349) (lf 3424597) (lf 125906229469349) (lf 125906229469349)) (node (lf 139101174472891) (lf 139653278580836) (lf 139101174472891) (lf 139101174472891)) (lf 103367511432038939215151174) (lf 139104396091565)))) (node (node (node (node (lf 172037) (lf 140203907735787) (lf 172037) (lf 172037)) (node (lf 127005338443943) (lf 3391845) (lf 127005338443943) (lf 127005338443943)) (lf 69823350956091) (lf 14564384981)) (node (node (lf 1812127763) (lf 16443547829) (lf 1812127763) (lf 1812127763)) (node (lf 12684992683) (lf 14362386518) (lf 12684992683) (lf 12684992683)) (lf 14161633475) (lf 69825364451359)) (node (node (lf 48929945329673) (lf 1148553160883421374) (lf 48929945329673) (lf 48929945329673)) (node (lf 11363464596172608782356) (lf 14630469649) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 120410282221763) (lf 13134568224772871192612)) (node (node (lf 14966579351) (lf 3309867) (lf 14966579351) (lf 14966579351)) (node (lf 101716973658265) (lf 105565599039546) (lf 101716973658265) (lf 101716973658265)) (lf 5839151171) (lf 109412288176133265261609034))) (node (node (node (lf 9739988966106397196292) (lf 9372026984762366017710) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 89464347826477860678582308) (lf 3342701) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 140200686117039) (lf 104576584825608357357961242)) (node (node (lf 46732801122323) (lf 17114783927) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879702699) (lf 1105937) (lf 11879702699) (lf 11879702699)) (lf 15369609413) (lf 140202699612367)) (node (node (lf 7969822190145161560200) (lf 3260675) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 9002857885867424645268) (lf 100065759117336) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 7315529805) (lf 9003074085041038983332)) (node (node (lf 2885984291) (lf 3522871) (lf 2885984291) (lf 2885984291)) (node (lf 105016045559987) (lf 131954281152576) (lf 105016045559987) (lf 105016045559987)) (lf 48933972369429) (lf 1941613))) (node (node (node (lf 1679533) (lf 132507057660081) (lf 1679533) (lf 1679533)) (node (lf 8560081976655523119240) (lf 3375485) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 4362477601) (lf 1810525)) (node (node (lf 6641530511650192507012) (lf 8523833435) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 106114751783081) (lf 14362001415) (lf 106114751783081) (lf 106114751783081)) (lf 127007486173379) (lf 122060556402848)) (node (node (lf 981871590655615122) (lf 3293453) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 9076653869361651925142) (lf 116559507521576) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 5302214727) (lf 8781695141208057757862)) (node (node (lf 55528357437477) (lf 3178821) (lf 55528357437477) (lf 55528357437477)) (node (lf 68723570860085) (lf 138552827412566) (lf 68723570860085) (lf 68723570860085)) (lf 121510330671253) (lf 139104396091627))) (node (node (node (lf 1695919) (lf 13651140118577370775602) (lf 1695919) (lf 1695919)) (node (lf 129204361715875) (lf 139269) (lf 129204361715875) (lf 129204361715875)) (lf 869299194036617376) (lf 121510733455517)) (node (node (lf 100615582834835) (lf 139104597409980) (lf 100615582834835) (lf 100615582834835)) (node (lf 3691405347) (lf 10200743953) (lf 3691405347) (lf 3691405347)) (lf 15637979273) (lf 15369789635)) (node (node (lf 14832607389) (lf 3277083) (lf 14832607389) (lf 14832607389)) (node (lf 35737953542169) (lf 126455917625396) (lf 35737953542169) (lf 35737953542169)) (lf 1513254010252525584) (lf 15638257893)) (node (node (lf 8412526037914533249156) (lf 3359063) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 139100906021037) (lf 139653412798566) (lf 139100906021037) (lf 139100906021037)) (lf 119311441748119) (lf 9298240007368016167084))))))
set_option maxRecDepth 524288 in
private def p2438095 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18543558b210cc6377c6f44ded966232a45944937870e234a49ac9371269376e59a8ddb1bd7189458e4ddb8c2a376c6f4c6311601376e4558dda8baf2cd430a865f0bae2c643128631163a2c042ca88ab1bbe376e048808f11a624bc491836706f6376a6f3cdd71619377e5968b3511ae024c04887671bc6227c5848ddf0f7e1f0c6f2c86d1661378e3b38091164a36746f0c7751661377e6ea80c514ce33442e44ddd92462ce26edcb151bb32c3459c8dd7887a11fa6eac091011e24bc58a88f312460f5c1ef8b3908fa374e21b8b109ba322a46e7c38511a53736062831e9b97234c1b384809b9309a4136863f0c7a050c0a385170a26310a6e3c87103c2370c6e2ccc50e35370e43980c503c20e0c19049e994b627a26e0c4950a9213126dfc5a90cad33ee44c8dbd19ae1fd467d4dbd9132240447f86911a81351e2c78d46815f02bc0884dbb872a36e6110826299af102c66b4db78aa6153c39a4db5905208943ae4db3872a0d726d7cdaf1b631a2c3fc88fc9b5f34046d54dad836a1a3436f4dab91fa23fc3468cd69b5332042964da7922e246c2208c869ad3138c6b44da58ab2018434688049b47005c270875b0ec220a41154da18aaa13126cfc82910d536760288053012620144364d959b221fe43fd8d949b372aa45528d998df61cea6cbcd910fee1fd46cacc5300c2364e20589009b2323f447f840918a71a0c6294d8f8aea15a44354d8d9056362e2c3886a9b1310f448d4d87874206dc09e4d858c621b8a6c1c4070671360626c875a9aff229c4694d7d915a234a67cc62319f135ee35786da9af320a46464ce5836e33926bbc0db0c5a04e2691c1790ab2348a6bac4b50e7535ce170886a9ae3085c1304d6f84320d826b6c89306bd35ae35784d70c2135a6413875a9acf0aa40304d6594b2280a6b1ca6b13fd35865148a1c9abf222444081f70f161cda6aec7df0cee240a6adc43d1a0935661cd8cea9aaf0e6c672496b860e0fc419b494380da250c4b54d5587be0eda694c5af1a51354e3438d5187ee24026a7c7f100c135363438d4b880e24024ccc94d133135263fa886c9a8f1fc44364d458fde23fa6a1c431079d35063fa8d229a7f22fc21e8cf09a7b16444354c25984a27da69dc6e90e8d34e6374874a9a2710c46894d3784421d7269acd25132534ce3618d319072245a697c4db0eb534b6166808090331a7440c890c939327241f749ab94c626aa695c6250c1934a6353860c9a4f16443c782eb10d534965318a1e9a471fdc0304d21987e26424bcca1b12f1347e409874e9a3b1a1468dc4bd0bc1346618683f7079d345e203838f08f534561fe83ce9a270c341af4d11945e1d2a687c82b1a1b16244344d0b8b2a172a4cac9491329342643f89a914d6292a683c5290cb9341645e86b11235340e25b85e09a031fec0304ced917a33b267fc825123133f6270861299d322a46744cfb8d1e23f2530ca6314c133e62d3860e99ef30fc4d44cf5886e30d2679c945145533c6182838f06bd33be31285910dc533b62d3861f0d621832675c2eb08fd33a63b988d299cf1dac4694ce585d61202670c5a919c1338e295865c99c319cc32b49b3929a26ca66fc2eb04c533763588825122d336e3f7886c99b318943074cd78812018266ac8a911a5334e182839106c133464a589fa999f172c666ca23149227e2665c9fb1993286c4d84cc794c627d2662cc6b135d330e1cd81f704b933065358a68997f1aec309498f94ae263a65ec94f138132ee45588d29973136c6564cb78f1213042864cb58fca23fa659c4db0ec1279652b89e4996322d42ce8697099617da657c38f194532b62d386210c1d32ae3bf8760995320944354ca78c4a1ac43714ca58b2e2a62651c4070901328644d840711fd327e17b83df063928a65358a28993b15540304c9b8dd21c6a64cc8e30b2e21fa640c54b1901325e24385390a3212bc4f48a5b13bd325639d87370aae1fcc0304c878af2321a649c83b0af20202648c2830f79323e37587c10f4132364138080991720743de4c898dd61f143cf4a3594d628d2643c2d10101321637587a8990709f41ea4c818a9a23f263fc82b122d30ae07b80f5185531f61a1874918f726ec517ca49145d31e605c85c898ef22f422586c5124131d605c832098e70f3c0d0865698e3056c32b4c6f886a0f3a636c4a90e3131ae4a48a2298d303c41a24c67841e0d0a632c5f90b92315662a89fe98c7220448c4c6191fe317e440891a98bb30b44804c5b879e3166446891898af22ec381889498ab253c4f94c41800a078c6204c538d020182628c4011875313e3db87bd055a15340304c4d8c52183a625c2cd03a5259644188fc92b3259449dc04d12762562624c80b0e9124d649a8004988f1c2429587ba988b1c24385801898870014620c04d126a296c4ab4c3f94d626d261ec7750e3530ee3f687eb00c130e629486bf0ca930de44c8904986b0c1c1f883ce986722444468c1c9863136c3044c2f916a1d1a616c881122d30ae108821318530014036893914ba2592613c96500d930964a38a649847125c24a87b49843086c3b04c1f820e183a60ec2210ec1306e0fb873a98332dfc3b78b82982f0e045c54c1597160e245ac4c1397961dbc5e74c11981e2e2c1c08b70981f0dbc1ba8b74981b30345f7876f17e530363b5877517f5) (q (ReplayFast.packedGroup 6 0x38fc00a80ff16022c744558093011a01cc560850d0a0a1d9c2728ddb11a5390e1b38e4191a61d9c2864e3f811e02340378ac1022604641c9813e9c7b03a458e80b90c2e31962ca88ab18c938ee3bd8b309c732c3471bc8ab01e217e271ac9f3117203c4719c94f13fe17e2718c61907ae22ac4988b15087a101c5868b0906f603c417a80c50bf2378e6f1831e9c5f024c048881f0fbe21a2716c6ab0dc138ae2ca85c69be320243a34de39ac626a24a4c5b702b9251e2ca8093011a29a4537894f128e27cc5018df0865f37a430a832f1292378a713c5950b91378e59a805300a21c3c40280930122023c4978923125a378c58a8b39166212044348367104a335459449498e1e046c19789490bae18540298051009e2a1447f89011002176407380e100260054055830b1c4e225445f88bb161a2ca4714c37b19cd389e444870d104a389636489169447089c3b249d7844e1d824a4c5d7165a1bac4a2811b065e275c4a48b2113f319dc48049498126023c039806f0c6625242ec861f0d8e1b824a4c633167202e4453870f0c2a024c047808d00e601bc029804f150a2c640708597002a13143128b1d0d8e1a64370865f0b9227cc4fc894f129227fc51185f70e36131c711c7670a0d3856297865499bb14bc32e49d78bae0cbc3df8b2d0f8a23fc59a432f965a185470a87c5166a388c199832f13ae337265fc8bd197d388e5968e150f8a2cd43df811b0bae013c54280e70bb223f270ac11b128a18540278a851c2a18ac0734e1587ae2cb43758333065e275c38d8a21128e299466e8e15166a197c46b88f299bb101c58a838b19ba234a4ebc091011a1d9c3bc8265160925364a689d69c43204c3a34c25984a23ca6ecc0f11b970bf41a24a1f8ef22c124a2c615143e25144db8a2b1b962c540ea8cdd1bb22ca43b588d31bf70e2c6f44dd99bf6234c1b38375071237645864cdd914a229c45488ab16722ca466e8b1c9bb337645824cdd926233745984dd981220234110825a9b9707545968091011e37646e58b051c42229c4568b39161a0e546eb4e218dd60244047808d1c420d9c1cd839511a62c2458687670ed61dd417a825f16522cc41028ca906862ce420c842708fa0fdc5884e218122023c046825b04ca08143b388d30902101c584836f1c0e2c3459c82211652387e40987489b97024404781e10ef22c242038dcb080e024404788ad161a38761c784809bb3075459686eb0e1e0244047805300a22cd44028e1d160a07846ec8b09114e22b459c8b0d087a0e3c23f4e1d8122023470e88a9115a2ca45868221072a096a70ecde50126024404688d306ce24b412d8265166208143c28869165220243a44dd98122023c3bc88d306ce0de44918dd89c371de470cc36711a5385e2cf89349c2b1c3c0498091011e014c0288b35100a24bc491892d162a2ce459886e108fe24544344a1f9bd622ac50f8b050ef218543188b011c270e344694e0d8c2a234a704c615197537de107874a936b1bac3e384ab0e3125d64da8a6b12e9326647282fd10fd287e6fb8b29149a287c0ea8b2d0dd602440468c991c1a097c1108b0d115a383c1328b3119522ce446e892b162a0e6c58482f510fe18943158e089c230e6c5844e0f8dd61f043ba87189c1b1bac3b387850e321f045984c999bee2ca40ea8717193124e652e893892b325640364c99949a1854048808d19322cc43c2826519520d9c6bf8b3899332cb4375870f0bae014c0288849125a24c44948801166a2c5459c88bb11fe23f420383f70d0e19dc3648b0916222c645908d8905ee2c344568c989bef293459686eb0e1e175c02980511bee2cc440088a9125a24c459a8b1511fe23f420383f70d0e19dc5848b1116322c8417b8c989c170bd41a247a98f521e8429e85189bef1dac6fb4e099632165458e4e078122023c1c0836f1bce2c52685c0c51a1537de0ea8df69c0b0e1c3168b009c07185466a4df78c2a0244046878f04ca37b61b38cd48baf18542eb889b112e2c245928ded162a0e046fb8b2919cf22a46734e0187020bdc1ec831c9bff0bdc5884df7912e2c946fb8dfb8ece1dd45988ca912562ce2654c093012232a26fbc89b161237ec45388ab16722c7444d8b090126023c6fb88f50d621b826fdc38111a537de1c080930122234c495893111522ce45988b291beb20944344ded8bae225c592889b16121854049809100e601c46fa88f71bca37b459c88a711a60e145828929166221b44348785108d255e4ab804c9bdb22046fb843d1bda0dbc5864df78122023c23f891b06ce234c45586b11639379604980910ece1dd46f24df5965a175c44b8b2511322c6444d8b090c2a02440478df51ba612041b38df7129e29a46fd4dfd8d2a1b826fdc419112e2c940498091011e37b459c88a71252234c598876710da21ac47a88090dc237e634a890c9bef0d9c30a89a913e637b459c88a711a61de458286250c620e5458e8b01161a165406282f506421c5c2e54ded8126024421e8b0d115a234c3b3876b0eea37b26e9c8dd11ca374c59c4df58122023c23e4df3886e11f26efc595018a17226edc787071a2c12667cccf0e31175e2eb8093011e1b8459a8ddb163a1ac46ee4ddb9bb6378c44e8b19166a16546ef8ddc9be317dc2e58def898e12942834ddf9bb6378c44e8b190bae024c04786e1166a) (ReplayFast.packedGroup 6 0x17ea74fc44706c93a0645a8e809d3b31ec1a14e9b826a2c0274cc2f518d13a5e3b487189d2b0f5c47949f794b227da749c30d1129288652c8a209d233a4458e4e6b8c4239aa622c07100a22a145608c44937f27644df4e919296024c0478e8f8c4a1b8a622c1d1188a0a1a746c0b302b93a2e37d8e89860a227c44a4e878cee013a735c8c11cd53a164128e839176245a740c5f70e8e39fe5178a049cfb0c5c44a404f9296024c027808f0dc539d637e88949cdb024c0488e6c948f29245234e7380e201cc37e86fb1081396645e86089c63169c304404f809e37aa664c6fb03ee1e0439d49fb93f6332418f4e0792522cc26f7c8bd122d37663e08ca293eb391c1a248fb8026005c2dc404f9642252c02780530cbe23ec34c8b390c5627d43494caf8f1221b2651c6eb0e35319671d876f166130ae1a28c2b0685280e1b38e0719462c224fac63113e9259e4b3806c93eb2c642ce8615160237ec7258dfb115618540498091011a31945988caf0ece1dbc3bd8b29160a22ec6dd891b161a280c07889b7137e298c4ec89f51412171c6f785fa995f37ec65d4c659bf622ac30a8e3b11a5280e20c843d086e2c346ec8b1091f72c842ce8c651672237c71888ab0c2a24a4495892316622c5459a8687163218c458088fb128f1d9c46948fb81260244047886d1cb223ec404847d08322434537894714b203145018b091c6e32bc5864e418efa1cd2718cc65167239046ffcde91bf70e2c1bd8387162a2c346578b0898cb2c842ce804f00a637ec7048c650c561a4a632c7670c2a252c048808f011a197c3438e3b16322cc431889310ede1dec5808b1516522c1445d8dbb12362c3471880f1090231941cd8dfe9bf70d9c7038b091ce6328c5868e691bf62c52739c04f00a62cd4349892f0c5a2c546f38b00923f22ec412843d123d38ee04980910ece38ea736c7ef10d139ae2d38c3099bb00540ad8cdc9bab0ce419e81f7075127fe45e860c9383167471b494f888e24624a5ce6b166a39cc73a8b1d12961a5432f8091011e014402788ab125e24b458a8b310ce61b24590859d11b227046ea894f13fe282c31f81411cda2c341cb843d160211f430d85f901d239dc1c784149cef22fc0388051061a24641ea881f06ca07341434e6d91b216744558e771cf93756049809114be39b45848dd50f7e21b4434881f165a1f143c48b249cdb0d9c455839d07362c04582861b1cda234a73eca0b149618fc43f814105ea0bf45848e7b99ea2c4273bce771cf3209440f8b290de22cb273bc093012221ac3c1878916521ba459249c191b21a540498091011e11fc2408419122a10dc21e83d710d22c4458687bf05fa23cc52f894f1382282c52583b50c7a21fc133879d0a1e1b9c3de8b2c9ceb1ac4739cb391cd63902738c8090f7e21a2737c307079d39b6049808d0ece1de428684c1164939ae343894a9cd302440478dd69ccf202c37887469ccb0bd418e4e63861a0f32730c419123137c62638df09cb702e472d4e5f820e33e272ec3a301b60ea272dc4a50bcd376e0f08c9a9297376c358894a8f631ec41ea4e59812602444354e518f7e1c62726c0c5064133ce107874899b7083c43f874919e62932534ca6f145b29644dc4a1f94de26c652c8a2c9297197c58c8e4d1672376c3538b210b2e237c7288b090d2a1b244958b1514d22c341b782f512962c0445389b1143e24a45988cdb0f061e3c3c48b29160a2c9437481e11caf21fc525894f1c9f26a450e83210b8a1c7266dc0930122023403980710a1621b443584db0fbe211a50fc093011a1d9c28584db0c0e2ca46c38773160926c645380930122023c469876712522cc443688fb0fde120459283a1143d252e4538093012218740628e530b921d9c4f989fb129e252c52589b110fe0c8449487111662336c5924a69914e197c0498091011e393c72b8b010c3a031472985c90ece27cc4a78a6912522cc4436886b11f6202423e84191219395e047808d1cab041c1cb813c9c9f023c0468367070e393a728cb191c9a226c59c88a70122023c7288b0d194624ac4948b151662101c6ab88ff09022c143f7839d164a2c043bc8e538c3a234a651c091011e0d9c1ba8ca316293946657892b1629393e5808107027932be048808f195d39366ed8053009e1a9c3494e4b9c7e2c52724c3671c0d391e5038a1b1379391600980150e19390e5008a63149937fe0628b089bb72c6458e86c91bb637fc58a86171c8638fe495892f167238fc59a4e43811e02341b3838b027a2c0271fc8ab01260244469876712622cc471dc86b10da20943f78b290ed62c926ffcb19163a185c4558ddb0d2a197c048808f00a6013c71f8b011c861aac6f3869311a638ec58480c518ca389c07889fb161a252c21e89b108fa0f5c1fb8dff063d38ee3b380930122023c203848108fa0e6c48a8b0510d638ea721c07300de2ce436386771c83248c59a4de78122023c1b3837b1bcd38fe30b88ab0b2a024c047808d027a04dc1b380b91c4e27cc4a789ff0bee234c26387670a1538f60f083249bb703a458c8b1d0b2a1a5432f8093011e02346ed8b091156185c2fc8c6513fe02e4062894f160227cc09f85c706ce12947204ddb9c7a03a458e85950126023c046806f158222ac30b85f913fe253c4f985c7094a376c08b8e43027d376e2528b1d0c2e))) (q (q (ReplayFast.packedGroup 6 0x223c37f8af50e02006406a85e911220cf40bf8739055a15640304c918e163242615c8b7185537264728dc89d571ba47554da38022368a691c08f1a4539de2238e769ecb0e1c7294cdd8b6e33726d3c03d1b4d3d1637e8f449b3b02446ce4d1f8de2347a772c7691dc93d8e44d8d4a9ebb22ec67f4ed3807a3b4a76ac77f1da93b6e1878eda9dc7230c7ae4ec791863b8a745c3971d8d34561838d149bb7230c7454db58eda376a65dc7071b69325e30b8cba992700f464940fb806203ea16cc08905b1322e3818c8a834f021c0d342d781120b5a0f2c02103c908560198214899b00d426644cf806a133a257c023095d15fe0118c96895b008c256403f811615fa00ec01d007d010600e80408193007c0644c8991ae3222780c39b1e01332644f8cc89b1322fc6c44da180563682057c039015d32e64608cb889cb00f427240df804e037a071c02701c5038601380e081cb009c07242ef81220bba176c09105d906e604781b8808b00dc0224c87807a321a088c0390221044e01c8112822f00e408b411580720452118c03b046108ae01d822a823300e408c40e7804e039a178c09105e1080e0148202845f00ec1174233807608ca116c03b0459131601584c4840300a410041fd805207f20ffc02903fd07ee01481fa9d5b15247564dc1805637027b0c61b1c6d3d761868ee29df3010c09e4d8b8a5219526bcc5290f75304e2c085049373304c56e8b19086610d404089b91df20bac6bc87851b153d6e27187649373304c2188b8d086e2f4c4598add163210cc21a808108322f2c77c82eb1eb60d9c1d0846b07362d145bb892305ea2f442c48f6114b226e41a280f1178a1abc37086e30d1a18547ae88d29ec3248c5e88f6111662c6454d8a6f1ebe35043ef868d179a1b8446e8df89ec3202440988690fbe2f327adcef905d6304c21b8bd315ba2c64219843501022a6c2c48f5b12462f446a08f5f8f1e21b27aecb1915361d9c3b58f530ffe2f227adc3f5036a12027acc7df11fd3d5e0d884809eab15ec2b6886a9ea721942b7886c9df3304c21b8eef97a624a45e74eed910a1952775c5290e0620c43da4c8d8086142a609ceed18260bac1728bcf16322a6c3ba892d17922f441fb88971df1304e58c8a9b1826323444088bb17a624a44918eef179d3236776876718262b7458c8eeb17a624a44918c8d179d3bae6098add1632246441c883b1ea9304e776876716322a6c7a98c130b223bac436847d07ea1ffa7a9cf531795351644b8d449eab246c35b80809ea73bb43b58bc89477292451d4f5189b618942814f4f808604fa6b4c8c11ad134be4608d2e9e9b1ebc32d49ad94b226b251bca63146d3d2e0b6847a9e9322ec48c4f47897e1ce27a2c7e70f6a152439a4f4383360f3a7a0c59d17893cfe2c786e09a4723fc69189009e7b1f843f180609e7709ec1e64f39913623fa4b1c96300d93cde28e87b49e6b0a841434f3381820fb418f4f318ae21ed24afc04d142e257a797c6991e5b16742fb4f2b90f21c62793c17d0db93c76432855310d53bee0ca847e991b2f441fb847d0b2234f40d78d9f19193bbe5e883f71e4e23fa776ceef171a3bb41b383a11e3a2f3c175878f168a3bec5e98b19153616444368f271e53248c5e84f2787ee3504792c1b508f93c8e3748bc89e3b3bbc5c68eed06ce0e845a28efb12522f4a6cac8971b293bee4568f191df524e649c80049deb0a041e64daf912e36ba776ceef171a3bb445c8ef51e393be676689009deb2a6c0218ef51df13c861fb88fe9e3f0dbc4694f1d968a186c78dc37b11a53c6630d88d29deb18c40db813f1dea11ea78bc1b708fd3c5602181349e27073c0e683cc9e23224437e87011e1f0a1c1e64f0d8086143277ac0a51de93c2e14e83cc8e7f22dc10886f50e911ce639c88830e7d3c262c586dc9e0f0a0c1e6460b9116182a782c5530a093c0e25a87349e0307dc44f896a9ddb3bec7764eff8b2221b277ec4d30c113bee6828bc49ddf0e5477788bf1ddb3bb45e94eeb8b2206d47754ef9808606dc318813c9def05b41e74ef587e20fd40724ef38a4e128a777c395061a0d7410e8d1315ba2c647778bd31232246c2bd819f01013bc62ce8bc69ddf0e54776c92912462f3c5e882eb07ee11e2775c7ff10d93ba625f87349dcf0814074835a9a9f0f541e68171189d1ffe3f98d4e8ffb1ff402f87fe9dcb1ba4457880f0e913b8e110835c9dc30bf421383b69dbf22ac4568b8e9dbb2ffc4588bd89db7089c1b24ed980ba016c4004ed78caa0ab40b88c8100c13b5637d836389b21d821adc363111a0d6a69bc8c31a6d275e38388c313ad3b4e2228c869da30b2c1434ecf8d221a3c0304ecd8d161a340304ecb80ba017c2084ec986760cdc0bd80e09d8f10ec081835e9d8b00ac39d4ec386e20bf420d8342949b293443f4c7d8de231f2760c1eb0e6d3a7645b820f1d3a1d1a696c03b1a593afe416844912313af6170882d10d53aee013802b0bcd3ae6227891a9d6f0a942084eb585ee0bd45c44eaf83c23abc6ed4eb38cae196424f852e9c871ba43758bf8993322e464c8e431c6d3ac669a824292c7296c4b14eaf998a0c72756c4950a5d3aae3a38d610e313aa6013817b1a813a9e43f8e430bed25ce013802b0bd103e603680f912d229044b94ea585ee0c72751c367140639a45864ea181d2) (ReplayFast.packedGroup 6 0x10a62158429184d41163ea8aa09f8f0bf47e3504396120034008800f149941062608d98a07f041c462835ea07b1ba43b6871c94270edc18f89ad138919be3378941142540ee0078a1aa06f188c81b503985d221b281bc8c5020e0d7c67c835b110e0c3c18885e1092600ea81ac4c10e713f8e4628fe2a067041c09d5031913a13042f048799d4a21e4817c1d71885027e2d0809f0bf1166e2cd80bf0b9140b6517896ca04b258c8128c269feb226433e88fd120216a47fa8ed6a0571bac5c05029920223fc3fd8c52a04f1e0c697502592ae129c49c5023894a1cea810c1cd0509407e2ca8be0a03b2f0c20d8b9ca03727ec71350199306287438d501798d61c6a80ac30f06222942809c8c3020e404631484db0c1d166611384e320010af60428089048d0ade15b82bd047d122e2458a06894f166425385c69fc323147f0500f88222402806c6eb17b5402e3418d92a01316542fc500785ee0f74802c0c7063d400e0ca847ca0030044006803a9ff71bec3ee8ffa9fff1bf43f4873c9ffb1bec7fdc77d0e6d3fd62058cd71902155c32d8ff50bd13b5e48088fd1dae195a7fccc3b11fd3fde2b98eac9feb029c7ba4ff3903a1d6a65ac89719693f461c2887985ee3f422e1c32110f2170c38e4ff193ee171a7f7c5990b3624d27f6c10702713fae2d2893c9b5722646d547d98fb2013451f4fe984da071260fc8c5183d3f9e5938aeb12b1396e69289ab0e3a396c1904fe58172179a7f1c5a70c463f86083860c9fbf23147184fdd8dee3f6e2d18a069fb308341048c289faf1cec39a82ab03f53f563f788629fa7041c1af4fd187b6077418e4fcf841e387a7e6c5a50b4605146144fcb803e00841904fc98b960c8425281d51b313f1e21383449f8b10ac21489589f87051c6214fc195722ce46028bc31b573ee4348868f187636aa590cb21002200340078a109f7f12bc00289e09f7b1ba43758be5105e2f9a7ddc2f7140d37264ec8a351b921e827dcc8fd1202102c61d4fb79902128c2ab855511f93ed601a855f099e00144f34fb38dd2281a7d8c5c913ee283a7d7c59d0bf13eb67d6838907022d5a7d6cb5d070a2dd27d5cfab06f20e145b84fab96ae0dbc5ac4ac587b22b127d4c8e111be2e927d3c2fd06853e9613a87b89f471b0c36280109f4315b42bb850a9f3f0a0c6a74f9d925e295a7cdc8a101ba101419c4f999f322d641c68b3e9f330dec1bc8b3a9f2f2e5c3e28b929f2b066c0af4f9397ee1de45b74f918ffe0184261873c9f1f0b2c16781d29f1b08943b24f8b85063cf43db4f899e7a1ed27c3c07f0ae63e163de8ac105093e0e3c1875a9f03236c46b8baa9eff00f401c860e9efb15dc2724f7b91b2235c5f34e1f8de222bc70f441f883e109c5c54f739ee63de660287c517ed3dde405879e9eeb066c0ae4f73980a3dc45fb432f865e2c927b8c6eb0e311f0e3e18c010f8a2fca762c0291d8937de5fb8b6f17fe2e7437488b71bed3dbe014802706753db618488949ed7236c46a8bb09ed316ac38488949db7067c0894eaf897a14126d1c4b30a09347e0cf81189a331c143ad4afd86720cfc18481fc8f871f0c3e78bf095f3001c004831695eb2d240788b9095e3179c0be85e095db0c2c2d6889495d304341af4ae591b2236c5d24ae185361eda56ec05d02b92b660148027067d2b5601e803b0ec917d62fa834695a31ed45608806957f072455f4acd83c2327a564c33b06720aa40fe4ac585ee0df40f0831c95831ed415087bc957f0a740fd4ab598461bf4261852d0f692a860ef8c9a94fb1db47574a798e0a368a535c8af1a3d0066558801894b72a7c52d4a599536296252bca9714ad29565488a5494a72ad45294a5195722942527caad149d29365478a4c94972a1c5254a4995522922520caa51481286e5458a1a942f2a4c50b4a1195422842531c8c31db529762188d1881032a140404a0d950a2832505ca83141500de0128036805b29ec01649d38036274a022c02500890076042801c80830214020401d805e0072020c02f0081020653e808080230044040400f801e0202006c00d0101006657a801894b72b8400c4a5995ba006252bcad900312956568801894a72be400c4a5195fa0062527caf100312936566801894972b1400c4a4995da0062520cae90031286e5648018942f2b5400c4a1195ca0062506cac10031282e55f801880ef01dc00c407580ea006201ec03d003100ee01d8018806f00dc00c402d805a00624e9ca79003101e603c8018807300e400c404d93a60132002c9d30009269e4e989a692ab274c4aa4953942e254a036ca4100d925065208940927f290449f493d94ae24f24c6ca571319267652e899c931729744c549cd94b627324cdca5b1335261652c8984940f298c52641c594c607124f7ca631419270e53189c2930729ac4c1495d94d625724ecca6b141525864ec8960938f27644e3497b93b225ea4b4ca1b12d1028e50d80a293bb286c50849db9436281a248ca49092121fe52a887e930f294c43f4985949e21fa4c1ca4b10fd25b6528887e8acf27bc2b3449193b612424b4c9dd092107164c281c492c3261c0e2495d93060712051c96d014501b64b4806c809b2584026495b92b601324a0c95d009900164a08004927f24fc002493d927a00127b3c76f16622ac43b388a10ee62dac0fb84c10e76)) (q (ReplayFast.packedGroup 6 0x33fc89b8e9c99ff002c0048007111a22b44548a55155210f467f5137910e23fc88a843d22793a768648ab9226e44e400480070016006c526805700aa3a741c2836f15162954175830d087a105423c4e9d9d3a234a864d1391d3a002c0048007003629344438a8500b2229c4918a53229e286c1c2915311fe44541a08f6511a618548645153914e0bcc3df87df155a23748a887ef154945461c281e10dd61c6c50e8a27130626cc19085bf11a5453e89c914d8f1e2a0e012802915053a764438891004a00a43b38ec5154a1de474e51498b22143289cc00b0012001c00d8a4d152e44e41eb83e907b2294c50b9149229724ac55c51478342451a8a4c88711fe1f7c446805700123afc14391430102112c48d914783360f4289cc00b0012001c00d8a4d152e0e04446892b157244f489c8a872282450c8a2c0811d7e113457c51438d6a31fa8a0c027004a06b489fc19d026944f6446912ca2730024003800b149a22341799139122e31fc41680812277112c2278af8a273002c00480070d2a1ac435a86b7153e02046f1844d14a944de0058009000e2234542802b004e009430a861d0c2e2a1c52d8591027e34143588505035a321c48b401b80362ae453d801b1572002c0048007110e2b64203912f9246294a74eca8b15070bac1324a7b92562a5a00dc01b0d62006c89783051522002c0048007111a0bcc449888711220094014891b122e2024412882d1056207c524823301022ab4220819d0de22a5c306861306ea131c27a8ec504c22a9450d876b1d39006e897800b0012001c1828a91115a221c56c83d7060e2a4c44682f311262a0c53d8027004a006c02c8a9f226e246c48b8825105a20ac40f8a4901022ab429781830882064c0ce819911ca197454b813514220dd4525859d01e2186c1a289b7137a270c4ed83b5076e17ec136826b028e30a289bca9f225e0c145488027004a001c34a8d1f22622a1c09d91358da204d2899c82d10560202898c00b0012001c45682f31126221c015802701e20dec1a289bd13b63d8485e859d14b2284433985e8a25f0c1454883071526223420c8427157244b648c891b105a20ac895c6b701011bb637686ef126944a60f090d0a24f223444986b121d140ce0138025206542de85b8124985f1bc46174de38b2a18640628de31c6d449645c8c68a24729541828a8ea243083c50d511f8d2a246a88ec59b03c6076c063911b895612a4621511990623e1288bc5730cb544560048007080e0fdc18b511383721b440c9891a985f202c61750958c3e4252651c1e3194544463f487e700c1443e10786f3068e03d449e510d80ba016c4024e7f916a17ec73f874a985313242658c28a21710342078060993b23fc47e840d081e32726b3c8ff11fa1cdc0bf8d66a20f0ffc2009106a21326fc43f51079d9e01842ab88fca20b165430c80c513f6172a881c49309c944062c886e4a1ff28ac3a450fd82e60f4a87dc88d079e0f5414f8416a1f30f3c14f83d4a1ef39bc1e982c91e6943d644f81f70e6d376637590a31bb143ce43d831ca1e306540dc50ef888e0f32876c53909593c864438f20a1d7428c38c4c4183b631027f9c7031fe543a66d38608a1cf0f7c33190e5863e332c2e4496b873a25aa871c19702210aee1a282bb068d43863c680430a1131263788c489f0b22447c250df8d2a1b6a86ec00f002200e286dc1b7027d32de3c4889d196e130401285eb0e721a243ff50d9903a1d7286bc1d5193d4356013802b0bd535ee2c48d7aa1a711bc6a350d18642433e662903ca19b1a1c3458677009e2a6c66b8bb29cdb01cc03888471cd9432e2c786e4a193335c012802715222a1c863c1b7072e04fa862c2e908f9430e2cb863ea183029406f508b9132422a85fc2e910d132de2c88cb6a09b226482650bd8c2e402285dc77516c942e609390b792f6282285ac47b058242ce15282eea16322748544fed836e0e5c7f650af99a2261a856c1b70dbd37361bf8dcca1570ab420850a98b5219cc2f250a78eee3762848c68d120137660f08dd89f733ee43469090a14b1acc3579000a14731ac4b650a1805e00cc573909f83c2090a748c08f01263a443704d018ff2340284ec2bd03c22c8a84cc1b7072e11ea840c89721021bf43f2802900561cf2847d099211d426e013802b15361a1c2f55099811e024c4a586e4a12f226434390958b4e179272ac1b70c4e3952849c6eb13052b462968ad0a1233ee47fc84091d99028e2cb82f7017e051c051508f811e024c371508d91022214304508b8d0e2402844c035006217ea159c24704860acc16c50878de2281a842c6770d4e1b7a841c6430c7a051c0a186611885420665a840b1b5d41fe66b8900a0971bec825507d8c4a1a1c2d3903098631894618507b8982227439a5079841e3e9a83bc6f504121d2283ac5970b8d41ce37b893ca0e3169c07dc6210bc1025e04b80faa0df188c2f242b5856a0912836c8990b5219f42f2506b8a92196a834c3831b99419e26085e6a0cb16542fb506393c61332830c48f099d417e188830f14ad417650385931cb5416e7ba865aa0b315c42975053a0a6195282bc7dd0e69397e4628e5ea0ab1df437d87ef0e6d414e0cd865aa0a308a43b2504f82de029c06f504d913a2fd2825c77f1a5d35b646281071ada3f82824c8c11861411e44b87e51209) (ReplayFast.packedGroup 6 0x200c44b916715262394898516d8056009471151318016001c0048a490de200ac014916d1236222439d878d226145b645b8809001600240038419122244ec43f8a07137e28ac1a2874711a603a42f986150c22296a8b3c43722bb0fdc1e6515b8036009c014913d880e0cf289dc01b06ce0dbc7b751318016001c0048a49116e00ac0128a1b22623834282513180360d9c1b58f6f9ede2a3a88ac8b70de200ac012800b0012001c01487390ece24b452988970e7a23fc44483f7080e246c5498a4d08321194231825b1436083c1b5874918f63e9a790c00b0012001c17e8f21086e285a56cc01b00ae01540158059000e00a456c815d086e246c1e6888911020fdc401873c95b3164c0058009000e2b6432e88bd1422167454f431b810220d40058009000e20ac00c8aa51072292402c8057100215ec18d90e99522001c48d8881117a433608c8769116e11640058009000e24b452988ff11fa101c8669161149a3d945254f218036002c004800705fa0bd450b8a8f1d3b0fc41e64e258b2600ac013800b0012001c48d8881117a2a7c2ca859d14b228442f4867d19fd0c6e04088351056016402b88011072002c004870d154a2ab41198007149200642b78579152210dc4888a9305fa239418d8cff925a294a56cc593150a002c00480070cba28442ce859714b6296487486130c46044218dc769005600940058009000e0c6c44d8a4d06de380c282431b916e006c0128029112a23fc2c9846508c645ac12d8a8a8037015c005800900b2001c00d8019126224a452b8ab915b20c6c8ad8f2122da200421f8441106a020218dcad9154a002c0048007003600647128a9b12522ae44988a57227a3a74179888700ae0164182830d22623624526916715261ac435a86ab0d6e457454f8081142244ec30b88371076239c4c38983155a20045248cd1143a1f0447e916519360c6c66a4ad980160024003801b003224c452b913d110e2244542802b00521cec8408aad15b233fc57cc78d15152b660058009000e006c00c8e25153624a455c893114ae44f474e82f3110e2a4488a88ad120219dc508859711c63c848b6843f08822be40408ad910720e6c524916b143545b67908887227a00240058007003600644988a57222a24044948ab9111a246c35a86b70d9a0204162847c9e43002c0048007003600644948ab91262295c4468f21123145ae40586f119b533fe0058009000e006c00c8e25153624a455c893114ae36243588a9f0c2e3a748b58a91115a33fc469516b8012002c003801b003224c452b8e9d060a44c46e78a4ca2d30b141775167911a2be448c4e259c4a44f28b2c00b0012001c32f86771422458e2cb85c8a2c3009c01281b70c6204da8afc6290c1945760058009000e1bac3748a4f105e2aa28add13d110e445447f4cff868244f40058009000e221c1b38cff06de295c547911515b13c8689e888715f244547908ad8a2b3165454f515794b61aec508513d80160024003913d14a545560db86310dbd454e446843722a31aac48d513d80160024003801b227324b400c5131860a002c0048007111a229c45488ab15722aa452d8d8915f21b14361891910760202891c21d08720d6a74ec00b0012001c00d8019110e22443b387751d390f960f183e5063933fe0058009000e0e041ba9122877f179c52c432785021eda00dc00b0012001c446801b064e0efc45388ad157229541a68918877f0c9c67f8a9700360d9c4468891077e2ae448b8919034244c455291390ece1dac3bc8aa91516450c3ae821f010144ee44988870056009c0058009000e16742ca8a1114b219f42f4513980160024003888711a624bc30a8a5321361ac430b8a9ea26333fc54b800b0012001c4438891005600a439e87ef1d8b24bc52943bf99fe29ea193ccff152e452c00d83671d8a33fc54b801b00160024003888700ae01544978a5311fe44f419383bf08213b1600580070012209452488a9110e224442788511d8a2a943b588d30056009430a850c9e4322340058009000e245c48c8695034210641a68af9087e2a441ce808114961b0c8988a9e99ff3c8455c8cff2272006c1b38887112200ac014913b154a251c39d513b80160024003913b14363c8455c8cff2272386c00d514f8ef2234a89dcf211572006c1cd8af922793c860058009000e44bc4438893227625cc54d8f210016002400388a700360bcc7b188fd120229343df87ef0fbe44545528aad072a286c8a2c77922a144ee0058009000e229c89c801b06ce00ac01280291246294c3438a9b22761fbc55288d30ece1dac3bc85910a0e2aa454582eb04be1d6469e513b801600240038887112200ac014873d11fe2a941939115149a0e5c1ca8a4b14361de47b24f218016002400388dd11aa23845278a53142e1f7c7905139801600240038893110e00ac01380250c2a179c54d861d0c2e2a1c52d85910a0a06dc09b91378c0e1b8a864c81d204d1c4e6638a070e26171a77dcaa9204e136c42885069d3b3b14552401b80160024003801b157244bc004800b000e3a7452c8e25910e00ac01388930d0e17a200dc01b111a44f489d9145110e00ac0138893000e002c0048e9d14b217a475d888d1056389274ec01b111a44e48648ab91d3a2be448c891b105a20ac4298efb01012be621b843d15f13a7689c90c91572)))) (q (q (q (ReplayFast.packedGroup 6 0x1663558677001601644fc890318ba22143ef882b1c2925ce0058009000e0c6c54b897314224584762497380160024003811b06320c6c54b8a9113ea108455c91211f2a1a544b9512186362a5c54884211572001c00580090836285c20c811b0036015c02a80270c2a186c52d8ced212e438c20b83ce9f2b0c6c54b8a9113ea108455c80070016002420d8a170832046c18c89730c66002c0048007152222b417a801b00aa1ad435886b71f2a020454f83d50b3a0b2c1408e371e922ab44ed8a4911c61bc44c349f5952222b417a831b152e0da48978a7b157244843588a9f0c3603c42ce89f494f70c6c53d512f86362a5c34a914b2243002c004800702360c6418d8a9712e73b142dd805700aa2264343909b12e6240444583bf0822444c48d86e10892112c87fc56f010127ee062861913f6377a71ac5970c32377c34c8e349b8b07846e283209df704944ba83468e23083c87f431b86362ae40058009000e1c44547915b225d1c468908a9106362ae40058009000e1c4477d912ea12700ac01487670ee644c277dc00b0012001c50d8efb154a0fdc44b800b0012001c47f87ef22e93bee1b788b30016002400387791246294c1fb89291562234c8458a9b0c3a2a1c0db9136829302640a4471186362ae44918a9106de0bd4890831b157222cc0058009000e294c1fb9159149624a4558908b15361c4433b80c50c3a002c00480071202240c44188970fbe2a9455688dd0dd61c5c2ca8a5b11a600ac01287670ed63bea388ca9b018a18740058009000e284446f85972126225c552871112061f7c55691658dd61c5e4c3887f19a226cc2e583210e2e234a388ca9b000e002c0048a110b2e031430e91651eca27cc4fe898313661c4419050939536001c00580091422165c48088ff22ca1f7c3f789f3155a424c5525161913200ac013867d139716a42f443ef87de25044e54d9b9b361dd444b8aa4a2b30e8489083f7004e009400381b721b611ec09a8627086a0462890ca9106362a4c8b79121150e456454583a10c62436a8acc0070012002c5299159112e2a948908a871572456c526836f22ae06dc459877922ee234c89bc02b004e00940058009000e185430b8137226e296a8acd121150e2ae40058009000e294c8ad8a4d06de455c0db88e105fa22cc013802522b226dc8b08a5b0c4e04dc8ba802b004a44de2c891370a09458601580290c2e16544698a0712521d9c3738ab10e762a943bc8a8b07422a0a8acc009000e002c8ad8a4d06de109c17e88b3068a03a48b05157800e002c0048a59113218b484d5121801600240038a531572109c17e88b306f645648908a5921361a1c30f8973153e164c2d480f114220d1434c89bd13b63d82890cab9000e00240058a5322b20dec8ad8a4d084e0bf4459802b005218740629171068645dc8ab8aa50fde3ff439c8a490f1644828bbc00b0012001c55c9175925200628b8c9b7198e26ac18f83d722ca24028acc37b0012001c005915b149a109c17e88b30056009444b8899154a2a6c30e80c512522ac48ab8343136e331c4d5832111a61d9c3b587171552172c2c8850709b645628abc0250052081446987670ef2455a8adc89b22b53aee2d38ebaa2df0c6c89dc9231571435686a88850bc543a61a28cf799ee0c7a86dc027004a436a18dd0e922e20c6c631913a8a33121c28c513b95220c6c89d88ad1232222c8b75173937e0d1a4fac9f51c6d45c621f84410d6a0202874c31b152230b41df89171bde229454f913b21d145be45e8a9f21d343348744af98b2e2be21dfc88b122d0c6e548800b0012001c18d84411a0a1adc54f891b1102222c45d90cd22760efc8b6ccd51491455e54582eb04bd366e3b3802b00521dd43b78d9aa263366455450cd801600240038889117643345244d7d86de35f2874c8d3077f00ac013800b0012001c30a8617077d433601580290ece1dac39d8aa49c4b11046ecc6b7123533fe3bb8dd895f303148734ad98882246a18dca9100160024003831b00fe20b4165843f106e20ec16282cf1c4a2be456c889d153616546828a5a95b3002c00380091492006454880590a5e33fc56c84e51e4322f448d4cffa2761dbc2c9800b0012001c8ab8a591c063aea57ccaad22623c8400580070012292445b8019004a00a467f8af90e46097c50d877122d52be68988f210016001c0048a49003200ac0148af90e7133fe00580070012292455691311e42006467f802b0052225c39d8af98ece22dc8b58af89c4b0c6c41b800b000e002441d8a49105a006402c843f00ae2a9440090e915220c6c41682cb087e20ec16282cf001620dc02c8aad00121c347128057100244c4790890f219944c600d800b0012001c46b88e514a6459c50b50cd954a002c0038009149200645489131110a45b452c85a7219945b63b488b7004a002c0048007005245ac545913b04b6234c1d0916ca263002c004800700322a945248769116e006c0128029112a45ac545913104b622641b383a11536234c8b6c61d1495389600580070012006400d85931c4a225448d915714b2226489851578016002400385970b2a455a898c00b0012001c88accff003138964878e2486372a4402b8009010220ac2bd85790aea15bc41c883504660a1c18d8ad9001600240038019149245b455688090036015c02c8f21222a) (ReplayFast.packedGroup 6 0x23741b28717032e0bdc52e8a1680af0024003800b00aa0c6c55c892b14ae456c526802500562a7c55885910a1a18c45258387004e2a9401488b112e634f417580568637016445f800b0012001c54f891f15620c6c52b491f80b224ac48f88bf1571247e54f8ab112562ae48a18cb7225901560058009000e294c86a80070012002c529913b00160024003891f00b210f40038009001600a44b98027154a366c54888ab00aa0d9c1ca8057a29e286a02ac059087a22fc01485ed0036015c02a800706be3dbc20a847b213206440894029800e002c0048a5b001600240038029123f2a7c00c402992e60164012800b0012001c53d8a571caa292c48f8a8b072a2a0c3b38aa9005210f455c8923126e294a014c0090016001c53d8a5700b2247c5458395150a009401482eb04b608745438a5312462ae48999130950f0024005800714f6295c02c891f15160e540128aa915061d9c72a8a4b12e624de8ad893714992a1602c88c5003610ec087835e923f29ec11a891f150e2ae248fc0090016001c53d8a5700b21ac421e891f150a44cc48e4a878016001c004802500b2295c72a8a4b071a009c552877912e635fa48fc0090016001c53d8a5700b21ac448f4a7ba29601644628d05228632da4b9c05900160024003861512e62a1c86d8a5b20660e5c54b892f126224ac5298ab1157229ec8ab50db801600240038973150e185c52c915714a624bc86d8a5692e725cc30e8a9a92e7001c004800b12e6294c02c861b125e248c52d8a571ab62ae286dc0590c362a1c1cb90da92e718543438972a2db1c0c4198326a2cb20bc48c5161832e044a8acc8510dc145263c28d36a28303bc34d9008a26f106448d512f87b20bdc53e4a8580b2231400d800900f6043c54240c187da03041925121924a006287fc1af08fd436e31690daa137167484d4cb7996e016284dc6990bf1424e2c488629edf016400d844712320d7448d82cf21352aa602c801b1152229c5548ab9087a3b1a547c5950bf5009e0058009000e009c44b8a53151e44e2762c6550af61ed275dc2c305e1366e440912c951f002c0048007004e225c529888100b224bc4918a5715720c6e21e912c83870e5c0838d12804f00ac0058009000e00a46cd8a53125a2ac418d800b0012001c6cd8a53125a2ac44978a570386286c5479093004e45b26cdc02b00522a7c55887ef0f121ce265bc44d089e020254fc0590036002c0048007126224a452b8ab9117e362421e909b0d6e1ac448c82cf06ba0d941cb811295270b341164a85845a0d92013ca85004e002c0048007005218545498a9f0c2e32dc52c4a938c2a016475d8a9b0c3a2a1c1cb90329523016400d802700520e3c19d4a8f80360d9c1c28f6e838701641ca878b150506f60e181bd06390c6e3be8d9880b3366c02c8631150d016600d802700520164547912106760c6c08d83a91522001c004800b152e24bc529912f15260bf489b8ab11d8a22b46cd861521fe00ac01286250b2218ac3c78a9f0a0e2a6c07884c70b2a0d1472385faa26f0c6c4988a969d8b002c004800700b22a3c18d8a971522106c50b912f1d8944c684d891c9bfb06946fe4d9b952222b46cd512f8036009c014889b22570ff419e50cd91ae421a84dc6b52255366e87f912106362a5c0058009000e24ac49789311572294c558909b14f6234c8668d9b151529ee0058009000e187430b8a8714b629ec45e86b12266245a890c059151e0c6c54b800b0012001c44d8ec4a1ff0c6c54b8375152143363bc9093154940be2cb86630b9127d607489f4a01f1e143ae498d92b626340f24a7b8c4e009c01281ad020a04da02cc05914f62ae21d1c2d108a9016602c8a87000e002c00483a314b6189c45e86b1122e246c168900f205e04bc08290ff0dc540be3138a85004e009409b8611035a321a807c059150e001c005800906362a5c8a09133200b24c400c4f95850211241ea43a380b22a1c31883a283bb077481743e787ce401268fc6b5122d27d60d2813687470c6418d8059150e17b47ca83a322422a6c0058009000e185c54888b9152e0da48978931125624bc5588ab914a6347c0d69133226227d4866891693eb015c02a89130d9a27d480751319232433686688d29a3f009c0128009000e00a409b81191a3e01ec0ce8e850dc62474119885510b2097a897c00b0012001c18d8a97225e2a9444b8ec4a25f0c6418d8059150e17b47ca83a322422a6c30b8a9111722a5c1b4870f1146234c6cdcd9b156200ac012878f2291448602c8a8706362a5c0058009000e16ec8ab8ec4a1ab24bc54b4f95804e0094003813b027e064408c49738056009c86a405986362a5c548836912e6197c17a88ad06322a5c02b80550056009c0058009000e24c4495892f15622ae45298059082227d4440888b117a43342f48a9f1536385630b88d293eb450c75f80810896376202cc00b0012001c02c89011206284444c88970fbe2a6c5528aad018a18742cb88e322c925ce0058009000e2a4445683190636046c1d282f5152e0da4012802912e62a6c062861d13ea28442cb8f650b921d9c4f989fd187e26cc18f832108ba0d0c102823904c22a2a4fac0070012002c18d8a9715220da417a8973153624bc529831900ae015433b893112562ac455c86ab00b20f5c20889fb14b616bc68283c30cad)) (q (ReplayFast.packedGroup 6 0x2a5c4968b30952f2ca44918b39125e2c548478e7b152e37a273dcb1d0d623a4254bcde7211e22a4048808f00e201bc039862b16322a5c586843d08fe0e3c1ca9043160a1dcc7b24a97a11e18ac58c859511121b9c54b891b122e106421b881f16223e0417e8c69940e26dc6344a978c562c642ca86150dce01c403780730d2a1aac71b8b21140223643318cc713de281c54b90c305fa2c240a08e7aa2ff3c4c115517d827e04f405281188ec722243b1517b918622528bcc8a101b61792881c50b220614328bbc43122ee05bc61a5177871e0ce444f805b08620e3c19c833511020d741e683cf039a05b40fe824908ed45c61758864a2df102c55c516587fa0c1c1e6515b917645922fac8b910fa17d28abcb8917623f3c5d54a9386c22a4c1af514f802a03828a6c2830f7544c619d833702f644c28a5c307066e44ee1fc83fb00c144ce44f83090e020cec19b87370e7605ec2ab9131855a0182625c70b0f560aac6258d4ea25b0c4c18a8a54a23b22243db5117911a0f3c1ea817f053e01826efc6191bbd44462ac817f00c13fae2d18feaa21705b40af4cbb8b221e0c58688c109b618947a89111222e442c65d84c51b82155c88e912d20f21acc36e81910c2144b641386af0af9447641487630582219a65dcb0d0f06136c31285911ea2442c88b88c10b4e32e4735819f0d5e41e44148cbb204e295444180a50bc9445e8888b0d0f06136c31285911ea2442c2aa8da10d1232e47358061033e1abc83c82dd1b3d4446586878309b618942c88f512216142c46086fb209635a43b0882920f21acc30881050216011410d8036a217230400b85b1092e3464304876110523dba883d0f30d1a366c66b83ff11fd43ce48088fd0802335a86ecab9081e240286dc5910c561b6a86ac785214b087c3ae50999a6641fc83c86c515b141fe41d843f123137264718dc8a0f32c34007800d0022295281bc2eb10d940ce7c28bc11256302a7c2c923125e2f0a19fc30b0e0622341848ad5060a0c1c7c2854d092a12643ad8765045633243c28806866b0cfc4438334a053036c45083388e43008c0108720a003013451f87d68e2b1c548794ff98b52445c6df4edb81623b6a525cb01001e00440068a4a9feb0bd41b483429f7305ec06f4f9f90162e027c8cbd9174622dc83c4f8b91ce281a6f0c33b015635fa64ece3b1bc1001e0038c9c9f13001c8834f7f800e442a7b7c00721493cf600390dc9a03001c6804ee3800e444276bc0071ff136ae0038daa9acf001c6b34ecf800e3b5a766c00720513b2600390369b23001c6c84599800e1662734c007200138b60038ff49c47001c7c84dfd800e3e2a6e8c0071f3d01de00380769b7b001c7c44075800e01d201cc007007101e600380788077001c01d4daf800e3dfa01ec00700792b560038ad49a47001c6914da5800e3b3a3ffc0070ffd366e0038ecc9a9f001c6a74d95800e36526cbc0071e7935fe0038ec89a83001c6de4cfb800e369266bc0071a8132de0038cfa992b001c6d74c53800e335a628c0071b2d313e0038c529883001c64a4061800e018261dc007189d2ae60038c3a9563001c6284aad8126023c71645f78bee01cc03780711642167434a8e490c2a22ac58080c5155a38dc58688d31c7e1dec58a8b05072a39a2556c093011a280466385cb11a6129471145f780e601bc0388b210b3a252c34a8e490c2a22ac048808d098e17dc50089ab11a638fc3b3876f0eea1dec58a8b29164a2c14315863109d236ec44b8b19160236645868901018a075417a83d706452a5e30a862b0c622c6458086631bbd283688e8e26805718ac003802b0d0e2a5c4438a0d1562350461d8aad12012ac63438893110e17940bd890080571a1c54b87f90fde00ac00c4aad855a224c44388011db212f42f085e90c5e0ca406f4aa9910e23f2552c5490a592a7e0b8815c9537130c2f44a97910e2a4634388fc950b0a741424a1b800e2a1444d840700ee286c548839b05de0a9c47f4a91800e286c542889b080e01dc5068f6311fe0c6c153855905de0184400817d03ee0cfa545d17514a1286e44d84071202001c2038a1b0902226c5068a8b1ff22a1447f8d010ab22004155833f036e1a1c0704a1b950a00641b3839b073a0e3c50d8a4b14aa22b43bd86871ca62962545c007141a016c7668f62950b226c2038a850fee23fa542c89b080e2a144804a8782ea11f2542c007141a3b32541c70311861d9253dc70311761d9218dc7df00320c6c0038a0d0fda3b324b9c703126f23043b2491f800e3ee22b1c4ab0952310218dc92d1262294c7b18a56856f16443c1850683bf17ec2b185f880ab326c5508054830b083415b8748810303bc2fc8185024501662fc8dfd0245015e0ef805583b2310a015c007141a24b44988a5314ae225c83f4029872a10c477140278eea234a012c007007600e417982f505ee295450b88bf1d3d006e21e800b872a0d6a004c0f10245001e00380090016016418d8ab9153e24ac5588a5700360e548a6401b8012001c005805506362ae44958a5722b629340138aa5003629243b589731ba2286a00dc059118600a418d8ab9116201544b98027154a006c0158025001600240038a9f12562ac452b85910f06456c283850d149a136431586311536292c2ca8387018a015c414881d0eb20204556843b0dd6) (ReplayFast.packedGroup 6 0x13c0b780608ebf1d8c3af483d907a01fc41f4f2b8b2e420a770c8b722d5015e01080568ac700842b14c29806a30a2764c2f721cd3a8e0198fd8928b22144a24af985ee2be26f1c36d1bc53a6e5538fe69d3322e474c437d86fa44ba74ac61922813a4e2d38ec895431db4550448d891a3ed2748c8e31fb93a1e2bd8f869c431bc47104e7b91323f0253cc8c114f139e63b690449a6722f46994e7790524352739c6171c4d39b6458909a9cd322ac85e4e6591824042725c7071f192bb64508aec95d323145744e4991c23b82722c70b229929ee4178a7a9c7f0e548914e3b8c3e425a71cc48721d938ce18690ee9c5f0b1c8104a8583922a12708c0ad21c5382625285029c0f14242b5850c9c0b013c007800d002229226ffc04f001e00340088a569b0336046f94dfb809e20e46498d2d0ec137d605691609be7013c0068011001e2b52696c04f1a5937ae0078e689bd30bf41a34de7871e10f41ae4de5884e3e9a6eec89f002607c46bf4dd386d239926e5c78b21e9372645e85a71129367645f830d088e0d7265fc305118a041c1c98360993b004c06f4c71802a0572632c6290a193116062836d063d2ce606d8b35873e0cea598c8bb11290a5614a8293047d073e0e7822a965b45cc5194b29839207f2592c89b07fa241258cc1071a7d2c5631785e496230a0c3db4b0d8b5e32fa2bfccc71a4a15fa582c21906b92c0600980e4957b106c6e54a81873e18bc06d8f4e9433207c21b89189407165473f471f8026071c6bf457f9e56171a2b0c2f5068d0cbe21e8db2812712942864091802a037a047c1fd066d02363748748810716bc037407384ca098c0e3820080e31f7c47e406f918a3a4a027c04f163218ac847405186ea0d22027c04f0c62423a027c051166a0244496892316622ce40278b290f06209469e404f9602014459a8923167224bc58a8de7140622ac30c89471602014459a8923167224bc58a8de7125a2cc450188ab0b2a18640498091011e023469e886d1012207c73c87bf165a367446b870f00de1b8432f804f0c66362458680f100e201cc4db8a010bf6335426387730e8a141c58283470e620bd4708826480e7331c51b85c70f3e15842bf407191ae38dc64c8a011622298474a832e80df014459a892d1662248c59c8091140624bc58a8d3d103e2cb446b809310da1efc73c8809115616545808619157a023c041807100de2a0403986950d561c7c48a8b2108fa0f5c4798a6514be35944ec8dc91c6e17e48618b11161a03a40a08e768d4b250c50c86a4963b0e547634b098b6e31c2556c1f10679280e0288b351cf637724a2c8930b6617de070833c8baf14ac32a4051a11e37fc02845b99c662872028d08f00a216e46f5405180a22ce462287ef1c0d16e674385b91202423c30a8dd3164a3a1c02885b912022ce44538c45211e17dc2eb862b163117de1eb86151352234c71f8775162a2cc41fb87df1622251475245d78b2a014459c88a70126023c74386e10d2a423c30a8091011a358c4698e3f0ece1dac3bc8b1516522c143188dbb1c722c022dcc0511672311484785d70fbe381a028ce87211e1854038806f00e639ec45580511202225c44d8b252086327458e40519cf63a1c5568093011e1b843588c45211e014447b8c65117617dc6f28367140637ec7518e49161a2c0458a8b090c5a0e241828b05112a08847638cd3122a03fc3b2849b0b7137965928c9d1c1117de847862b0bed30763c08c1c8bef31143f78b311cf63a1c5568093011e1b8484786311632185458085f71bf6374e58484071c9531968478631165231948478615160237ec66a4ca9912e23f2622cc45167202440498929166221b43b38b39114e423c30a8dff11a53116743908f0c2a01c4037807311fa39ec44b889b11562c948218de5163b39244694a97867602946bf449d893a13924a5c36504a20d7a391c7c50e351c7e038806f00e6198c3558b208b7f125c262446382b6196a197c091011e37ca029cd25140101460288b3500a62ce44948b31065e1bec37e8e6c865f014c59c892b162a24a4598908f114e014459a88830dce01c40378073164a3a1c48088fd1ec60f5c1fb87bf0fbe410c588894511c2118c513832f13662c747528627070e2c02231c6e701260244046871b0e3e1d9c3b584a510d62ca43aa82b6865f0bdc50e8a27130626cc2ca8ea51c0a2c62029c051166a014c5988931162a3a8c8478e7b0c2a22ac1978b25193a234a197c053166239ec4558931162a014459a888911060244046807100de01cc37d8e730dfa1c04594891712322cb4632894b0d56374c21e890111fa3d8c5908b0d0466118c39190430b3a0bd4131916b1609014e0288b351106014c3f78e8711f9014e0298b291152014459a8e3b1c5e220c049808f011a01c40378073164a3a1c47e87bf0b7e2c548478615065e251464d8aad1cf61b8450e8b210d2a358c2ce85f919aa03a41b3838b1d3516fe0288b3511063a1c47e87bf12020f5c71780531c8a31145928b29165a38ec44886e701260234038806f00e63a8c7b1916720862c4447282f714fa2c142df87190e3612944a2878f0a1916fe454888f11061b9c50e8a27130626cc18f831d19aa02e44a285bf0bca2c62029c78319510146049809100a2014c474892316722a5c38186fb100a24b46fa8b30952f))) (q (q (ReplayFast.packedGroup 6 0x1cec5788559055601828e0c571093214b28dfc0170a4e0a1a8dec04f0a46018433c81510cad32ce3c38cb2a37704341b24a4d862a0c4c52651b9802a044a897c197225d46de0ba81b8a35f06848d751b58efa1d728d9c77f0eb946be0cc8656a35b05b43705197910e05541e9519189ae18227c6c78f1f19463e021917ca30f16f438e518586f62dc26f6c2eb1ea906260db86e28293190431e8189029108de4408237170e37b45c2892f125a2dd45c19185088210fc8a190429bdb08dc5c38881112e2df46f69187231e245c16891911706209463f8b7f208622a43b584410326113c5ba8b7106ea383436f5191a30e08dc5c38881231e245c1688ded112e2df4498877516ea10f42208b71208622b42b786e10db606dc30a8f1b1679463e8c3889716fa08dc5c38915231e2dc445691910ece1dac8c68b7ea32308dc5c391870342464411b8b87230e463c5b8889916ee303c3588e1516f1463e0d0844d231d461e0278881046e2e1c48c880911322ddc48d91970af61a5444b8b7d110e461468286b70d56461c5c18b791f0e410c5bd8b7f181a24c44558617106e0b1416586e916ea2e048b38e810f82238c5b984c71d46314c2c591ab16e246bc17e8c9921d62cf42528631008614128d5c887110238641ae4ea39c3211e26f6c237170e220447c8ea3170624c45ba91ab123624646f686b70af60b1482151ab809e22645bb8ea3170619dc5bd85971b3624c45ba889716fa1dd447c88f5046e2e1c440843d088210dc21f8b7116e6410c45682fd11ce1ad448b8809106a20e45c08b7f1c861f04764898312da2d5c50e8a3b05ca326c64781d504ce0aba751c04f11ea225c5be889916ee08dc5c3888511023a8c8a186771b362dec2cb9185083246ac48b8e85101220b440f8b7f1c86410c5c088a90ed6112c22788e316e62dc460782fd140e26dc51583450e8e234c26385f30c2a18245bc51ab8d6e1b2c48a904305ba21a28c2c237170e220448d918512313a8e02788f9046e2e1c44091431b360ba46f68e1b888210fc8214ded9102246c366847c846f248c494892b170a2e0c5ba8899112e2ddc5be8e1b16fe1dac04d8367046e06dc59e855d8c3a335211bc04f1bda386c5bf809b06ce08dc4818d9b05d222645bb847d0aba185430b8b790b2246a437182d12355157670d8b7f01360d9c44b8ce716f908de027889716fa1dac66b88f5036a335430a91008137013c6f6855d112e2df470d8b7f0ed6229c04d86951d46240c3df87df19ae2e040da8813090211ec175885f08322d5c372890d0c2a29bc51089b11936023411b88d29d47013c6cd86cd1abb0ba4240455d91ba237c5c08d5d16f5026e6f6855d1206026c33b88df16f515760278cd711ea06d4370885f0901026e0278ded112e2df470d8b7f0ed61ba444c8b77114e2c1c54688851102240c32f86771b362dec1748597090246b423c81b70dae1b6420c8b3d235221b430e8809190e0b44304904316f2157434c890d1d0229bc264878f13ee35944d8898516ae172474a808d01363a8a6f6c04f112e2df470d8b7f0ed622645bb8887110223e447b8c530b1e37b40db81af08ce11cc2388b3d10da21a430e91b50db646dc5b8835d1f0e15d48d951b791322ddc30e88971c522df28dac887110215ec7c3835d16e20dec66a4ded809e314c2c788f711f2225c5be8e1b16fe1dac37086e50c2a46d4434857b1bda11fc8d682d1208546d60278c530b1e23e437286150dc223dc44b8b7d16fe1dac17182eb08de46bc8cf90430af615cc8d391b389fa156a8d7cfab19a9386e027889716fa229c70d8829104e410c0d791af05d20bac42988591b362d5c48186e10dca1de4237919f0c2a46c67d588d2a35f386c4148827208606bc3c1859110da23dc47a847d03421b828d6c04f035e120423f88f918a6068479f4e1b914e1e0c70d51ab8d5e1acc82151a9809e23d485f8d9a9c37013c44b8b7d11322ddc8d388f719ae23d40da91a916f2185c2c8886b0dc20bac8c68b571c3611ea8d4c883204d469e027886510c60ba42c78d9b18a6240a085c10b00e946964fb8e2aa347109c17e834aa34303f403a519f910e22040cf81a106bd467614d82eca337013c36981b51b2e21a28ccc21d1b65465e2ca859716f21aec5bd5195843609828c9ca0714da24328c8c43f231f1ad4821518d83422204441875d0eb6462e2bb8d2ca3130aa41e64c4b809e14ac291815502b601846258076a30f15ec35b883b208546162bd86b7105a410a8c1cd25198e1c6447685c6a3032dcc17e8b70a2e7152c297516b89b642328b0cba703c22d6a8a6c8852283197432a817302b944be056815ca247013c48d8fc1122d43be027800d1e793e7e5c18f9f16fd43b608080e5027d439e471902da05a399a871c21d06b94356027888711060a046a750bd82f6105a84dc44d2105425e361908f906a245a841c837123141161688840a043135c846501185ea165407880c50c320db489289b7137a331c4bc89db0b92197c02c4cf799ee44927f3c04f001e00440068a529fbb13947ecc5090a16153c2624fc1833a321a7dac04304c93e3602182629f0f0b3c6f54f2b821e18326f5c04f1bd53b864738f2a9d931dc47704e998b2e3b224a2c5a71289378e17a8de29c430db474c4ca38f92328a574c8af1c4120fe1888ae88ec7) (ReplayFast.packedGroup 6 0x137c3b2835724f7229448c5279845249de226835ca4eb20e441d90ee9b07226c6c152739bb649b41c98305114a0d841af844f1a5a49be41c8d1e9fa724c45ee4fa39f4616c43094ddba4da0e4c18288a9115622945ec8fd3020e11342278e0524de376a938c4d70c1549be45488ab17b21b0c313860b0af20efa6edc8a911562f649368393060a22947e9844f089a38143618d9d8c4e3f820b0d26d07260c1445488ab114a03fc1b0835f089e34b40b08bd90b661b0c3098579122d05864528393060a03fc1b0835f24da113c696844d019a004c6ce8221107205844478885245e2b220b0c8a507260c1407f836106be113c69688390442033400980b7122e113c35f8ddb02c2016c0b881fd066949b645488a711562f845ff8cbf044e49b401d85b3202549b645388a917fe22ac5f08107114a13849374d9d87260c1445488a7115622946ce8be117fe3f4c65f81070452089c222859924da2944937c5b1189949b665f8393060a3f4c22282290b32041c2d98c4c9b3b0e4c18284471b3a0d7c7e9810317b249ae1148deb10723d22934c447124146f635691bca4cf208c1708866a4cb22748e14f1f8ed63c7a931c59511623a9a0e8c7b90f6a074414252618f0a40da92fc0d70671184611088c306c1182e30586109ad718c418288c5197e041c7e98e8b1ad634b2320c6630c814976202840300c130ae32b865502aa148c0304a2d945a26143798c2aa4b72b04717525987fe3cea92bc8a9115a2e5292ad25316860dd459f525387160dec5c550f18dca43c436d525191ca238c5d252439a82226492188ff11fa1a3c7bf524f853e0a22926c1ad089e040c0d1524b83d61cea924c6891b2d491e0f48336a48b240447e92438fea3dfa920cac50dd2342290dc1f10e79354e2d38d5324362f826a9c5a71aa62f7c2d685ab14b649044968bdd246f222c91b882d1056389400752418b4e354c91fcbdf247b24bc5da523b808a141213fc27f001d354e2d388851aa636ac5da893117ba1f7c5484d538b4e22145ed8d5317ba3504343921991fa335c851c1770c5648626a9c5a724362f842d48bd51aa62e8c47385ad0b56296c449888b0b2622144478931176a1a1c47e89011ec61efc2058c5316f234042a982f717ae1bac3ba92372472246c2bd86b7001e3e3c83f81d517b21c6c45490a2a473119c48a86e0a46f222c1df891903421ad421f800ea46b222c48c5227912622140f6840d0679354e2d38885244e2f74498892d176a354c5ef52278b4e486c5f085ad0b56296c4458885246a489c5ef52359d7e24bc5da84371232246c41586b7001d48ce1e9819902bd48c61fa83f300c148be3bf8d80a45b2414915c40107fe0182914c51312b1489e8798d41244b0ffc6d24e5d866e397419e5223930648864d4831ca43f10c41ae521d96c20e245da521b8b4e248c494892b17be2f7465b8bb4a4331a1c88052179232246c165857b0019485641088230019484e2c886250c1e142c0808044a423223c4448c30962b033c58a520fa41a2d943b98beea41b1dac3bc8b66a2df2fd43bc8b6c809f013c8b75111809e444288bc04f222d44c60279130a297013c8a55107809e441a879c04f21e544ce0279132923f013c48f4007809e001a7c4c04f1f113dfe0278f7e9edf013c7b74f3d809e3cf2680c04f1a013b8e0278ee29daf013c76b4dab809e36aa840c04f2101449e02791269acf013c6b34ecf809e3b3a766c04f1d9936460278d908b33013c2cc4e2d809e38b2711c04f1c4537f60278dfc9ba3013c6e84dbd809e36f2007c04f001d0036027800c8023013c0084fa3809e3e8a6d2c04f1b491ffe02787fe9da7013c7694d9b809e366a6a7c04f1a9d36560278d949b2f013c6cb4ea9809e3aa26a0c04f1a8133ee0278cfa99af013c66b4cb7809e32da64ac04f1929369e0278da698a7013c6294c51809e3142627c04f189d324e0278c929883013c6204045809e0112643c04f190d018602780609877013c61d4ab9809e2ae2558c04f1561482e3b581e319360a6418e52098f06209c903c4d90ebd4816374876b0e31480e3ef87b88cff013c33f867b00c148062d386230bcd47fe45088930b5616b419d81e900711c8e3758722a3fb0e647e951fb85560cf28fcc9191f0e0d928fbc5570ab217a28fac04f03ee227c87a873b0aae44c28f9c8891116470a8f8c8b71cce31ec1a251ef809e1ac46828def0896321c72c861123db16cc088513b809e44ea8f5c2a902fe104a8f4c2ad05560cd257ec0d7073a2bf28f3c04f15721eda8f2c6090c2618a408851e3809e10041ff83c300c2313c2918658a077013c008903a9f83013c46183610ec23f043ae51e18aea16bc32e8b0d0caa05cc89751df925a24bc5df4f439d6218342d385b301c13ac60528110939306847a1445b9d6240f2149c36b041e22dc3b686e903c21c7450e8a27145230fc4cc89b3011a1d2c1a18347030a08fc18e83210aca062c149845b02d2258c4e451dd911a22443b08d1923b70b3c11551d9809e1a143448060a3af475c60588d917d9475e46a88df17d5475660388d51811474e3dd87b505960a128e8c04f001e00340088a16a39b1ed48e687b8a39f222448887b4a39b1c2c8e5c2c90509437602790dd11f947264958bbca38f24ac5cf51c5809e1fbc7748d66a387013c26090310e6a)) (q (ReplayFast.packedGroup 6 0x1fbc6e28bf688bf229c4548bff11562f8480988ab114e2f8403788a917fe0584452845e90df40541b0810d14a11b26629890288bf136c65c8e6b021e043435790ef25023ee406f8229087232cc3b0876500b605d423e878322d101be45388a917fe22ac5f088a500de2dbc110845f196632e408692808b333f0458e445f914e22a45ff806f16de08844668161170e22ac5f08873114a21bc5e98123202a0d4c528810d016e46ec3088141083206641cc839516aa2f0c81980c51262302422f8883220e2ec41ec8a1288bf1e1473b8d6900190d4e45388a917fe08844558be1114a1c1c6594123914e22a45ff822111562f844528705196501be46688cb119205844538b8711522ffc4558be1114a08d436480e9020e043c086928116aa0114655820506ae0d4c11482271bd61664528806f17ee12d425181230aea225c3ad8c0b0efa07164968c08824708d4453816111522ffc3bf8fd680df120c57d8b37156e21cc43881e1024634944d5871d0e36370c18e8321094a150c5e988ef053205a405d84a312ae302c2938935113230140e2806f04da2ec2091c977132608fc16a8cfd17a6031409181a508be11fc5e14cfd9cd618842b68da29957229c4558be10d9204344548bff2502043c6558c092542409a655c8a711562f84364810716aa04344548bff2502043c4648161170e24b46058e3b17a632ac5fb8cd9180a136c9518a829957229c4548bff11562f8445284db195533663e08dc68d93229c4548bff11562f8445286c9202a138466c46c9846a229c4548bff11562f840b088a50d924a6495283ab06c208a41138f6f19fa2942952c8a711522ffc4558be1114a4a94113870714c610ec21c800f09c64aac30952a5914e1b244548bff11562f844528a5109c2184c95c88ab114e2f8421d84390d5e004294cc8a711522ffc455901317c11b2645388a917fe22ac5f080b72026004c11a88a711522ffc4558be102c2229436492a52376066421c85d9801a4a6435785d8a54b229445388ab17c222a45ff92a509b6184a952c22900263dba524c88312011b261d5835f06c206641148f6f251d058645488a7115629245f08bff09b6229c52488ab17c24a940b088a917fe0c1445286c9254e294495b91baa54f292445388a917fe22ac5f086c902c2229438292bb033e4a9c35790eea54f2ffc1828229254d4aee45388a914922ffc4558be1254a1b240b08305114a4ae61b292b784523dba364c8a7149222ac5f0816103421b2495ac6af1a591b264538a4902c24a9495988a917fe22ac5f08305114a1d94441888f0e0a2944086860f06c20e3c5e18931181240cc3649244a56706842bd82d1256300340088a50a557489c3b252a5914e29244558be111522ffc383822702c20c1445284db13ae1d943c18c09244e0d741c789311785489e2bd81a105a2003a3abc4a51c1d176608685b30c25058645288a7149222ac5f088a917fe1d5c952889b02c24ac4955888f0b6616c4528822713ae1d942ec8f6311fa2f0c427929c8bb32f8495292ab0b6616c452885d90d1a366c07092268bb3226c1828d531c62369430985d9081a0d4419c52ad88764ab2958c8ab1492229c5f088a909b62ffa957c65f11f94ab66968305071e10e48778360a54b0c146059033125a0e3c21d843918124a94954c4e3001e4a62952d2a50c260d842d985b1044e2942952c10d06ae4a8494087648eaf229c4548a4917fe22ac5f088a50eae4a9495492ab8c4a1822954c10d2502043c18285b114a2089c953c35d0eca0e3c950929ea54b298c3098cf18b6616c45284757860a13849528cf106ca298c3ab8a510b66225444d9032a54b138c182810f021a43bc3029281045222541ae889b071e40ca951c833106243ba950c827105243ba94fcbc3253b24c4604529b90d6218c15382eca52b1b14087844f00f6298c3ac8fa30c2616cc03a4a499492113c4528dd8a4df24b45ee526b904a24726edc30507223b1a524c8a911562294935844d14922f649378a5a949349ac2268ddb1a7e058445286b114924a3494c8fa30c2616cc52b929525331384271800d00794a567d18613111e16cc56a882520094a361138707001e20e47ad4a498d6222a44528bbb1c0a4a543098a49110a16cc4978bfd122e15bc94692271b361b84480929782ee06e294ac6b1114a321c48b4a499f46184c2d98a4894b70044006800f14b54a4e18283910c2149ae6ed8305115222ac452836524d634145ec5291925e2ff2947c2290b32184a944c77b16cd49f60be82ab0ab201826edcddb021a1ac493e92891bdd4a368db86e30dc2187c945c17d01c14a26416882b1e794a1e022850aa4fb49f46ed88a9250e2fea178c26304c20a8c17852879152341421e893117754a164968bfca1c70c141c890e2a4fb376c08688a524ea49f4940876509c6181c877844d12394a0e03084c30bc14a063838705007149f693a8ddb021a0d5c1148f3d0d8624726bfcd7f01c2016c0fe527b8eba08a46c04ddb9bb649ec226927ca4f722ac4548bd924ea49ea93ec6b521dd49e615182eea4e710f448e526d8f0e1d7a6edc8a5115622a45ec9275122d058618288a5072649b40b08ddb24e6040c93a92791e7a49f403c82270e0e1d942bb8916a4ff18b48ec85e4a4fb49cc0818161114a0c141c9926d1bb649e479e92750e0a) (ReplayFast.packedGroup 6 0x34b4189801320662c94072933903a6080c12c933f023204ec878533f8b5e196c99dc3c312054ce6441888f120a4c161e1865aa5eb4bd432c815925cf003c21984492065416e982933a9983005c0098cc1111e1c942628dc100ba416c32a4cc1a60613ec27e8cc10e5e4ce4756933d25ce003a99ec2d105921eda99cd333267206840078d2d0592074c449865b02da1b9299cc65902a2003c69682c903a6224c32a4cc1a60613ec2758017094a13146e0933500ba4ccc009800f02ba0b4432c87b52672196c442888b0b5e392c47e8e4305860b440ea84190ece4cf481988690872330299ecf6b26774c4c6054f9f915e22cc5ca4cc18f2207a46608edd97ea248c5fb4cc19dba1a5438e8a1d19824cec4868f9f1d6a260c4949320a677071460552d3a5a62f4a99cc01302ba4cde3558658a6674ccc99ac1a103321962999c013001e34b40ae82c90cb6224c0e95331889e1134007532f861e4c7406e81ed00c14cb60b7815c985b13f461685e4a6572fd49958c069aab0bdc6aa532b9c1e300a118c89503a622fc11853298b5e2314304532792622eca992c13b027a05d407253238de21d22990cbcf0b2a2f7298fc5af1cb14c7692e931b871e0cda98ccba30b2a2e8298ad3150cb14c5e4948c06a62b05740b684fd09f61b72980c6bf0cb13b769808edd17c14c4e46a88dd18054c464508336a61f0e74814530da17e40ca985c1ed22954c261768868a60f2fd457b8b3317fa2db45cd8b8505270bd41494edd915e3b72721ce4317e21bc45f7530591aa235c60253038d524bb2980c8b51db94bae2b492eaa5ff1aa432a52fd866e0cf41cf80e0a5f7301c4948c0aa5f32f5c5ee8e0f17b54bde97b88b9116e2f6297bcb8f116a2e5297ac6550cb222141e18904a5e710dc978d1df180e4bbe4988bc0a5db13ec975c4fd0db534c645d8d30a5d3241461b872d09894b9e35681930db94b966a99030a5c70d9c1b7836120f14b86460860ea5bf01842918dbca5bb06740cb83d4a5b7065c0568118a34722cc8d152d997fa198c5f252d780ba017c20a52d58f1241ea969c6170d4e2f82968c36700de234c819861d073a2d522ebc5b50bad4b3e2118425184d42460fb839b066932568488c94a59b083440b8748a5971acc35792b1801e4ac2964c54f0aaa1b92816c6f120594b1e16f92c5887211fa961c2eb0f0a098a94ec89b11fa4a7448052c1881a1fdc79c512b91360c1c8954ff98b523fe4756865aa57f19f42d4889d1d9a32a43f28d0102e205ec7fc865b1d5a17a295ec931125a2f0c6ca8c0aa53b3d8c7bf8bc30fea4a7295dc86910c60afc14d878b05d9497e030925d24bd4ae60f49194a56f155492e4d858b223612959cb3f0c362e3a955c78b23e94a9e0218631027d495e31591c2a1330c0c4c150239106224419d45d98df6086c2ec4edf8e0620bc69746239aa6188c8bc48ad83e60cd2453c6b1123901be456806f1dbe22944538b9d24ae408c84c5299925a2e6a900c8a12401408e456806f204624c45cc520181b6480294ac93117154a4637d87810eb93f0e0a18fc2a4db136c9365099a1322e2a811c8a7115a01bc5ce925711523b7a6e4c2cd0455232e4508dc891571b143618dea91531ac4742406f9156229403788a91196408a917c6fb245d4a36188830f0055470e44e86fb0efe470a811d023107220ec52d844f1bb1408e48c8917089a113c35a8a5a919722a403788a51195048e48e812306ca4a5494748cb8d6234cc6c4891b1bde408c226844f104a4a3400688ca91534a4445488ab17b201bc4528d051b1211345dd929912622fea952c1070c4e182c6828def089e321a94cc91b18fe113c702529180de22a445586b117b1484e083839706b5481e4168918a37718848c85023889a113c00840df8bce2bc406f500f843a0d6a7dcc78709aa30ca6e3c787119937165c1892d1709370e4988b8299fb24bc5dd4cf185be096a66cc447123532ae9488bba983b004426e8fa29493408c2e548cd9072481a465d0051bfd2326412900e8c0b138401e4123821e49d2037c8a711562f844548bff09b622ac4538be1024622a45ff806f19e2089c44988a506ca223c3b2887302c318943054123914e22a45ff88ab17c201bc67882270b4e2f4c4478161170e2294083810f0c0a2d543b0876502461d9c9518c09180a32cc3bf8b6f19b22fda439d227256521c67c3876090df1bec60e45d98f021d8222fc8971815048e3838765104e20a400740e389c21d92037c8a711522ffc4558be102c22294037845f024630244988bc301c6004c086831120260d4c073805b02ea05ec43782ef08fa10ec2ec486f862208a421c91ba8247117c03788a711522ffc4558be102c2048c819886f01c7404c071486f914a0434188835309b61e0c9094353872a1842091c8a708be01bc0b088a917fe22ac5f0812302fa0d4a091c8a708be01bc05c88cd119205845c388a917fe22ac5f0812316de232c481817b06a7404c0734123914e117c03788a917fe22ac5f08161114a08843c28123202a0d4c528886f23760e64073817502f6240c4388a490eb921c6959915888bf01bc05c88cd119205844538b8711562f84439887108be2f0c81989311132302430f8687220e17845d884a507b20c7c4d78c6b1426240c3df87ef0e322fda509cea911f9232e43988710f7e))))) (q (q (q (ReplayFast.packedGroup 6 0x39c9a4c67725f54c7623586e2a5eb0c1498e51cd8c3a185c5a340e78cee039a2edcfad11a5039e33c92f5239a039c2db80e103124bc2073c5db265a1974756857500fe11443718917036e11ac233888d066e039a97ad31f239a01bc20c86e325e211ac0db8467066a4bd45e88bdf17362e148088b52a5eb24b45e78b511eca2e0a975c2fd1d91473621e92f0a0d70e4c9bd4d7984f2003c3858d78a08f06740cc8075062202da73ad25d067130de1c783388797096433983ca982f01fc22b464f861e0c4403c45db80fa0664756865c8797096433b83ca88a724a44958bbe879709646d084fb1b820f2c22985d783424bac9c8445384b237046d085b5002a0f1e1e3865c879700541e385b50d5619721e3c1730332057212ccc170bb6114c3928259208e0ffc20083c100c215243dd425984b24e4c229425988a61c9439685db182e096448a891307961edc32783c71ce909662ed8437182e114c12c85d71612294c3c491de962b44ec19e44538bb6114c2d48b15186e0ffc20083c320d6018258acd8b08a64bb458a92f526ad362e35592ec962b114c2d485db182e0964219933d1b16220c27e84fb162a179406990f09b7f13ec36d43cb8f6a1ee444783cb0cb5362e1688c2300ed176e60b85db0e4a4cf412c8d8b03423a1c008800d0f1200644968ca91fcd362e60b85db0e4a4cf412c85d70f1236fc6c58ca92229362e2db8d8b001936fe0cc80750b6e195a2edcc1704b247349998dbf04b2305c8e692f50bb64d242d486550a524d529b5c92325614d266df8259182e473497a93570bb736fc12c8c17239a4bd42d48c39001a4d242ed86ab0cae057427d935b82da1b729a4c259182e473497a86ab268b16a432b932d09fa17926dfc259182e473497a85a9267a220c27e84fb0bca4cb46df86ab11fa4bae16182d1269147366e0933525d64d149ac86551d0e15ec2df805f23994d166e08add0022196c262888f00be474a975c2d11f4a473260bcc171952096460b872f25d64d149c3935b26ae2c249b59362a6ff4d5c9b1cb0926fd4d6e21b935aa68b01fc16482c3268a3ab4231865b00ee0f0c0aa84b92715118e2db8462a6b74e1c224935b0d7e4d8a9adc449270e2c249be935aa5d7305c65492eaa73b0294307539ba17e01829cccc0317362ff47e78b6ca7271e2497d51579752455c5ad52eba5d64e4c97d539794b6185c52c5395908637ca9c9c789182d4e463548010a71f1df497d537fa6fa195298ac56f0dc14bae60b8259270e1c94396931526fe244c32a92eb1d593e465c78f9116c14e3692e833ca62b16dc9be86ab26294dfe355937ea7170abc0305389a6322e8c7b08b40a70f01f47569334a70b0bdc1ec83b6a70701fc228537f912a195c32a80b326f9305e12c84530b524bd460b8ff902b60f0c61b937d0caa4dfc219843726ad4dfe2298c1704b23fe40ad937d078630dc9bf9032a703204c486537f8b5233029becead092a01e260bc453182e4cce44c88fc982f305c99992faa6f70c1419d5161a2c22dca9bcc61f26e94d964948baca667114c97a8c1726ca4ccc22b4a6998062e6c5c28bdf17fa2d4c4098e2114d224329bbcb9d06de2e1a9b2d365182e114c97a843926ae436c2295375918a183471890ef021a137401e53738d9e21a29b8c0ad02254d9660b9032a60b300c4098bfc982f1aac60b4c2d873e0ce260bc4531ff2066499685a90caa3ab42ba8c2c88a7114c6e08c1711fa240c4429304982f305c229825926c94dbe0068018a6cb4d946e0933526db4d5c6e08b090caa4dae2da936994a6248c5285367801a45d29b2cdc1266a10dc9add35b26c737fc9b0c92f1fcd4d7e1078c48982f114c6e08259086611249a2865b0786240c8194c0f981e305a9a8cbb306ea2e32229c25926a2114a9aec3051b054cde44288fc88a7370499a933708ae114c9ae8add26b24bfa9aec4fb1b82196c44588930b6a16dc01c803b09fa4d041b053379b824d6c56e9336a6b71afc32a93598b6a16dc03c4add8022003456e84c4a6af1aa49aad2b112463f9a9a8c4fb09fa4d449aa890308ce1b929aac07b1b8209649a2865b18e24d429a9d35311c223745d55353976223946024c7191fa240c44d8ecb02e231c426253519b8209649a2865526664d3e35592faa65b029c996534d9f022ebc4728c02a6970bf42ca8ec8a68b16d42db8076a68311ac372533385a20b0c27d8868a6073dcc60552e78a9e21a227fc05d00be104a12cd30309fe4bd4007934104b13e7e7cf8b9d116e2ffa12cc25909fe3fe41e18c3726064bd49734259a60613fc97a800f05920b4469685a904b21c0439787b7268a3ab47fc8655266605c461b800f05a20b0c35586cf269321a497dd2fb038b248c0e252f5834206646df4259a68213fc03d82cd059213f49a2801325ea0b0c2d48ff902ba4cb40b8816d00b6179483688a1040609642409032a68f06d403053458b52004c7fc932d0bca220c44381d2a67f1f0c99f8bf4a6870b0c1688868a5eb4bd49a0c70b26794bd698184ff0b523ab4660c6ab0ca913fe9818cc109fe1c0439792f52682003c0ac81a10cb23ab414187b70efe1e24422534186260b3499cc27d03a54bd6224844b001d13fe6609303002e13146e0805d00be153c27e84ff26724bd299fcc030f82301a99cc1a1001e110c224843304fa) (q (ReplayFast.packedGroup 6 0x4bfe1528414a42b14a497f42b9a39a2f1430d8b4484e30eec1db82b904e13d8646d93549be71aac6f986549e97207c48e4a8d9f962a3279ec1711e953bbe4978dfe9d1b2e8c5c78bb508363e42543c17b150d37ce75692150d7e24720a0cbbf08362e62059c14101664eec99b4ad59be6392c56a40b382824eec059905326663702638c5951ec125969c48b88816702cc0a093bb2666259256ec0a5007125969dd84c51b82017402f865b02ba004c4b291d2816705049dd80b301ce1d9c9e986ab0d521a9c756806f0cb64ccc26284fb1dde2b7402e84fd0f223a3447e888111363cf411b86e518e206dc660d3af263d2b763b384c509f63bbc56e805d09fa1e1c89788fd11364f243728c71036e01bc7d5931e828333049a2888f0b5216dc6d084c509f6370402e805f09fa1ed43dd91d327ca1ab40a053e787360cea9f2c15d04fe15ec32c5345816633049a292faa7bf1ed416587baa75f0dbc1c38b3ea68b4ebc3558c390caa195c27e84fb0a46370436e818f02da4d149da806111064f7a890c00d1fce003c89092b09a172f7c5e88b851a162d4a9f1c1e703a54f861b3847ea7bf20dc9eec2750f6d33060598cc10b52368426284fb1b82017427e85b7269e0502660ccc10bba4f7279ecf3d043a0d741b2839926e117762ee8da0a7bb02cc66080e727ba4bea9e4c88711024f229eec88127b71aac49092150ca933060598cc125f54e5e0f99310924b24945cc4cc1a75e33043559396a60720ec7a452158aea3ab2660cda11b823302059c0b326064eec90a888500e1485698193bb01664f6c4418899098a370402e86550cb6414c3da92151ee94f6e0599303277601c29ebcb9f08422e229a3c81f18c623f2981d3af26064d1c27e93d1835e44029dbc92317614d561ef83baa68f4ecc0599347104620849aa5347816613ec27e9303276e12f488090bf268d4f3630780a51b5d4f16385827f0f6d4ede2628dc100be1ed43dc870b276e0a1213cc70b04f21eea981d3b32065460632a93d50cb5455e20d8b9a8beb3ad48c040b381ce12943b393b30166221444588930b5216bc2db8da1098a13ec6e084fd0f061e3c47e805d0282455c98185f4a2af4f3435686a91c9201bc819839727a139261af835d0072088c87741418cb205740c786dc81674ecc07384a50ece4f149dd93d30d2a13f427d87830f1e01bc9eb84c51b82017432d8f75225e05040cd80b30d4e1b9447e890318e206dc239888111360f5c238886906be20249ed809b26a63eac7248a2b14da455c469890d239a4f062138b8c9c9334944d589c327823a947248b9303c22d629edcbff16de2e7496993d986f233529ebcff920da4f560cd932ca7a719546e08899272d4f169d98767278a13f427d87830f1e4f52981c06f27a517d6721806f26a62fdc5d88be118164c0c7bc8bff16de2e7417e8a1d041e0de48758a29187e17d43a553d58d4e01bc9d793cd27a740cc37281b727a3248c5b68bdf279f2d4c1c68f18a79b2f845ff8b6f20661b940db8b55071a186c66a4a1f943e24329e5c37911a54f2611483649e7b003479e8deb06c94f1e5d7842717354f169d792eca7873e644694f1b80de2e7478d8b54a7832e9c5d591610dd61c729dfc88b22a14ef60f08b84a77719f46d053b389fa13ec9d953b9905a4ede1718868a76b00340ae53b38d561b6c9d7c6731b414e5e32a934500fa3ab29a4c41b1771203e9a4880f101a2fe29a4cbfb102630028e7c6a90af90f1e18391ce84b30b2416182ae81cf096433b80e7078e4bcc97d517b918218221e3c2590ce60f1a2ebc30d22f50f2613d87ba878f0f1c33b8258878f1e0c07383c7092a124c27d934900de1e3c27e84970b6a1d9c2eb865d07924234819843103123e649cb8923263e2f429cbcbd3263f473446943c987922254819843103124c7c46345d781ce0f1c24a849309f6175c9a4c4490896004435f882b0af90f1e12c8673078d40368068bd6a63f384430551cf862607fa6bcc6bb1af2321c6f7505f97be2e145cd8e2116a535e635d931e962b0c1c58a43c784b236843c483c72691193e0ce90ee8c97313c1e5c3ff1d990f1e12c8da10f121e343bf84fb0e5e1cb427e80e70ece0f1c2aa86ab0cee111c97b84370796477c5e88bdf0c2e46c21e5c437088e0c1c89d914b067a0ea409986e2878f1aec9d640e784b2039c1e583178f124d22073c0e707961c9412c83170c8e24543da431781ce0f2c39787250e5a09642aa8767275a0f1c33c86730cee018427e84fb0f1a1e2418b85b70c961eec13c9114862f01bc030933d275e193c683933d083211446bc8189062e22548e785291c3641e452d800d1496404452c464fa67a113c45f905f1af222543278311272d4ebe9d78d0708a2062492e931d066e0cd418580e09a0f064c3714317862e3a34683800c839f1c9439688bb0f02315c41784eb039e1d921e3c5b5078d417e227843d117e2254327831120be40ec9d8c38911a54ebe45f8e88878f005429583c6a75b13f4275931ea7572dbc5c3906916a94ea633c806081cf039c12c83cb0f121aac9a453a797a216545ef53a5911a0c241858daea7470cf419b839301c14e866e78b84a73f05f40bf833c982f01f460b539187224dea9c5cba301e22d029c3d25d2121039e12c867307961cbc39682590ece13f427584fb0f12) (ReplayFast.packedGroup 6 0x1aa423e82e30021175e0e784950b6a196c0aa85d712060ffc762c4b100c1114e229929e98b72ddc0f08b5e8baf073c24a85b50cb6055482983c79d8a1aac258934f26ae40cc17185d701ce01849188c5b0f1e0f1a762c6ab0e5e12e40308c5ba0664d5c9188c5a9c930b041574df3a2760f321e3c3c70799316e1399354982b31c45a14653982a19461ba837916b9175e13982cb25ce0182231c5b520a63b149ef8010839f194405980e7039e118c2eb8653185644841f992f08ca74d3c65488fd1dd6220c54545d792064bec3299151123a195444687b30799118e0e786510166039c62d84630cae30ac89083c507e6175c819446381ce02cc32881cf18b637cc7248eeb08c6196c8298a8b00ee0f1444187b911fa207c9ab4eeb8a9237047c492310d5640ca724c0e7016619440e78c5b0e4a32a43558a8b206615249184c5b9906240c3298b091856294c13d89230bae2942329cc830ca6118c829807726f9194e6418653079e0f4418a82810f6601d462d93569be73914329884499070c4c7834a8b8cb60f143dd484586263c2a2ebc81f223a24820e7c651016611d442285d706262a2c9768ff720a6073c48188fd07fe0fdc44184fb0f1e080ca00807f0af64c220e7c0b30ca24bb47fb865b02aa414c54581cf1906175c1898845075a11d407390330d521a9c007827d05c60f341f980610a9e21a47c3878f2066004c2528767040613f488084bd03a611c40db88891c920ae498389231e352a2e64180b30bae0c4c42281cf0ca2039c3c8883d09f64bec48188fd07fe3e244418df31b824e24354865b001e0f1410b82d304aa074a2ebc65101664d8c7fb846320a601dc2eb8a5126ae24ac48183f714ad211665481cf0e5a1c943978a8b108a1e2c77580b30ca20c4c44a80e7222a3fdc32d90531dda09dc1e682a527e6231c9b492e98ada15ec4344eed82aa0c4c030854f1dd944561898df304ee0f341f990329dd702cc32886ab062619546f98ead04ee01fc11848458e5a320c4224df38caa195c2a4815500c1320e32880e71be52a2e32880b326c63fdc231905300ee1aac65493568ea300e401d836706de0d6c52a45d78ca24fec05941cf8166039c6418eeb22da1e0c0e783130506003c0ac83d4839f320c2eb81cf0e06194405980e7222a2a2c3818881111a1d4448292590f6a10042a4806095172a2c18a8463112a22646e051218ca202cc32a8c2b0a920ffc974511599064bec2ebc0e722b5073e6548651190602cc8b687030e5a175c0e7938e99071e0c6414f8991323e22641c6510166039c6418ff902b644548908a8aa45b15dc2bd8764a2430c4c7fc8155097a018413b83cd07fe4bea88ac8bb27b5320e3bf8651016611d42628dc100be1e1c23190530caa080c3558a8b0d520c4c3839339044b0894007484591fa4bea3b1cde314a9194644288fd016619443b193b30b52131402f84750f1e080c27e8dc109f621149ff8c829b7f4ef45b64c839126223c9f79400908b16a42db807700ea4db23b1cc830b5219442758dc109f616dc44780b301ce1e449df93ad108a20f49ff91cf22421d8c13e821704aa0b4a641c88511fa1e0c97d80e727f9194627e86508ec7224c44787628ca3221405984bf245a1e242db9115112602cc0738dbf0d521ab43288c83001d3c2e14183d488eb02cc073830708ea22849bf85550bbe19fc89d8f0b1629501e18383f1261d4dfe27e937ea80b2ee43e28bbca807130c58a537f81ce02cc23a8b25114216a42f280dd060e13ec25e93f9227601841e68e6f04f609cc13b815926fd4fee3559362a6fb1aac9ab44758166039c23a85551b4244ec3c48e6f02b619dc9be447589fa11d2776c6a928011d8e0078217267111d69fd8475098a017c02e80b3164a13ec073876308c60c1ca0193f920660fc41e68eed00ee0a1a776c30707e20f349ff84630e0e3c4c0e493390bee1aa477654038166039c3c18b2522b64beaa00c00f26723e3c1608868a6d3003c111933888eb4fec262805f01662c9427d80e728021e3c9fc8475060e07f40e483cd07e240ca23ac0b301ce1d8c592846327f61314a0084fb27f24da402e8307280644041f881b725da0f3407086a9066a11d443482cb108d500e9fc9032a6d339149b4540181662c9427d93f925f54ffe0ac86ad0cb14ce699c800ea7fb22ec8a853fb8f124fea2fbc30707e225ac2fb52df903e4b7a9fdc0b3164a039c3b1846326f9211672280790f6a4f7c42253f98d561b6a9bec72f0e5a12fc89d8b151cde0554070896b25e11d8e18385491b8244ec396872f079a39bc58a815b0ec609ec13b937c85272b4c5878ba716b62ea41498b88a75b01dc03c80752241433e114835c9b1707848678ac48167362c33b80b3275a4e4a9fbc89327494f0e15c88d29d87083c76153ad9b1613f405980e70ece1aac9d684fb0f1a1e249e153f5820643ba9e1c06f0ce61aac48d88bf25e2062415c93c29b1702cc39688fd1b154a36461928d11294fce2d786a70ca94fc65e0838916d94fbe35486daa7db0d740968364a7d718b48bc53e99bd643bc1ad53e5867611bc19e53d3815a00e280ed01d1761407e80f8bd2a7931b4c23e4d8b81661e246c553898d5a19640c786e09d8b14a4762535585b60aba9a2c0390076002a99bcb8707022f0a98fc30507220cda6c5cd8b25f5))) (q (q (ReplayFast.packedGroup 6 0x1d9c3c785910a0250b436d81b7035e1fd430a862512064dc4238846706be46c2a27c7f70812240a701c647284615744958bbb0ece1e3c2c88fad1c061b6a99cc5910a021b6c0c7863103713e962c780b30ab621a49a1851b108d191e3c7892317fa40cc2ae876716da164428086db036e1854a27455d8cee1574323892300de1d9c8198bd10d4e19e435486ad0cea4d5436682e917be3f9c30b878f28aa3e9420f843926713e966cb88231f495156918843308f9170e69289ab0b86281aa29c01301c151461cd81f304b5157633b878f12461d9c5b6903317fa2f442ae86150c62513e5a9838d19a915762c88bfd0f1e2db43b3818916a60e342ae544d8c2a1782a24c5a928914d164628395160a20fc9a2544b97460bdc5bc544991321782582c30f160950a69189428a88f0bac1cd925d08f1206e2c7881aa8731f8ca1c544591420fe40f98307066d510e5c083df175551061d0943f836e1202a1ec7090a562b02a1dc1770dc150e61fc82e704f607cc157543791363dfc4805435a1e605544428656a86722648384dd18e160c4c6e85369862a4da20e1c8c5038540ee006903aa8630764123542f90460b8c219919b08f950a61e783cd02aa50aa40dc7e1016650a2106c20d10360232a16c061036a4d5aa15c27b00c150a63f085230cea156aa13c03500661d2aa12c7df0cee164403889030a021b6c44281770c62195c32a818f0a46314c0dc50c58b5218ac8624b29853a2ca2a11c89b0cee4912041c557010550860db8d84a83f0fdc481541d8c62506e0c7816d037150662c886250db5505e17a8a06a82b272c317904ea827278425654118ce6436aa07c1e10e455036956835ea8170e241c58b3aa7274e4c6ca93a308a53ace03e86ad1d6550261c48bbca7471fbc9d154018d2a39a29ffc0ff00714ff606b8334a7f71bcc3a353ef8c2613d430653db82e619729e1c18916a94efe1ef82f707694ef61c2838d16790ad610682b4883f2db45d78bfd083e2e6c9e38a3306f2083c4df8fa69dcf106477353bb96b60de45c447298e52020a9d9d2311a854ec61f982a10799350e1868d4285a720b417182d2a75b1afc63f53a9905621a295ed2bd18114e8e33b8ca8a71f1114221800ea6ff225c88344fd860e056c27e8b08a6db16d432b865502aa147c030536982b62c249b1d0f926a94d5e9aa85018dc2140436f525f873a497a896c30d22590c9e41183269deb4cf477a53558cea4ea2986c6270311435699e90d4a31346240fd50d590464352973c52910421ed2897c4330bad431633985e09cfb2db41c68b529b83258c4d082d892bb384c5aa472d90263a02325c1d705f208244ae45bf8a4a004227ec65d0a9644ec275ce6f07a60b24143441f92464e6216ec9231709039e37f8701007102ce04182dd01ce02cc45d891a839f16d400881590cb902ce0e7867701061e0c97d4083839e19dc97380b3039e155426285b5002a13f427d8dc105ba197433c841f01ce073c2aa92e7016613142da82dd01063414037867900c2370432e84fd09f61d9c0ac84eb0f224bc4918818905ca11e415c8e1889d74c24008882d1239020e0e7855525ce02cc26285b505ba19e46e0865d002a13f427d8083083f05740c786e281074bec04181cf0aaa4b9c16e867900c213f427d80e70ece40cc918818905d20ae47ba84788107073c2aa92e7016616fc6e084c505ba13f427d84eb211a020c30585b50cba38440c4903287970f2c11640b3839e19dc0594317883e4072145c6790dae431403040b3862e02cc24a85b5002a0b740e7855501ce19740b9815d00c201f403d818f0516192c3968c47053e0a6c397c47d25e11cb6420891c8c970c5c059849505ba0a2c03785b50cba00540e7817302ba063c07387670f16246c48e88bf10aa215c37186152672192a36acb6117b22f6c5c7820f2645192e037864b125e4ec45b6464b97161944469428ba5f60c5c05984950b6a0b7432e8015039e05cc0ae818f25ce15540308493002e1cbc392872d01ce1d9c1458c23188e215c14f847d20650a2e037865d02e605740c7807b00fa1554030828b108e192c81982e908fe0abc1b3925d1cf9192e2aa817300c244bc30586d526190c5e18b872d0c96073a23ac06f1822234a18bc3170f120b740e7855501ce13f427d84b50f1a11d497892310cf201848a98d8903120f341d3829b08f10c5e18b81cea6931b6423e4df3962a0c1c14e8df2a2af455c5d753399c3211fa984c82b12394c1e378874a9dd700f401c860a9c930a7c3dd48a3a4620f42322c2cb058e24da003c89b000d0f2e1638e4885bb073c33b82dc878f0c149d142dda69e1a9c355806f039e155433c80610d9a1b2c1e591210d5a4b9c24b8017002a1914073876705ba21a44149307078e40cc775847f24ba0d9c4518e7d9cfa0e5c9e14e7d918e39f21e3c1cf079619e435683c6a60f12d41e552e78ce6073a1e5c1cf01664b9c9dd8c4f0e5a0f2a973c5550ce613143c4934ea53f0c4c13b83d4a2431aa43568010a22b06dc5aa5051979e2f745cc8de316a13fde1e682bf08f1175e171847c839f073c24a85b50bae19527bac3671e1701bc46945d7839e12542da80150bae3c2c32d9053153e240a785d34f0bae073c24a85b5002a039c32d90531eea2a7c355816d1dd640ca783d349174d3bb646190509dd7) (ReplayFast.packedGroup 6 0x512441a8837276a195c32c9483910a1eac47e54498cee245c1df88811d9d5056a0a9448a903106c892547f96fa1ba45bf547d9bfe106c83c547b977e0f645c15479a3c2411468254778af215d42518078a8eb01f403d8840a6b720d42948ac126aa4d6aa39d355237a1952a38c6f1247147862bc91e09eef1bc47bb4ac18a522b02a37c16d10b9518e3398ce125da14040c79462a5a322fc48d82d125a14fa69f48103060a252aa36c39b03d20cd273ac39b1ce951ae9909425173151a621f84411fcd519e1728476a6b7161403e857d2602217427a935aa8cb22f48dd54638b5219cc670862b265a178aa30cbd117be377c5c2545f905a10fc48e545d917e113448d545b88964da403a52e78dfa4b9aa2cc6570dc24ed60c7816d2769515e0c98450a89f146c030542d8a9619727c8cf9116c20de45c753bf91b64efa9edc529285a4f6c61c51ad903e1f7c8d68916a85b365c973523991ca373a7fcc6ab18a23fe433b888118a6245c48d858f2471509617e8a06a7df10fc90353cf870a2b329e1cbd10c2e2f7a836c00f0022290235dc6bb20d92a863e48aa0a4d322fc93453718cee4dc29d2cc7f117e4e82836c5af117a41b49f793ad123620b432753a180fa01fc415845112394dc69b888812727222c7675371a75a245c48d884f105a23f4481888511363b2c32a91af0b7e14ba994c8bf275a4ca29abc44d12314ce6891860ca65322fc48b891b105a4b462278fe6a56f1aac33c929d836a1b8291dc3a108fd48062248dd100ed426e45f909aa35b22048d68c4f11f9118e384852b08c546b602d881f111222048f3829f11fd460640f86ab0b22245c434888915c14216440888d06710b4e21f82d2985b223444080d7185941b635d8dee9e331104360891c9ca7040401c4cf19b2e1f8c33c935702da195a041c76700de4e4c041879119e2394c2298677210a4a745aa906d170e0e1c78c8be09ca733c49c980830f2201bc729506d8d4e41b2729c7671252114c842867716a23d8c5c18e531c5b22646a88e2c9ca70e1c7298bce939719f42d4890111fa0ff47bf85570a9a46044e5506d8cee16bc3128ecf0cae41b47088881110a4fba7a6cab90d062ac47a68900a35725544f0506d8d4e41b28cdcb73070e2d028cbc15b00f13eee4708fbaa10b0e840218677036e18c46c38501210a1aa4356917d258e43ba8c3c2a9054a096a7a6c88502aa3d348cb511597760e045bf50d583e60182678c08325f528563149201142a12cc9d24a15a4024fac95b930e842f085c6784671809a28543384e0b86de382a856c28303a541b636d84f126513bf61c08b3c92bb05d40bb8338883f223477e93a481071e3c041806f083e25745b7876728462e1c1c288d30cee1854969906d200722645098d4092bb1e3c4ae4e03910643524aec083083e01bc5b790330ece1a9c35486ad0b222f8495882e31c06400c31586730dca06dc4ae5003a5a6234a701c38d06f22d545ce81b708724f824aecf1916a9251e48184810362335a20fc083128e400c628889b170e32dc5e9888527262fdc5ff86e900de1d9c701942507ae0fdc9a9841f1761251ea08911501062f4c4a38bb118163dac9c98bf717fe1ba4037876712ba2e1c1ef841f85ee107c3c78b6ea1333fbc84c893492bb1e3c801935505d219d492e808317a601bc3b38b6f0b2242b48c381b712b9461e5e992d10901251ea088947222b1e3c0418bd3200601bc3b38b6f0a0216440db90ad12b9251e04190030cea4d543398bd305d248c43c79003010601bc5b78591215a251c1b3838d222a1202856c6150c3a4f0a801d033200619dc42d88fd110a195c0b893389c1b383436d5003a0663fe64fc88851c053e9618983d290b7216ca1d8cd69d5306848014ea385ea237437481e106d63f3c2e18a2a9c0719dc481885b1c06335a709c2c9079d380e33b91ad0cad373e17b8982951728d43cf494985c6208c8cd485d8caa252432c481b8172389a3b1c273079915764db83428107020c2ae86478cfa22646a0807111fa335c75481711ff2272a2aec083124601bc2ae90328bb718b4856455d8ce61d9c3c794110b2218ac5b686a70dca2f7c0db93ce883f07841c2831d135e26a46358983230e234a205cc51110a220c3ef92e71c06240c32d905315164f7c20593b48107020c323855d2846107c62882370bb6217462988f70d4e384c2c780b30ab6147c7be86ad0d521a5403787670f1e38643b18dcf16bd1d8e86586311c26163c059855b0a3e01bc3b3876310d23e9423f8f872356206a3b1c3d705c61194237800d001e292c52d93e90ec5386636881b72475384e30a82b9036e432a42ec55d0106107c03787671206217442d8cd7036a1b9424086151c31206e3c78631074d176e40d87df0d91107e32386a70106508c495806f0ece2ecc5da86170f1e176a041c6470d2a4e4c491806f0ece40cc5fe8bf517a21a9c35486ad0dd22f7c7f386170b2a0b8c70993051d021e3c2c884c716da4dc4751942d083e4e841c7925d08fe1b440db804501061412a16c61707e24e829b8c923087210cc20f4ea38ece3a8a709d0330c8e1aa449186ad1fce0b8c5e886a717be185c2ae806f1046466c49187670f1e44045b686311c262d4a8d8ca351439380e3ef85230d91191e323855d00de380ca278c51110a195c44388812846)) (q (ReplayFast.packedGroup 6 0x1ef2a5cc481058611ea492c925173552de46d88e1181552d60fb91332967099413082c10465415e37e9056a96338dc7239478a95f0d6ca56c35d29570c4408954a985fa1ca471b54a783ee2a5aa52c2e30fba208c432500f8732403aa51cbc31b9a2d52a50ce471c4150565d591d1210710fc84153f99bbe2d529f4cb551c6e2e729c2c00d0022003c52c506985ca07d47da498d87be236c17b80c51bbe41a419188ed0cd619b43d0828f04da26326c8ca3b12d9217642e8d90a6bf18c40d686de991b18c42c88c8ca68f1644431441d883a4e1297bc5910c624fe26a4c58d1a91443e06385c88fa31f440f18c9a80ab1db402a4a69a62629a2506c61714191bd637a910ea5c7438c9f44cc180de3302960d0ef25c533de17a8cf6a48b2264a0a51c58f12471257ec40515f90836457820c8ee31dc49af518f8fbe4d1a320c5970c8145de424918e9447230c5115097917a425a6d8c3fb22ed325644d92c11b364912516c897192a36c46294721917228b202ac72100a929a697b8a68941b008c506510f9172443a38bc06f0e2d43a645c90e89d4722dc75150e78de2439a808c8b920214fa61cf93e88dab4bdc36a4e5d91423972971cdeb25c5048e45f8122a3f322fc8fc445b8eda116a04dc89b0135451603791449c331b4c70c54158cfa505242dd11110b537060448dc09fef10cc7fb44eb860e13aa145c67505154a3644c928ca6eb169c9ba53798b4e4de2947c8c5251d3c7e45b8f1e98971ebc62551c5912e47128f7c8bd23dd2bf602d8afca1ef0c1c87b4d67912e359a994d32925e133ce45b8cf2841b1db410654358d0650d26f9c05f1be54d7e45b935ea59b1bc49664d6b872635aa997c8a1265d190646c8640a3bb005c8ee4dfb917637ea711c89d1c453d960378f64883f224c20f4a158b4e2852705c06f1c153db644f8f6ca40320dc900545185ca51428c7c741231d433e46190ce8c971bd4325548b8fee42fa7b0c2f71ec13b0e45b8ec29aab236c6aa524d8d6e49327d1c8bd1f45307645e8c1c919322ec4644c95912e3252618c8c11861288e3838a22a377169c8dd51b38df646ca963c395258d188e2f686229fdb189c7f652a58d624a92197c8bf065d47f646291fca3e722048f950dd91364372659c8c119653f1e4598fc6a2ef0c148bb4dfd8e1637f218bc3ad062d0dce22c83728ff3227c3fc54498e02522a9aec6ab2891272e44d89ca981f0c6460752cb871e4d72437c8c310dd46fe35892caa21701fc8df45198a72146283fc8bb20fd21ce48a8872949b0c1c5264edb831e442a301c6031db52a9624a8aa4a2230ab48884fb587423ed29e0c8bf2781527e40b82132645527622791d0a9371fbc65452e78fba4b9aa4cc54d1001524e18f92391351522689981f704ca098416f8232a63f07dc98f4e178b42385a899c1f1226538262638e0899ef03141b68cf686e751841b98b3ca9030a8c436547985fa0dcca405463905a4742a30c36906da2d0a9f0c885001a00448a6948900ba152c0ae8656a7b7029c0b780e0a7b30bcc43e8c7906714f2e2ac855110d94e26202817d2109402e5be87c117013b3615588fe8ff33b343fc8f7e90bb27e433b900b18a632042a9938910b942be85785c681530aac8f48337015203829e0c917106a4b429b8ca5f11e54dbea308b529edb1c047b6518f901e202c6025151801e4dba388cbad18021bc43884ddd86123772836cadd1591385615182a5067933c602e805f0a4619d4a39885c8e232dac5cc946b0e213356006906c87070e0c882472993b6261a328d3c11741146e03e805d0cea146c42e450181061944280946319e21944041876719aa1ca43c6918f25e23624037932922a224746828881111620dc9b88a5b1c2a3f9a9b8d473035e3ffc9adc2a3055211f270ac92d29313356041865119e2463c3c892f11b1201bc942932922a2247444588371a0a33545ee892d17bd33563b38e15125a33549a5c617179d38563b38fe717a251cc0d782e508fe0d9c70a4cd5925a524ca3981af19aa0b949f05329887e1104a34800f001a004489c518f906a4d6c8c0c889122d33c60418651103e0efc48b888927b62474678859123024cf47fcd35528b11aee2d4867d11323b3a328c65101061aec54f47f98ff21a0465446bb810619447fc93708ca3518c041918f265251e435d806f0ece19445b38bcb17b24f2c5ca4651a69624bc32893d9176919463288b8b27b350849ec4651a7b250843288bb30c2e33529eccf99057233529a5cbfd27862e6c9ec8b6ca6534ca4497934aa8f31e3c8c7534b917e3624a2e891b275a113c6ff518fa69a020c3b392f128c651e46c4928529225254a4b918f293624b45ef8bd117364d2c5b6549b80de2f74a4ccb99179e2dac9e5c6172795525e5d6892d175d5256600892d1805463e9428767292624b49e18b9b19aa0d9c1bd918f16a5524e5ee8b99179e185c66a836706f62d448c7c631036e463aa48d4751e314a169428bfaa8f351e46f74b2d85fa2cb2a47c0f106ee0d1a874c0f5017e43a2a46c9c5076d522e44b87fb03de1cf2a44c5750a5d4e460fb9390953f19dca2494752912221444585b713f2246c54f948b20895226a2486772911522e2ba8658a913195476785751102411448d538380fa4e0aa43c17100c152168218dff1c024742280c6770a02) (ReplayFast.packedGroup 6 0xf0c4fc4cc38d563b3c48d8677235e066499a888519023aca660c6ab26ba3b3c168891a8e231aaca8d8cc10a02488c355951b19ba23a44968f8f19823e0433e850128ba5534037807f175a52545cc8bcf17ba4c84978932905fa1bc430b891d1306202416282cf1352558c66187111e160e6c1bd847f036e2d42661cc0d0ee6330c5b55563975a0bf43d28b8306de0c747858c4503aa1dcc5a8953716d53e3e5fd945f19553376355951b1982140466e8f8f244720b448e82c31a793e3e3558a9f180d337666086ab28ba546caa6807f0cfa21244988a9f17824a149948b9b27861dbc48e82c51e160d9c1bd847f036e2d4a660c6ab28ba546caa6806f00fe19f4224891b123a2224445888d1d9e20b41658cdd079a4bc4942949507ae48c41f883f30de219d49b6865500ee151c7c786db03aa18c4660892d11ae2e649908b8305ea0dbc9114cc197a2301c5c2876f1981553668282d11bdd3b3e44588810d5619dc767554b91022224059553b86f233a291dc1ab24753ae63b38f0a8d8322fc3608eb8a9b320b49ab5141aa762f72297c7670ebd05760069173228200340ae852ea357276c2fd515f8df61df43ad48c984362322862c10522bd385e2d7819d03324914586473f801a5362142c5291112222c56087bd218a004c142434b85fa1cfc8d58e172a9624d4109842301ea0d2a408c8112a9955860e6822aaabf083c122555d80de300c603876f2645556e7da81c7046555665c7836f16f1555e5cc836f1705555649a893d12ae25f413483db02960eeaaa9c593140d55460669391913e4e42a27c8830e0e2b22630c155289d313e21b83f712363184440888d2762313c6a8554f853a0a1aaa6c21301192a3e01a8031151e2b7aaa5c963126a03d40ef52bfa1764afc5f950bb8ef642eaaa4c0152a9146d637d91b4aa93134c8f2532da65a195aaa3cc4103ea0182aa2c043073e098aaa1c8e50dd63a9aaa0d04319a640ea07cc03101f154fe23c847f24624974156817708294d5e45f9356aa7b2e7c91c8b74aa730bf4a9c553b91722e62a9cc8b91d4d544e37592389ba70f5c6e954118f0e544a855c901215623f233ec67d0d565042099c47d026611e2466c22111994916922865caa6f010c12f53b59c0a338641287830ebd30e61cc804329ad1aee583909d160519f62d4867d0ce61aac3158ce10d7630e432a852325e21b7c0d79537265a4ed48548881210554de21b915328512ce64508b38aa6b010c88152bf8ef22daa925cbf5207a2db28fdd11123f546165fa8d3b17f9431603e85292281413e3c6924a9d5b4ebc8c28b3c8cfb16a433e934f25e219cc3158ce10bb6195436d85851d5a43142f188a1209d19f695f867caa671dfc37d94dea48b15c424c91729df351d40cc892093970e8477c415d80ba147c03a815c8f4b301c5c183df17591e8e3d187a48cfb19f444c89cb11fa240492282ad100154c660186eb17e93c1e26a84a296631b9c5988e429c432e4c7838e20aa5f2e0c3ba8b7caa5b0114283552b8f0e0972922c5a9097a1534922865aaa5310fc41b891c9fff07e47ff55279c2e281a74fce9f117e41e2a92c2e703e609920f7c70103de1cdaa91c2e704ca0aac4335521873e47d2855ced9215521d644c8f8912011e8e43a87a2aa3f20bc741551d980e1dd45fa551b917620ec48b5519913243caa8bc92d1fcd545610f9290aa27087c3af5511860e2c541fc829d07a5543e2269302aa1b37d41b249f5817227d2a85c00d002200daa84d47d23a11afe35f8d30a14b20cc8525507a39e1264a764d7f9afe2b2260acc151765541641987bcaa0701ec03a831527f5540614d8286a9ff15dc2bd875aa7f74fec1ea54fd858a0b043ae54fb858e0b2c3ae4e2197ae2e4c7108b4aa9f32f845c38b9d1c422d529fccbd327f22f82a7bc27b0fc61eda66ec15b19ba2c22a7ac75910cd53ce5b090a717b5288e2ba8571144550b613b83d299bb50b466e54f1a9da34b4643875ca9df0b44421403b807600f43b054d98022003ca6c487190e22b528eec4d523b944b6340922b189e1a0c55c827b225953b63b08f870eb5473e2ba85710eb53a5e37887a08b7f161426885bf239d33365fe8bf5180e4dbc3748ccd1d2d30565da8c15171553ae2c486a910d60ba423693550dc153a644688890502353aa73c2ab04014db69aa936ca22f222c88b8656a9cb0b6ca2a54e38dfa09ec77187baa9c326a46e94c4585ea3112615d3551855537e39d82ab0e69537621b891a9ac335843b847cf98121f3c5fb4ea38eda3a8a4accaab15de2cac4ac54db95462b9c5918958a9b300f401c861286db2e145cd82f5170a2e6c5a9836d1c99535e17094d5843a098aa69cbaf17822db47618b9a9c27384c1e954d190da218c16282eca99f1f145c054cd821e43ba4c4c98903c945ce32e91730cad532e28484971fb15326708865ca98f0aa41014d6f820e35ba896d12d0791531629493590cb53ba63f88ee8a987017402d8802a983016c0fc8c40a97f0c1c89d914b067207e406b806081671cf40598736a25b19341e84e9f9bd600448779079225a3a7a9fdd0f9050d46ae45a84c927f512be02091ab095d52f636094bb8896246aa2dc035006200cc73f41cf8896073a900d201062a056c7ca41cf82b2211403d86c128b614ac0e75201906e0a0490087090a56)))) (q (q (q (ReplayFast.packedGroup 6 0x2dac5a8925d288216fc17293548bef19f45e786170d5636245cc806f1e1630343b98b6b0b0a4adc03082e503ea3ed45a880f1068e1d142fd45bf80fa1aac2df8917077e4cb484244fd853a1aac0ae834b09fa22fc9d691de8b7f15bc2ba807d0d564c04a3786e089fb4e848ef415d8e221aac0ae85af117a341470b873e82bb0d2c14e871102ba2f6c52786c1172e0f0c7128441035e3c6445d884109fa0d9c1bc847f05d62da227eca4f0786389445d8bf90cfa2f3430b84fd19d22da227eca4f1c4a22ec78c8841111606bc2208bab0d822e5c17e867d179a1aac1758d592476510c5c08b4f13f6197c145c59128b1057614e867d0e221aac66c885d0b7e14040ae8a5b17b22ed42fb8441292206bc445828b09fa2d843b988d71e1513f65538a5a85172e3caac83791ab22d820aec29d0d5616fc280871119b221741a588e9269a19f427e888b02ba33345848441035e3c645868a57153e185c0d784410d560a2c78587731f1e2d62145c6f10c2e165478c8809035e110403786ab1e16339c3b98aa716b62a2458182fd284216444c189851676516437189f3135228e44c693550516100c5ab4aa7835e11043558f8e94af1c4414e867d0d560d2c66c885d0b7e140427e888b02ba23a46668b09035e11045ca8a570e22336442e85bf172a2c3414e867d0d560d2c28084fd111605744748ccd161206bc220888111124d345538e430b22516495b86e326aa3104154828a954f185c7858ba905fa2c9c55385951e3220240d7844100de1aac4c1898513e626a451c8c61241a50842c88b4d28b21b8c4c693550516100c5bf4c6185d648ec23e847f169a0f5c1cd8c4516fd2c36388829d0cfa1aac1a58cd910ba16fc28084fd111605744748ccd161206bc2208b8d17962c3446b8f0b06ce0de423f82eb16bd2c36355867d0ee63e3c5af4b098cfa1aac42e850109fa222c0ae8881111223a46558bb30c2e2c24759925496131aac6738f0b17721dcc5ae859128b219e49aa81f518812a7e1b3847f10b20ba47fc4a5786ce0de423f82eb16cd05763558011001e057246bd421057113f6474934d00de245c48d84fd108210642ca8a571c4a47446f5800f1c0a41e417e950b219a26dc54f836706f2235a54fd1252842292a52bc41900de32ac6ff8b9f17161bc40c982fd140e26dc52b8d8524a9295e8928d851685235e66f903a90bb1aac6c486c11bfd17de52d8e25176916fe45d86ab12360d2c474885d122d13f69c28e2517650a7638886ab189e330c14e85af117a34146f7873f190e35e42ba8b0d0c4e532214ecc4f069623a438886ab053a293c66c8bbd086e24744159494853b19f41a587110d562a7c4968cd90bee13f421b915312362474445882b0b7e2f3c5ee93b107e60f3414e829b2a9611e46068367192d13f6388834b0cfa33642fb8a9f11ae1aac66188e923be32ac5d98bb50b124eb441586f10c2e220444584fd0b7e017c66e8bb919ce0d9c9858c108b7f1aac63044fda75a222c440867d1766185c2ca882b0b121aac6618b8b189e01bc52b89f313060bd45ba85bf00f22c240ad84fd0cea544466e80cd177249546734a5790564eb42c486ab1986295c7c08b0918224d546738cdd17713e069d6888b110219f45d986ab14ae2c240ad84fd0cbe19d463c951094af20ac62785bf14ad17de4968a9f189e1aac33e8e0514b64e1474f8011001a003c6ff8617003210dc8a9891b27f622040aa85f720860dbc7858f1f0ece1dcc66a903b0ffe0bac77f45f787e217dcaa783cc99b324bc1a54cc3917e336254fcc4f0d5622ec35f891b0022003400784371f39293e008800d001e293a539cbcd0c2e2f6a1e1c92f17790d2e38886ab069616bc45e8d051bde385c39f8c870aea35e48f08b0d0cba189c2238e1086970f0c60187110d562a7c5fe8cc30a024d341a5807d14e64eb441588bf123a53ac2284a738d56146c5d786f10cfa2f445ef8595278601bc60392f10ede36245cd82fd140e3b247858a2b16da16141b7837b18924adc5c28b53040a0184021945086970f0c6618baf269a1c4433e8a9f0d5614046018bfd0de22f445ef859527862bdc5598b3300de241c7f381830d822e6c17e8a07136e28045158ccd10923e045e0893328d238940d78f1914e6222c404834b0ee62db47c7c2eb0b2211f4a2c911110d93e06a3c8b531d6706b46c24ccda9224bc2661c3c30e2219f454f8bfd27861aac6278fe7198616249d6882b117e24745cd843717820dd4666935519ba339c5fa4cdd8fe6552c1518868999b4eb4355882b123a10dc4458589189e195c370815525ee06e2661c711189e3f9c355867d25e210dc8a9891b123a4da44448881111615d42b78655256e197c33a935524624ec41e68277053a0a6ca3b954b0bee11f4252933f036e3332630d3550caa318432b4c4f8d56112c0ac94bd222e222c33a8656953f1aac45d86bf122e246c42ec82526510f0e38886ab26ba19dc767891b1986321c1e18b0d27e615d487743c399863b3c38886ab0cfa21741e18a9f22864e8ca118e05270a296c008800f19aa410c30b815d0ed6224c9608f0a8787330c3558ecf123619dc9ae83c3108200448799435110a335c99d917290bb330c9ae86ab0d7e3a140068011001e00644988dff189e4f8442e43c38d563b3c48d867726ba15d432a9301110a) (ReplayFast.packedGroup 6 0x1bb437b87d688ef1be450343c78df634dc437843b190d0b3626a84b50a0d085e02183a118560bac9618fb51bd606ac10b82a90901085e02180fd05d60e849618fb50436085c0d58061247612040ce817b0269085e02e805f0b1a080425f87ff29ea141a095c25509010466220847a81fb18c407e40ff8742010caad826281fb03f40218d8681fb0e84021863101fa142404180ff142a04040838105189e0464203889b161a00e426985b1059a107c8f28d83066e222409581f304aa018423b84b1042e311c28242cd8c6203f407f8a15189e04640808b0d0072134c2038105020e010c16690ef05be5102166c07f0ada08cc28294511d89046607f8105020214243c7878d0c620e840218119042e1ff466c92fb078e1ac427d8188842f03fc082810101fa14240418631189e057c08383a10086337c10b896b05be0b3412d945103d2018401c84b10a42134c24b84a292d743bc22b84d707e20c1c1e9827b0506018401c84b11825085e082810702020e8444285b1007207a410b896b08ad337e21f909721dd33763618e5899b318c462780ff020e03f428480830086005c26985b1092e311c28284b124ba01840f9945104b208ca627c3a101ae06c47a74c4789f6128c2a385690a61125e07f85b109a6041408386310086220c4448891092e5524282856d1a5a51442c5925e823303fc08281010c620e840218119078e134c282858b0c620e846238f4f036222b2623c3a101ae04ac62343c7a7ee00e40f4821721de135c28285810ada49748108336823306dc07f850909f61e3c65392fa81ff0e8408c810315c2035c09580ff0b0a162c8778439188d03fe02183a10c62142408c80ff060a313c57080d702560f1c3c792fb031222fc21e86b525c50f1e203889b161a0f1c56e81f304aa018423b84b106b24ab42688c12999b13442824ae18c620e845704c4f8c620e8406d88a123fe179c73a855527d5046631883a1189e2a0406d88a123fe06ac2f393eb023215541858e74989f18c41d08043189e06dc8be408382ba020a627c5090c620e8402181ab033e3d3c06b8c4f09e20622660c40708f5313e0ce8c47189e2b74258858b0a092416203889b1209313e0ce8c47033e1e3400b8c4e98c3165c2ca8bd4989f162c2828da10db92c360f48309080e226c97e450981fa18c41d080430a1201f40828103035652245408b0d002e3f72586c5090c620e840d58f4f008603f408194b3033a0ccc23d45098c620e842848ae1836e3d3a284c0fd0c620e8402180db019a035c0958aa715ba2b8428484d109a643bc08c82df29a92a9e00b81e9226635c40078aa709ae3f62570cadd0962497403082e5161903f631883a100861e1c95c8c2b01fa43bc26c8ae10a16142406d80cd15ba15bc25a94cb1a6e34bc08c40fd8f0e0e8402192b90c6203f40ce81ab00ea3d3c26a80d70a1614242a78c47a4ba519c0304c2b843e0b7c1314b0d9612098c23b835704652c2603f807b05be098c696847695c30e840218f4f0a1614240d8854f115b49744568060954f00e408c81e90432098254fc01502312a2621f847e81770e1c17d80bb0641295e37d877f0e69294647e85530dc91e9e2b7857b0dc51d16819873f992a114a388c5ab0b5a2942360c59717d91afe3458f7e8d571834082873e8cfb0c1c19c914b01ba0aac03045bf8dfa3b8c39e81f903e2474c2a580608a37226484588fd02f63402280c15d25f61a5403784531b2a1a9c33b82851ec614046048c0117322fcc9908bdd179e2e0c46e86eb0c2e0dbc17a8717140e02e40628a0116a23c2c2fc81b70ef203a45b583a11e2914060ae92fb08a6365414286771ec624a45fb92d326ee0a2e3ba8f0a850b19dc716423184de1e9a0e7cbb50c2e2eca0aec15d0d56073c03f88350a360a1448b41cf8d560574a8f86bf0e8a54a40e7881f1e96245c1df84371112140446b93550515073e35585bf2a521b04a8f87110cfa2f3c5ee8bfb173213f49948617039e38940d788891102222c446947319e221749ad82312a962e0c78f8bf28e8b0574355951f0b7e4bc440f8917077e22243a2850111ae4d5496f865702da26362c886e08e8b207c35587448d831aac45f909b0d82245c40f84fc91af1f8c57088648e8b53dc61546bf8d560574a8f87110cfa16fc42486bf12621d1449692f126524a149e18b9b2a52246c3b78fe711122204445888d19e208c46be8b8490bb0a9c156847c84631aaca3981af2a52547c33e925d08fa11ec17282a305360a9c9f2839d0462311c56e93db03451d1684d885c8e231aac2d788bd1a0a553439f819d0c4a34a235fc5bf2402313ca8b45bf8d564d7433b91ad1d9e330448d85bf0d7e003427e89311bfe247c442914d19e21eac36446bf8cee4d748d79483266916fe7a691e3120515762c28f0c8a3714a441a86ab19224d64615865d287a465a27ec01122a10d2e8778deb2a810a76866855c82bb1aac14e815d069647846f7434b853a1aac0ae86bf0a020d2c27e851b0b7e17de47494948a3713f41e1834a89fb0a74355815d0d7e140428d85bf09fa49bc1a5451b89fa48f41a544fd853a1aac0ae86bf0a0213f428d85bf905653ac48e451b8d5613f46c4829d02ba1afc280851b069623a49a6867d00de24b4942949726422e64378946b05fa26dc50085f706ce0dbc1bc837b1706)) (q (ReplayFast.packedGroup 6 0x941c08e851c0a05745908597063601bc1f48a0b13a600b450b845111ce0f64682891d19aa0c7c52d881f063a401c05f86970d36293c39086f1138a48e41da89f3037e0a3c1359024949b38a49588011001e003401287331bfe0e047428e0502ba2c842cb80371bd6295474f88bf142e245c47383d919aa373418e8a4b03aa0e64130885704b50c6e71492b10636296c20c8d048637106471492b102ba1ccc11a8011001e00347778a531e1e0c6ca8488bf06950c6e8218011001e00345268d150636057c0b98b249e1f003c008800d1dde294c20c8f0f142e38a495887331bfe0e041f490791c0a3c2c6be8f5d09f941e671492b11d3e0044007800d0e6637fc1f4893109fa3fce88388971e3e290266ac06f1352260c37386e9126233548e284fc9e1f38a49588011001e003401287331bfe0e047778a5302ba2c842ce841900de43bc6f5947d11ce0f6445f835b06ca0e64443802b149629644fd8dcd1262197c4d488fd123213f403889830fde20947214eef8e663bba526c011001e00348218a4d27f6057c02d83fb1e1d38a6399892b1bfd36ee14d825e8e67006c3998a5a94230dec7854733801e0044006803d006e43bc312860b237e45d409ac5910f1e142a00dc3e90022003c00690ef1bd61ccc958801b20f204d400c8a1120860dbc7858d7d801e0044006803d1bd61d9c3ba876f19aa381437d88bb0ec12846007800d0022006450d9516826b1ccc95890ef1bd6006c83c83e90022003c006803705d628443c2878b1c0a29046be90430736096c09a8e29149504d61cd81b728820ccc09a4d7d94221d9c39992b121de37ac00d907907d235f2508c2eb1bd6003c008800d007a00dc131825f07361644283886d0e62539a399ca11001e0044006803d006e37ac7f982eb0b221e3c12f850b0a0e21b431587331b753fce008800f26cd28464838011001e00344918a53123e28444238d2722e928460078011001a28426ddc557098928466dd91ad142136ee1f4800f0022003401e80371bd6167434c81611252248c27e8a530f0a0bac9618ff3220e1d846dd83a1149e285c37390791932292a8d6c011001e0034494892309fa3144529484b932628ac11f884b0119465e17b9240a2f3078472d5151887a0d6a6e9c2f510fe42bc4d984a50e7207546e988fe9dd7167467f4daf8b8a0c821f4c6150022003c00683e9003236bc7758929237d36be30a800f001a00441f480191b5e221452d861714b2186c8a88a4aa2a7422c34382ad11f93abe2c58eaea2a30044007800d125a24c45298dff21161a1c0db8a5118a536be007800d00220fa400c8615125224b449892b114a637fc6d78a5b0c2e186c52c8a4b1132422c34381b718a64b242f04daf917a36ba67cc8990d0e17921f4c615001e0044006803d006e454c1f48a590c2e296c77587890ba646fc2628da10aae33e40b08dae99f30044007800d110a248c47e8a5287d318548a89153010618540078011001a00f401b83e90ba7164428243e98c2a003c008800d07d2292c30d8a5b1aa63bac8cb8dae87d3381430a8011001e003401b90ef19f20fa444285d3026e06dc0d98dff125e294c66b88fc99f318540078011001a00dc87786870bbe3f9c09b81b71ddd0fa625286150022003c0069179208633e43c484fb0f1e290481d838503c240f451389b325da1b9436381b7004a37fca42831d07d254645294cf98c2a003c008800d007a43bc67c8eeaa32f05848df4cf9a37e058467c51538c2a003c008800d007a00dc2c8850aa2a3003c008800d007a00dc2c887830a1545364978a530fde23f288bc62b0d0e40c2452cda90f691d4602d827b23cd0586440800d0022003c01e8deb125224ac49184fd1bfe294c88b8c95123e29648218a4f02c220244098e051182230c3af8a5b20f21d9c30b8d7c82c324a427e800f002200344918a53192a24ac6ff9117110231445908a590b2e22948219107142e0bdc7d4891f149e28b452086eb130a29bc0b08a55118a230c52d8e050c2e1a64673890d08321d420b0c00d0022003c01e90ef084e243434a869902c2296a88bc011001e0034494892309fa32dc529459f8b3e1bdc50350bd8c4a136c305502782fe1a4a80fc54f0aaa1b82784c6851e11407666b80dd1c752a9e3148043073e04140808aa700793fe618291f49fbb2304303819f29d93e7e06185c8989f0c1418480af0c0a313a7ced1db0ec13e5e022850c869f3994813810525410d361a7834d138626ac20c8e0107b20bdc0ea83b5063e099c05c90470e0e074a7c7cb9f126224bc5d68c95175d3e0620387ef1e713de636d86e31e9b05e40dc4e498a2a20543cf4495a22205fc384873d0aaa125472480609e3316ac44e84bb0bd2444439e4f158ef23c2a786c39b28893bc658f815d166d3b3e90490ee9aff2b240528d7e9b2b407c0ae8c619b2a31845e24317a03a0c5c9eb4ec59f2e2e6a759cfa727160d22716cf791815385e5f18beb0f8a2f9a57acaf517a936566308ef09af32f043318bb29a5353f46cf4cf18d621b6a66fc21d065d336687c90bd079d21d63438874989f067c3044c47862650b2615d39700c1304e99b8f0a961b2e745ff8f9f041e15824b5c1f900c121be1108cb28faf121426646ed918a22144438fe106c20d7c35992b48a131abc93844b191fe23f41ff8d9a892f) (ReplayFast.packedGroup 6 0x15343828f0680f3315c97d403b87363e6c92e8c2a80572244446830906161e1c01d84b30f0e22341858309112200ec449833f00f21e1c0158cc90ffa0bac446830b0612224401d88930736497478387ab2a0d01e63c3802b111a0c2c18488910076224c1cd8cb7096633242988801055601e2298c5591ec501e640082e504ba087c26a8f070eb6473c421815d0a6101de03c807700311eae24081932a7d00ae0158309111a224c06a8703007612cc26a8f070f561d6a19fc54d1e0d00ae38188a10f0e434473a888d214a00ac8fb833e9ceb22841cd83391cea444486cc5570bd14346450888b112616b42d593e703d200ea19fc39b23d24e1c73a8807103a0cfa015c39b23d222840278da51b0651b4449830b005612cc2f44c2d80ba3dfc616508f8fc2163c431401b80364bec819881d1a4d410e64b8bd2950748c421a847c80371c0c00d881d0f0a1f7c3db87b510c6235c2a38d9b00e2240c440922b1c5e3f3a00dcc0908a6410c6d58a2d123e2f4c5fb88850eea2a0c10f821b0036185c5f08f6f18613cc60db8f309507114c8218a83181228b49bb8dab0e062fdc3ba8bd31966421e64b8be09e6318c44e54a83923e221c3818221072a3b1c3c38fc080371c0c5c38f0b070e4ddc5aa8221118641e497d81b7123e4b1c4438353020e2f848438e8b00364a8c7988a82a10f247c44388c306ce1c0c3f58ab90d1a17ac21d92c1254648b4541856b0dc141e646182210f0a3f3a821d2fb207f226c2038a1698ab36545f093f918aa4fa281dcbd30cc62fb2812c829104e0062802cf6f0c25322e44388c30442322c58e8365200a49d48195005910e322c58e9033110e322c11088c306ca3fd60cf891a9917322c16880191072209c97d4c8b8876113c8194b21910a220459045eb98a611ea2f1c5e3110a17aa50cc703104e22eca8f8a190ae648b492d8c8a9fe713647c14fcf8e0643627a6cba917762e54a3c8b4c9e1f11ec23f8f3d25fd3bbe14d82ee9383186c4e04e9f872640fa714c62b206104d631880430269381633388f29bff03c48928e471cd937ae00c86af1ef136a67a686da9afb186c7854d15838e08aa675c0e919d9338606d862d19f12a9e2698aa699ab3f3c63d88a4998323844738bc302ba2eda466c44d089e233400c4b25873e010c3c6889f03ee548489994b51b32223418584b500752c860d090c48fcf05743f387b70f6a472c02f91c08fcf05743f387e92382472c3de4ad5806200cc2b08ace94b70e74660499d874233aa0a3c99d1272051c1384a598032295635a908e94a70784343889919f2178405c84a521a129362588d010d1a1004480472d8d321cb2525c6fd0fca32a439a8a418aaa359a50dc44f0031285e480868d1dad12863dc8c3b10d212842c4852c90e34e0c48c857b123513f62ab85e089d70c1c1fe923322c90fbe18383fd1e72240465a8d010ff605cc9cf81f109d50586358954c804b22648a9400f881a3ce2006c011001a003c01e913880330094958800f001a004401e80191afa0d2c1f48f0a807b0094958800f0022003401e8a171c0a37ac6704025804a40ec1f4800f002200344838161124624ac5298dff1436410c1c284fd07de3c5452044fd925213f40b08a171c0a003c008800d007a1c0c40e8ad487df285c70286fb001e0044006803d10e21df49ca42998ef2503a0b4c321063a05a414c83ee942f274c6ff831b12564ac24e9c02520761dcc1f48011001e00344e98a531436410c505c3851e15274e18d936a914b01bc1bc820f1bc90d2e012903b21de00440078deb001a0e241a58dfe8e4323f435f88fe8783238c843431b804a40ec3b983e921de00440078deb001a0c6c6ff8f0b06970d9c1bc915114a90c6e012903b07d20e2478540378f021bec3b040258e6637fc0129360805b129415b4025801e004400687331bfe40140078011001a009452c86870022003c006802514b2350444c9218804b38a4958815d16421ccc6ff8011001e0034012865f0cc6294c498831b09fa410c1c0802d0022003c0068a4107d200f46f58ce7276900b644b914c804b1ccc6ff8011001a003c71492b1005a3a7c50b8a55046a22fc1a583d9004a0e048778deb19a616ec1f48037125e24c452984fd149a46fc52d901b13f602e45258399226a4c92016c7211c524ac40ae8b210b2e1ccc6ff83e9001e0044006803d06820dd40168a1708a224c468284fd14b652c45258f0b0ece3232016c7331c524ac4008800f001a00b40129043063737fc008800f001a0c6a016c7331bfe0044007800d005a410c18dc92f1262294c64a84fc805b1ccc6ff8e2925620574590800f0022003401688d911c60f04529402d8e6637fc9b087331bfe0dd471492b107d2003c008800d007a37ac0168e0511763c2c3b38d7d0ec213f44419106805b38a495887331bfe1c840ae8b2106360fa4008800f001a274c0168a0b0783293c802815d0fbe207c4528919164a220c3db87b5078214b42a58902964b207c0ae87df114a24646d488ff0782480a452c88911022292505c59700de1bc44c2887f130e42bc50789bf19a218f47fa859b1e3e144c24382111f7d1c8671492b10e6637fc1f48011001e003434a8eef14a624c427e8e85192a38148218a4d1fe61a540078011001a3bbc52987331bfe24c427e8e29256232548218a4d0682))) (q (q (ReplayFast.packedGroup 6 0x2f84950861b0ebe131c1008bb126a60bdc81981e71b2a16743238bec840308843c291bd202a230c06f836520f20cfc5c391e1072a0e645aa828925020424950875f015a1c1c9fd90f905c2080412f84f31b3d0a2680a88c306ca03a43b0875d098e40948e0810f032e067c0848be100ea186c1448bb120661644370929f1b350a265f0806f17ee301437582f711ca40cc0f38d950b264a320f3d1ab130d037e8de9015067e47841ca8bc307320d9c5fb8b8720f23014375822111861e1420c835120921d843ae83631cee53c44048ed310e606645d8935305ee0f641a6871122e614fc700831f2946075405c8bd3208e02dc0e9828903ce13dc27680df1132322a29fc4c7180a1bac59b8afb156e26bc4d48a3b197a0edc1da826d04d209ac29f924517d914fe7e685a30c7218ec2b38fc30a7e1e7a8b9c3d905ee10640378985130627144d483b51c020c7c13381d50172074c823471197860f6417b806f0b2626144c189c513520ed470094a304ce07545e981d30e210d3617b806f06ce554c1a65049a37a405419f91e100de0e545e1836717ee2e1c83c8c050dd608843c2888f0e0e4824824801905c216446cf5049980a411c2228199034202e45d8917305ee0f645f6831f135248e42ce859717c22f4c3109048a3c308843c28ec70c2206747e092a10e0e08843c2875f2412006417094d72a5613cca738866867f08843c292931bb60674950875f0e8a136419f51bd8f0a230c110870509aa1d82411c82110460062829d1bd20a5476e44c9106a3970bdc81651c38c5618946ca51c1832606441b251af860e0f4a8d6c2fd22123e9a8bac7b70aea1eea7adc8311eb5454e3db87bd0a9a14b22d9c5b30b6201d28a6c3951a2544fe06c817f0bc930ce6198610902322dc408513987a60f340cc84549ba747143f786e71ba544d676c88fea1a3112c2248018a16f1b1400c504f879e4ec40b9806081a7034c03a46198c3242dc8044ce38b6a338a7d2c2831f493f6e3798fda93a7110421f89d2a083222c8a14fdd8b5a16ac03a8885111e36ee260904e83cf079c6dd93e29e0f1354782c4b30a053b7e5a8861b17b935fe38284e1124345ec3578605a5c23f748bd42578efe095a2ecd1d92505095e052861501c2470a10fc8a101ba1a242f240e1914216b42d5807503e24102052c61505723c1c46080a5111e221444985b10b6601d412b877f03e237742ec904b13ae366439b83a9008a12fc10f938d0a16038442894c31dbe4bea12bc61505723c1c05285b30b6201d44498885111e230412b87830c0a24842294ad19b421b6a49bcb510c3a2f3a490c21f25f5181630a8f0705722304052888f0b6216cc03a82570d6242f4302893724ea06746824605844e1d4c088819d1241095e7ec876104360112127cd9b0db6437447e824d8aa6200210fc4071ec623fc94591fb1b35029615c88c11e0e1854307917b033e1a9c35786b1014a006494081110c0a44647768783106653bc867838f08a502961268787008a185478382b9118245ec307819f002a0294568821f100e4bec2298407120636843658504849b185478382b9118245ec307819f002a0294568821f0616201c88c8fd9110601141278257049a0ce4936927525f61afc47e424f802a3c1c15c88c10c2a45ec307819f100e3f6402291190e06220c0528ad1015a0c2c54b833d27ce093c94b926d0af649d400c94ef05960f546bf8f7f25e135fe02f858b09fe313e6cd86e495a3201c3c1902522323f643af8045049e0934811421f8572230430a8f070c1e02b4052810d002645ec0cf880715a2087c62791190f0e01141d49139066a3c1489d4c4f8e0643dc1fe87fc900f1bec3bf9118843f004c7838615100e0aac89c821f0f0e20042ab85530a05201e56882b911821854783860f014a0c2c009917b033e201c10f8ed90ffa06e444d833d222229447bf4807814a043418580130752313c6bf8335113613fc4034ad1802a004c15c88c10c2a3c1c307917b033e434402291350efe44e45688f058aae3c12568c0a5061600540cf938d098a220c44d85050ffa15b49518ad0a2730aac0fe5135a2321bec7ec5119a9fe53b2868c30b00260e6c03c821f0ffa01de3c08076843f0ae446086151e0e183c8bd819f0e064a8c49b821f1edd313e02d82ab23d237849ce80e08c0b313c3024de1910a224c6f04f0789b60ae2612d02f0cc63092616c19f22f9251e21a83cc8a6320c4419801884a710d400c41b180ba016c20280d72122201a03cc39b080e226c29889471e0e1fac55c87ed036230b406b925f066a51b4183830b00ea120423d82df04aa094c89f8078928f101c1cd82eb19ae355c0bc89469e0f14c42038f630ab239d40be90911db139d60308c5785ca5102298c89b080e0e6c62b830b1b060cdc06882ab0a62018262bc39b18ae47a46cd8f6298af00ac9458f6298572d541bd8b9c8c0b230444983090c0a183a2dbc5b70b6a01d2421cb990f570dec5a840798e060064a83911880ef1bec8fa402b873600ac01d85570a9a15644218077080e4c440f487aa80ef00ac01d85570ab2210c66488a1073601dc10d81e90e0e074c61587fd0f5a01e444587870eb930ae3c282eb04b9210e45080d50b5a17a23d5c0750e0a16ac783433f91864ab46ed4077867e01d603a8076867f00ac2d5803b0aae) (ReplayFast.packedGroup 6 0x35403a415382a601d20a6c14d00e9055e0ab8074821b043403a40cb819601d2067c0cf00e90336066807482b7056c03a40b5816a01d2055c0ab00e9058e2d68074814f029c03a40e5862201d2058c0b100e9025604a8074802b0054072415f802a057a091c01502c5045600a81148027004c0af411180260442089c0130225039e18285ff118a048c36286c31a5a0d7c41f80e71d11048e18288c5024615ac1af810f1f0e24722b5c44f1a59048e03f88ab1bba0c1444f85ff0ad62a5c1ab81f7024608b260ecd79176d15ae455807d1bba0c142ff88c506be34fc309928f088e15ac5499391236e227c18281f7066e05741a684ff204e1b82455c3050bfe231474f8107197e113c2268c1d11564a3c7b6822d2aa201d22ffc5b3112623142ff835f0a124cc22ffc10f020e180c2ff88c51b52246a99dc3c1180136a62d988c5087a4cc46d48916a66b24c45e7532da64e2f3a8a5c89f22954c963b98b6a80a301bc02841b183621f943ee92fb212e4ca468241b18fca1f746038bfd0ede2f7c0d88b530c364bc49858a1117354c063b78f0a83631f945fe87dd1dc64bc498081b0a6174bfc97d53018c2a4bb49e141b18fca1f74603876f1dc64bec78581b117364bfe84d856683630dbc1bc8dc503622db2976c0d90d1213042f152d98d3603dc734436d86da2f4293ec17702da3e9293ccbb70b2e2eca52cd09b089e29620bac17702ea0cf2576caed1ed201d2913d2d917954296240927908f51fae85287eaa42f231441f8b0500e9414e9aa905281a344cc06883389ed752dc7b58baea25b057497d4f3d908a489c6484edb82ba1f943ee92fa84bf0c4c12f4d83836e18c436e47eb803220c46c045098c4a142214dc29b1b062e0a14dc2f305ee0bd45d68b99015b10c48ae8a5d07ee3fdc23c847b1e7a3bbc14d8061242e220c4408d13160a02b403a82871db61fac8968462a42f0fdc6a892df11fd360e90b8d8317320bcc44d92cb080e49f26c1c2f305fa0bd45d68b8307ee226c6c1927d9ec63ce493e8336a42f0bcc97d815d25da4bfc5cc82fd05ea525c5c18c3507e211ec1e681af1db6485c0539084a5ff4bec97682f3117e0d7448c82cf0acd4bf615c8f0aa5ef22fc1ae82c10acd4bb621e843717320bf45d652df8ab211ec23c8179054e0182962c40700f23ce2961cf630ab23ce2960c0d7259549e616192788ddb041c37652b981d215828eac687195145e660388d923aa05745f4506b81b641aa3b6c2f50dd20dac3b69178a13f083c1b5876d213d4ade35b86b51f0d310e31f863d02ce121c62152b592021a4476b52b185ea07844c194e0a0330bd40f09018a50310dc23d410182024a02938c1a129e1332e6658dde86ff40943af437386e62cfc5b8837f171534662708d189ef73dec9388c02a5430f4c7098286a53f0c342238cc3123215eca3a884123f20b2c71983d5080202b40af528d96ae3b245c0528b916e1d0440488231c86336a941c6b11bdd3b364428203298e3b326d4c7a70ade36a293ac6c3105637ba938c8e317d549be41a8837003149b65e78b5f179a2f2c7648b8c86e70dcca308b749967086c65952298a2a48a236bc6d71ab9496e3458c52a48b106c8d64fe984123fa2920cbe30b2e2f2291ecb8f0b3a2e42919cbe10b3a2fb2328c65117a548b672191e3140d128614f82a50941488e5e48ba116be2f2c5bb91971765284e6a08687142633e290cc4272249483603e807b108d481e8a19203a3fe536450d520196b60bdc5ab40b7816e01d26b9d0251ae600628ffd20723ef0a2448d502ba0562df28f3c9190342245a8f2c44108f904265d882f7170d00e60848038a3c749445d588e717cd1b063608bd2a37b109c9c04a41948232a2895c2cf05822192275c57b0c0905be18383fd22560f4c053816f09d546ae48d844100313ba63c48ee8a2e715641558d970ffe201289aced3226a2dbc491892922e544d689a940b16ba3e647698367087a467c5b5892d16da101c7208478a33f53642b351359da644d45ae892f126245ce5b68c9516d544d67698367036e44d45b7892312522db45b58d5d19161fbc48251359da606dc1b3904916d624b45b684071ec63ce4240904f854e366a824c1b7208f2a241448d8495130b8c5444f819f022bf466b501596d21f145b24fc78ab244448274d5d9aba366a769cb57070e2cec7d681b71f560d9c7698b6f124624a45b68b6b1f3a3f1c00c85891aba366c80a86e09abb10246ae50158b1215eca458d9b135d3f36481846525d13f1e0db843b0bd61a2c2c787f50dc2467c47e4f9d85c64b12769c1b71c8f10f4720847e8acf22fc6c48e250acd390645f843d1b12389448c86b51c6f0b1400c4c8b836e0e7444d84071aae120457e82e919ae366c48249af836e21ce31886e48e231a1c481463b9f3a1d6a31cc39f27f916fe20791348acf1ad400c437781e20ddc71b8e471f8d14fe47d8f6c89db1bec720430b86120c2c03a434d869a10342078d0107dd0d8e06b836287df366c47e436387260ce2003c3ef0fca437465a800702fe16fa1a6cf3912020cfe3fd8d9a81a3034403a42898d6a0a2218ac47b09020b0c17742898d6e006212fc31500e908062bb819f0031037e3c28bf7118641e41108c050dd646f480a833f170e47841cc839516aa01bc06f836501d20a24940810d0212)) (q (ReplayFast.packedGroup 6 0x339a9accfa9276d4d4e7d48bb1269b225c99cc923175d1bb61cb86eca4c34d4c7d4c885110218943589339211934be1ba9359173d303e0a68c0e89d7220c69784db110a13ac8b5414d89b62214441814c981f2e8c7d4934d181e2ec49ac892312522ebc5d68897113216445d38ba10c2e498478a8b5aa4c31ccc47b9260a6b30d041b7837b27762dcc07e8b40981f4d3483f8c0ea69b2e7c9988baf1262471c5d68bb104ea1282998c92f173d3ea65c48fa9174222649a64fa997122e8c44388810c2e3ea45d7889722c22ec49ac93311d164da49b25161971222048b084a09f533ea45c453699102220c9b0c5911a5240946c0534d975e3ea64918fa917614cc65c4933116b62d041c68f15174d4cc6443888304422c741ca8fc0a6333f7493251d1833a044a8a8c1c703f5428e7fc939122663e3e37f807494b727cc2e449658dda2e223b4c78d29691286250889b112e22645b98ba717421da45cf838112ca05845d186171e2a24c45ad8bad0b22463a4b2c769094222645d0889b110225941a0933092cb0a2448d8b73173e0e0422885f5032624c45d68d8512c91da62508897174e226444d88871102428c5d687690ace0a246078f8f1236474448b4769a1462eb45d08b7320fe05845d48ba30ed2337c2dc8b5a8ed3185c5b98f1f1711128625090a3175a28b45d3934d20fe2ea43b48161174610fc03d807f2632296c5c48e41117e4d5c7c391e31682186c9b086cd120211c4a569150a6c3345c8cd8f0aa3c706dc1cb847e94b712849a6907f175205845d188b502ba2e942ce90a3175a28b45d38769087e2eac3e086eb14aa478c5a081b714b64da45b982df26c14c662508a2d174e4d3483f8ba902c22e8c45a815d174a16748518bad0ed210fc5d587c10dd6362448e8b89058a4c649b4ca55036e296c23f8b7307424d8680c8b5aa69b128451690a3175a159c1448b89181e3e3c9a68ba31a0a47446f7534da1462eb451691e3168248563188585031147465d48ba70ed201f45c48c870ade24448e88ba3242a062498ccb4123c7186c8f152158c2a478c3188b40a3c72e9c5d48769142147465c491d10c2a189c5088b40a3a3062430491ed0c153e3e6078ba90512274c48e90a31081303e14488bb1a6238948e844a197562e7c2508ba3181e4d326e9cd011acd303e0ae8ba50b3a01bc5cf8a55192a481c2c88b731712303c6e98289105a3e3c5d386eb231e2d6c78a92b10c2e0f5c8458ba0a31f1e3c75e4f8f8f123f526e9cc9516e6481c5c4859102ba2e942ce806f14aa20fc7428ba11752185c7c78f0b19ce18c43b38ba70db6197c6e944a18d6234140b086250942481c683c5911a0e11427d4c8bb2a1e0a24698949d123529567d48a5520a74c648f14fa9975e3dac0ae8ae494ab3ea45d88a55231d3ea68e38a55a6c2247c441888514aa2ec47d48677242a240c62984090a46414c9ef91d094ab247c440879314a94d863c987df26c2247c4409365176229567128a54a6cf22fc8b053618fbe12828c7c27509432eb44988b9e84eb05743ef9207103e463c3468d9b0d1609d42508a1684eb481c8c78d9b103e1f7c44188810f6e47fc8f3827508a1463e40f87df00e2463c4418881267a479c228535d8b6632fc6ce821d1edd4abe21e92a7872a11e2399c2eb0b221e3c693886d0fbe1fbc3fb8cd719f64a740da857b1d5211f41688732a4a31acc08290bca147325490385f517122dcc0ae8ba5196e28b45d08ba721462d049579251254e185ca1086b117454abe5d5891f103e220468f91e728294a9e0db859706de1bac78a871716b602e41d092a6a14705745d28cb71742165c5168ba7240e2e2464a8b7306de17d408d861d018a2594440888b111a247c59891e30e2d3e3e22c8f8f255e2e84845802521461042957c4591f1e481c2fa8b7316820e2c30e8965111222ec5d491c519ce2e9a4b2cb41018a18742dd9207171247fc20c92af0d2a1ac45d194a112c94abe0ae8ba50b2e01bc74289171752207c8f18bab0de21c5c4c38ba719a2225c3f792af0b91481e45f9206a6b34cc49a9d1c717614cc65cf9331269b24c45d6533197122204a6c82891236245c227882b23a10f1e3c083c716394c660ae9352a2c3296484d91f68b7301bc5d0893112522e7c5d88e251b1210f42b38d5b21361a5435a91f917464c645d580e90c2e16e48534293975e226c5b98385046a225c85d8ba711020d0417a893112522e7c5d88e250526429c5d58a5594aa5052149cbaf11362dcc44b916111322e8451389b306423c2c30a85c50c2e0a4c5d186b122d54b4e74287850512164475e529f97261dd45cc528f8e0a1c1c56e52198c4249920a6c625124100e601c814d016d46f6582810ca1d31a148ec86cd29c9239647295549887007c621506d8c2e3c7a24bc15d253d0006000849690971da4425429d916e0a72802c8b929511bd643d86f48e5b1bc43964fbd91ba46f27dcc5b320093be60cd8ef89edb0bd48744e9f861641b2744c2fd243133563b98cd49c931bc47244c67916e319a2d8c5b12a9135be1878d6e9b53055ca8147d18ed21f426bfc5b327990d8e1828362915716c46bf483f8d0e436a28dc6870a3520463b488108d8b22dca4f45ff8b4e51922d6c15d25a515ae1828e9e86233ee406a416382ba3ef2072c5ab02c5035618780e480eb) (ReplayFast.packedGroup 6 0xb8c14482e91aee23ac907829d269a1644a10928b1c3e1b6c8ec81aa9c3f18ac0d54e1791d235dc475920f053a4d344918e2d0f861efc6878d11051200340d78e1f0dc63614315928b03573d940d548eb91d2248c71687c30f7e23ac688c591277123ae3e1859111d21f0c17587bf124638b4687800d035e110423f8367051235dc73e86e306b31854785429d91d2248c71687c30f7e0a7480a82eb06b210fc2208d0f00190d661758d59288e06bc2c793b92752003214ec8e9124638b43e1829d233e3b1214ec8e91aee08d49078133124638b44759353053a0bf479784371a0a0d6478586170c3606aca03928a853b35dc5f7820f17e208d490788e90266057470b806f1c860a741ac859d140e26dc51583470e9617cc785429d841e3444503829d145610646798809114d3446358815d0b263444920535391d235dc11a920f0266248c716815d1c2e01bc4758e430f8a2fe4107935326b2281c2c985970b3a06ac1ac86b11a2333b430f80e91cb20d1c2638d1113754d666bb87c517f2083c11a920f11d204cc0378e43136e28ac1a38c6719e634e47858419101217cc4538358a6a735dc4748235241e04cc4918e2d05fa3cbc21b8d0506b24d4c64b81aaa6a723a44918e2d05fa3cbc21b8d0506b208d46bb87c517f204cca03928b2673186c673490999e624246334d09916e0bd46848c44a55b3afc8d4c289122d3f3e4608fce9aef23a43e18d77235149ae0d788590b1e2a0a8d4d1a90f861efc70f886298431adc61051a98f061f0a797cbab0f8a2e9a458c8b11e5d44661618018a1274094696875e9aef20946bb5037925e501235ec22124120c443c18ec70c22067400c90250586535ca0884f310cd1ae635e86b900313f9e4328f53108d39f63b39037241d39a617491d89c3f16443e14477a04a424c23b4c21888249aa23bd025001a0b8c43242ff85fe11da080c8c106964b843048105020244621a5c8c1111e30842d94223a04a219a099ce7d026640541bc8ec526a6088c18283671c3e3a2c99f8e69087a06dc7ce9369069539a66bb81329c3f22fc6bbc9231c592bf6318910086b32f6c3e28bd6844704cc80a8385269906ae5e687c5179104ce5b68133070a2e12099cb6d02660de47624133a67e0d9c73e935318061efc9ac8e2d06b204cc0818fe7036e3e72099c7c907722f7c8b783050ad622044618bfd06b6081470f8a2b198e04cc03d81ab045a11ec0e3925d067641ac2c680b917a24f0c9b58e2682671f241ad856b11020c147c38fe704460b04564813310d2163492e47c9887210ec00c456b860a50321dcc8c5255a15aa1acd3591cfa4d4c8b783591ad64cfc9c08d7686b34cfc2c393591c5a416c73e935322de0c143df80e9020e4e047348bdf235242fc431888106b22ff40418afd24be385c8b08c35175e0ee49e18685135d0ee62ce869922de01bc5fa8c030f921f1ca988ab316662bdc9a98e6d0e5a28042648a0726720f5c1dc4d7797be4cfc2c38e2d20b60d9c03783052a62300c3df91a910c621a45fe93050106385c34c859d1aee08141b0835b110210642329193121a40a45378bd1278627dc9ec936b8cbe26ba6bbc3671c3e28ac4688cc7036e26bc3188d770cbe04e463c8bd09cd32f7c99f85871c5a416c1b3806f060a1efc9c091a910c621a49b593050106081470b835d0d321064232890d205229bc5e88d651cd14e062bd9420a6d74cfc2c38c030f7e46a4431808317fa385c70f8a3113b623447365359a67e0d9c73e9353060a1efc45f843d1d160d749ac807f26d320ac32153599f0e3f9c48e8a890da64ee29a9d3f1202a4d4c1c48bb8a6a740543e29408a69b533c5be533986ce11ec0db8e7d9cfa40541c6928b969e1f145a54877a4ba11ec23c81b50f370ba40304643851224721dcc303060227bc4e1887d10ee3f0c49c86430f36145421483b8a3cb0de478a51a98f06424a7a4c825086e3d228b0d161032e004a8b0d3d3032e057a836c6cb09ce17827e7c61f09c618227d4c1af23c938be0c493b9051134be1738f5e983f3f041ae4c0f8c4e1bb2505c627183d25964408883103e246448b87b50ae6274a2dcc81d1102220c7e788d71c5d0a4e1498c0f17510a4e5058897174e226c5b9889911d2259444388810f0e1e0c5ad8bad0b720a4c5c44c0f94aa282c44c8ba111362dcc44b89650ece1d040418ba50b2e303c5d891c712522eb43c7859116b60e146978ba30c4a3c2c30e8b410dda50844d78b890bea1acc94591a89a5f282c44d8b7312ca303c5d88929175a1e3c5ad838511322e843b38c96981f22645d08897174e226c5b98fa922c241b45d14a0b92ca22045d79497125e248c3c18b9f176234bc5d449659102303c5d48a0b176225945d79497125e2e7c697ce251a5e318c48b86b513a534be415946292cb25945d18a0b1762303c5d48897113245845d38ba11a5e49863b58c96941725945d18c0f1752471c4918929175e2eb444d889711322dcc5d38ba10ed6185c9308a0b16b549862c8903711ee1cca4b2cfa91762471c7d48bb1269a25928cdc1b7133925964b28d2f181e2ea47d48bb1174e1dac9ac8baf11322e8478589290c3a2eb45a08591135e366c47a903892cb18947d48bb124c20d9c4b2919b11364ce2930cb890c4a303c5d492610dda2d049a98ba726b22ebc44c8ba10c3a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x365491e8be506de0c7c7b0c0b91ec20a249dc86cb0d9e17927b0c91d13a6343c2c482e908da47643704c6991b60bdc50c806f0f2626ac8668a070dce2cc45ca836f193e07543c487369557246448b843f05112676037815d125e2edc5da859d219a281c5dd86eb11763d745dc891710e2068469691b48a1f0f7c17b899d0a1e0f0a50cc8bf18d1143e40f928311b6270c3dc850f02ba27bc474806f125e2edc5da859d140e1b9c3db8267076a106448c891d0c86220444586950d6a0afc31e8aa526e6197c2f08c1c933b057438989c31356298446d83df05ee0eb450c8f6103562f9c5778aab17e2267403793cf11e6327c5b486670cd2078c4ad81bf245a1e1461084769ec3270c40f8a4f1a22190a527c419087e4efc1448267223a245a50cc9ab07be0c647b08a4f03aa3a9450c899d933a0e1c0db8b4e933b0c641c2836f070e3b4c5cb8b4f087a26727b0c70f1092057438989ef1356298446d83df113a51ac8cf93e117ce2aac5cb8bcd11e60dbc2cb9007188a327c5a78297036e400429e863d0d2a3612527ca4f088210fc00c8589105639863c48862949f23a4730945f1e9624744158a4f1ec2175474887368bab06bc80f815d10ae21547d486e10dc617548134f618e7a3a46444891a9cc334441444a198dfa207c3db8abf0f1645c23ccc9c31d221e6450c41bf8c6a3fac0df8f608f731ee43da8267111239841da4a199f860eea4b2d4ff24e11c9644787248e2726ac1ef82f70e26286405c831f07022c4c491892d166e1c5459747138096011c03280670092018c4b294db0e262c5c46d82f7110201bc033806500c6012c0238049124624bc4968b371de22c4c5978e2528d625643758a070b3a2c6c0b0927521de33b2a35c8811c4a208c84191a8943326ac025804700ca019c024806312ca536c9e78b0300de1c4c58b8a6111b60f7c17b946b0f7e23cc491892f125a197c59b8ef116262cbc84a8b1b0b3a281c37386e90dd62c9c5958a190f0a22ec61094f122b551ae4d5804b008e0194033804900c62594a6d93cf160624bc4968b131c2e2cbaa34c92f162525963898b171356298446d83df05ee248c497892d166e2c4c5978715193e0c7c0ea80b927991c561c2836f070e2c0c5858aff05d610f48f1471394c2236c1ef82f728d623cc3df806f124624bc4968b371de22c4c5978597140e1c4c591871512ca51a238acb230f122cba389c06f13561c4c468871492cb019c03280630096011c02488811c4a11dc74d896507822562a34c06f11b60bdc530946b12463bc42cb8a070dce0f7c47987bf13561cdc39a81d5094a3a944689468a8d7198c4918ef0a8d3331c2e389230b2e3bc29e6c89d098218ac2f385e3111e197c9e6873c8917122424554658a861504479464b84da192aa31c2e3036e50fc23f91112685518602f805b0d2551665b794518ee6325aa24c339066a227c0fe5445a6ba2d52048c4b30122179aa21cf6900e950d61cc8df4a82b057495e8083282a19dc605542d8c3a2d52a0ad41502ba0712a0ad41502ba3e12a11c77316dd4af60ae92bd0cee40ca95ed2bd0efa505295ec15d257950569aa82e90fe63bfaa06c38516dd50265ce837916dd501e3be8082a80b1e1404153fd9cd632e40cf8110a7ef0c141c7931090071cd4a6f8802a7eb197c2f146ef8dde4896180898295632ac491292b4956323f45588900a7e725044ad897f127a121c0a450cf9186433c9fa835ea7e3033c2f353e7802e1c2c9db53e5855205ec03053e396a22efc5cc947917b94f865f3866317994f5e2c584bf0a194f4e12f8894a3bb0c148ee830aa79b1efc47953bb835e2a0a0ccc19900254ede3db87bb0aea14b29dac3cd088a110c00c53b180be1564a6853ad919a376a9ced0651402331c715518d9232463448b539780ea0ce2112c88f0b661d6c3ae84e304494e5645b9014a71b27cc6b18e6ca17342e47365177a2ee2ffa392c7250bcd4e2e5fe8c071016300a9c3c70f1f261dac00d8bfe98e731cc70986570cb615cc00c4c7382b231ca9c2c887112617826dcc7871b714d5e21e8397036e478c23d82a505de45a49ab53819136101c8528336a3ef0e3478551d5917641fc8fb44bb913a0cec25d83349e334754978433f912e240419f88fe8d371a5c34d89668977224478c830a881b369420684ba9f1f1c047c744bb91421a446d28d0103f24e0419e8891061612ec39e53819b4a07e43488d011142177c39e94491f1d4dae6808902a6d322f46f789190892387a9aec61d1e154d6614494bb003131ee63d8c66a5431cec39c87010dfe1ffc3f983f502a64a829a9c091193a35fa4facd6f26b925361ec89b3137e253418f8abd13ea11822a7c06123b21b6c2a785e0a69b057c12f50ab8d0e42aa327c2d10c9d4a2e0c98d04a483167445c51bb911e074c07250b79232245c224828898d3347c8f39357003122e645c8c68a06f2dfc5f28bcb15f22d32814c7a511e5405610792449ebf1c1408641ab835640da077c59d0d3603bc2fc4d71917a387c2ff90c500312a9e26984d700861854553813b027a03340d681e91ae20fa2782c4d31e093cbe35791ba9e5723143598f2a9d8b15e44234e7d872640a2716c0cf0275387e36190b69c2f0bac4754d77a3b2436a475c5911ebd1f0e85f91d8853b47642ed41ab91d2248c71687c31c2e) (q (ReplayFast.packedGroup 6 0x27bc53088db0002060c4ad8feb140e09c44798663029509c62879000830718cca06831f01720c6433388f30a7a4f345e986c1275618f4059c6952841000636789ab07be0bdc14789230c6e503418f80b916de4f3c5fb8319077630240e281d514c2236c5f69407000202cc479866b02974f345e940b38f963014a5292e7016600645e986ad28424eaa000c28f124626ac31b8b6f279e2fdc1dd8c0917da501c1ef82f7281a0c7c05c81c503ae3f440378afb004207543898a6111b6255c0a588f30f7e00045e990b1113a187c39b8be10dce549a000c02112be28f44ab81d71fde02fc503800103b9052e0e2802113560a3c491863716de3f44389894112fe257c4cf8957279e2fdc1dd8c0917da501c367806f07be0bdca06831f03ae2bec4e188db0cde3fbc05f8a0703ba17043798c0504e22ffc76d814b030611da367c28f1f0918de1478f85051e0eec4918c0905d60c643678367070e4ddc5aa85110f921e3c31b46cf851e0eec4918c09038a07544d58a611a4a236c1ef82f7063e02e41758e170f1e349c3df8fb511e62d5432f80c517a64f343158bf70bc64f442529025240a2ffa31ace1722220c8e315910081671f7405941c5851e26ac46d83df05ee3a9419180b90c6a07122e0c01f0cd61704367895a8f4718c409c4637836e17dca1f46359f0a0d9c18c806f070a0e1c4918ed326ee2d541758fed0a2206dca1f87c90bee50143c5878524662fdc7d98bfe8bef16247a9886b1eaa44448ac451185d6478a0e2c28f03890eee14788e910924bea059c6fd113a02ca147c8e90352051c978400da10600320e0c6b12a521e8a0dfc8bb105e2aaa0a3c1a902ba1c4c4f789c31356298446d83df05ee01bc0df86351f96327c31b82890bee3624a8f87a3001a2224440892d15e62fa45cc8bfb17ba3f6c2ce8a0703821ba45f98147106a247420c8a4f277e35543df828f1c0a3f0a0a3cbe90b3a2bcc0ea88db003206bc55a88f30f7e0a5c39e8147154a1eec13383b507764b3c7e186970a2218f255ac65f0cc61b7c3158bce801b2aac712883500191e8e45e90970f33389400c45f7835206fc2fb4637835206fc4749495087e01fc4d583df05ee236c0d481bf0c6a0c7c64f815d0e26426c41b915b2a52420c0b086951102222c31b80b900de27bc5308cc711d224b49428af317d22f742ce8a0703821ba45f98799179e198c30b859b0b8e23cca32829718851e660db862d24fe179c42e8ab48c6f26ac1ef82f7063e02e464f81d50352057453088db11d218dc496928517d22e645ee8edf20a2167480286e9183918de4968b508c6b0dbc4968c0125fe2e620dfc1a911d20c641d6892d037e0d9c1c2836f070e2dac5cc8b51087a06dc8f18f0f08f64b1c172924d082a0a24006864303c705fc98a41bf82ba06a41ef8a61125a2fa4557806f0e2628dc4e189ab11b623a417b8c9f063e1e6447986670cd206fc4ad8fd103c60a3c5b58bf3076a0eec20c86350c6e43343d19285101222eca8a8642837f06a40ae8be90cc62f3c5578af30172075417b89c314c2236c1ef81bf140e1bac60ed3cd17e51e6603781a907be24b45578af302ba2fa417b871311b61f2c2878a070b2616742cb8bdd179e1ac445e861f1b4e3962367d073140d143e46d86f90f9a1e620d4c15d14c2236c1ef850f0f7e23cc32f81a90d9e3074741892f24f13a0e941861f10a233c260ec6cf035229841ef88db0a1e1efc479865f120e23a417b8319075a3074144882d087e0b8c6318f7506ce3a0a7bac47925ae54fa741c59313560c7c05c91c30bc930763678a6107be236c28787bf11e6197c86d4855a8be2152367c1a914c20f7c46d850f0f7e23cc32f815d120e23a46ca86b1125e3074a2f86cf10ab20ac8ac81af00191b3e48381a9250636520d4c8db05ee143c0378a07125e0eb453083df0f7e23cc0d4815d11d21b3c60e8855244e22ec55548558de21ba49f087dd1792198c5f146cf91b60bdc287806f140e24bc1d68a6107be1efc47981a90cbe215474186cf21b52a1e4408aaa8d9f0a2436782e310d61d9c54386e5151218547ba4a87929206d43ff8e428d9f0a2421f855310be1b3c3698a869d072eec37886e907861f745dc4a8798c621740308a870bca267691b80e490ab236c17b806f140e1b9c49789ab10aa1ad41448f5d117639dc938843f0efa2d749e78bb890ab0eb417b850f14c20f7c46d87bf11e606a474145d58d9e41b20d4c65f02ba207c412882b105a214414480190dc206a43ff806f2459143e4ce882b105a0064412850f02ba0bdc037892f0baa193c2208bbb223a433467692788bab175468288548bab01bc4ce882b105a0064412850f0f2605744d583df11d20bdc18c83ad219a48b465581af0baa07547528367070a11fc1758ed28bab20b41448c5f1d2220ac00c87370baa1cf242ac92f133a143c0ae9279105620b400c81af0512317c748815d120e26ac53088db07be0bdc8cf923d06de435c6ca85930f260dbc18f80b923861b8c2f288550cbe1cdc0d588f2a4f343bc2ce8bb4a23b2eec93c806f219943be4978bb69ec324bc56b4c69925e2ee24cec50f120e26ac46d83df05ee0c641d69283143201bc4ce8aab1102222c45d8c6917b25564866831f1ec23652634caab11762234445888114324a0c0ae890713560f7c17b8c690b3a) (ReplayFast.packedGroup 6 0x467c58583791e16080c57f839d03fd080e30d861d16362c5c2c88ced0d6217fc653945f03220fa20ffcb3702de2cbc4979049162507ee450906a839722fc1828de682df19bc55a80490096018c0328067008e2cdc0e5889b02ba3bc40948e9b1ec6101c48f8d9b0d161a1c47f895905560a8497a8b1711c605bc585859725d62c3a0e5cb3700c601940248067008e012c0948e9b0ee62c1c1c2893106762c4c3fc8b2b1b56070458b8c97163506fe03180650092019c023804b02523a6c044808506d6557a094c1fb162604a44988b2e8253090458381fb162606fc3be8129081a072a094c1fb162604a40e5c92f166504a612082350252072c0df877d1122221c7eb8731148106fe1208b070252221c0248067009601940238063037e256411a81fe83f709045838129110e0124033804b00ca011c03181bf12b208d41018b2f03f607fea6d8c371666170c0e581fe83f7080c5978129111a07ec3f782bd166507ee1018b2f0efa0904094888d110e224411a8ffd039607ec02f82bd1ace2cca101c241160e080c0248067009601940238063037e25643bd833b0ff109063798241025222340df8235057a2ccc20387231e710af64968923057a2cba391c39d080e3d8c3918559165e0cec40082a7287d1c8e4438f8084830904597866f04822cbc094830b1126221c39182031e2a0cec591472395fe185446d80a509d312cc2f042418482080c2748b332486029478544e982522234497892316260af63a28b36848304a411a876723b9080e094838506f22c1c1828b0a82530124033804b00ca011c03181bf12b208d4044808b0252075427494db0dd61de41018b2f0f8230f45138d251332290c15e884d06f20e241c6880d16162c4c57f9357166d080e1208b330092012c031806500ce011c27494db025208d43918b0703fe080ca6383850e0e0aac76689031e2a236c57f8a491a822c5a524c617069e2c6a46dc61d0d0e2c5a391c24116660124025806300ca019c02384e929b61de40df89590dd604a40ea83bf1626101c39182bd1326349438d8f150f7e240c645868701491c8e1df8b13071a322c57f42418092012c031806500ce011c27494db0ef204a40ea81bf12b202240428723144e266415e824106ce0de41c4820516162c4c461835d09d710f452744e98df625fc27584e9046a04a44bf86fb0efe1d847c190251052071c4128b371a2a24ac46d8b13166606bc21d8d1726b607ea274c4e912ff2cbc19dc92d12620cec59944eb91762cdc49191c5166513a637d812909d63ba43bf823512fe2ccc3f7873509ce13a4524948100c1292602d94d1036a366c88044eb912e227c5998a49160d04a60248067009601940238063037e25640948b0709d62ccc61b8c21164529260248067009601940238063037e256461b8a49164530de1c281e10ef20a6469a82bc984313ac5998a49925a2cbc4bfc77d0df6236e2c88923125e2cdc58988bb104a30846948d8089d704a458383850092019c0258065008e018c0df8959081a1d9c27585c3165e1dfc3fc44eb8ece0124033804b00ca011c03181bf12b2225c3fc897e881b0e140248067009601940238063081a2cbc2e188971132536c58b8f150c2a185c2758b1a8b870e140248067009601940238063037e4154a6d81e10ef20af44c989911e2a1854883804900ce012c032804700c625643758d250e3a12944d5806f161e414c17b92390b860c842c98fe5162d10361c2804900ce012c032804700c606fc4ac877b081a1fe6033806500c6012c023804929b6427469a90a6881b24c419dca2d162504a609488db166504a661b80b906760214043889b18de0efc5898407066e0e7457f812912ee331c78a8b230df61fe458f840d162e3c2c2cb87671491103606e840d26d531be44d836707120cdc2038b12986f0efc58988db1666226c89e48db877e2c4c491892d166e2cbc61088bb204a2aaa379cb13077f24bc61b8b3286770cec3798b1b0c2a236c5998923125a24bc59b8b2f1626308441286b1077e517c9548e5891b71bcc58d88c10c2a226c61b8b13080e0cdc1ce838f014a1a1c83884db27fa12cc6bf433b8676236c599889b067a101c5898c379262325459748db924624b44978b37165e2c4c3a2c82515550cee44088bb11820cec58d861b15fe0e743a241bf91b606fa60ed25d0d0a12f42f141bf966606fca344a4b8e061f7440e87b69283225c52548db92822cbc46d8ab592622c4a46dc941165e24a446d4941928208d4552c703103a1f7c3db87b510ca218c46b82bf0ad2151c176801918a601847ac890302e6221c63785b8837f06fc527c923166d28f614f8d9a88c30224043841b08c125064a0897f8f062cba4a0c93112522c4c46dc1bf166d1d9625985e68de7186c30b86f28e2724a459746f3962e036c57f46cf8e061d9495183608cdf24b4599466b966e199e4918b328c6f302c98291848b831bf40fc889f0e6d14f61828c368a1f1c0c8644477835e1b64147c82310d109c61ce943e83af0e6c1f88307262107161728060830718ac44588811a39052e03091d91a35000646d83df05ee29844d5828f038a0754491863716de50349e7831f17ee02e400090070295000636789ab07be0bdc14789230c6e503418f80b916de4f3c5fb81c503ae3f4403783bb18122bec01081d50e26))) (q (q (ReplayFast.packedGroup 6 0xbf4440806f02422c0c033806500c6012c02380491176230459b8b1b11c2109c495892312522c4c5998b2f145a05bc48f8c5129b6256458f86eb0d32464c4048d26881b1444440840d162610dc22d440d9102103222dc45b166d17fe1d08f8c8a231444597892d12622ccc1208b128a232204288888108b62cdc4468121160624bc5898d271c2e243c7e388548a23441c599440d925e24c420644eb8f1a47ca22dc923125210365999107165d0fa60a98060878f339ca6d43bb91162204316927f01b21762120c88d11020fdc2588fc7120102461ae943506c902160428b13125624c459b9207165d021612085c31e16048458180850f1a0e541e38091165e2ccc1758d471c2e13aca9f424184822c6c04281211606185430d861715fe2c5c9768fdd113a1e3483485d8848309045998d5b149d09065168084812302140908b03078e2cbc3f78e16810b170c033806500c6012c023804929b6090404280911e1505be2ce8595163e0a1458b409182422c0c3b58311164d02160428887112603540488121160605bc1aa8f3082df0214443889301aa024430a830f02422c0c0b783bb1635024630a8aff0c3a2c5c2598af101210eee1ca81071ada484c71f8f6e82df185406a8893110e04845818395010a2c1c30d861715fe2c5c0db8511008612cc1018f4f165e2bc48ec868502de519a120c12116060e5412083bb07d22cbc2068b1b0c362bfc0db845a881b048458188c523fa0d7c1ae8b0515fe043c10e8f6f0c3a4de458b43e98c2a048458183950a222bfc30e861b162e2c6c3c78591118a3c148de835e877709040908b03087a1f2459b8929165e16244918b33077615ec69343bb8c2a062436d88db15fd0906024804b00c60194033804729b6170c0908b031e16339c1e38b27165e088458e92090f9106a62bb87c8810b04845818391081a0212043d02109ae2a5c30481e90b650216042830502422c0c1c880871646227c0fb83bb152e2224669821d07d1021e12085c31e160efc3ba8b130bfe2cba042caff0482048458185c300ce0194031804b008e012404394db010a4a4c35d40858092012c031806500ce011c0908b03010e536c0d48b1b0482170c04286bb99ce3a6a043c3910f1a428a042c0e90c562284182812116060e4404280870442376c3c388cd1f822cdc94790b921522c7a0d4c8c50c3e169c7958f2f024206a4581424182422c0c30a824115fe187430d8b171636354c79588c51e5e06a600c90e3089a1f240d48b3684830c140908b0304822c6c30b8b17057b0dac15e424182422c0c1c882408cd7226c2038d231aad170e1b381211606170c585836f06f60dd45838aff162606dc33582eb233609c492e84071666293c337c58f1512110414480190dc215649d4466b82422c0c597892d06762ccc44d8407207e4b0c2df8e748b870d9c2e18aff070e0e2c5838b130bfe2cbc182812116061c4c59b843d0cd64bdc957466b880e19ba2ffc1211606467c2ff866a8ccf1e2c6a345ff85d604a420381f31c3a366c0da8cd712090f1e0908b030eea1dbc5918b2706220f1a2e1c367081a2c1c1c08b13036e0484581845b165e0bac8cd943f0e2a1f2459b858912462ccc62987f51aba3f34370440d877e2c4c0db840d165e116e4948e47166d10361df8b1302422c0c6ab919f080e19aa1f4c3bf1626159c59b892912462cbc64a8b3287771e347fc436b967207a407242bd81b6228459c81f324fd090646289f484070354259938482df0484581806700ca018c02580470092314c918806127ca2ccc58782e5230e0eec1328dd71b720814515878d166e3a6c77294da824304841c68aff07122c4c1b3816f036e18c44948923165e2ccc0dfcd5d220104860b781bf0242199a0ffc30d243d06fe389816e835324ac5894121824232545834129860a226c203931a824306a418c816f00c601940248067008e012c0948e9b0ee608d4785892b0c2a2c4c628891f220e2c7c4ac8b0f05ee33545858121145a1aea090c16f00c601940248067008e012c0948e9b0ee601bc0428087132626444cb83c1145225e42c9859d0b2e2ba458d8b17098e231471d8a0b0c1e02e457f80e9024106a618c816f00c601940248067008e012c0948e9b0ee608d444b889929b61aec58b86e903c2264c69289ab12561c747858b130b8a185430e861706422bfc58d82f50dda2c2a0b7c06300ca01240338047009604a474d8773046a2cdc0b78b2f03522ccc0ff8b130712080c58381bf1102225c44c94db0d762c5c4c989ab158a3c2c587861d0c2e450c8ff8ebf15fe2c6c59083e8837f080c58381ff16262cdc0b78b2f03522ccc03180650092019c023804b02523a6c3b99207220e2c2c58781bf1a423b0a101c6f303ff06a4599816f165e2cdc65b8b1700c601940248067008e012c0948e9b0ee608d40428c95240e28b45838b0b1f56536c35d820f05ea07844c98f0b08b626ac6d741a982de2cbc59b806300ca01240338047009604a474d8773125e2c4c1208b07070a3c2c1018aff04822c1c1c2892f162605bc5978b3700c601940248067008e012c0948e9b0ee601bc55d8a7f03fe0e5c585820f05ea06fc4c98991035228a461f8b0f0ac20d0c21b842f1a0a273c58d86f50be61d2a120c92f162605bc5978b3700c601940248067008e012c0948e9b0ee6) (ReplayFast.packedGroup 6 0x1a6449189290bfa2bdc5798a0511321a1c0388a2f14d62bba392c08315c6167445a874100661c9457b823311321a1c3958af3192a481c65b87ef23b601c45678c1115ae2b4c8298e4324891cae3928af70d0e422c0418ae30b3a22d401a893115ae36ac7b183f715de2b2c569905323951c964968f6115e61c543238ac71586186c8fb46bba8d6129482b4647836e18b4a10859106460a2471791d908c310fc42e423391322a42041c15d15f6020c119840b92462bda041c15d15f6248c57b8677010618540ae8afb0e8200cc0188035125224ac5798ad72746191c2058adb1c86280a041c15d15f6020c1dfc92915e5020e0418af7046619dc45a8033006a4e8c2c88ae70c8e1b6c69c8adb0d2a28c430b89db20c908ce3b7876b15e64e8c573408382ba248c57d40078ece22d42f68741006600c401a808315c616741df86150c2e186c56d8ac3000e2b9c69c8a3113b617f434a869915f61c943a08af30f2224c456b81b707421bb414e82e51bad001e1df861b1586185c56d8615000e2b2c3a0808315c616743c4878d098222741198460877f001c565874101062b8c2ce8767006600c401a8e7f1e161ba41c28ae70f1a2b1a003c0070e82020c571859d0ece22d42f68033006200d430a86170c362b6c56183bf15ce34e451889db0bfa1a5435d87910e4b164441f81890e473d8457b46bb81b62a0415e8043073e06b41858305153e04ea1dfc61715b6228430d8ac30c2a1d040418ae30b3a1e243c684c104660efa003c74101062b8c2ce8767006600c401a8e7f1e161bc43748aef15ce227c0038af7125a248c7b08af315f61e2c8cf8ac706f22b3a230c78d15e622743b38ac7070a130478586150c362b0c97684610e7a223c2e1c7010dfe4fc2230cd01125a2bda1dfc0db0bce1c942f188930e7a47ec8ec42338ece07543958233159607c406d80e50bcd08ce5638af3116a00cc0178031006a0e141218991145230fc6b18c2f15aa17f44948aef0d2a3c644968afb21024f020f7d3c31e1505be3c18d9f05863d72090cb8d0c2e2e3a08cc3050442376c1c892931f824a3c19c408594aa2b944738bea80cf0a0c13d8157029e1484030406580f601f49da913880c71bf48e2404b8b3603d49c64049904a4632023c0490096018c0328067008e07bca6d80850eea08cc597408991761c4a042c08904662cbc494892d12622cdc5998b13010a10dc120891b256e2462042c3bf04662cbc4988b13125a2ccc4948b37011204845818b0f010a05bc57f83a1036e0f1c23d81190b0a34b21e3c9af0d1a39d20b7c16f162e170c9ae408584662cbc4948ef111ce021458582fd077e05bc58b859712622c4c4968b330092012c031806500ce011c0f794db0b860174961858b0d162c1c4d7890315fe2ae430e80c512b21bac38b43bf82de2c5c1198b2f12622c4c4968b330b86314c2c5868b135e4d7457f416f84662cbc4948b37125a2ccc4988b130092012c031806500ce011c0f794db011236ac845895918a61bac0c18aab059e05ba119c233162624ac4978b3716660484581806700ca018c025804700921e3c2c88ebd05123a1474d83bf1102441c1e3423384661aec59b423382421c5458141ef92fe1aec0908b0303de1c5459b41ef82422c0c3c58089010a2c4c495892f166e2ccc3f7889722560fbc96981ef0465103644e862109823f74578433b8d0a432a045c8971482295a044c121160602245938787081a1aec59b8dc701162cbc2c888251d7a46a2045c931162641fc3cc4089881a0214585806f0112019c03280630096011c04580490d762cdc77883bf165e24b4498833b0ede2ccc58994db0dd22aac404816f02c2420c1658b1b12b2167447187c1109a29144c282f305fa459c587416f966e2aac4048e25010a2c2c037808900ce0194031804b008e022c0248289003253746d38835161e256482982fd0f82213452289850b2605bc8e1860916350efe35d8ef1166e021458585c300de0484581806700ca018c025804700921e3c2c887131d7a2c3c144871516260efc4978b0716660f6441f827508c22c5c4ac89d50b2e51c238ac78f0b223af41448d271c2e0bac4158019035e3ea488886e08e274ab475f882b26b11bd67ee90308bff0bac2ff46f38f1a07dc19b889108b735d4185440d881a116c1e3c06300ca0124033804700963a6c0428b0b161e0bf444685c300de048458180890d762cdc77888bd11ce2c6c1e3859d0c2a186c30b8aff162e010c27582bd29b62c1c374887f0dda2c4c20d894c8ddb010c1d081b71e6245f40cf819d053a0b9491d46bb82422c0c495892312522c4c5998b2f0cd7385c39985118fea314a1e3cb0f111a222c4408889010a2c2c2e1806f00ce0194031804b008e01242f688c7120e3bc42ce83c716260efc4978931160e2ccc597827507b247144ac8461166248e44ea43c7961e057403180650092019c023804b1d36048458183c7165e0bac3c785110cd63634599869513a6517c48e80191c2e3ea40d788550ab218d481343c780c601940248067008e012c74d85c306760f1a335c9071de2239c2ce808516160484581806700ca018c025804700920bac3c78d8d13a6349c8cd881f15fe256437890048a23021458581211606019c03280630096011c024866b238a2c1c78f94da88b70214585840d161e)) (q (ReplayFast.packedGroup 6 0x10865738779214101ae22c872300d62b3c1ba805100de00c421089bb132a014434388990e6201ac567837521161ccc56990f307fa29345798acb0ef64282399c05111321a1c47e89b713561cc44988af3192a1fbc5658ac515cd1cc60038aeb158e24ac4988afb25a62bca210cad5157a2b2c56983fd21150d2631680250d0e422c67088990bc244fc7c4841080d724ac0358afa80a3014457d83490e61106e26d8787072a21bc61989d71ebd0d261a48ac700a22bec494892315e619ac57b434980a22bec1a487308817136c312850a86930d243b3877915ce1dec579800715d61bec0288afb08163ba44918af70fde314c2c8890310da0ba46cd440b86921de4573805115f6225c20543bf91863a2c812927a87731bec8ee889f1dd2530492f434980a22bec56d834915be185c7858929124624ac1b38379071a0e145798af715ae2b3c5618acb2582101c0db8c8b1aba4daa1a4c00715d623041a48379071a0e141c48acf15862b2c56b8107077232fc03f84e3044e3ee21a4c00715d623040288afb15b624a47858af30c2a187449584db0f062b0c56b81b70b223d44a109251115644044038da08523225c82a405180a22b7c0038aeb0d6242f46828d330c9e37ba080c4db0f0e0d2c61840698f0e136c314810080a32b6c0348acf00a20dec1ba836f06f22b0c56b8acb01fa2b1a028c5ed00de185c5478a09137e001c575803300620d24028841901074c0c144406980d22b5c035c931240e2bca034c00715d610f48ea40518bda01bc30b8a8f141226fc0038aeb117600cc0189137069100be8cf9356800f01bc0038adf006600d40418afb0e6621243cc8ac300a211642108aef0de2106c3b48acf005e2b1c1d082eb00d226ec517874f0e9620243b3876b22e221ac78e8ae70fde161c4e9953e80d32b3c0038adf006600c456a834715960bf41df8ad2805f01bc0358033005e01a40188773284e28cc4cc89bf048a090c14882d9134227341a4834705fa10ba3b4cd8929b2387a20dc00715be106c5638379070a2b3c58c8aca8837001c56f841b159e0dbc07e8aca8837041c3b48d8880a32b5c3cc8ac30e66001c56f808315f622f40378033006200d435892a50e262b3c569841b00a23d844dd8af7145e20323ccc733000e2b7c0418afb117a1fe456b871311b62b4c567841b0f31236e0418afb240e1cca3ccc03100de020c57d87330f3200cc1a489bb145e1fe40038adf117a00d435887131ec22bdc406c91704ea202457786f10e9d1fe60038adf01062bec39988bd0ff2203445ad3ef1c3d20360038adf01063c8457d46c38d864c223fcc733000e2b7c0418afb117a274c3618c7e884322f440f84208f330dec1c58acf233e2b5a399c08315f6001c56f8af30e662b0c4988ad71a0a1dbc0038adf006200d420c843d13a610dc567909715a60dec57782fd23e11cce0418afb15e6001c56f86290e651da671f8e1e8e67001c56f88bd12622b5c3588d05122e06dc3d389d28843425c4e98918877f22f41f8830729ba3fdc70f4083877e020c567842115860dec3b48ae70f121da45738033006a1ccc3fc476980de00cc01a876b1a721cce51989bf0f3110860418acf00de1d040198031006a164439987670ee61dac5638ae700861da42108349137628bc3fcca6b15de25042054421883210848cd8ad68ed32b3c1b3836f0ed22b2a399c03300621ccc4dd91a315a61e641b3836f06ea0de45658ad7158e0fc46724799806200cc03789230ac22bdc64a8aca8e6701bc019802f006a26545178a6b1a721d345778ae710121f74434886305aa1e2c563837904891cc64958ad68d7723141cc8d6e8bb31acc9af40838106248c494892b15ee2bcc56b8591036e0e5c6ae89ae8107001c56f8ac301062b1c1c685d9159633a430e8adb1252248c4958af315ee2b5c343901d12091766561838d0ee63c2c561838d000e2b7c30a861d15b6354c494892315e62bdc83e91db15ce2b4c17b8a52810724a4491892b15e62bdc3358ad680c7227c1cd86f30f1607dc92e87f11e8d001e35d808315c6167445a8031006a1dbc3b58af315ce001c3f98063211217f430b86951aee2b6a031c6bb0ed62b9c3b78af3116a020c571806315f61dcc563873115ee001c3ee8aef0de21fc42ce8a0107820bcc2ec8acb05ea2b3c45f87988bb307dc44f913107363d82003c73115ee1aec3b58ae70ee62b1c3b78af300c62bec0418ae3000e22d43998adb20f640d42608fdd0dce22240fb81f515961e6444e859d2112185457885d88f33020c571873115ee23640318afb0b3a22d40198035140228145038001145e0bd4569874f159e20244a747338bda185c54786631402331c71584a50e7207dc565892f1bbe000456b8ac315a645c417584370bfe20ac91d8f868e631aec3b58ae70ee62b1c3b78af300c62bec00388b50bda00cc01a87ef1952471437388890e562b6c30b8a8f140a28bc3a78809122e3f5448c886523ce15b488c472ba06a07d46d240638d76020c571859d116a00cc01880350d3217f45028a2f14d62bbc3b7876b15e62b9c491806315ed1c9634c8afa8d77020c571859d000e22d42f6872515b6185c547945b14021bc43748cc715de2b9c35d894115ed1aee30b8923125a3d843318afb15e61aec715472581062b8c2ce88b5006600c401a872515f6) (ReplayFast.packedGroup 6 0x2b3e1828e7c959701d42f24ac78e0620c43de436b91260daa25dc0db073e07dc25d4a578986295a562c8c30eb925ae4b592f49437113450d4ac3911e486c0724abb898250ca55ac78920692a7e47e88ff0d1e314a057c19f015d2a4631785e2951f12f4a194a818e161eea53fc61f17bd29e62af8f7694d71bfc38080cc94af1fc439c4a5383d2075a527cb4d0c362f62524cb4b0c362f5a522d13b1c2522be13d88a2808f22bc1b0835f040a011a3e6c5b702b6196a3e5c7cd0f96201a521c437048105d644688811abe07dc3ff939f02ea1b823b6c76d136d287e49e8942942b3d345ec4a0d9e462f2a023c419008d281649a88069407250440349f9911622048ec84fd00c1011e50f808c800f001c02393f28d37001c023869a93eb011c003922893ab001c0238c4283bb011c00381dc939f001c023911a82d3011c0b448e5808e001c47246a5800e011c35240f9808e03e24e6c0071f7d1f6602387d89343001c84c4671808e19c24cbc0071b8126560238007259d25fe00380471f85259e0038fea80af001c02380568ac7001c023856292c7011c0038a0c80ab011c003805492bf001c0238ee092b7011c6144879808e001c43c4429800e011c2144959808e001c7e24005800e001249fc007127d24e60038938927b001c49e4935800e24d24abc007008e309a4a1c007008e259a4a0c047000e258a49dc007008e250a036c007008e01b246dc04712bd0136023804c90df011c4ad480d808e24ea403c04712ad1fe615591308fd7208c6de47b99c8a152c9f347999e161da689a838d28162d0a3acd44517a51d3e75c886a8e8b18c4a96473186c247441ae4725917e207c84d8a590c851b768ec909486ef167434c83768c771e3c28146358f7a15cc8a945d99f32140224ec7870e061faa1a7d14f15b903ee1ce80fb050a1b74896834e850b06dc314828522010d3e07d86dd036e18a450a80fd073a1764a30828525f60c54653858b24b90afe3b98bfa806b49d401a425980c2035ca2441d38c520d3c26d8a7925c21c1c729400f880e0c54399800e81f71b7407d4139857e3bba07dc13902ba1d1424e8c6101fa0e7403780fb138606dc3189049037e0214a4b82fd140e074c1eb925d0806162c0c489af0d6a0a24888854b265211fc8b487b9292a1bc483f928483a7057418a90a50e6611eca30825905121b7a0dfc3f1250103ee1ce80fd037e04e424e872514020574630806f036e412431a8f0b0ece074c07d92850ede4c9207dd1330df622ec07d863b019a131c75087a28e4b41242808635a78624b42fed34b17b9140678590bb16d63c545f9449d8c5e036c60e8724865318bc39241d396c21dec5ee41398dba4bec1ce85010dba17f42c587690e621d3c4d7854b0ab218c40db92c90dc6017c31a88630a061e9c10086c70272074c40e849d1efa005c8e941d386520ccc927920d09aa1d543ac81d3019918d636e85fd0b1626bc34281bf0c691da61ce874f0dba17f42c581b70c621b8c4d785590d0a06fc1f8847b086a00642bd88630c6b1d9c31a8c970ecb2f444918bd28c6b2f844918bde8bfb18c492e87250a0206dc07e839d25f6164488087310d2617f406b87688a0318c40db85010c6a508492e876525f51da6183833502722ca496d83d28ecb226c4fc4501873a1aa435680190e9e140481f934e8e9f18c40db859128c644023a2c39d0dba1d12392c725261d1d163a78b9a8dbb101c44d80fd073a06dc3a246358b1619d436e41bf8eca0de431a8631037e2e6c1ce874f836e248c4968b9d208e2e6231ac76506f218c431a8b9d124624a45cd8c95173118d60db830b111a0e743a78aab02721e9c19486348e8b32543a247238616224c443862f0e451d9607e91348e9f22348938e25153d1d1647f873389020a9c18a47318c6206dc880818928c611ec1428289182e068436347258616224c443872381b61d9231ac88d1c4a120488c847a8bfb227ca5f45d9836e0e7436f85d9135e1abc2c5801924ba52e2210c6b10dbd0a162c8818928c6093635786b3003106fe0db80fd073a06fc9c040fb8dfe1dfc26a88bb0c7503460db8afc80d73ac4057833c80a316446939025035e18d4018cea90dc5001e0188af7000e2bac4918afb125a22ec579803115ee01ac56b800715d6248c3a28afa806b517c00c403386160342018c03100d628b456b403180a222643438033006223f2019c24d158e01ac56b8ae70eea19ac57940318f7e01ac56b805111321a1c6a88ad308422b2c17b824d158e0a145718dab15de238c5738033159e03ec50087230e62001c575822100d62b5c028806f006200d42f093850b26354c19787250bf91cc60358ad700a22264343855718a62402391c0510c2a18b47858387158503ee37588e300a201bc6928a071ee2164c2ce84a501f62b7a019c6eb00a201bc019803106de0d1c4db8d25140e3dc42c98f0b094a5132210c24d158e0144343806b15ae001c575802b120909360358ad700a222643438d5115a62b9c6d58aef0dd6093456184211ec62b2a210c38d15ce1de402882f703c2108478589930c2a186c6a98e5a849b2b9c3bc806b15ae014444c86871aa22b4c6d58aef0dd60a1457188e300de18b41268acb070a0bdc0f0842120ba264a126c0510d0e18b40358ad7036e1b946d5890501b6322c1ce91e90499)))) (q (q (q (ReplayFast.packedGroup 6 0x230426d8f511ad253b43b084b5086a3c4c2878da882632e1c5e98b55018a1874756806f173a2f84a7c8c5501e2020434b8d15085e01b44e840ab936e30fc6638c1d205e117a020c313215900de06c877f0df6057445d89650262173c4128dfb033a1104225875b006e227c60d81f721ea14fc25f84b506162254055833d1efe0ab4a618412806f241c06c86fb11761dfc4b285cf1bf606743ad8d95089611040c982d1104a04c420c82350e8204dc1d283730082081401b82f109ee13cc371437397ba24c45da404180822d445cc8b83175a51ec67b8bce80830ae403783730bea4a547598041137a276c2fd80f10fcd010615c90531d6626dc4de89ab140e276c546848f0fce03c40ef84cf13c6279c4aa804112ae4c9c05e8c330df224e23f3c93116851d6e65984db0ba316cc30941378b9e22ec3bf86fb1bf605744b2819d0326010c06c877f0df64d7c31893d7026e05f46e986928b9f1dfc37d88bb0a37259448b413191761dfc37d882f093a4a443ad844b04361f9a06cc0d924ad0386812922e81b3036444e84c12a6618ac8ec85e281b3222c7ee889d098254cc3bf8d9901c245448d98ed511261bec83d85cf0a3604c42e880d927da3b8c50d94ee8ba31dfc37d907b1fba222c44e84c12a66366407091512366173c28d85d101ca32740bd89011a65146e26087ff10a203647cb41318a363f74445877f01c2173c07292fb0efe22742608d992a66454437d907b16462b7ca618803193a36dc286813105123c221abc3571f81116e1cd845a8f0322743808dba83d707ac3c0919481a703942f085e5097a034c0304acb81ca22845654d67850200626afc2eb08f2355c8b88193204935564978b8a9a8322ec8da46f3913e1bca587c62f161d34d63ff90be994b22f493a8ebf0032387ca5d4c1b913e306a4ebcca512cd13d66cb882310c642fc27a80610a3a15f2307c6250c1d108631381b7084122ae0db839307e210c423d460f918a136c3c189d7115616cc086860e88b7227c0fb845b23e934cea61882f25f5348653590229a3b22043894d1b906e387a575c2e310a6190a3a7c715241d11ae037843f088210f43a7828900322e540db846d105616245a6886b06f61d9c706874f036a10fc22080190b1211b49d48cd717fa1ffc5f7882b1b2e10f45ca81b7169a0dec68b8a8708d6119c8b98cfb066e2dfc5758d2716cd1d3e21b8ba9087a2e5417e843f088200642c4882b02ba2f94473828908321b843718d1b0e9e4764344862d0c3e42fc3ff8d97169a2f64721837b2481346e21f84410032119488893a88e9f10fc22080191056162414486e118de2ff43718615086e2ea421e815d0e9e2d9c6ab82eb28822dfc9d790368e9f057421f84410032162414486e1105631bc3718d17150e10f45ca84371a3615643a74d17911a2aaa3a7c3790c2a2ea45fe86931a2e05f45bf833908d21d3a68dc43d172a0de421f84410032162414486e30c2a20ac75c88629a2f185418c8631206d345617a82ba95d707843f182ad05422fe414c8aeb144e2ea44d98c9e99c3164431593b9051235dc37182e9035e343c00c4cc98f12130431585910dea14340fa80448deb1e24260862b0b22476437a8f9685470a8c61c8018997f22748334c938a26198431e4c8b87423d5a63fc6bb0b6531ee1c7858f0b121f2443b4c758b224404637d48b1b353166175944098a318849724c4383ea40d261bca330c1a26fc95c4c33970203145a74c2f927a27aa614c7070e0a0334a274c278f6e4674434496f835a040c09e493f802a394a064c143019224fc4b7497593b2430a379c6f3199212fc92e4957868a25d409243b391c21e7c3d085150a2e144c135826d04d20ecc4c189f312ae20343328f9e92af238421489570d3e464a1d9c8e106060ecc49c890d0d3e255a610ca3513061e7c3d083010a2e144c1348a04983b27cc4d48fc8967324e4214890c964f1f048538cff143a16742d185a5145228d469d90771c922c9a59bc9b318ea33e2599c6af20412cc60ab83ce965f12ac3308e2a82cf29b44f78a6f13ee19942e481670c7d1db617a876d18cd2cae9c88a92964f24e48314b2382ba1c0c417875d0eb6136426a915316430b1cab041c7838e08b258fd0b308f52ab603d844b27f50c2644f830915592c6e0b89160963302fc0638a04962f2efc1ba8b9896271374779413b9ca604ea2ccc395062208842cc45ab91321a1c0bd82ad00c229442a986db032a155c2f085ab01ca27e458992971ec63272589c6db032a05ec03089af01b604c42088eaf216e324c7be487b90f60be417d871d000a504a587c4c125aa170e44785c29617220c44785e48b1b1e3c2c6850c960f0d1c581c5f31a712bfe26c85870a15170e44e85c28b0312f403042a380860e642c080611c0e12cc130821927fe38b2130c2610546098a2c0c4bd0b02143257ecbb71256481c5f64afb8f0620940b7929a95ef53a43214af3959a3314a074af190d216242c793bb00312bbe55f918895d710dc62c83cc95cf0c1c74e4ae582ba290c45183cd1df24d32571c89b02fa103c19c46bfa1ba1afc76b4adf917620ec8d94adb8fea240a55dc26b04d227d24f0c9e11c71287e1058a1e8e6306848c5430f861e1cc2395cc7b0ee110363c68abb081a34043954ad781ca17a256ac5a720dd2b4e18487071129) (ReplayFast.packedGroup 6 0x199e79f86c88a230bac33344f385a20932120cbe5104a1a920a3c24117d213cc0a384658b2239820a3c14704822fa428884f308ca2fac3ff81b508fa2bac35244f397c609045f48d2709e62d8a2f5c91d285e190a279c51108ca2fac279824117d2051c78a892317da229c3218bd505c6186c2f2847c8a2309045f4859108ca2fac279824117d2051c28891110bd62f8c3ff81b50dca18544918f0b17da1d9c575886a8bd709045f485eb1a4e2d8a2f5c46517d613cc0a3877912462fb44538bd51e16185430d86e50bcb06dc5a4451184822fa42328beb028e21a417186430d491196232848f945a2f8a232c14704822fa4242848f0a221194369885f08f91446247824117d2051c637890319ae06d423d847d0dca0d9c17586151e2a2d8a247c24117d204dc5bd8c530d16163c3fa886310d21d9c175847316c61b941c28358890b1214629868b0b1e1fd4370847310d112161e3846519ae217c79244658b1e469c364886126910f1e6378903253a335a120c147125a2fac1e382411556119a1e3c3c717ce24b45f58147026e2dec5d2892917da2a1c50c8a2d1a0a247432191d512322e445f1869517ca390c242846516c63584853446585be0e84232448597aa2e445a4861b193231840c1d08b0306314a232c6951a0a2f5409b8b7b038a11e423f805d00be0f5c0db86d107de2d244fc8de3178d0fa669290a717c50f1e4968beb123e2a1c2334067850209ec03380190a3a442c1f441c598a617ac23c81b50389051e09b8b7b028e12141b78385070e2fac5c88b63169210f43e48bed0cde0bac2c488690a2231620a3c14717da1b5c23283c7091e2fa4434886b18de335c3b381b506b21b92247c14708cf24a45f643c7828e2fb4494859117d1094e2198252828f119420c813716f62a1c21e8437088210fc1448b911d6a2e9400c8147123e1bcc5f38be5091e2fa43958b630b0a4a0c5ea843d1722106409b8b7b08ce1a1c6cd868b178e404420483c71691119e21f82890dc2119c62e448f950e1624687886b18de216c4804147972204dc5bd8beb028e26dc70580e9091e1794687886b0ece3c2c30a86e303121b6c0da8af50ab233b4349448f8b121792232c2c308ca123c42c8a8708820a2400c858917d2255c3f38c5c90b32fb4247866f10c2217c8d386d6891f11942478be910b2255e4968bea90b319bc5f68a8712021f9e82788fe8bcb24b45f4448f88da119416182eb16c6123c1448bed0bca2f8c36b8c6f0fde240a2f2c92317d631bc2f286e48daf248c5f5448f85d62d8c2368469026e2dec37186e10c2a1b5c5f5848f0d4b248c5f6448f883249cc21b8b91174a3ad400089b712ae319c78a820517ca35045f14137891e248c5f681370de62f9209bc6a517d2123c4918bed09e604dc416882b0512274c00c81af1ab22d8c3b98f0b0c2a1b8c2c7885924ba3ea209bc6a517d2123c4918bed09e625ec220843f12aa0a2409b82eb08da2d8c371877306b104de247892317da10fc14486a517d211044aa8d17233e13cc47487e710d23c2c30a81370db64c745e38689222245cc988497b8d4a2fa4247892317da13cc32188a705c62f543f3897b131f35f45a4497b873a06dc544495780de106421b8fa7174925562c4858f00324974a2f843f05c64f22478c43b10ed200e175839b08f11f9e3b386a51a7a2fa23add3db1a851bce45d907f1c4a2aac41c80188d830e6c37946a5925a123e5f58407145a2f8c35281290d82422c5e3848f0eea2e4407d8a1116911b065f58c9517d11a963528bea8d7340fc44d8ca11a960aac67d46a59ec632841558d9a8cdf24a45f445e58c2a3c5227bc58b135d044e182803b0d0a31ec19490cb0db606bc27b84670b9e2c1410c88c502260d6a2e7c8a101ca340c565453f914207a419980e50bc913de182803b05d6228423c83370f9207a497480e509f90ca60db862d0676497419444f3890a0d9c496892321de2fa45f6919f17220dec1bc8b4916c606dc8cd82eb1aae133e337925c891f185c30e8bd506e62d22242c48516f50a8e317878f054512161c38b4906de2e441c28b6307022edc0db8923258e159c5f6445f9ac65002217c78d03ee34847fc8b24882703d44ad43a591422bb21b9cd6b01f50c4e3c686fd263108d645f891b274a286a10ad251204904de30e80fb169104c6098815d176e28b45f54131978628b460540ab97c605745fb400381b21dfc5e98003026236540554131a57a1dfc37d88c12096136c2d78761059e1ae43098e110cad02ae3198b55170e2e745f080ab181606340988137136d04c65ce8b5517c203c4756806f170e53e468a8130831b280409bccc71356377c4788c4482632e745aa80f10c3a01bc9f481df031a1a92055cb9d16aa2f8407892bd170e031430e82f51d5a01bc37d8897183a30fc6b1834727d217ec1028695098e4e4c3b04003970e03645e98b55018a18745ce82f51d5a01bc3bf874117da1b040558131112e30746b1813717c253e407893e9068e34540ef85fb0d36263c4f284cf000612145168215070611745e141378efe03645e9861d05ea031405586fb1182412c26d8761040a0b3c1a380e9237e42f2098c77f01b22f4c5c386c116aa18747568b9d05ea03145f680ab0df6302c97d903b125e40bc74c90e5178627cc4fe8bb107ae358c4bd85910262)) (q (ReplayFast.packedGroup 6 0x14ac008465982ba123c2ac88d50b6a14ac32d941517ee4e1c7b58659061a0c1c9bb8f0a8cb319640ae848f0b6a14ac32d93631ed5196624785b50a56196c67184f3287a4d52247c15d1ed6097c24783d304f63e942db935518e5123e0ae8f6b091e40cc9188523192219d43e6448f82ba3dac12f848f0a521ecc1ea82532065123e0ae8f6b091e197432c85b705062a048888fa4891f05747b5825f091e3cf49aa87cc891f09ec87c83d305a20ab43dd888f091e1972008d43d0af61c2413d83c9055a0f448a382d100211fae0ac882325f515660ae8f6b0e1214ac3f5801702ba156481947eb82aa05643f5912c8ab305747b588550ab216dca62865b04a6148c295825f285115660ae8f6b142205747b587090a56338c416819f04a61564008485582ba3dac4f68a4310aa27a40be8015060e27c242ac67f10aa19ec4574a4393da05747b58a1184be27c24f4c5b702ba3dac4f489ed02ba3dac384852b19c620b412991210ab30a049ef8559114520b60ae882c93e305747b5903326aa20b412990f893db16dc0ae8f6b0cb6148c295825f18e648c481949e984be02da416cc0b2626475c03f85b70a52197403e937c86370d044f28bfd0b2220b44f4918f10560c6a416c44f117e3762361c8a70d8620b400c42a380861e3c1cc815d0b2218c4144896f0dc61b6c28681790aaa0a8c34949e994322e6a4f2c8251431274630e85c70b92030c4e749bd9686495499c498f8442230c18886fb183d262e37e8ee30cdd25ee17e91091579255ea798bd68bcb2c7c23f45b18bca16c248acb8315e6300220fc15d007d02be185841f09a602bc656432b8656510a464c7a115761e7a45ac8911851218645b8c7c83930724aa7412b8256429242fcb8318022f748a08bf316d6167437590188f63097c3d893d289fb156427e47298b3a1ca42fc485b850644443dc4859822e02da1d1d26f074521562d48253298a14a433d867f0cba48c413d84f307a6224456040418e16010233ed13b0cf9214e79b806090a30bdc0a289852919213600f8021064920ee28b85131409034e6d280d29023226455845759dea1eec3db91390aea4ed21f2c38107c91c7e18283610e3e2a4a3f3c70b16210d8e182889b1efe0d8c86a83368e4f3e3c44f872728051f463108cbe8d231c0437d888914d64ffc1c98b2a8bdf1c1c46445e5a0fe387a2d8d07f117634c48d54539996e22641fb8dab086e354447f8da50d1e1a441508ae489d316c472941fd87e20c1c19e8339073607f201ac8bd116a22f456c803489870e3c182835c82e305c4009413183362ab201fc03f176e24c409844678ea2366a098c03f17d204c457e8b90881331fc6ce4241917e296448d41378b2218947bc413197d204c45bd803f176e24bc2044131807e2edc1a08be9048204c4497892b17d62fb41f481370c2e18745ea8b49089334140b094571b0904de0988e8517ca00fc5db83751e163c7c09b8be30fde225c2c88d2f07dd0fa668e910685af228489d84c30e7a07c41998ad683cb262c0f240d381ca13a406942918f1a310a120c03f176e0a4401f8131178e20fc16b41638b222bea098c03f176e04c40b1414781ca22842748aca82630a240a3859102de2f948c78b630ee600fc5db846717220dd41f48bd5048204c4785892f0c2e2fac5e392350891119e0a3803f15f9112684582330c5616ac67c43e9807e2edc358816286fb0c349da834996360f52120c03f176e090414842c38b260d24630429192622fa2120c241058604c401f8bb7052211245d283e917c616448c7816f10d22d8c5f287bf06fa24bc5bd8409992a2faa1f4c2c305890b5e8778bea858b16443c4886a852300fc0b18bb6848300fc5db828902c724ac5f6413182622fb4144882d028f2fa401f8931176d04de5b1803f0ece1de43b98be317ca16443f7829129025342098c03f12562eda01fc24117d2119c01f824117d2051c358828917aa20ec5f2876f02c6263c0a3803f051220ec5f2883717ce1bc41208be90ede0b1448a8907101204dc5bd8459036e478c23f8b9107422d8c679892d145604c41f44163828e00fc14482c5122a04dc5bd8367070e179423f403f826e2dec2048bed007e0dbc6c48b90807f1f9c2048bed04822fa40a3892d17d621449378853028e10245f682410fce2fa44968beb10a249bc5f38a2d17c6058c09b8b7b1b122e4417a8be50ede202422c806f007e28ac6928a071c1e164c78585bd0c2a2f1c6d68899004a153a01fc7c105ea1dbc03788111a7633cc16b8a3b14f200fa16bc4c700de25b478585930c2a17bc72c8bd4807f1f043b78c6b148e28ec3e88e0f1eee146429c89ed13d2269c4f882d7007e2132429d05314865372428c44128ea317c48f47e788121bcc5f646d7872e0c34867466fa8564eda204c66f0483051c12086a508122faa352c85110a61fd466b8c530d1a06d423e86e109e70b44247c1a10af60062204c1470482214c4918bed105a20ac144801910aa44447d44241828e385c5b1840917d6123c3b98240891f10245f5813716f6385c5b183850b22248c7858bed0c2a33847178bc70c3a2d22204c13716f6385c5b183850b2210244d78b49196e2f1c30e8f15091d102609b8b7b1c2e2d8c1c28591028e1a1c6cd8bc708120ba443687671e16187430b8b4917aa06dca1084f308f9) (ReplayFast.packedGroup 6 0x111c186815d02ae0b2c2474157a7f60a1c02d9160810b111c186815d02ae09f40424157a5ba00e2042c289198500e61e6817107a900460088f7b02ba416a008c011007e475c04288d9033249bc41b882f103e112c8bc8039002e055c18688bf032e0d941af822d072a4bba0cbc011007e23648eb819924de055c41a85ea82af00e4008803f11b2475c0cc882f010a49bc2258455032e2fd40d8881f106e055c0cd8307113e39bc1e6814f031e09ec03084b90e7a07dc177872e8337004401f88d90072475c0cc808524de112c22a819717ea12d40ab8011007e23645cd91d7033220bc042926f089611540cb8bf50362092c0cd873d110e272462f419b802200fc46c8b850072005c8eb8199010a49bc225819b0a422bba0cdc011007e2364042819923ae49bc2258455032e2fd40fa819a849749bc22588bd0a39066e008803f11b20dbc2da41578022055c24d8039002200fc46c80850332475c937844b08aa065c5fa881f033612e491892f08337004401f88d923ae22344408039002e0664417808524de112c22a819717ea06c439e87350f1a2bba0abc011010a06648eb881f07e24bc201cc011007e23648eb8199105e0214937844b08aa065c5fa81b1106e055c422819b0ab200e45cd851d0ad100e612f90f9079e0d941af822d04a20e4412583950e6e105c66c8885007115a6008803f11b22f7c04291d7033249bc2258157108a097c87c83cf08aa065c5fa882f17fa207c8bc876f0ba235f45a98f0b2786039444e80cf24fd15660cd8011010a475c0cc926f08963fd20cdc011010a475c0cc926f0896055c422825f079e00fc46c882f17fa207c8bc876f117a22fc5ef8b9b0ba2066c8d08d7d16a5066e0088085007e236412f91d7033249bc2258157079e243c40f81a302ee066c5c28cf525e1066e18c81af21f5055e0088085007e23648eb8199105e49bc2258455032e2fd40d8819b029e063c0ab898b05061ee472285470dc111564418889111e1c2c38481570f61065e0cb8011007e23648eb8199010a49bc225883508aa1eb429083cd25ba0f54156819b25a22e6c2e886348947097c5984455832e115224dd1d7033249bc712801123ae066440f803f11b24bbc8bc4197802200fc46c91d70332021493788350a42065c2b4801123ae066440f8521032e0214937844b25e21adc6829231035e15620cbc01123ae02140cc926f0896320c01f88d9105e2ff440f91790ede20d41e689c9079e09ec0ab8197029e063c030849b25a22e6c2d68f0b0ab218544ff44558022475c042819924de112c22a825f0946320c59844a388aa0044042825f007e23648eb819924de20d425185698ad2066c9688b9b0ba30dd41b78bc107e22e12251c4550946004404291d7033249bc2e8819b029e19bc02f86358c6a00448eb8199007e23644178bfd0c16185467345d189460044042825f23ae0664937844b108a43e431a88bd1a36174231ac011007e23642dad1d7033220bc5fe881f22f21dbc9378bdf1e164f0c30d92f10d6e0a745a944a38022021412f803f11b2475c0cc882f17fa49bc96e8197050615a48d0810b16a64ce45ef44558022475c0cc881f010a49bc22584550f760f2429085b5078a18d40cf819125e2246c918888b203e128a31ac01123ae02140cc926f0896207c31a81a3035e4bc231ac01123ae066435b926e8ad3004401f88d923ae0664042926f089620d41b38569173622fc1af85eb833e4b422dac011007e23648eb8199010a49bc2258837106a0f3c4e48197029e063c7d1806125a22e6c2ac85ad86ce0dd423d8bc08ab3004401f88d923ae06644178bfd103e45e43b78f0b0c2a3c249e145218022475c0cc881f24de223471292f08a3b346c48d44558022475c0cc808524de112c3d98455079a451c446891a88ab14840cc8011007e23648eb881f22f2021491892ee833300448eb80850a3a11540cc87090ab106660cc851d002202148eb825f1f2a0a220ccc011010a066422a8067111242dc8eb40678f6e019c3da451d8022475c8c0851c8ad30dd41b78bc119ea2e1228ec0110a3a24748eb451d88aa1edc00880850f6a0a0401f88d923ae49a45cd85ad17ea112c21b80191782149c2b4851d06ea19bc2da88bd11762ff43b58f0b0c2a4f0c34486da8b6b004448b91d68b5b004422a86fd0f6a02143db828123ae16b422580190ad216d495d92f08b5b00448eb85ad123916d62d6801123ae021421b891c8b5b004404291d708aa1bf42acc7b705020a2222ac01123ae00fc46c845503621bcc22a87dd25e1115622a85590b6a00442d645b5802211542ac808523ae53a448c45ad8c86475a2acc011010a4bcc8eb4455802200fc46c8bf5010a475c3f18ca5091e2e6c95688bb17fa1dac22a8bc106ea118c4898d7703dd115622a8d96891f22fc4a7446395ee1c4a22ac43707ea17aa0ccc011010a005c141870b192218d48a9856903323e9442d943b1875066600880851ba2324400b82830e16454c2b48635033205cc93e86e0802305747b5801102b2118c12f815b05061c2c24787bd1a9e1f9c625852904a64e3c22a448f82ba3dac3f5801088c705747b5801102b2118c384815d25f64db441194f688c705747b5801102aa19242318d9725f500460ae8f6b091e14ac2da8ce30ab2196c46a80110cfe16b432c401199c6))) (q (q (ReplayFast.packedGroup 6 0x149401f467b8cf600fa341c683007d1936326803e82a3054401f415582aa00fa0acc159007d147e28f803e8d031a0401f46ad8d5a00fa354c6a9007d1a9e353803e8cf319e401f46778cee00fa33ac675007d19ce339803e8a5314a401f452b8a5600fa291c523007d16de2db803e8b5f16bc01f45a98b5200fa00fc777164d001e00f800686d30da44a647ad85ee23923abc84d10f11d4e47188c88e8b22dc66d472f873e2a9a396c30525ed093e44d824e8e4b0e6c6af45ab8b56422a376c62f0dd918de03786368827415c95040af8e4602ba0b3c59702cd03de07b841282270e6c08941d380d2074a367c8c30d9d0ee61be83b8877f1e0c1df45bf913616fa36bc68b14a11afe2ce872c81530ab405446bb9f2637da0a5c62b02951a463c5954686af165c649435586aa0d5a33fc01f163101964a380648a071d14281467d8aa24ec2056c30d0159077645b8fbc804300840ee42178f0e085a011c023139d1576318855c8cdf008c4e6465d88724662024c8bb0091196644c8a9e81a72264069436387260d8a324c30b0d2111d62f68c50806f11d401b46358f921b5a2f5c709162517463c18afe8b83227c4b545b591361afa2d6c787275916663c385988ad722cc6f245698b4e48622acc30d2769149e2d38d708a43169c7e744f5871e15aa112c88b044913ce20392c289c3444496f44b98c5e4bb224dc8992569125e4138ff2891f1c0c7ad44758f0e2332231c8e31c9111561cd88ac859b1dfc166444d8c563aba223c8a10cf910be02f94e4882f227ca6043d5a6524bea1e5c60f1975038e1cc80e2846b362411a43c58b4e1f421bec39f085d0d7e3128b3286b71a3c547434d913e3ffa1a4c7e90b810bc63838cb285df230468c42d3a6164bc200dc0b700350b2644d834c858f225c52642c3896a4382151c8bf24ed057613a9115177e1dbc5ba838716863eb40378c1106ce2344978845326ce057445f803f254a2ef424b905309420b0c5da86f105ee439ca9e896d130e131c50e8a2f13b6010c3188c49040a0a8c226945d06b61a540748fae85472efc00c82f10b0a1e342828757177109d61b38c111f5a2dd41c38b43008618c44b7827484a3409412842758442010c13a40e3820e1aec2d980e284eb0c443c3861104ea535c76740e3918a0884308835b1122035427080e309e6184a13ec65d007d00f63c78c39008625bc2c88c8d007a15e42bb88631faa548c36d87df19f508d6661823484eb08841888db904c23aec76341f5820e1aec2d98d9d1416093410e900f03ea0b24168889101aa12643de42558f1e30e415142518f0a088446192911a6e092e44891e0845f2e141c08bc083eb2314083839906c1073637f8701021905c67298c4c81431294902409f9f5e1674050809f130e277431f40b782e2207c0ae803f0e4a4a0c0378197039a004405b84630c863d7465581f5173e2ee45c58bb505fa1ba43b5859d140e26dc5158591231e194c5ae8ce7041e2c1a0fac81f02e21c949418197039a02dc2318f5d1956190c008806f02ba00fc4978baf17be2e6c5fa859d06ea1ba480a8591231e2db20e6c19707d209d205bc0b7032e07340448caa839b02dc40f81970e4a4e0c655811782ba1c0ca8f81a1051234b41648a7b2a0a12648a940b7832e02dc8688275022e4cc45d74117903e065c05b90d104ea4a0c91f881f02e21c940cb8419016e434413a928302ba00fc2ce81168337186c5a941178b2200443a0806f022e0bf40cd8bb90dd2281c4db89bd0c6206e43298c6716b906e63c7953483370bf42c880110e820dd44978bf50dd2405445c8b6d16a606663c780430c62440a08bcd55173502de0cb881f25061c9435a90410b124e8448b888d03321b6c370807d0c62045c0dc941b236e49f405b852709a215f20ccc81f032e1c9435a93a1122e2224a7b888d07d21624820807d250647640cc817d02f205cc0bf8fa5033615f46c284d110b1066e2c486b5032e1c949d083e9103e245c44494f723b206640bc86e30c2a05cc446817f07a63e940be92831102410403f807d0a4e1ebc05b886910c6309c08b876704aa2cd423a4199903e0574349854b1b79065e40f86f31556065c23584411226274c0cc819b249233820cdc197103e2aac48986f328421c540b892830e4a0ae490781568333162436d929d09e9065e40f8aab11121c947a5864312920b8c544847d032e1ed46de9111080a1c5406883a6832f207c3218f4b0d6a1bcc392815d1a221f843d7852d05a6005c38a822e82e3207c3ee846482af3e6478541318ee63d92042ccc3051201ec03f8447061a057424791f905960df201cc8bf0e2600e4719830d088e22fc04283651e260b1c14381c91e6a04c40cb83ca826300e41868447117e02141b28e33058e04c400c88390c8504c61868447117e02141b280391e2604c201cc30d088e22fc04283650072073416383c527f500e60428171007222fc186844706ca1d4c2474039810a055c1868447117e05c44a583d506ca057477c8039045a01fc8fc417182ae22fc0428171032f4534978417182ae0c3422383d5117e02141b28171032e3be48fc4197861a111c45f808506ca05c45318229003204c60988cc282e3111c18688bf02ba01f403f8039045a20e437d94ff24d1055e45f8712810b111c186815d010a0d241e64085810a) (ReplayFast.packedGroup 6 0x96c282846d0d5e093469682df259204aa12dcfab18220d9c2c5858500320b7c696812b84c6096c9f2812a88db18c40218d830a1614140be85df0f1a00546d0440d9f56010c3188367182206dc6c3819d22fa135c30380191a5a0b7c13184f10dc50f4e7568fab182211b4a1081350e6217fa1c2c319070a3b4a148c2911fba445a148c0d900221034037878d0f023f7426092fb25e24a14a4a841f0c5638a4378926509d632fc32f91d911221bfc7c785c301720b9414880a71b8a1efc15082ad255e0f4ca4b85f50ad22f7c5a98b9b1d5a49042ce861b0832447c64c456987be23cc53289ad130a0c7c2ce9558881b1e343c0840d078a15a437f8add19da4bea3e8d1771811050e33281430fa2171a459c65f22c619da439ca1b1a090eae6e585910f12105ca68435d9b3a3cac94b86de854b16444348863054a1e3c176412f8b224d0c1ae88eb10d20b3c097435d8b224d0c17082c1025f16445548c9511fa22041b2835d075604bc43948af995240ca456c88b2082480a44ec019204a3bb2447d225134121e602f805b0d25216e33a867900c12166285857922051b2e0d790248c03240c6cd86cd0d9631bc174857b0f9211f2238c2e3059e21a20ffd2310b1e10c418681ff06ca11c486586010dc1215617182cb10d121360af80a6905f19d433c879b1ea621b41299348905b1ab40d7898c9057162435486e08db30fdc4818d9b05d2469c4368f5324d61b6440fd12f0031202e2c88cae8feb1e2c17581af1a8e2a0a24cd25d0b1e4c321dbc49920b1077614b81dd076e1a743e3894113111e563788370876f0edc1da814502861e541358807121a1a744a047f38df224d2341c78b0d051fae0da868908fa1b7c20c8df88fb73ba420b925d04b11ee63c5886d1fce219416882cb07a20f340aa8891110e36dc3484727841e523a380c7011d811a0e0fb8dcb0e4e1ce2306c6830f710cde19c833727b61eca274c5b31fc2183486284e8809b013451f87da8fd3227c56147d192ea27ca3e6c431079a07fc7fb84791e2654023dcc68100c11ece8d78e130391074e3c181d28f6323fc47e868118a51c1e375826d03b608444b047058caa4f5401f40cf8e0e1c1406747af92ce21ba390c4c909524e7235ec9ef140e430c180897e8cdf339c5fe464791361c8212ac7070e0a0c141c993ff0c2209521abc665004503861ab80e10c8e2e0c29cd2d302c5020e45d80831235022e3bf86fb0115045e41788bb1a3e045c8ad435781c22dd41ab80b71b850d5e07086bd083e03845ba866f0a72370c5c088e328fe2df45bf823707d2481c2c88b7316e20d5c1b88b5719ce1e3c75e861505121b8c36d8d231b3644446974357883e241c2c9859723860d5c5bb453981c2304490385388eef2264855466f96fe03845ba85390eee1ebc33746f58dea12e43ff8b0e8deb332437a87f315691ebe5b980b717021bc420f88e301c22dd490388970fde35141f78b7104660a945bb859706e223ac5ab47778a720fa407086bd96ea19be4978b848c8f03844988b748b631cd439e878d157d14e60708dc316e9026637c86f7198e27bc7138e2b06aa430c04c866e81c314e46e2853901c228b435e4539a33e038629c80e10e2a2d5a070c0e10a7211b42d887731eba2dfa236cead23363eaa070c43f0882386c3238ead0b62038460c952f117620e491740e18ece10fc1448e1b088202dc415858910d6218c23682eb05d21b845ab8cfb0ee62dfc45d80e08c8f10fc14492151c3516c62d885398c8e14e22d8c71516ae16c478545398a722e0a323cd050d62110470d86250a12161426b930d23da33722d8c5b1170600d45bc861b0c2e2cf43238b7688c31184144472b841e2cb498345b196e214e445e86b1038216c468294dd17022dfc20c85f50e5514e620f8b790b3a2dc44248dc5046e28b448f86f32a5e2e045bf88e30eee3c2c30d8617167a2ddc37685390bea4a323bbc41f1092371411b891f1702238c3798b7f145a40ac8058b7d2a5e2de42ce806f1d5a3eac3bb84371c3617d4875902d094a131c31880430b0a14123bbcfab1d5a06dc1b38dc5046e071431886d689bb3eac21f82df09b91af6a97843d117e356c5bc86bd1e160d9c50c8e410ace38948f182cf295d1af630d8b3d036e4d5c27fd2c70acd13761b38f171d590d8670f810f021a396426e801886a30bdca4942558df622d208cc783060a0574461836106ba48241a8819d11061bec382928f00323a7c19c84430d7a04643fa84fe82bb230c3838227183d04661c88ddb20f2263c35e835123d2220c0308805081e0462043c625049a021c00c403d98223eb45ba8387168605741b38631007a095481942758c5a16a41ab4241898e04d20aecb75070e2d0c608827508a6057445f86b704823be49264409849a1022396ccc11b9d007e405801e86d30bd41b4437186e24e52392c38f0e59093e64a824e8c431e1439245ab8b5608ca057c621015d074e80981d28067227c01943b98efe0ee21abc899142502a602d80a880cf1f9c033435591c60d5a1a8c35106a9192637f86488a431abc290448f9182123a363c05b29c518ce31986c68d2718cc34940138c66004a0afc63302bd048e31981228cb718cc47d45338c6614ca296c6330a5914d63198534807f196c01f46558caa00fa32bc657007d056e0ad803e8a4b)) (q (ReplayFast.packedGroup 6 0x2f845ce8c0517622ffc37882fd06e222e45b78b550f16164423280430c622162457c81108a606549bf9053062e1fbc03780d3125647248e38bb3176a2e2c5dd86f105fa1654457881323261a6433b4875992a04aa408c453032a1ef63f788970efa1bec52084ec832b114c06981950eba2f0c5e98bf717c22e745ff861706ea339a3aec0d312562ee40e78bbb192a17763b5877689ab2f849308bfe832b114c2c8806f01a61e0c2ee831720a606545e18bd317ee36545f08b9d180a2ec4375861706ea0bf48f288b916de2d543188043026a143426384d52a72368486f4195a0a61e0c2c880d3125647248e38bb317722ed40e78b8b05fa1bac2ca8c95140e47940958b75136e2d747d38e8910ea1fb41028b430cee220c44088850eba18c440886e5032a40922eec4530f06164403780d3220e32544418881110a08dc09584971a52006430287bd10ea2f4c5fb8d95173a301437582f511c61c5c78a80c516de2d543188043026a06b428684d50bba1b9243ac92b2392237c5d98bb9176a2e2c2cb86eb0d320bd44c38ea71e2a276c2638b5d026a3052408c6db0dc2507432b47ed8cee240447e8cd702ee20ac37086ad1ae51ef688388870c2a0ae40d686e30dca23e44e446058cee157e0ac86ad0cad151646f869d0abe18f2208c5af0d4e18221a5c4db12e5086e3128767181a4afc26d870304360d2c30242d188221fb416843118e06230c3c382210622307a295c5430a8a38aa292c6a90031126e2d78c3087ff136ca08824d020103363758c3c80cb0ff4183889b1b3619dc8fd80650a4a033413a42d18cee16bc13f84110d4e195c466852b07fe09ec0ac801902b6097c1e682d1278910466cd86a70b5e09fc32b852302aa0182207c6ad00310dae4708a5484ff1a9c33b85af0ca909d6a2993db21ed034e1b5840f1022126c7658275083e1a1c012841102f605dc31586df01a62c2c35a86b7002e09fc296926f0f791dde0958f0a881f09d41b5868721160094315896b0b56178c26088750eee10442c881770dc909d644c8453081e1a1c13a897515a920fe4db8e2119ce285220ec8bb21a220e485b414591ce051420e45718ae214b2388cbad2a263002314c62902b2208a13ac2750c5a1a1c41f85910dca06cc0d68cd70c661c4403f857b0549103e34388990c56103a4bac687200525be01e838b1df90e061c0803c92d7169c45e861f0d6224924a7c8e714a9103e2c890f10dca05dc480436b8d0e422ca1b836b081d1a3e8298bf3175a30045a88b9917ba0bf43759240828305045d6440f9efe1a3c207862b0b1643c24a6ca23158d252e3b58bf6928f131c983406584ee311c03280128303112c0af4123824606024a1ce671775149600b90f702be01ec79a806484b7149412d4941a7c62eb249fc96712850dae06d836a8b9f173c030492593fe448c72c491997860e245b7436b897a2a42187c88b0b4e03941b58219061d23fe4918f0b170a0e1c5a948fb836e18b419d47c58b52238c0728d530b2601bc37587c511f623fc4c182f5173a10c448c8b6f1e2a186c4898b549233224c44582191b65244e0688e6923c523fe3e286eb143a1c6c14c8f0b03aa2dbc30d82eb16aa1e3c7da48fb91c61bac0378319176204241ef923906a243ac52f80b9094a23cc31593f491cb089c18748d9a40e3012414c2f506410bbe26d8625118220a43c1859105de504472582250a1605c402241a99fc63a4c0d48e5e91ab1a3c31681b7189e154c99948d191fa240415686550cae3204a4348cd8a521952299c54b0a6515ce2c4801704be37f4648828324fa0fd42b990fd0dc1232600b8dfd19220174296408f91061bf4385808e916f227c98f425d8f1e097245ac8a10616491c03a4709914222443858709272d228e4508893248e0392418c5230f751ff63ff889f12b9019e0338c3488db0fc4236916d04a600640ac8e6e8c5305541898dfd02b50c4e29587090f6904f620f8043036e18c47a78313027a45f40be86930d6e162c0c443138c6206dc7a7862908410a4618982908c5305f42e1c629008643b42e1464d89d6496c4d7858b18a50f2613d83c904a6193445147818c4e0dba37fc6ad0ca9103629486c71c8a1032355d16d0e061f9c3da85290a56148c12980192462128a236c703106211b228cc923170d04fe0db8631027d03fe10b807d01fd13aea20890305ca366a1e9c7b529ee148c030436f849a1aaa095c12b06de03845c383d309d5123e33b8902820b1374082426585ba2e1a039c0430f1e01cc155826484371abc271848f22f6086c2d942df89fa314a161c1b7123e2ae40278c8b11ea36b416f824d027906760db819d0ff907ae6178518833b13c44008553189d04fe0218f4f139607ac56e84d50585041631480430b86041409f8019033a05ec5844105820a170e31489ca8ad3010c3c68c6489e30b94156944089d724a4aab44dd80861e342c286311e9e3e84793446d8a521ed2206c85b0b6e098e294825b8d521952111c5230ca904f609e8c2d0dbd0676580893e825704ac75640ff8f1e0bac03f8587044603fa095cfab182206741b383d30256162c0e292992aad067675683d302563eac608863106ce096c0ce937684b73ab460884dd051206220cec631036e11fc1728c4f124904ae31883671f56010c60881b7027e361c0ce917d081a) (ReplayFast.packedGroup 6 0x65408786150c3a04bc06f892b17722eec5cf8b75007a073c5a186e90ed60bdc0fa8b5d03c204ec2cb872d1c9d04ee33b85af0d4e0d7448140df88a602443ef8097220e0c3444180df1b3623e413d857481bf441c3ef8e030c2a037a097c4530122025c83c87831549043e229809100e232540878453012e024464a9079154a3eb475c40df920648ac200858f21e21b940d68823054901c63ef80710421024604b845301a602445e980df0fde04bc30b861d04822f841708b54825f034c0488bd308a6037c3f782110b2e4dfc5d89053112e30145e1806f012e1cfc99b8109170e0f640978bff0de233a44c1835116de26a405c878b0e023804a5181d507321ce42c88465096a18c4021813b10b104be22987bd01bf02440698bd3178601bc04b845317ee037c5ff84430c2a185c5f0812f20a62ec464a9337170e084c5b78d8b0b7a465a02bcaa10ed626d42cb86eb092a1c742e585c702d61bac02b883b099225a224ac4a9004624f44bf86650d36430a221c09117ee037c5ff8453192a4cdc67340df8122034c5e9809708a6037c7c9891904823c2a1f3c0b91165090630b860f17c1024604b845301a602443f787bd12562ecc12081cf0c3a2d0c170c5910f121194083886d241a142471b42419256114c048937f0fde1ef45dd8c95007a33a45ae88eb05ce0b842c884651b36211c481857b28763ada108c6771951024603784531092034c0488e4304220f9c4958a9517662ef45dc8bbb173e165c3b58c9516ea00f4a9e8fbb143a26444d48a2b136a328c8038f0b15d2203430e895113462d0c00e824116ba078415940478ed6204c46f806f0d321afc26584c919ce0d9c02380e91cda1ca46b28301060629bc59c43e78122025c22980d3192a24ac5dc8bbb007a07946738615025f441c4428f2b061a16441af801908860f9c372812f19ae23dc77b43e79b3623e43b143b58b2e1994887421188a619dc4578453192a0244069892b17722eec01e81e5839e339a087c92b17722eec01e8ce68123025c229860f08a6025c087809120a601bc069873f12562ecc5de8bb916ea2e7c01e8bb5039e165c37582f70d323c5438b954316ba03142638972821f02444618c950cee0f9c0f285af0d4e09fc6ce88d10cae0edca0d88830c2620ac087889c83cb024464a867707ce034c0f28fad12562d745dc81cf1e29079633b88c30f0a08840f28883110a45243b09025076e1bfa0f2c7850b221fb2048c92b1772183c64a830d03ca034c0e780911e2a2d72048d107110645240488445204902468838883061a230c3c29149044239dc812876106ca02448e0820121f2366c4c641e586ce25bc7d68611020609420cac0d312562eca0a6d107110a181433b8cd711ee055470985250cad025e037845301a6065404b8c9502560534470807104222f0c5e98bff170e2fdc2cb81e51762239c8cb821316dd07965fb876b17a63c2c30e81e516a901c664a87df112e4dfc37e8cb5195201c476588111b350c5e3dd852d05521252108c453032a053447088df012e325409587df00de034c4958bb317722e2c5dd8b750b2e1ba43b582f5140e26dc2c88f0b0c3a2d0c0f2831718ce2d743c78d2f24ce366c126941883cb18943ef91071c06220444281dd86be0dba0a6c453012e143c0ca407180e228f450b4097832a17b4037845301a6053418b90530eba23840ee8bc317a62e746028bb117fe0dd42cb82fd0f2a1bc44c1887f16de46b44bd89a9138e0844109870f192a2e1c1ec8e01028a37341a883b5012e09a40f289708427034c5e9845317ee339c30a861d0b221e3c5aa81350086134c397850d098a36841f341dd92ea114c34e8875032a1d74470814d20a60c5c03780d312562a545d98bbd173e2eec2cb8c95067e0bf466a88130de20f04a9e8b7507ae21fc4c291ad14da26a48038851063a06f44e38a39042607743a9469d8d3a25d64958b8a8d3b1d747218453032a23840a69053062e01bc069873f025617d44958a9517662ef45dc8b9f16ea2eec2cb923910261dac8d68a1d1352464c65189b50426401c34e869f14051d760a69053062e0654037845301a61d744ba8bc317a62e746028bb10b2e26243de8bf693130dd4375897b235a03a4102878309b642f4359837e92eb1ef43ae80d3192a0f2c09588c120a6472449591c717662ee42cb86eb235a08143c184db06fe1d8435992108ebb230464a86770b5e1a9c13f865707ce0edc3ae917a87cf3b2c56d414d832a01bc22980d3220e4dfc64a8881110a04ac4ba8ab717862f4c5fb8b9d180a2e1c37582f5029a23845ff859711c61dac1e08983132628744d48f1f241626d41f385910c4a0d7c30e880d16aa25441b7801d213e2dbc3c78043026a0b8428684d31a9213124bac453192a04ac883937f032a01bc069814d1c86238446f91c9046e24ac5d98bb917162eec2cb82f510261dac7518a0716ba28ac69d8f0b098e18744b9c1351685238633b88af8d4e50623aec6130c4e38420a6c453220e06543c1814c832b114c0ca87df192a1d7444b937f0dfa32d46548ecb1b3619dc14f8811855245d43dd84950a591d762298195192a04ac069875d17a62fdc5f09387192d1d762298195192a04ac069892b039e1d7422987df103a3c2c3b39346832b114c06981950fde4dfc18b9053102221d44578bc31b2a))))) (q (q (q (ReplayFast.packedGroup 6 0x5dc606816b0eed025e5cc87ab012d05de1088176848330245cc8bad17ba2d442138dfe842328b401e4177811600f444c86871aa236ac0b58177037b04ac494817f85162fda0bbc5f50256414c0378c0917e630045cc8bad17ba1bac21386990b3a550c8d69193098e0814404852f1e1505ae01e88991a9905865fb80d39e2a2dba04bcc0917322eb4213868e811700f444c86871aa236ac2d487b1145a422c156949918a61c1486c403d82c200f46a2949b02fe1fbc44b816b220e3adc405404d8a9214b201ec03d009a034c0de403d8422058444b816b007a107c19f8ecb012e0844045803d009a034c12088bd1a0a4a0c43890448117058401e833f009a185445d86fb0106022c680911102ee1b7c3bf896484230b1c0b041499b221e820a2c597198e17242e3859b13de238c0a284a7000d05164718597198e27bc2cd85c9127a20ec4be8148809b00f40b0804d1a8a526c0bf87ef02d603841c082c71d6e3c2c3b38efe82834cec5fd404d842205ac01e80e1070201345dd9301177d013601e8141042205ac070838100de0584387841f11d20b1c19f8a1926ce253c1eb880909420bdc127859712622abc5fd8c010de248e44b6898506a227cc4d48a3b138a031c062831d028a2d443a992a5052e2f74295804c828308440b5803d01c20e040b08897083e0b1c19f85f5129e0f5c765824f12622e645d6814104f2300404bc7e50dfa025c47e83ef106a0a7c18b427997f6165c03786f119d248e4922887f1a122dac4d4820516a23c2c18e876703aa54dc318804305aa0da2127c0d32659084601e808302c205ac19f88bb0df603841c0889701161fec680911102ee3c2c3b389650dbe1b8427784f9006e1d848a8873a82c300f40b580e101a60e040b092070422303478581bd849e09020b0c03d083e034c152861502c202dc12088bd0d6234149419097124a0e8c44285b303261b5c50b80170dbe14b46cd911104f105861528615037a00f41518337117a1ac4682928302c221c46839044866f06f415282a320a605ac2fa8e430c2a00f4070838100de241c0698d95057209042c88a07136e0cdc0dc92230c2e3a3219bc03d0d6a4e92151c615007a107c06983e9048222f43588d0525060a8c8f7892521a222142d9856f0f4e12c467881b31b3644440098c468483073c120932c854b06f40b5803d01c20e0415280b704450b865068f8b17410a960de803d054a22f43588d0525060584170887108a241140c98cee85c300f415281bd02d603841c08ca504450a960de8e4302d600f4070838100de241c0698d95054a0fa42fa9053140e20fc7858767241e010c31885911d7a21640dc864300fa1142152c3810447303478541bd807a020c1529383044606f40b5803d054a17d41708617083e165c08b9053094203841c0806f01a6073c0908bdb17ae40341ec898306a24ac450e85c516c24b4c97c42e181a62ecc01e8539266906f601e82a501064e0c0de82238d624a0c32790bc837b00f41708117054a12840b580830832034c29c80e1070206f45dc828b177d06f607083810446038420f85f512620f642cb905300de2abc6008b990d1e1c445ee86eb1e2a27cc4d48f6d0e2e46b44b68b6b076a2cbc70083e5037a19fc31887870086158c41d84830922131c7ec42e181a62f245d9803d02d603841c093351e2a4b4c5af42c9898e140a152c41d01050a8ea3a8c7684f70c1c1d48336832b22fc35a82891436438a0b5c19502d609ec127c615007a3414952887302c2113c2c28dea82d7084c164827b032a185401e88bd192a191c3588d05250605842df824f124a05ac15682ab10e211444a29251208909ee0ca80d3039e325499a82418c2e3f4a0cac2c900de226c01e841f01a6325432387bf042616fc0b5905309424cb41118195117e28641828211101251d47218c0d048224c454a8bbd17763c2c1b381f51456312410282a3051200642c2827b1b361a2c3fc427b8db61b84318911283eb165c0378d25198e28dc50380cd0f3e1e84181830103aa09a441d81f526f5090601e8c950426088c0ca8211181a2864a3a88bf0c8e2efc785838b07122d4489a863100860d8c02f85530aae093c28685050d6a321c9714223977224c45f94195807a107c0698c9504264cb42cb85bf02d6128482986470f7e01bc0ca89310eea2ef45c586eb05fa4794503898321d62d7451589f3094a3c2c1b392550c62010c111858b100250dc1f391e8844714342828787098e250a0cac03d083e034c64a8213265a165c2df816b0942414c323806f177e30045cc8b170282065437591e5235a26dc4bd8b6b040a3c2c0748767181a020c1118801054e0aaca9b89410d6242f2111c05f0aa6155c75d8f512a8a2502109c5b50d1a4372108ca19010620e450d41f58cca31e20cacc0117321baca12416b8c8e226c20f83fd060e24046cd82a123f645948d7844b0277004c426412f8f06136c3af410f8992256c49e826b102e27ac3d440df8d02088a04bc7e5112e23f465a817f0dfa1edc3da829f19020182048c7671a6e4afa038c3fd1e7100f604b845301a601bc04887df192a01c401e8bf717862f4c5c3810f0c2a185c30e824101be2f845aa8bff176204ec0fa859711ce465c5b7410f812200f4229807117ee4e1c64a8c12807b114c0488071192a1f7c037809701a6) (q (ReplayFast.packedGroup 6 0xf40678dab043624a403440cd807a247c443825324b245746cd80cc843700f46d586150572080e021864d07420b0a0a4c67704fe1a9c20886db0a8e0eda09fc615007a080415c40cf804e24a406740e38d0e226401e908b05be23f2067c0cf0bfa01a60348936819f1a1c44c8615007a422c47e8c53033a13f42d38ede804f00f45168026815b4d944948b9918022fec66a8b6a80f30e8409f407185ee1a640378cc71356270c4f78fbb0b3e0ed47e883550df2257c406897f0a2a1e7421483bc804f00f40138071207e086c0678b8700f202b47854079804e01e403840cf804e01c403c8929007a086c81f8b8304463c2a066c1491acd025e01e891f110a220433b86a70cae45547088d2a8123237c168836a80f3086c01e903f0eed01c601380cf007a01e404b8c0917ee30140388bff0fa202445c38ce7015b50341c380df16a902463e086eb17a62adc037803d1136101c048806502520e3c4718597176207540668a1d144a260c668830327b219946104071812e2fdc604877500f2009c0388b871e1650341c380e316a9025e101892900f2009c067803d00de2f3c60088dd0dd6025c6068bfb015a2e0c6738223870e0e145a880df836e4b1c20440ad807a02449658129071e165c05c81d5053625b44c38c6b19a202b204bcbcf00e22e0c06f817f012d037e1c3838501c62d42056c71b11661efc4824079804e01e45fb80ad17fe177401e83731856339a056c07917ee30243ba8b9d0eee00f48f292c516dd01e6494807917e62fec2ee8b99007a037c67340799252009c067803d179e2fcc5cc8c01015a04ac5c182f500f205fe2c985970d4e30c203cc07917e502b601e91e5258a2daa032c89b007a01946a84027807a009c606817f207e247c4408887015a2fdc5ff8b8704463c2ca0683870cba2d5474580190c9a161447a89ae844708a45c340ad82fe009c0678929007a247c4408887044602b481f806f17e64c845ee8b8317f61ba45d68fbb1402339c1c283870cba2d447458019045a39b40748f30845b00f448f88850cee098a056c03d07ee10c452e80ad22ba320c1cb8395050208b4a864223807a40fc0decc0d0eed05fe0138c0d019e00f4721817f1b2a2fdc5ff87d1180a06f45c38ce7281a0e1c1118b5484533c7c5ce41bd819e2f4c60487c1007a01bc44d84070122238c0de92cb02520e3c05c81d5015a333c64d8bb1143a28943778a351306334464793d9060609a41ab41bd81f63c6a0bfc0cf02fe06f4494803d17e64c845c18097070a0e1c5a882238c6208060ce864c837b05fc038c071007905fe0138c0d0eee009c01e822312522e6406fc37b01f62d42048c89b007a19dc6a54027819e009c06f809118122f846ca8b87037a05fc1b38311281906f66048bf70eea2e1c0678bd3007a01bc60286eb0f823c2c1b3940d070e02b41108b5517620424829923921d628744f980cd0452197c4b1409181be009c04881bd12520d9c5c18311070906f606f8091004e24a401e8b8304820e141c3925b1b36315c5a8409181be024401e8501072a0c42048c2030122033c0c180df004e24a404bcbcf170606f4600409181be009c048824f0cee00f448f8097110a221c1008385046d093e06f80910cee009c494824186ce2e0c1c2838704422d44114c03d0f0e13dc021864d04c22002048c20301be009c067892901210806461839504420d4c58e865d0d9e1f2410088cc812319dc5e79321170606f46008703012e14c40488f0a837b00f403c829b072a140206fc0270256037c0bf8c0881bf033c06f86770d1a00f492d865f004e04ac0de929f1e1506f601e81bd157204ac494803d179e2f745c18e3516a213ac28041bd837a080e4948bf2837b060c0958929179e2e0c60082f500f1067e9c38f0a812f00f448f8885012d060e2cb8f4081bf037c01381bc81bf009c09580cf007a30245e78bf317324c845c182f500f2300448f8881110e037c78592bf093a05241208f31033e4d7a0a4c03d07ee10d448183cf029e2ae206fc03d123e22144408f0b257e127404bc6ad01be195c3648151157101e646e8f150dd62dac38b80b9018a2b845a84027807a009c038c6b90251009e01e903f019e01bc07d80710cee019404b807917ee30ac01340799252025a038c03d01f6241403c85d880cb1a3401e903f00ca01c2067c03d145a033c01e8dab0d0e05242d3861f118a3cac101835b1e5e314c36488010f920064153865d08f20d9c28041778c3e169c79588c51c761a1c01e8dab0a421f2400c82290986484c1ad8cb90d923b648604149819e022c01e8dab11321a1c6a8905300de11640b58177181a390c0c1862b040624a473d810917c22fdc5ff87d10b3a1f044b690eb029231ac51784a504ce033462485e103aa08148dd4183807a36ac0bb8e43019e022c44c86871aa230245578bf318022eb45ee8bfb0c56080c0c1804682ef05ac067808b007a36ac44c86871aa2414c037845902ee18ac127892916de39ec0848be117ee3bac5c3424f840616641a9928f161505de0b580cf011600f46d588990d0e3544829806f18122fcc6008bad17ba2e0c37582f70d321ca4074862b04060d4c1c28500819f00f4516817702d604ac11186871132169c30f85e11c7600f412781b7019e1b9427384fb1241093e71d8e6b0d663ac465c41778422) (ReplayFast.packedGroup 6 0x8419041778246033c0228849007a11643bc8f150c2a0ae430e83cb15322ddc5d08c5b17960bdc0bb85a50b46062450e8a270c9626644d989d71fa20c844d2811f0565062617b86eb0e3a1c6c25287c70ba612b426389df15d224d4519826d041225820bbcba105ee2f2c37588df05c2260c5158a1d15d21c7426384a50ba502468838887007a0fdc09180cf03122d2c59f877900ca3c2c048859102ed062609180cf03122e4c5c6819d8ef24d720c4d107110e22044418123007a10c452e806503122df45e485911eca1d9c9078d290db20f2c79a8df514c50626883888700ca00f41fb8123019e164478a809102ef44bc42a81b519ad03b62d185a505fa05c41a183450416081c076893e82e310942118995132e50c449c416b970e2e045b88b5716e633545bf4025996e00920a8d20f11a505362cb81e10ef21bac72b8f0a827f441c443803d07ee053424740278d5a009a096cd8f04f9022e045803c8253237c34c87288247003c335803c820f0e1c67340ad806a00f204bc1af087611fa045c7b10fee335c3068d9280d7094c23e4027807a06bc33b86570cce054466b400f807a00947b1808b145a1ae43438129004e003c15c85d8804f00f40128407004e32847b18d9b054e3ea451686b902521a3410986f31136341445e86b12506369c822856f261a25140358612811700f401284f31942226c1cd816b0116018427880a8811700f401380251ec632841cd84e1087e110400c8437080e4e24571817d11224244a368ed91d0e49bc48b4025807a28b4013803d01c2022c1c280971ab64d5c01282b90a01025e01380e101160e1495f803d083e1bcc056809717e62e645b58c0117f60bd410788e301c6217c3df8f15046617f2071cd05250610644048860812f00f401386f3015a390c04580e1083e241c0378097004a06f46ca812105ea29cc471898324da287430b8956804b00f401386f301161e4432c908b004a314c46a85570aa60114315850c812f009c056803d0de6341445e86b1250611040de8da7208a18542b78cdd0c1606248f6408b807a009c045843d117e159c7208d5b1c4a337c71f91e32955022e01e8027012e022c05681bd0c2a04fc68288bd0d624a0c2208da7124a182c82287a70b6606dc08840ad807a247c4408a871c4a49ba04bc12b004e00f432c808b181a25ac845868718a6155c78586150b56178a045c0270de600f2034c6fd079214a43634065807a10c48ae404f968a0e1c5bb4027807a28b40278c09004e00f45fb806517a6187430b8b5517c20dcc5c380690386395460781090086247c5b78c0520a61f048a24069809e009c0328bd30c2e2f8401e861d16aa0dcc5c381b718122fdc3ba861500de2e74034808b123e220c440888506be0dbc04b925b1b3623d416d933d08f9025e01e891f06be2214440836f00f606dc04b8b6f09ee1b7c62986c90d4e1efc55c8733129e165c80c86e917fe136c73285311c9604b409181708117013c013861500ca2f4c30e8b5500d22dbc30b8be1007a0dcc5c38b9d05ea2fdc6048c050f824514471821b20a501a601e83a100861934161819c80cb013c5fb8c09004e185401e806f08b22264343808b1cf63544471806516de05ac5c38109281a33fc85381e10b262cdc5134065807a013c6d580270c2a01945aa861b1aa6038a027c03d145a013c013803d00d2247c6d5822d181e08a2048c8850c2a05dc15c4069809e00f40348091045a02b40db8397020e14243e491e3216a484a0bbcf2b06be0062056c02700d208a2048c0270c2a04fc05688c5029200f41ca841b107a024436d868b038a1f2426b857d0c12127c29940ad918a00f41ca824d0872197471f9217038a224444388930c0e3eda048c03d072a16142c5809080d3013c0138615007a1a1c04580ad00d206dc1cb81a90bb61b942b687c90c6601ec2f24069a57e05ac01e88990d0e185403780690b4e38ec46281770bc2203c25284bd0d921efc76c9353098e24a45f98eab17f5033e9de8ed2815b009c30a80cf004e1854032806881231f240e2406992523b7a032c687007a0674999404f809e01a403280ad1252024204bc03d123e220c06686af0f4e119c36f40918122025c01e8dab123e40fc0378bf317322fec5b58bcf17061ba42cb82f510fe0d7c4df80cd114a0a4a056c065004e24a401e8dab0c2a080c49b4065809e088c100806512522fcc5cc8c0117f62dac5e78ea3170501961008223009e019405642018446009c4948615007a080449b4229925224da111c0270c2a01a4067c5a701c501a6013803d00d236ac1114069804e00f4067813f12521bb476f404f804e01a411482411252185401e891f049e221444087031b5624dc0db836f1066136c1a58e4b0c8a372416087b7009e11f2127c6af09c64232120c03d1b5608b61118026845301a401380cf045208b4494812b11824afc30a806f17e62e646008b6b179e2e0c46e86eb03c20bd426d84110b2e395a116c03d014a003e1ce81b7001d08a603480cf004e185444c86870b4e38ec2f080b9094a05ac494812b257e2fcc5cc8c0116d62e0c37581e10e3a331441440cf804e033c111c9290bf9086e01e83f7036e19dc24784f7135e20042c2825310b9033e343808b11be24a495f80270c2a00f45cc8edf036e1b942c580fb0d921efc42f4069804e))) (q (q (ReplayFast.packedGroup 6 0x107c2cb8825011202dc07080d3125e048c4f2812b0bea04fc6938b42827f00442cb8af9174e2eac3758090824700442cb80d30356033c0918b4b169e2d0459d82f72289048e57c8f65174e1de45ad40d3801e00445fa953116a62ebc1c380c505ee1c5a045c00f0eca022c287800f1dba0334069808b002204ac09f8c0516aa2e743758122827f04ac4918011001e2e6ca988b5302470bd40bf809081ef1a9c24d40d38c1e022a035c3f500d5022e0078edd011603dc09582b90246006c0694123811603dc40e8923024504be40e87030f06164469e908f11ae0b8c030885b036a4a74415840e8247003c15c90331a4e003c8b788fe81ef003c0668765002204ac091892317ee30146ca8b55173a1bac07b4123801e00445cd8bf52a622d4c9d380f785ea0242066c00f04c9022e04580ad801e40ca055c2eb072a025c128409b82b220b487c885a807b003c01e408b8572008406781610042033c00780210116248c5fa408b801e0ae478a892316d900f68b78f0a80431e0c17582210b320e5469380970eaa0dfa008c011001f01bc1088021192a003a012c0a5004a2f3430e8b4e804b009430e8b55167e33545a6402597a62e3466a8bca804300f4012802080cb186c78a40218042003a013cccb1c99008601e81230042065c3ef891f11062204442808b013601945ab8b5f004e496c6cd8f6505d22cec23b847d267a050c64b8b6080cb00f4010809b032e247c04588851102220c3ef806516fa2f24055925b1b363d941748b4b08ee11f499e8143192e2f5a055c09b004f0d64013409b82461d9c552920e8117048c1c2809b170d0196010803d123e022c44187df032e048c032408b807a247c44187df283e03346cd88210ea1019678a8615004e496c6cd82e908ee120423e933d00ca115c1d38ea92841019601e86010dc616243e440278fbe00f448186c90b1e432c36d81af129211cc97480188043048c010808b110622040568027025e01947698f0a80cb0084056813f20a6107c09180f7015601945e98c0502120e148a281490f7e123a097c76726c2483a07bc0210116026c01380ad027e0a4c44088830cee00f407b8bf10292123c0978cd7172606d466a882b17de0064171847d1d7253c20a4c0270116048c01e88f71e161d9c9079025234d009e0458885004d04be33b803d091e1a9466b81b510561f2423e848505c6103a04dc123007a0d9c1c2809a81ef3c54056c08b110219dc01e86150292034415c4021824600f40108065070a053c07b8b6f16be02b4379812f16c1053e091802100ca0e1401e8bc917ee02b43798bd7025f185c0a840f7824600840328385007a04bc07b8c05015a1bcc539815081ef0bd43bc8123070a00f447186eb029a2f4c54c80ad07d21bcc6ca8bc509422f2c170887f041e1c1c3a289b7145615843a5881701ed04be0918065070a053c09788d9172d053e01e8bd3233e2e32097c8e30ef200f4785861d0c2e04bc0a783e9220e2e746078be0825f2cfc9038b5480cb03845c34021807a048c48388df00420d04095806516ca2da45ab8b5f0dd60bd42cb859101222cec0db80d10c6204bc92d868d1b3631bc66b82e90f4e211c9a1847c81231874062871680cb00841a0812b007a048c0328b7d17e22f240488ba707ee441c4408885031206dc897814317ae185c09781508313441c4438881110600f41fb83410256048c1d38b4b1fee18740a8849702d7094c00c81af08f502462138cd517de0244097c631025d0246091804516963d943b385912022102c5eb406580420d0409588df007a01940db8091075a0fdc883912f1102221411b8143030605ac5398f1482d70bd40f08779007a116447486eb029a2a6480c89830f8e26a40b44143807a06dc3138781049a16243d383c6812300f40108065036e0d0409588df0bea02445e68bab0b2e109c78a8615284231d409786951012390c8c94091868217d4032812b11be048c048814d174233545e58f150c2a04be01e81b701a216443c18c751b361a9481c40918dd60d0409588df120e2ddc5b9816b0b2e109c8f291ad0c2e08145bc8215025d01961a0812b120e00f409183a7012201941fb9107110e3fdc2c88f150c2a0ae41af824d00320f1c8b5920c81230d04095809080cb0d042fa8123008a04ac46f89070dd601940a68ba10ca22d1466a924117962f142c88783081501965bb8b3d0c3a4792010c123007a00840db806502862d62032c03d004206dc03281431725019601e8021036e048c3bc806507ee441c8978881110e06241c2819d1e162214440861503ba04820cec3970f99062601e8b71072e026a032c03d004206dc0328143172d019601e8021036e237c0a7836700c9053e01e81b71e2a053c0c48143171906260a686170bea512c0bbc3970509053e01e81b716e2050e1cb80659aba0342010c8df024600f4067802116ca2da45ac8b5716be2cec37585970c3a031438b82f32402441c52e806519ce220c4408b6702861d9c36c94fb092e335c0a780188287048c9ae8b3a8043048c067802117e202465e6819d169d00860488123019e237c0108b45167a2d2c5a082f7029900860488123019e011446f817715462df45e48ba70b2e187406282f702a20f2c5eb869900e228044588faf098e03ac15b84a50b96050c4f989fd13b248e44d983550dee) (ReplayFast.packedGroup 6 0x120c2438019190a0ac4238885504de0d944cf8607021a236c86d8d7702ca19cc1f9801307a101ce0078baf1806302c5b68bfd241e2f7c0518a2b00e64e62051c00f175e2acc69289ab1b6a1f1c0b482f5173601ce2188ce70c36244c5a94051801e300c605930517fa1ba45b68ab3241e01bc17b8cd5173601cc462861f00a2264c51581850c6e41dc67384c71cbe10440228b530ba612949259129143a289c08f92391366091c4b38fd1013b269416c405185ee1ba40378d2513563eec6da903d15423a9419084890f8e0f7404e805080e7003c0088c0318162ff466a8b9b260a2acc0378bdf00e628ac536863719ce186c2f88b53121a1064489407380220bdc3748d251356167c7dd8db515423a942d087c707ba01464378fe912790126007804917ea248c497814f17ed01260078049022e4bec819881d1a4e003c024811725f640cc01880148093014400a80a300e603fc45d8825011217bc3c289e501ca01243798f5d122e21c414486b71d7a175484940ff8de6477a079cb6117462f6c5668cc50531028e00780512a6201cc0518011001e107c0378015011227940ee85f50bda167450389b70e2a2f048ab814320bd01ce0078051002a01cc051c6f325e101ce0b180318c5600c2028c00f002a4bec81980731246028c175862b00a1028e051816080e7003c81992fb00de00545c28c0b2a62042c0a68b9b05ea066c46780ff01e601cc5ef867316a603c4094419b801e4bec8198f0b001e005407f807303362f7a085c00f20664bec00a8b6d1e2a028e30a80318f061644051810b23b20ab4153886b204a06bc01841dd801e074e4b58bde83771a644e041898946006207fc7850c56164478382f101fe0ffa085c7830146164481c91d881ff32e4085902481e70c8c3658d2681bf06d403540a38f0618ac06893d1008a40942e88d3d01170b8c00c403d8b221e0c4314015801e00f400a8bd1125a2f3a00ac00f007a4bc4007803d002a2fd400fc92d17e5005600780ff083e165c070806f007a074c00f836702560e141c39367010a10f4721933f002a198c04581b723c64b1c23d82e50512190c20a809183c6210200ac00f003e04ac07f80e1070a22fc1b3843d160a0e1c5a981b71e62010c9ff863108f6431c0bd8014803f003c008803d03a603fc20f859701c201bc00f8663125a2fec374809117320bd467389830bfa297c35888bd0382537499f90288123003c00880e105a6021499f87110f4a4dc200fc011001e107c2cb806f15662ff4374801f17360bd44c3887f12da06244d98c6b147618c40db920b19ce4f0c3588421117a13a40e08ca729ba154434981bb267e4e2c601932b175e0594011875301e6028a00fc011001e2ff43748c071566107c2cb806f05a602146018baf05ee024400f8b5316da339c06f93c283a71bcc07f41bd801e4bea07fc00f007a4bea039c14d00e603fa0a6c3950496166209fc2eb1a4e0e5404b825d020f231410e82191f0e09342d99190819f01cc70b40c780223092039c2eb074201ca027c3ed0cda031c872403d801e033c5e4803d17962f445bb804f027e2f4c05b81ab029a32945d082f707be24bc53e8106829b003c067804f027e2f4c0a681bd17a105360078bd117923c54497810796be1c545d9404f96ee074c02740cf801e033c5fa806f020e00f44978bb901c200d438a8385037a0542067c00f007a041c067920f0ed61c5465540cf801e041c05b814d0356107c3318591007a390c2cb80e100de3d940678615037a1ac465294190dc621e467d808b254a50840d693a1038b1b0c9a18018811700445a7808b168106f60078615016e164420f82b9125e073c4d78e2f10f233ea067c0e11eca24bc06781d31e15033e5a18715019e3c2a0a6c011001e1644083841f016e0384037803d17fa300c3b581bd038a1ac43128ca528321b8c5d7817905ee3d94349814d16a615545b680430b190716007810703de06f600780e1045e1c541c24107801e041c76e415582aa365c3144107819a00f408381bd03ba07143b5877904022ffa0e2c00f002200f40668107037a07742c8806f12462ffc374903328420a140bb86a7049a0e845ce859705c607145b742018c6216445b3878f008604d428684d31b42249c0688bba83bb003c008859100de2ff43b586e92066508414281770d4e09341d08b9b0b2e0b8c5b681c585ea40647388744837b033408381d3007a07140de41d387020e14a1081350bfe1cc48cd41c5924613520dec00f020e03340de8367045e0e1467280d12222385a0dec00f007a2ff49e18ce6820f033401e81068353248c5ff4189801e2d4c5fe8b9b0c3a3c7a083c1891246003c0838b52833b18942c894190dca25241264197801e19ba083c00f0c3a041a0c4cbff16aa1dac7b24107820e2ff20bfc0110b2a498c70490ae81170f7c91c9370807b022c0a1803c829f1bcc5dc4143904a02dc3c186310b2205bc435886305120a9c67d86da827f003c794403d801e1d94045803d0246003c30b93c312462f8201ec0cd007a050c1c0403d807a003c045813f0293248c0b0403d819a022c007803d045e050e09580ab070900f601e800f027f04d426c82172065048e928878303a6409411240d3801e0b72045c00f0116048c41280d317922f440278f15125e2d7c6938bb28247209494182b881a7)) (q (ReplayFast.packedGroup 6 0x83c425401d802a012400380e100e61ba43b580b7003a02840d5805112d60044374876b01c2107c03780c1010a339c30a892f176a2e2c2ce89bd0b221e3c17a90eb0086024a060c0110dd21dac0378ce70c2a24bc5da8b9f0b3a186c2c8878f05ee43ac5a181b9094a1572028c011016e06ac20f806f125e0f0c5ae8299144e26cc9e78b9f010a32945c580511769028600e8007002a01240708073014225ac0078bdf19ce185430d8b530b221e3c021918f10b221ac14482e71aed0286007841f014202ee2ce81d28143003c0088b6d17821ba4070806f232e339c5d786150e260214440888b17361db422e92b0803b001c00a804901c2007438a80b7035601cc01a806f0142339c30a8a2b136e264c4ce8459016e21243b580bb16c22f6c07981e11b6a4b343898085144e22045c786d513660bd43b6820f102a0c7414a8347047e062c4cb40bb802201bc67386e90ed6107c2ce861b01761c4c21b888d019e40640608b3a819f1c4c4468437010a2cfc060cce11f8e034205dc01100de339c30d841f0b3a1ba43b580bb16b62d0480c9049072e2e2205dc0110dd20bdc1ef898514fa299459d88f30cbe0342050c0110dd2107c69280011b6a2d6c01a808516c22d642ce9416803b001c38a800f000e02dc60184591092005402480e100e61dac483806f16da36fc05089931456339c30a893314ea29dc4a989a7003a2f7c45e86b119da329471880e9175e131c395918517362024939401d801e1164424861b003a2d4c15980d1051a4762050c00f16da01cc6928db50f7e3382039c00f250a003c6558715001e004405b8bf917fa06ac721841f00de483c5b38299144e26cc9e78ba9006a02145ec8b9500a3167480c4007801e4bec007903300e602ec0508007002a339c060805117c101ce4918072817701cc02481a88143005408b810d002a045c024807312462ffc3b58c05170e06ac721800700de0284515800f002a187c2f68c05170e2adc0d58d271c2e033c08f880916aa129425e87471ee6201450e8a27051a0aac51a89b3027e118c6448b9d0176144c17a89e31e662032050c61f0ed62adc0378d25146e000464d8ca3176207540ed80a116aa349c09f8809173a322417a85131356433479987ae823f16446938df10c75045e024807312462ffc0038be119ce030630d80cf16a9028662c88fb246101ce0078007002a4bec81980a100a201ca050c00f20664bec0248bfd000e005408b8a2b145e34945388ce70c2a047c5ef810d01820ac46938ec50141030651b8d250b76003c0088c0318164c145fe86e900de349c70b80a1241a15e47c387bf01824814231879f1276278208fc00f0c36033c5a94117801e300c0248c0b260a40cc97d8bfd0ed6001c00a8637098e01cc30f810d023e045c5378a210143164470b863b0f7e028208fc00f0c3e0ac4362824d1fbe2e6a08bc06f0ed6023410280c1098e187c08b85911c2e18ec3df84a5240a46c423141178bda1dac374893b13ce02ee0088e17017613343df8a1d0a2e2a2a060c011001e1a7c4868419085610b45d78b9b061a23146d940bb9c2e1f5c7284073801e01245fe8bdf019e4ce45a94051833a492470b4007801e012400a920f00a201cc05d92fb2066248c5ff8b6f0dd2001c5158ce70c2a03045f08d53021620244118cf31e562e72060c61b16aa1644a1080d123b21f8c85f8809104633cc0d089131739001e007801112462dbc0f08bff20664bec69289ab13de00046da8e79207a2ec447688ef0fa6028c18e8e3d10fa0be417d800713aa030434a942116a9022e411886310ca162404540bb8a320142051c5a90ce6157c86d83230d52252400c4073801e0144024920f002a390c0d5851925f640cc491892f125a30145b7816105321f140f08a1d144e28a461f899913664f3c5d8807317c2028c5ff806f030a2e7458682f5041e319c679818b063a08fc14a8815132d028e0088bb117fe01bc5148185146a185455b817716aa030405d80a3063a0c844c1811f0486082408683eb0566259c4d2410d8ce622ba051cf2b118a3cbc00c82e3061a10c417c80a30a6e48c4a2a81b50ec60182051c10d0ce6476414680a2821b436c88086a7036a028c14683eb064a02e42c085e281470044403883b133608c2039c01100de186c5aa81b701a223ec33991d924621674174848120320e5c5ce4051801e01249078015170a2ff46df8c0b25f640cc494805100e62ebc05180ff833a476434287e305d203fc23b8a831045028e0078bfd0dd22db45ef810d136e28ac67380a317360bd4484410d801e2f7c5fe892900e624ac5b68ab31a4a26ac6da903d0a8605a417a8b9b0146339a039c00f0f262db403989b7114a339c5cd861501462f7c6a98f2b1046042e0ce924901ff16443e1819c8147003c30d8b532842034448991d90f921f8c17492e880e7003c5598d25135636d481e8fd11d4a150c1ee87d880a3003c0088c0b125224ac81992fb1b7e01245fe8b85241e01bc00a930500a22ebc039861f014628ac53686372732023426388c5038608147188045049a1abc87482e303fe1fac226806104e61562051c00f00220144039861f0b4e2ebc6018c0b260a2db45fe8ab3241e16ec69289ab146e36d481e8aa10f7e1f1c252816905e60bd417c8b9b086223140e18f2b008a21ec2c88f2f0ba6) (ReplayFast.packedGroup 6 0x1bc40bf41778a32026c00386f50f12045432f805912462ffc5d8810917c22f4c1ef89fb0c2e02b45aa8f0b28421dcc3198ded16dd026e00386f5022a197c02c817717fe2e1c5d88bd30b2e02b406783df0dea2f4c3c4808b180a1bc41a89239018a297c5aa804928421efc04d824c82ef001c08a865f00b2248c0a6801d015a1bd4094859705ee03cc3c485910116061437883c1247228ac4f98177119e1dcc11885c9003e12940628569027d05de0c280f31eca2ba409f84c702ee04d410a4115815a045400386f50f12016404580d1019a056615c8159019e06265d88b5515f22f4a0acc2b90306056417b8923033a03cc060813f0252085c0c28699018a1bc4103835103a609b426583dd07b6283c1aa895882b3248c00e4115800e02b407bc6250b22440436d81b5049a1ffc04dc2e3101501a6461927a80b3001c0348059015a03dc0c482f1035e1ab421a81590136068c12f830d02290bc63be902505e206d417942f18efa409417882f38ffe218c432858f0f350bc633c83f51056207a040c5112462316202cc0ad05e20be45f08b8717620424003806903ba30141798b550c362f840678001140225dc1ef8ab70b2203645e98d95018a44144fd804f063e02041a885410cbe26a437b86f900b232f407587ac85e7001c179806885f303dc03442f181a601a4056800701ee248c06082f102521df437d859105e604fc17c88c3092e34a400c81af0d5a1b8433c885b0ffe40e217cc16104224042179c59128420344356867910b6409469a42f181b2001a0eec77d14961f74a528a850b723ff2035c2f50e4d01a60ee82e7000e0bcc0568bd317fe01a40358b6f0ee60bc484342f385e602b20ccc59103310bce179892301e50bce17381dd000e01a403582f3124608be00f877303dd0626a1081b701a21aa4356885b085e0062034c6fd0fba055420682530312211441185b70abe19d4034885a80d714443c5806b246219e43ff882e83bb0b9c00381dd17fe2e1c5d88109015a2f4c067878907be0bc417d8be11b2a301430b86f11e16070c1a88773135203145b78c9f16aa0bac0ea8fb483bb0be417380ad000e248c0ce814d01e604a4130801d045a0bdc17d8217030a1bc491c81dd13e626a451d90071e161dcc00f8e170f7e1ffc03980510cf209a4068822f0a7619c217dc7890b221f74045880b035e1ab4174885b0dc10be605682f3800e0bc6353941905e219e43ff42f18d4e506440582e910b50b9e37a800680d70bac28892310f721ffc0da882b00d50a0641587c908fd022e3ee808a809b1df437d881d14961f7414086ab0f6a2afc44091cf0e72308c026428194962afc7fd418982aa21143db87b507a60c4c140852907ea0622170d4f710a50b66315859106464f4406890db036a011431985771b2e368c16c42df80fe208457842dd8862398a16dd01703b90b6631590db0b220c8c9e880d11efa06d44118045089a4e6a16ac8bd212e4da4868851c8023004440c4071802201c20fac01103e9043e008810e80af004402b42d38022223a007c00f10f10b4600886bc858f003c47f413d801e04f204cc01101310b0e00786928583003c98b409f8022027a159c00f22ad00e600780388563003c18d42ad802225ea0b3c01102cd0a9600892408547004417f429f8022308214dc00f14fd0a6600886ee852f004424541ef801e07ba14ac01111710a2e00883708267003c099427f801e47aa13ec00f271509e600889d484e7003c169426f801e0db2136c0112325079e00881e684cf003c6e24265801e35e2130c00f274d0946007955c849f003ca98424b801e492a123c00f20bd09060078caa847f004474b4237801e534a119c00f2a3908c600890ae845f003c9b7422d801e4f0a114c00f292d089600792848447003ca4a421d801e0f5210dc00f25e1085e0079304842b003c9cc4213801e4cfa108c00f278d082e0078a688413003c68542078022498a101c00f22dd08060088ec883ff004486141e3802243aa0f0c00f22190776008896c83b700444c341d3802226120e1c011130506a60088a06833b003c559419b802218fa0c5c0110c7906160078c0282d300444864161801e2e6a0a7c00f178105360078b84827f003c5a94129801e2f4208bc00f180d03ce0078bfc819f003c60540c1801e2f7a05dc00f082902860078bf480e700443d0405180221e7a024c01111e5007e0078b6c803b003c5d74007801e001c5fa801f001e001c5fa8c69000e0074024801500a21d3c00780b71e16292467081b711f65084230880480a300d400ec00f1dba001e007801d25e2007400a8049000e0384039876b00de014405d80a1117a1ac42d3861f19da449c72c94dd01d2131c06089b7145634e469d8205101224b4197891d1732106470540c1800224b45d640a181760144003801d002a0124070807319ce24b40508ede8177003c0288007003a012407080730ed602ec45e86b103825374a4b892d122a2daa05dc01100a20074024800701c201cc374876b083e01bc673892d16d62f7476f81e10b3a4d5c5cc82f52032260c477922080a3001c00e801500920384039805112d6003c5ef8ce70c362d4c050c1b709fe1bb2028c00f01c2024c603841f16da36fc05d80508127003c17b82f5175e02145cd40518022003c374806f19fe281c60193671736)))) (q (q (q (ReplayFast.packedGroup 6 0xe141c08037002b0bac001812b233631640db87c90bee16243c580150c5a1e9c372911110d100de491813e800b134c26b87c92689000e03780050006209400386fb0efa22ec28d8082804f20940b18591006e05bc3214005804e000c00280e1016e107c0038039029e03040c2809301e6167437883c1038626dc4d485910dea08b40948ce9003e463c144804b027e0ac46e6845d048d012e37a87890b2218c40218d850db64f5c0d982c28073009c002800301c202dc20f800705ce060c02c82410572012c01c892f078609945d98bb517162d0c3788ddf05ea33440ed40598006001401382e700b2001c03587131112220477486310b2206e434886b503661b8a035c6310b2201ac17380270006001402c81b90d6a4e82035c2e7004e001400380d300b324bc12081cf19d22d72013c0030d620014013804f8b2204dc9458176809724bc5d98b9f15f22d0a013c003194a001435892a5089100463ff8f4700c1001600880050006038401380c102c2012c37980f28097107c2ce8093016e06141e089b70e2a013400f806b027d009e00186f30022001400180e1016e107c173804b009e0ae402c8bd917962e545a68b670cc60bd406280f11eca009c11c823d1df5016615c818300b21bc4038807905ea33a401681db16be031466886631ce501e65c68b3f02622d62038cce916c101665e68b4f02622da2027c04d08d606dc2c8863101a238bc8888aeb08f901360db85910c620344a108e2f22221ad414489d30bad012e38a8002805b2d346748b3a802300d40014005a33e000e03780ad005a026c0038005000600145c3805901ee085c0c1802d173a2f4c5f08011075a001c04d877d0e8202040268c050166033c17a8617009e198c55b804b14023ebc79680f5098e164428184a51c5608c44f986f913b212340c5404b8cc60bd44f781a900e2012a002c02d042e03dc02c80070e1e001415c81991246242c0a680c1025204fc0b082f501e2031471a8c710c3219845008cc71356082413782c7052e08f42574005802200b402c80f7042e026c0038081009a0012025c66314c20a8c0a283eb009100160c180070efa1d043878923033a0534060822d025205840c2869905ea164431880d10cbe05fc02586f70df202640028a0113ce22c483084c70a8a140c50784a5234901c63cb818a802300b410b80f700b201c400880ac80e30ae405882b90bea248c1054011800e026c0ee802d0bea016407b821703061df403c8011019e2e1c5f08bd316de2ec460283df0c2e198c000901b009e280405f859128421a5479684c70a061294715823113e627f437b89d913660d543ab40118b22508431880d10d2a197c2fa8183124606740a6801d018208b4094801f042205840c28071009605fc4db8a0114da1bdc37c856b25b2004450f4079800e01e404d402d815a001c04d80f7019601a421d80ab008a1df42c882cd01aa00b40268da914c605746fa8d4321a64eca016c591000e026c05580cb008a0b3406a80f7042e01a421d81af0572230c02c81dd00fa059401680b1819e06245c3402d8b22001c02282cd0efa1bec0588293008a0ae40c18923033a05340608129030a007c09f869900e2280480488b101d6131c01681028163225432d80b1016a02547eb81a3094a1a5449181038572060c0ce814d003a03040948185003e04fc10482f7070627cc0e183db13b21bdc37c883b12bd01f602c8007013603dc10b80cb00d201f42c880ab008a0b340ee85350efa1bec3ff880b05d2018425f8ee90ab61ce4149865f03aa040c4918b8717c22f4c5aa8109004d040e0a680c1025204fc17b802680d31df437d902500d1032e0db83971f3a032c03e843b0206025c23d87a305d205ec31a80ba8197230c3be86fb204a0064562915f0b12089c26f886327fe1ffc06587a2842f001c06c809a83330664491814d05ea0582105c0cf0422066649180c1027e37fc0b040f781ee02b2080c5910c4a136c080928681ef001c04d8207204a412a04dc09b0159034e3c485910c62066409a8043073215e49eb952300c206cc26e409b8136016400380f717fe2e1c0698be104161fd45b787730dea410a105cbff17c2167406787890dea022c5e98c050cc61bc41058b5527f23d944f9877303862dbc17a851105d62e749188431254d082e37a8bd317c20204a2c40d381360164069800682b31acc0d7861f06761b7c7348a8281ef026c02c80070dea248c07980d3045a03dc3ee8e1702b103de00380d301821a6437a822d01e603dc0accce9003d03de2888e1701020bac91887ff036a120423e83950832082a069c2070f1203dc0698217008a0a140ac923108de4f2a10bc0f70c4a1bd43c485910a164f5c26b82c300320b8c06f4159a84206dc897824c81a703dc31286f50a220bac69382c3036a1e9c06f409b815a026c02c800701a6033c5c38bb102120f7c0678bff00fa164437a820717a62f84331861713f63c2c5aa87730c6206e45b740d382b2034a103c1af0b2205da0acc09b00b2001c37a8923025203cc0d785910f1205dc06081590cbe085c1034159835e16440bb80c101e604a40688159042f1f7470b9451003d05de3598e8e822b4d6c39e409b822a197c02c80070b221e2437a809b02ee0534103808b0159081e00e82f7019e030434c822d025203cc0ac81850c62) (ReplayFast.packedGroup 6 0x4175839b036e466c2678ce4804b000400280cb17de00945b383290166293c78a40b38c3e02ca065c001000a02dc72181ab083e01bc012920f1e161854194919f008a02cc52480cb25660bf406980cd094a48140f18a1d0b3a30fc7c840cd8002267410f88a10296100c67082ab0b22174c066843f13a60a24268931d06164c42066c001133a087c450814b0806338415380cd08f9034e0008329233e4acc17e899d0c2a087c450814b08060a3467082a7008a116405b8849083e01bc20c847d019a129490281e3143a289c2ce85a50b4628d461f8999153a2d845ed8b4708c605c4107811d1bd1033600085911142178428686cd109e2472065cb410c362e8a059c001133a087c8cf8329114222f43588ced224e153c20182e91f5225543618f4302224c74564408b87c6012202ec6b10c3e229c6f88e58804b1c54002c0ad037a000401280cf003a03cc0028063003e1dcc065805d02c233540c28f0b011608b202ec05d000900960de800112462ec45ff800500c62dbc3b980cb17a602cc8438b6f00020dcc045802519d102ce000892301962f4c5ff800500c62dbc3b980b3210d032e37a800480bb000463d838f00c61e2405f804501960174202803310ee12d43e484d10a0d032e0008063017e01143c48c7b113e1ffc2e08465101612fc171850720ae3b12062c001071e01740da867910ee20ac3e440bf80020e3c3c49133060a227c32487da81770afc5b540b59ad60002045c789040e022a059c00100c6227c18288c5071e0a146ee871f0b66073444a405b80020e3c182889f00b610144ae88b7062902ae0008ba90ee61dbc5ad80631759001605680ab014203cc3b5800503de000405580a101e61dac00280c1037a0ca46be813e8157248c5fb8bff0ed600145f080ab208502c6403866d13a102ae00081bd12462fdc5ff876b000a2f841948d7d16a9026e000862b028d01e63158112800b01e400280ad013603cc0508129013b0004673861d01f604fa04dc0ad000a01e44918bff17a62fdc0008ce70c3a03ec5aa4005800201e400280f3014204a43b580ad037a0e3c142935d027d0016056800100f200141c781bd12460a143ac400580020e3c4628305181a483c142865d0c4a00141038087049a182a049c00118f60e3c04b87bf051e06aa03cc079241e024c079801d019e028400f86e9013605844528cd5125226ec0c28117015a28bc67988090215026e05680810379024e0008079241e169c30f821f114201bc05681bd125e248c496807106522ffc55b8bb117ee2dbc5aa86e901022e7417e820f19ce052c146809b0d7633cc0498565143a289c61f81c313320d1c08e80ec8137083c3748a2b146606a44cc89bf068e0474122824303b2259c63382b50139024e0008b9d17fe2fdc3748329008a2dbc30f86bb19e6131c40485d3021612947b940818002169c30f821f11423cac04087c908721abc6bd93750a9e1a140f692f48103000463d838f118a169c30f821f1142130c43b805f09fa153c238824c80f3000430f85a7043e024403c80ad037a0e6c1758081182e09741038d2c812300040f981e923b2173a040c00105d60e6c30f85a71142511c4018d590b1e1a1427e853f035e35ec4348f8704b901f64a58bfe80f302b4000861f0b4e3cac46283050cba00ec12680190d0a160c36d4071821a06f2001c3190003000c000821a80d710f458e403787e63cea00ac27707a1001e00f877b1e15000600086f3000606f2000c0030002053407981170ede06f4049841f002a03042ce8037070a007c003870f00d6058410081850dfa06c4785822d209a13042d8873d0f6e45d441b821d051201c430d813e80e306dc9ad829c80d7000401b801f029a0e1400181bd002a03040799357027e186c67440378006000400a811701e61dbc01b812b000e00e40f74037800200540608003022e03cc3b7814d072a01ac0db813f070e35f200ac003037a00040a68093022e03cc3b7806f117a1ac40e08223006e04ac0b08f0b0c2a005400f82010ee2083c2c98c36802b000c000811701e61dbc01b812b1e16001c00a813f0c3a00e409440378006356c0de4015800600e401b4001800606f44968267044a000400a8b6b0ee6000c5a88387000e3c2c76f893708ea0f146768689218100560018267125a2d441c38007037a107c037801500e208a4042805917322f7417a80f10b3a00e45e78663031a377c7b285fb13e61d0c0e14071870e2be401c8bce8003000c49681bd083e0894133806f00f22f742ce8071070a2dac9ab800717320bd403e8001028208a437e800d086e2204446808124de243ca9d85fd036e4d7c7e391d909820452040caf7037901f6107800304ce0bd43b98007125a2f740de806f136e28ac63385611e1610642f985fd0e964c1c3a686e71802202425c800d0c863b8c9ee83ba80e3000c0de81b7074201ac09580070742000c038406b800606f4139843d010a375c963847b05ca190c144806a80f3000c112892d037a4a940e0805902562e642fa822300f22dac3b9820f01c501e600181bd254a04ac00383a100e300e409e406b812202ea02cc4371a09012e2af8263003100e63158290806f0e840db878d020a170a00ac615052224da001c003002a03841c080150006467c0954015819a000c1c38385070200545aa8003070e)) (q (ReplayFast.packedGroup 6 0xac11680f501c60ee401c801f027e01b41bb816081eb000401e80e7037a02b4002802b04c208b406080cf003a03d40b0821101f60bf409f820b052a04bc12740f5814200ac11680211e2a007a073c0ad037a0014018c1230061038e000877d0df6116a045c669011500f601e91df000a1bcc01e81bc817b00042db81e91bc1016e46188e4807b000400287830b22016c05e80b7104a058c013816f007a21ac2d682890c860a9c228819319f6263205ec05b015902ce00086fb082d026600082210722046202dc0050de60004002802b0b221e0c037805b01f602940188923156e2ec45f08d9516aa2f4c5ce82fd01662fdc44f86fb0d82077420b8ee9008a301403082cd02ca038c0368663013227cc4fb80e714ca012204cc66301e20bf481785c7017a129415b84c70bf6079c5008a090dee1be404c89bf12721a5c4ca912481cf0f8407882fd187e358c4ec9125057603bc1d789f50c8101b600087830df6105c44f8ee900c219e403640e38002227c3df88ed0f9613b47fe84a503e208c404a86f70fe502ce00082fd033e30148f286eb16de0a541cd8d2705d6106487f902480db00043c186fb082e227c7748061036a20b4415902500320b8c16240698002349c3658d5680631e0c103810105de0932015c001006200ac70b405b800a0084307802500620ae40a4803980020e3c44f86fb00d23ba4478402580020c1412a83be800b00e402d800501820094036405d800203cc0e592ff00b901b609f861b022e4c0407940058072016c09f802500da0012057c931029d01b608b80f30ede25ac9ae812880b70014012804f043500e601291df125a00040028025007201b4057805b083e01bc5fd8bad179e24dc331859717320bf478587670ee62dac0fb839b08b61b9c81181c30172296a02dc001113e0c141c7843d039634fc02d872501ce2a5c2e08dd7012e07dc0e384bf237201fc16784e51c322472057c04f000901b6012806d23bd00be017800080db0014027892d004a303401c89371e15013e00080fb005f03f40174039804a477c0008025125a02bc1128f67000a01bc01c804f0c56038c5b58b51044601b45cc80b3041e35f44dd8bdd145e22f435889471c6101b6000804f1a7e016c2e0805f00d9038e00084c1001a0d3444591d91c5102ce5fd8bad17322d445b582fd041e1c9c6f48ceb17b902be0008005114200940378c0d01660894114892d173203ec3158b511e1635f476f8d53117a1ac467681c1015e087c718854f01d23004263805f0e5600ec5b540b380020c141c7843d1a7e3e6c39291e308f24974201806d80021a14450858b0c56052c30186da80bb081413e8250809f000426080db0c5e32fc2f180e50fd244441844025800a0094079806d01c6017407a801f009e1bd405940f5804a0174071806d000a04fc037804f01db030430d815080bb0094071801f000a01b407980b7030a1bc420f805d029e007437a804d025205842cb828a80bb009407980e3003e1dcc036814f000a02dc0c286f1003a107c0768161046e0a2c4dd85970b3a28bc094805d018103b605080d5254a08b467340e3804a01b40a780f3000a02dc0c286f1003a038c066816105660bf409f841f009e0a9406040eb9afa0302071c00106fa0014021c001073e16443c78631026a010c8c7850d092654941448d7715a101b601280f3000a1c5403640b3857233a2036c01f0ee601b409f8d7d006a0302036c00101660ca401a822e805b03c4156402580da00b40618001000a00b4071804f004a16440368767016e033475e828902ea090420f83c3125e1bc45cf8b8b176a2d0c17e891b08320a92071c001004a00b4036837d018733f43b9892f16b901b603680c3004a1bd497e40c380da00b4027800481574aac000406d800200b401280050f120df437a806d1e1624bc0e7406d8c62164420f86b119e2361433e81790585013600086310b220df43c4889f060a19241c983ab1dd2105c89987fd2262096413f86e4805b00040128005016e107c037845900c601343b380ab0196467c37a8591006a060c15c802d01c62d9c2358b9517962f6417e866301e203ac4bb89b714020aec1a38e9503be01b411d8981024a049c06181a681d7000420f86f5006a060c44f8cc70352171c37384a51dd2105c39a925d00c22bac79240e383061d9c037877316d22d645af8b610de20bf4331823101e2129416481e68197000405f80fa809b0094002804d01961bd45e58035239a3c2a065c001113e0e740db846b151211fc43b82890c862bac80f8e9110ae1cd2026c005009a009437a803525f901360268004804b009406580d398d21dac12040cb804a090400280250196034c070d2fd009f1ac402740d3819600140128f0b125e073c95286b127421ac405b841f0b2250646c2800f19f606b40e2405780de4b3402b40cb800a009406980cb000a02dc0128e43083e01bc06a8f0b125e2e7c5dc8b5d1716083c17e896b176a16740d489b714562c0c6f4405d80021c8c2c880db114201bc2d386230a4e1b7402e91fb2685035600080db114222b40fd8acf055249fa065c005004a032c069cf0b125e2d0c30d8bb50d6233b409b8591032205da066c001032a08d2065c0010e460af2012c0050e9e00040028025233e3c2c07d8035149d009601280051e1600d402682b88167) (ReplayFast.packedGroup 6 0x306c3df8639094a0f5c0118663009229944fb802f20e9008e00e93510009003e00e821b000a0074012804f0ca6000c9528047243a107c01e8597016e04cc007836700de058c028920f1c8624bc89a83c326622a545dc802314ca297c5338a2113ee26c40e989d905320c0c02b40238cc6165c045804907ae0f8402e8303060201540118ff1141d017600082db038607544f9881b066901561f0830306020ec441d8640809f00140128003003a0354329402f80aa018a012c01d0436010c001401d80060074002802f1f3201e48cf892d004900be0278002803b001400e8099004200bc4968842805f1c54001401d8002000c0028367060a34fc017808d003a227ca53401d80020234001802f233e0c14035843d083e00141b3808f057202540ce801d014204a408b80f30dd209cc111819500ba084c13e8c5f03ea28aa04ac001011a000c20f808f030600bc15c830500d6467c60681cb040a337c21e806f044a08a449682730c86088c5578bf3179e2d441098e4310124c8c3318a2b0afe12ac058408f8002000c1828cdf1a7e22fc0028367087a2c142d9862506c1023600083050076017c00283671f360c3c450814a805f00bc001c003037900f601e8bb2810f1dbc944402596a20e345b54003815a021c00180250009021e0018005013230ac4918020804b5024491801f06f20582010c16106f604fa001c0ad000600140108087004a01da043c003000a008404380250005021e4918079803e0e3409f4003800602b2031c12106ea073a02ad2550ca6000409a878f0e5d014e0a7837502c101465b383891775011e90e8617039e00f61c48b5e804f000418286490155003e0a78389003d000e000800f01e60014001813f071a007c03180a10dd21dac1bd8161060a0bac067801d033a0d9c03780971c2e349c3df8809104606140f080790252187401380c104c200f435f8699008e132444080a900c214dc0298a01145629b40288e6c80a728dc1e0823f07660c0c180826902ce281201ec6e900a61a84351803d145634ec046820504ba075416d8c9b06060c0450e8a35021d00f66928c6d0079014e3748e810996132401e8a01145629b42fc8051811a3b9c0b4403d9a4a28dc0d4871900a20c0c18081ea804f00041828625118a041c32e808719a5000e007801d000a0d9c000811b019e03cc0ce806f01f603f405f8341003e02843748329036e0dcca1080d1012a04a4060822d04c21a5432f8721000628045158cb1013e39b410680e901f21e8c0c380b91f62066a001c00300de331c4f781a91ce607fc18183010191003e002803d01ea00f4002800f01cd005e0008c7b114218ac00b91d90d0a100c43b92f50a7a1f240f685df199a01d200bc0011142436c04d80171efa113492e932f0a79003e00080b5004e0ca40c181b7007a00141b3806f1b0a032c0688695241e197c4918bff156e2ec45b78be117ee2f4c37486170e42003c0298537011e0f8c1f082d1100e2804169809f143a0152047c6170dd201bc02480c714ca297c5108d6513b20a6473c9205013e09e2029c001036e497416180d70f460cd407481d51f5e014c38d400f800200141b380bd0c2e0ca4068800f0cbe06dc6c286950c62032c7ce8c7b00de1efc09987d50fa6023c16892c90a96280483284c70a06215c0e840bd81a206dc6c28f9d012e50fc00c911125d1023e0008329001e0c1492e88770586023c3e480d722ea2ca419a40b5807a001407a803d000a0d9c0738095800231ec0db8f9d00e61b8433a885b24ba0ba413840738d52103a01ec03d000a038c00080fb007b000403182eb004e00141b3806f0126025c01e809912462ffc55b8bb117c22fdc5aa86e90b3a1dac30d807917a6349c70b8809104630140f0809508aa14dc0588a01145603bc3a38749040a09740ea82db0e360c0c1808a1d12b628d41358072812b02e48a79453205e031c04a89f307c60a7a03cc0790001026607e8000807b00040028367016a0bac01e80bd018a1e3c70b80990cea444427084551aae1f249ed86cd02590266000802712460bac0028367012e349c4118c051012385c031809317fe2f845fb803d17a6365405a80bd16aa186c3b586e917622adc0378281013214dc2ab854d016228ac08f86d10ca902c60378cc7146e460c0d4807309520c0c1808269126a02c201ec00506ce00f204cc001018a511c04c86a90f9102d600082eb036e3394140867524b9009e0028027016a03d64919408816b009c00280b501cf248c03bcb6f071a2d52013c00506ce009c07180010c4e06dc8cd8ce500ee068422b925d0b1e518c86540e3924630aa03bc00109323392013c00105d600141b38305010202d446280970cba01dc0134099800211549ed865680ef00040438508807b0004182803b0cf60c3c45082eb097a17a403b833304ba086401e807480ef000418788a1060a00ec33d84bd0bd222d401ec51f0e0900e6000889f0f123c0a013c001118a533427a40078b0e20844334005800a00f401c80e30182009c003821a805b00041cd8076800f000408b804f027e186c01686c1000d00b61198f0a804f00e401e80e30182001400e80b7083e167403786f3029e009c0b18143049e026409f802d02c1038e002803901c61bcc10d40e3807222a40024039800200f407380c1019e02b40de801d000a))) (q (q (ReplayFast.packedGroup 6 0x3e001804f004e015401e80d1013204940a5400d883e02b4004841f00060284002813f00e2030430d800d003e01e478a400d809e16a4339805b0202042c0ad825b04a5002e0028009027e000c02a800b0082003401080ea801702dc05680b7000600dc05b8003004e031400e800b020203a408388c7021d0026001800f0012006c8ef84370105006e00780090112000a007c009000a248c05681bd17ee003c01580a50036021c5b7401b8006013c00280550f0a041401e82eb03c2049c7fb816b019a209c78e400f800602b40de892300120014381881d003653dc03b800f00ba00ec0528f0a807753dc013803b020e022c6cb405d8ae6232202dc0551c2601cc32b404d800a000c6a182dd011a4f6c594805c8083000c02a800d0e06001446181110506089c02d894d008201342ac403ba9ee009c03387e704a6041c04582e0801b1c0c01388c10b4e03ec088400980060024006803b00ca023c8ef843700d603e45438c5f0af60b2c420408f80ca00140048003001a02147cc8ca525f901ae001800500aa013c06e843727b603e4594806280cb00140048003001a02147cc892f00d6086c5ae8bb9168632940328bb480d7009c004800d0006107c02a804f01ba10dc07c8b2900c6022c03581391f5204ea035c08b000600140428f991e16000c21b80f90c2a338438982a113f100ee4968005000602dc8ef8273044a2dac02c8b991dbe54ea006c1bd007601ac006803b800a0024047400d9f0a1854013800d0076390c0028009008a000c02a804f12462dbc5ff8b550c36354c5f080d7010216440a58b9d00be0ba400a84a51ee628745148cf3101221a415080cb0556018c2ef934101f1005601380d70296056402785d30bce134c26b807504a6004c00a400d801200340358005011f248c5b78bf7010f01dc78a406b9246015e0028056801b0024002806b0f3201ac0018009000a00340ab406b9f0a18542d48027000619cc06b90db029604240398277086603e201dc03b0379015ea168bd2807700ec004800512462f4c5aa807726b900ee0568003001200de07f800300aa028c16c91d905d21f8c01b82df04a5003602782dd1652039a004c009007600348ef8009007600340028003010a49540704043816e086a006c003000a0154027803d01ba10dc9ed80f90192031c02b805d008600347688c62807702b400180091372013c0028923037a042c5aa84310c3a3c6a004c005000601ac004803b125e2ed45a180850c36494c785403b815a00260018055009e00f408080e90132021c08c80910012107c06e843702be03e403d81c88013024472180030202021c05c80e903aa013c035803b000a248c0de810b011e2fdc5aa8be10862069438d861b173a30ac5128979001102460018055009e00f408080870232026403580271ed2002c463841f01ba057c0c780ee8017000c01e80e9009e00142188d431bea002c124847880d7000c0358091194a086a048c8bd00aa044c20f804f007a040401a809901ba046c3868ef902bd01ae0018055015a00f4074809900d500ee00281ab125a024401d80b704e6210c76f8f0a8077024449180ad00761f3a048c92303560244056801d0f9d024616a8002810f009c068810680d7187c048403b8356000c062802705d604040748107021e024c463401d8b4e000c062802700aa013c01e81010076041c08c84b70bd6094c0854005800a007410d4025810e02ea00ec003004a007405b80050e26222401786310b22048477487ff015201ac0d980f50dca05cc04d400184f60002093c27500010496451800082471ecc00041218756000208fc68300010476236800080cf019c000411b8e12000208cc8b5000104566ea80008227232c0004111874a0002087c32b0001043616b80008217200c0004109828e0002083c1fd00010416310800082072554000410194a6000207ec175000103ee569800081f32b9c00040f78a7a000207ac309000103be0df8000806700cc00040e983ae0002073d3f70001038e1a4800081bb33d4000407580ea000206dd14b0001035e10f8000814b029400040d584ae000201dc03b000103467868000819b115400040cb888e0002064d46d0001031e8428000818b50e400040bf9be6000205ed39f000102d658a80008163397400040ab9bba0002054d13b0001027e6d88000813743dc00040999f36000204bcf01000102567378000811f355c000408d871e0002045c0dd000101ae06b800080c70cf4000405d866a000202bc33900010156183800080a70fe4000405187f60002027c3f100010136196800080970cc4000404983f20002023c1f10001010e0f98000807f07dc000403d87360002017c89f0001009e4508000804b000c00e8085000a02246528025004e08b40508053032d009e00e8003194a00940448085000a009c329892f048207945dc402780860072012c0010e26222c440830701b64fac93f91fb1be6385486889111a19008e000913b1cdd003e42d800e803b0014056400f80020c1c0aa800f0b6e00fc02585231489003e000815505063e94385913b0fc220c2002c001000622ac07d4003803a086c0018005003a003c92a80cd0ed1003e00e821b00460014007801d009a194a011c01d0436000400784bb000a0d9c0fb8d21113e0074001841f004e1e2c6e580531882) (ReplayFast.packedGroup 5 0xbc3b3800500aa013c06e843701f21bd49ed806301ea02fc0e48ed105c634f2008c00b0006025c10d800d8026002c0018005001a00fc01780550022018c9ed8e130e26164414480fc8027002c0048003002603cc3b9801f012e02b2009c0130159001e01780090ece001400186fd01c61f747748039064e1cdc17680a900c2011c00381530066006404a84450751004600487670006014c02880108027002c0048003012e248ca118bfe801f00bc00487670006015405c804b0b9a1294209400b8012002c0698009241e303438a800b124601f4004400b801202843b580f28013004c10d8013000a000c005808524aa038400a80130436000c0058009001a003c05487f10d0a1c4c444810c801f000c004800b010a00141d4800f083e00bc02a81150162022c023801d02460604053401d883e01541e683cf050e029c03d815e802b004c021800a8027000c0058009000a004c00e805925f9004e0048003012e002c21b80f9002a04e406e804f083e00bc7d4847d02da004c0af80e500ea02fc8ec8a9b00c10056001800b086e03e406e804f001200bc0028055016e00549ed80f500c602fc76881c9123a01fc171912f0da6037c3ff93b8802b002c05b8003086e03e406e841f001200bc00a816d031e1ffc009815f020621541438075017d0056027802f00aa11f489782e91e220724031808b1c45002e0028021027e009c094861d002a009c00480ad005e002a013c0090dea06f2010c009000a000c49180ad037a025c03b86f500ae3c2a00ec005005e000c04b800b1f31006e001804f005e0014461808d013e03dc055834f1a25005e02a802d0df600bc525877d0fba20745909057023a1ed43af8f45184615c2007c05f0092036a006c02f007e1e2c08f8a570ffe022c05a400b8006013c002875b01ed00260028009027e002c094861d000600340428014801b02b40068009000a04fc00581290c3a003c00ac0211e15003e001804f00520132006c00b002a003400480f3001604a40508005001d005600482c1019d003e010809c801b000c027804d0862042a005c0090016045c057800d0de6003a006c00300120014079800f010a0164010800d0181003e0de800b8006002c04480ad0056002e0048005027e000c079800b029e0e2c056800d194a0302006c0090142001499c813e80170024002813f000601bc027800b010a10dc01a8021021603b2005c003009e003400480f30016009c0508005027e0154067800f008a005c0b08215145628c469289db037603046a9829b01ae052c00a82e9094a12cc125920503aa1efc03182af04ee01d200bc005001e0114040808d002d)) (q (ReplayFast.packedGroup 4 0x7c04b821a800b000c002808900150016056800f00121d9c0058007016600bc37d80031dd2018406c801b002e06d40278005131a05f40b980f50135001600380090ece002c059802f0df6000c04b8ee900c2013c0028045001a03647a4801b0b220b3401981b5225e00c402a89c90c6648247aa846922fd003e00380090ece002c059802f0df6000c04b8ee900c2013c00280450b220b340198ffd1016011c234815300450036005806d000f000c005804f0002002403482028003000410d800b0de606f4000c00b000600047a4800e8003001c008800b005e1bec774800301520054009800d000a0002007c0090ece004400580b3005e1bec7748061000602a400a8013000a0354006804500aa00640188591036a0b34897803312462d545ce8bd317c2198c078801d008e03d405e800f253a117c4f9401d80121d9c008800b016600bc37d8ee900c2000c0548015001a01540a9822b079e48241294019802201b40054007802a0044006800b0006005c00340158022002c009800300360214056401380160364008c00d0016002400192bf0112003400489231f250036008800d04361bcc0054011837a00360058003011202b4001800b009e01a2005c009001603cc3b78773022e003400f400b8012004406180130012009405b80030016) (ReplayFast.packedGroup 0 0x180090002001408b82330ef6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438095 : (runProg 6 (evenMask 217) (s2438095,get4 s2438095 0) p2438095).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z536 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1591 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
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
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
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
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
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
  intro h58 h60 h64 h100 h112 h125 h188
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2438095 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z2802,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z896,Z3718,Z896,Z896⟩,⟨Z1517,Z4158,Z1517,Z1517⟩,Z2203⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u121 Z2930 121),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1045,Z3900,Z1045,Z1045⟩,(R Z1639 u128 128),Z2363⟩,⟨⟨Z504,(R (R Z3207 u125 125) u128 128),Z504,Z504⟩,⟨(R u57 Z1234 57),Z3980,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u100 Z1842 100),(R u121 Z2523 121)⟩,⟨⟨Z682,Z3472,Z682,Z682⟩,⟨(R u60 Z1388 60),Z4058,(R u60 Z1388 60),(R u60 Z1388 60)⟩,(R u100 Z2038 100),Z2677⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2835,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z933,Z3778,Z933,Z933⟩,Z1541,(R u100 Z2251 100)⟩,⟨⟨(R u1 Z382 1),(R u121 Z2982 121),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1093 70),Z3922,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u65 Z1685 65),Z2399⟩,⟨⟨Z548,(R Z3263 u125 125),Z548,Z548⟩,⟨(R Z1293 u58 58),Z3998,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1884,(R Z2567 u58 58)⟩,⟨⟨(R u71 Z732 71),Z3545,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1418,Z4079,Z1418,Z1418⟩,(R u57 Z2080 57),Z2722⟩⟩,⟨⟨⟨(R Z164 u36 36),Z2855,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z974,Z3823,Z974,Z974⟩,Z1570,Z2301⟩,⟨⟨Z433,(R u121 Z3039 121),Z433,Z433⟩,⟨(R u71 Z1142 71),Z3942,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u100 Z1733 100),Z2424⟩,⟨⟨Z580,Z3327,Z580,Z580⟩,⟨Z1322,Z4018,Z1322,Z1322⟩,(R u6 Z1923 6),Z2594⟩,⟨⟨(R u1 Z802 1),Z3589,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1456,Z4100,Z1456,Z1456⟩,Z2124,Z2754⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2904,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1001,Z3874,Z1001,Z1001⟩,Z1608,Z2334⟩,⟨⟨Z469,(R u57 Z3118 57),Z469,Z469⟩,⟨Z1196,Z3960,Z1196,Z1196⟩,Z1786,(R (R u112 Z2485 112) u128 128)⟩,⟨⟨(R Z630 u69 69),Z3380,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1372,Z4038,Z1372,Z1372⟩,(R u7 Z1973 7),Z2644⟩,⟨⟨Z860,Z3641,Z860,Z860⟩,⟨Z1490,Z4131,Z1490,Z1490⟩,Z2164,Z2782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2806,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z902,Z3724,Z902,Z902⟩,⟨Z1522,Z4164,Z1522,Z1522⟩,Z2217⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u121 Z2936 121),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1054 u69 69),Z3905,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u1 Z1649 1),(R u112 Z2368 112)⟩,⟨⟨Z512,(R u64 Z3220 64),Z512,Z512⟩,⟨(R u121 Z1251 121),Z3984,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u100 Z1849 100),(R u121 Z2531 121)⟩,⟨⟨(R u7 Z701 7),Z3488,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R u60 Z1393 60),Z4063,(R u60 Z1393 60),(R u60 Z1393 60)⟩,(R u112 Z2045 112),(R u100 Z2685 100)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2839,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z942,Z3784,Z942,Z942⟩,Z1549,(R u100 Z2258 100)⟩,⟨⟨(R u65 Z402 65),(R u60 (R u57 Z3001 57) 60),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1100 70),Z3928,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1701,(R u112 Z2410 112)⟩,⟨⟨Z553,(R u64 (R u60 Z3269 60) 64),Z553,Z553⟩,⟨Z1301,Z4004,Z1301,Z1301⟩,Z1892,Z2579⟩,⟨⟨(R u112 Z769 112),Z3563,(R u112 Z769 112),(R u112 Z769 112)⟩,⟨(R Z1426 u124 124),Z4084,(R Z1426 u124 124),(R Z1426 u124 124)⟩,(R u121 Z2096 121),Z2726⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2859,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z978,Z3830,Z978,Z978⟩,Z1575,Z2306⟩,⟨⟨Z442,(R u64 (R u60 Z3057 60) 64),Z442,Z442⟩,⟨(R u71 Z1150 71),Z3946,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1760,(R u112 Z2462 112)⟩,⟨⟨(R Z601 u5 5),Z3335,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1347,Z4023,Z1347,Z1347⟩,(R u70 Z1938 70),Z2616⟩,⟨⟨(R u65 Z824 65),Z3598,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1466,Z4116,Z1466,Z1466⟩,(R Z2140 u58 58),Z2760⟩⟩,⟨⟨⟨(R u7 Z292 7),(R Z2909 u128 128),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1013,Z3880,Z1013,Z1013⟩,Z1618,Z2339⟩,⟨⟨Z474,Z3158,Z474,Z474⟩,⟨Z1204,Z3966,Z1204,Z1204⟩,(R u100 Z1827 100),(R u57 Z2490 57)⟩,⟨⟨(R u6 Z650 6),Z3386,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1376,Z4043,Z1376,Z1376⟩,(R u71 Z1988 71),Z2648⟩,⟨⟨Z873,Z3661,Z873,Z873⟩,⟨Z1494,Z4136,Z1494,Z1494⟩,Z2168,Z2786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2813,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z913,Z3739,Z913,Z913⟩,Z1528,Z2221⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u121 Z2943 121),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1069 6),Z3910,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1661,Z2374⟩,⟨⟨Z521,Z3255,Z521,Z521⟩,⟨(R u121 Z1258 121),Z3988,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1854,Z2545⟩,⟨⟨(R u71 Z717 71),Z3508,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1403,Z4068,Z1403,Z1403⟩,(R u112 (R u100 Z2054 100) 112),(R Z2695 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2844,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z949,Z3791,Z949,Z949⟩,Z1561,(R u112 (R u100 Z2267 100) 112)⟩,⟨⟨(R u65 Z409 65),(R u57 Z3011 57),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨Z1110,Z3932,Z1110,Z1110⟩,(R u100 Z1720 100),(R u112 Z2414 112)⟩,⟨⟨Z564,(R u64 (R u60 Z3282 60) 64),Z564,Z564⟩,⟨Z1309,Z4008,Z1309,Z1309⟩,(R Z1902 u69 69),Z2586⟩,⟨⟨Z777,Z3569,Z777,Z777⟩,⟨Z1434,Z4089,Z1434,Z1434⟩,(R u121 Z2104 121),Z2739⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2888,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z986,Z3839,Z986,Z986⟩,Z1581,Z2315⟩,⟨⟨Z453,(R u64 (R u60 Z3071 60) 64),Z453,Z453⟩,⟨(R u71 Z1156 71),Z3950,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u100 Z1773 100),(R u112 Z2468 112)⟩,⟨⟨Z610,Z3352,Z610,Z610⟩,⟨Z1354,Z4028,Z1354,Z1354⟩,(R u70 Z1946 70),Z2625⟩,⟨⟨(R u65 Z837 65),Z3610,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨(R Z1478 u125 125),Z4121,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2150,Z2766⟩⟩,⟨⟨⟨(R u71 Z302 71),(R u57 Z2920 57),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1027 u5 5),Z3884,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1625,(R Z2353 u48 48)⟩,⟨⟨Z484,(R u64 Z3174 64),Z484,Z484⟩,⟨Z1213,Z3970,Z1213,Z1213⟩,(R u100 Z1831 100),(R u57 Z2499 57)⟩,⟨⟨(R u70 Z667 70),Z3424,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1380,Z4048,Z1380,Z1380⟩,(R u71 Z1997 71),Z2654⟩,⟨⟨Z880,Z3689,Z880,Z880⟩,⟨Z1508,Z4148,Z1508,Z1508⟩,Z2175,Z2791⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2820,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z926,Z3757,Z926,Z926⟩,Z1534,Z2227⟩,⟨⟨(R u1 Z373 1),(R u121 Z2978 121),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1077 6),Z3917,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u65 Z1679 65),Z2394⟩,⟨⟨Z526,(R (R Z3259 u125 125) u128 128),Z526,Z526⟩,⟨Z1269,Z3994,Z1269,Z1269⟩,(R Z1874 u5 5),(R Z2562 u58 58)⟩,⟨⟨(R u71 Z726 71),Z3515,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1409,Z4073,Z1409,Z1409⟩,(R u57 Z2072 57),Z2707⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2849,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z955,Z3805,Z955,Z955⟩,Z1565,Z2289⟩,⟨⟨Z421,(R u57 Z3015 57),Z421,Z421⟩,⟨(R u7 Z1124 7),Z3938,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1725,Z2419⟩,⟨⟨Z576,Z3319,Z576,Z576⟩,⟨Z1318,Z4014,Z1318,Z1318⟩,(R u6 Z1912 6),Z2590⟩,⟨⟨Z786,Z3575,Z786,Z786⟩,⟨Z1452,Z4095,Z1452,Z1452⟩,Z2112,(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2895,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z992,Z3861,Z992,Z992⟩,Z1587,(R Z2326 u125 125)⟩,⟨⟨Z460,(R u57 Z3111 57),Z460,Z460⟩,⟨Z1187,Z3954,Z1187,Z1187⟩,(R u100 Z1778 100),(R u112 Z2476 112)⟩,⟨⟨Z622,Z3373,Z622,Z622⟩,⟨Z1367,Z4033,Z1367,Z1367⟩,(R u70 Z1951 70),Z2639⟩,⟨⟨Z849,Z3620,Z849,Z849⟩,⟨Z1482,Z4126,Z1482,Z1482⟩,Z2156,Z2777⟩⟩,⟨⟨⟨(R u71 Z310 71),(R u57 Z2926 57),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1037,Z3896,Z1037,Z1037⟩,(R Z1635 u128 128),(R u112 Z2359 112)⟩,⟨⟨Z495,Z3203,Z495,Z495⟩,⟨(R u57 Z1225 57),Z3976,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u100 Z1836 100),(R u57 Z2506 57)⟩,⟨⟨(R u70 Z674 70),Z3437,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R u60 Z1384 60),Z4053,(R u60 Z1384 60),(R u60 Z1384 60)⟩,(R u71 Z2003 71),(R u60 Z2662 60)⟩,⟨⟨Z889,Z3712,Z889,Z889⟩,⟨Z1512,Z4153,Z1512,Z1512⟩,Z2193,Z2796⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2803,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z897,Z3719,Z897,Z897⟩,⟨Z1518,Z4160,Z1518,Z1518⟩,Z2209⟩,⟨⟨Z315,(R u121 Z2932 121),Z315,Z315⟩,⟨Z1048,Z3901,Z1048,Z1048⟩,Z1640,Z2365⟩,⟨⟨Z506,(R (R Z3208 u125 125) u128 128),Z506,Z506⟩,⟨(R u57 Z1235 57),Z3981,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u100 Z1846 100),(R u121 Z2525 121)⟩,⟨⟨Z686,Z3477,Z686,Z686⟩,⟨Z1389,Z4059,Z1389,Z1389⟩,(R u112 Z2039 112),(R u100 Z2679 100)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2836,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z935,Z3780,Z935,Z935⟩,Z1545,Z2253⟩,⟨⟨Z391,(R Z2998 u124 124),Z391,Z391⟩,⟨(R u70 Z1095 70),Z3925,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1687,Z2401⟩,⟨⟨Z550,(R u64 (R u60 Z3265 60) 64),Z550,Z550⟩,⟨(R Z1294 u58 58),Z4001,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1886,Z2568⟩,⟨⟨Z735,Z3546,Z735,Z735⟩,⟨(R Z1423 u124 124),Z4080,(R Z1423 u124 124),(R Z1423 u124 124)⟩,(R u57 Z2081 57),Z2723⟩⟩,⟨⟨⟨(R u100 Z187 100),Z2856,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z975,Z3827,Z975,Z975⟩,Z1571,Z2302⟩,⟨⟨Z434,(R u121 Z3040 121),Z434,Z434⟩,⟨(R u71 Z1144 71),Z3943,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1736,Z2425⟩,⟨⟨Z590,Z3328,Z590,Z590⟩,⟨Z1344,Z4019,Z1344,Z1344⟩,(R u6 Z1924 6),Z2597⟩,⟨⟨(R u1 Z806 1),Z3591,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1457,Z4101,Z1457,Z1457⟩,Z2126,Z2755⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z2906 u128 128),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1002,Z3875,Z1002,Z1002⟩,Z1614,Z2335⟩,⟨⟨Z471,(R u57 Z3122 57),Z471,Z471⟩,⟨Z1198,Z3961,Z1198,Z1198⟩,Z1789,(R (R u112 Z2486 112) u128 128)⟩,⟨⟨(R Z632 u69 69),Z3382,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨Z1373,Z4039,Z1373,Z1373⟩,(R u7 Z1976 7),Z2645⟩,⟨⟨Z863,Z3644,Z863,Z863⟩,⟨Z1491,Z4133,Z1491,Z1491⟩,Z2165,Z2783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2807,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z903,Z3733,Z903,Z903⟩,⟨Z1523,Z4167,Z1523,Z1523⟩,Z2218⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u121 Z2937 121),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1056 u69 69),Z3906,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u1 Z1650 1),(R u112 Z2369 112)⟩,⟨⟨Z513,(R u64 Z3221 64),Z513,Z513⟩,⟨(R u121 Z1252 121),Z3985,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u100 Z1850 100),(R u121 Z2532 121)⟩,⟨⟨(R u7 Z703 7),Z3489,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R u60 Z1394 60),Z4064,(R u60 Z1394 60),(R u60 Z1394 60)⟩,(R u112 (R u100 Z2048 100) 112),Z2686⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2840,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z945,Z3786,Z945,Z945⟩,Z1550,(R u112 (R u100 Z2260 100) 112)⟩,⟨⟨(R u65 Z403 65),(R u60 (R u57 Z3002 57) 60),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u70 Z1102 70),Z3929,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1710,(R u112 Z2411 112)⟩,⟨⟨Z554,(R u64 (R u60 Z3271 60) 64),Z554,Z554⟩,⟨Z1303,Z4005,Z1303,Z1303⟩,Z1895,Z2580⟩,⟨⟨Z771,Z3564,Z771,Z771⟩,⟨(R Z1427 u124 124),Z4085,(R Z1427 u124 124),(R Z1427 u124 124)⟩,(R u121 Z2098 121),Z2729⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u64 Z2868 64),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z979,Z3833,Z979,Z979⟩,Z1576,Z2307⟩,⟨⟨Z448,(R u64 (R u60 Z3058 60) 64),Z448,Z448⟩,⟨(R u71 Z1152 71),Z3947,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1763,(R u112 Z2463 112)⟩,⟨⟨(R Z602 u5 5),Z3337,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1348,Z4025,Z1348,Z1348⟩,(R u70 Z1940 70),Z2618⟩,⟨⟨(R u65 Z826 65),Z3602,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1468,Z4117,Z1468,Z1468⟩,(R Z2141 u58 58),Z2761⟩⟩,⟨⟨⟨(R u7 Z293 7),(R Z2910 u128 128),(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z1019,Z3881,Z1019,Z1019⟩,Z1619,Z2346⟩,⟨⟨Z478,(R u64 Z3160 64),Z478,Z478⟩,⟨Z1207,Z3967,Z1207,Z1207⟩,(R u100 Z1828 100),(R u57 Z2493 57)⟩,⟨⟨(R u6 Z651 6),Z3390,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1377,Z4044,Z1377,Z1377⟩,(R u71 Z1991 71),(R u60 Z2649 60)⟩,⟨⟨Z875,Z3665,Z875,Z875⟩,⟨Z1499,Z4138,Z1499,Z1499⟩,Z2169,Z2787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2817,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z916,Z3746,Z916,Z916⟩,Z1531,Z2222⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u121 Z2944 121),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1071 6),Z3912,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u65 Z1670 65),Z2380⟩,⟨⟨Z522,Z3256,Z522,Z522⟩,⟨(R u121 Z1260 121),Z3989,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1860,Z2547⟩,⟨⟨(R u71 Z720 71),Z3509,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1404,Z4070,Z1404,Z1404⟩,Z2064,Z2700⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2845,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z950,Z3792,Z950,Z950⟩,Z1562,Z2276⟩,⟨⟨(R u65 Z411 65),(R u57 Z3012 57),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u7 Z1116 7),Z3935,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u100 Z1721 100),(R u112 Z2415 112)⟩,⟨⟨Z565,(R u64 (R Z3288 u48 48) 64),Z565,Z565⟩,⟨Z1312,Z4011,Z1312,Z1312⟩,(R Z1903 u69 69),Z2587⟩,⟨⟨(R u112 Z778 112),Z3570,(R u112 Z778 112),(R u112 Z778 112)⟩,⟨Z1439,Z4091,Z1439,Z1439⟩,(R u121 Z2106 121),Z2742⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2889,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z989,Z3840,Z989,Z989⟩,Z1584,Z2317⟩,⟨⟨Z454,(R (R u60 (R Z3076 u58 58) 60) u188 188),Z454,Z454⟩,⟨Z1158,Z3951,Z1158,Z1158⟩,(R u100 Z1774 100),(R u112 Z2470 112)⟩,⟨⟨Z612,Z3357,Z612,Z612⟩,⟨Z1356,Z4030,Z1356,Z1356⟩,(R u70 Z1947 70),Z2627⟩,⟨⟨Z840,Z3613,Z840,Z840⟩,⟨(R Z1479 u125 125),Z4122,(R Z1479 u125 125),(R Z1479 u125 125)⟩,Z2152,Z2770⟩⟩,⟨⟨⟨(R u71 Z303 71),(R u57 Z2922 57),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1032,Z3887,Z1032,Z1032⟩,Z1627,(R u112 Z2356 112)⟩,⟨⟨Z486,(R Z3183 u58 58),Z486,Z486⟩,⟨Z1216,Z3971,Z1216,Z1216⟩,(R u100 Z1832 100),(R u57 Z2502 57)⟩,⟨⟨(R u70 Z668 70),Z3427,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1381,Z4049,Z1381,Z1381⟩,(R u71 Z1999 71),(R u60 Z2656 60)⟩,⟨⟨Z882,Z3707,Z882,Z882⟩,⟨Z1509,Z4149,Z1509,Z1509⟩,Z2179,Z2792⟩⟩⟩,⟨⟨⟨⟨Z35,Z2824,Z35,Z35⟩,⟨Z928,Z3763,Z928,Z928⟩,Z1535,(R u60 Z2233 60)⟩,⟨⟨(R u1 Z376 1),(R u121 Z2979 121),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1086 70),Z3918,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u65 Z1681 65),Z2395⟩,⟨⟨Z527,(R (R Z3260 u125 125) u128 128),Z527,Z527⟩,⟨Z1283,Z3995,Z1283,Z1283⟩,Z1880,(R Z2563 u58 58)⟩,⟨⟨(R u71 Z727 71),Z3517,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1412,Z4075,Z1412,Z1412⟩,(R u57 Z2074 57),Z2710⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2850,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z961,Z3806,Z961,Z961⟩,Z1566,Z2294⟩,⟨⟨Z424,(R u121 Z3036 121),Z424,Z424⟩,⟨(R u7 Z1127 7),Z3939,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1727,Z2420⟩,⟨⟨Z577,Z3320,Z577,Z577⟩,⟨Z1319,Z4015,Z1319,Z1319⟩,(R u6 Z1914 6),Z2591⟩,⟨⟨Z792,Z3577,Z792,Z792⟩,⟨Z1453,Z4096,Z1453,Z1453⟩,Z2117,(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2897,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z998,Z3866,Z998,Z998⟩,Z1589,(R Z2327 u125 125)⟩,⟨⟨Z463,(R u57 Z3112 57),Z463,Z463⟩,⟨Z1191,Z3957,Z1191,Z1191⟩,(R u100 Z1780 100),(R (R u112 Z2482 112) u128 128)⟩,⟨⟨Z625,Z3375,Z625,Z625⟩,⟨Z1369,Z4034,Z1369,Z1369⟩,Z1952,Z2641⟩,⟨⟨Z854,Z3627,Z854,Z854⟩,⟨Z1486,Z4127,Z1486,Z1486⟩,Z2157,Z2779⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u57 Z2927 57),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1039,Z3897,Z1039,Z1039⟩,(R Z1636 u128 128),Z2360⟩,⟨⟨Z496,Z3204,Z496,Z496⟩,⟨(R u57 Z1226 57),Z3977,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u100 Z1837 100),(R u121 Z2516 121)⟩,⟨⟨(R u70 Z676 70),Z3439,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R u60 Z1385 60),Z4054,(R u60 Z1385 60),(R u60 Z1385 60)⟩,(R u71 Z2004 71),(R u60 Z2665 60)⟩,⟨⟨Z892,Z3713,Z892,Z892⟩,⟨Z1513,Z4154,Z1513,Z1513⟩,Z2194,Z2797⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2804,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z898,Z3721,Z898,Z898⟩,⟨Z1519,Z4161,Z1519,Z1519⟩,Z2211⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u121 Z2933 121),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1051 u69 69),Z3902,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1644 1),(R u112 Z2366 112)⟩,⟨⟨Z507,(R Z3209 u125 125),Z507,Z507⟩,⟨(R u121 Z1246 121),Z3982,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R u100 Z1847 100),(R u121 Z2528 121)⟩,⟨⟨(R u7 Z695 7),Z3479,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R u60 Z1390 60),Z4061,(R u60 Z1390 60),(R u60 Z1390 60)⟩,(R u112 (R u100 Z2042 100) 112),Z2680⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2837,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z937,Z3782,Z937,Z937⟩,Z1546,(R u112 (R u100 Z2254 100) 112)⟩,⟨⟨(R u65 Z396 65),Z2999,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1097 70),Z3926,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1693,(R Z2406 u48 48)⟩,⟨⟨Z551,(R u64 Z3266 64),Z551,Z551⟩,⟨(R Z1295 u58 58),Z4002,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1889,Z2570⟩,⟨⟨Z739,Z3547,Z739,Z739⟩,⟨(R Z1424 u124 124),Z4081,(R Z1424 u124 124),(R Z1424 u124 124)⟩,(R u57 Z2083 57),Z2724⟩⟩,⟨⟨⟨Z188,Z2857,Z188,Z188⟩,⟨Z976,Z3828,Z976,Z976⟩,Z1572,Z2303⟩,⟨⟨Z437,(R u121 Z3041 121),Z437,Z437⟩,⟨(R u71 Z1146 71),Z3944,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1744,Z2427⟩,⟨⟨Z596,Z3331,Z596,Z596⟩,⟨Z1345,Z4021,Z1345,Z1345⟩,(R u6 Z1925 6),Z2604⟩,⟨⟨Z814,Z3593,Z814,Z814⟩,⟨Z1462,Z4113,Z1462,Z1462⟩,Z2132,Z2758⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z2907 u128 128),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1003,Z3876,Z1003,Z1003⟩,Z1615,Z2336⟩,⟨⟨Z472,(R u57 Z3123 57),Z472,Z472⟩,⟨Z1200,Z3962,Z1200,Z1200⟩,Z1798,(R (R u112 Z2487 112) u128 128)⟩,⟨⟨Z633,Z3384,Z633,Z633⟩,⟨Z1374,Z4041,Z1374,Z1374⟩,(R u7 Z1977 7),Z2646⟩,⟨⟨Z868,Z3645,Z868,Z868⟩,⟨Z1492,Z4134,Z1492,Z1492⟩,Z2166,Z2784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2808,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z905,Z3735,Z905,Z905⟩,Z1525,Z2219⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u121 Z2938 121),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1057,Z3907,Z1057,Z1057⟩,(R u1 Z1653 1),(R u112 Z2371 112)⟩,⟨⟨Z516,Z3237,Z516,Z516⟩,⟨(R u121 Z1255 121),Z3986,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R u100 Z1851 100),Z2537⟩,⟨⟨(R u7 Z706 7),Z3491,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R u60 Z1395 60),Z4066,(R u60 Z1395 60),(R u60 Z1395 60)⟩,(R u100 Z2049 100),(R u100 Z2689 100)⟩⟩,⟨⟨⟨Z88,Z2841,Z88,Z88⟩,⟨Z947,Z3787,Z947,Z947⟩,Z1553,(R u112 Z2262 112)⟩,⟨⟨(R u65 Z405 65),(R u60 (R u57 Z3003 57) 60),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1103 70),Z3930,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1715 u36 36),(R u112 Z2412 112)⟩,⟨⟨Z556,(R u64 (R u60 Z3275 60) 64),Z556,Z556⟩,⟨Z1306,Z4006,Z1306,Z1306⟩,(R Z1900 u69 69),Z2581⟩,⟨⟨(R u112 Z772 112),Z3566,(R u112 Z772 112),(R u112 Z772 112)⟩,⟨Z1428,Z4086,Z1428,Z1428⟩,(R u121 Z2100 121),Z2730⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2882,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z980,Z3835,Z980,Z980⟩,Z1578,Z2311⟩,⟨⟨Z450,(R u64 (R u60 Z3059 60) 64),Z450,Z450⟩,⟨(R u71 Z1153 71),Z3948,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1768 u36 36),(R u112 Z2465 112)⟩,⟨⟨Z607,Z3339,Z607,Z607⟩,⟨Z1349,Z4026,Z1349,Z1349⟩,(R u70 Z1941 70),Z2619⟩,⟨⟨(R u65 Z830 65),Z3606,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨(R Z1476 u125 125),Z4118,(R Z1476 u125 125),(R Z1476 u125 125)⟩,(R Z2143 u58 58),Z2762⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z2911 u128 128),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1022,Z3882,Z1022,Z1022⟩,Z1621,Z2348⟩,⟨⟨Z480,(R u64 Z3172 64),Z480,Z480⟩,⟨Z1210,Z3968,Z1210,Z1210⟩,(R u100 Z1829 100),(R u57 Z2496 57)⟩,⟨⟨(R u70 Z661 70),Z3408,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1378,Z4046,Z1378,Z1378⟩,(R u71 Z1993 71),Z2651⟩,⟨⟨Z876,Z3670,Z876,Z876⟩,⟨Z1500,Z4139,Z1500,Z1500⟩,Z2170,Z2788⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2818,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z921,Z3749,Z921,Z921⟩,Z1532,Z2223⟩,⟨⟨Z368,(R (R u121 Z2945 121) u125 125),Z368,Z368⟩,⟨(R u6 Z1074 6),Z3913,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u65 Z1673 65),Z2382⟩,⟨⟨Z524,Z3257,Z524,Z524⟩,⟨(R u121 Z1261 121),Z3990,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1866,Z2548⟩,⟨⟨(R u71 Z721 71),Z3512,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1406,Z4071,Z1406,Z1406⟩,(R u57 Z2067 57),Z2704⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2846,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z951,Z3801,Z951,Z951⟩,Z1563,Z2283⟩,⟨⟨(R u65 Z412 65),(R u57 Z3013 57),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u7 Z1118 7),Z3936,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u100 Z1722 100),(R u112 Z2416 112)⟩,⟨⟨Z574,Z3317,Z574,Z574⟩,⟨Z1316,Z4012,Z1316,Z1316⟩,(R Z1904 u69 69),Z2588⟩,⟨⟨(R u112 Z781 112),Z3572,(R u112 Z781 112),(R u112 Z781 112)⟩,⟨Z1450,Z4092,Z1450,Z1450⟩,(R u121 Z2107 121),(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2891,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z990,Z3841,Z990,Z990⟩,Z1585,(R Z2323 u125 125)⟩,⟨⟨Z457,(R u57 Z3106 57),Z457,Z457⟩,⟨Z1163,Z3952,Z1163,Z1163⟩,(R u100 Z1775 100),(R u112 Z2472 112)⟩,⟨⟨Z616,Z3359,Z616,Z616⟩,⟨Z1360,Z4031,Z1360,Z1360⟩,(R u70 Z1949 70),Z2632⟩,⟨⟨Z845,Z3614,Z845,Z845⟩,⟨(R Z1480 u125 125),Z4123,(R Z1480 u125 125),(R Z1480 u125 125)⟩,Z2154,Z2771⟩⟩,⟨⟨⟨(R u71 Z308 71),(R u57 Z2923 57),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1034,Z3891,Z1034,Z1034⟩,Z1630,(R u112 Z2357 112)⟩,⟨⟨Z490,Z3201,Z490,Z490⟩,⟨(R u57 Z1220 57),Z3972,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u100 Z1833 100),(R u57 Z2503 57)⟩,⟨⟨(R u70 Z670 70),Z3432,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R u60 Z1382 60),Z4050,(R u60 Z1382 60),(R u60 Z1382 60)⟩,(R u71 Z2000 71),(R u60 Z2658 60)⟩,⟨⟨Z884,Z3708,Z884,Z884⟩,⟨Z1510,Z4151,Z1510,Z1510⟩,Z2185,Z2793⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2833,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z929,Z3775,Z929,Z929⟩,Z1537,(R u60 Z2239 60)⟩,⟨⟨(R u1 Z377 1),(R u121 Z2980 121),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1089 70),Z3919,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u65 Z1682 65),Z2396⟩,⟨⟨Z536,(R (R Z3261 u125 125) u128 128),Z536,Z536⟩,⟨(R Z1291 u58 58),Z3996,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1881,(R Z2565 u58 58)⟩,⟨⟨(R u71 Z729 71),Z3519,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1413,Z4076,Z1413,Z1413⟩,(R u57 Z2076 57),Z2719⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2853,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z967,Z3816,Z967,Z967⟩,Z1567,Z2297⟩,⟨⟨Z425,(R u121 Z3037 121),Z425,Z425⟩,⟨(R u7 Z1129 7),Z3940,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u100 Z1730 100),Z2421⟩,⟨⟨Z578,Z3321,Z578,Z578⟩,⟨Z1320,Z4016,Z1320,Z1320⟩,(R u6 Z1915 6),Z2592⟩,⟨⟨(R u1 Z795 1),Z3578,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1454,Z4097,Z1454,Z1454⟩,Z2119,(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2898,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z999,Z3868,Z999,Z999⟩,(R u64 Z1591 64),(R Z2328 u125 125)⟩,⟨⟨Z466,(R u57 Z3116 57),Z466,Z466⟩,⟨Z1193,Z3958,Z1193,Z1193⟩,Z1783,(R u112 Z2483 112)⟩,⟨⟨(R Z627 u69 69),Z3376,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1370,Z4035,Z1370,Z1370⟩,Z1958,Z2642⟩,⟨⟨Z856,Z3629,Z856,Z856⟩,⟨Z1487,Z4128,Z1487,Z1487⟩,Z2160,Z2780⟩⟩,⟨⟨⟨(R u71 Z312 71),(R u57 Z2928 57),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1041,Z3898,Z1041,Z1041⟩,(R Z1637 u128 128),Z2361⟩,⟨⟨Z501,(R (R Z3205 u125 125) u128 128),Z501,Z501⟩,⟨(R u57 Z1229 57),Z3978,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u100 Z1839 100),(R u121 Z2519 121)⟩,⟨⟨(R u70 Z677 70),Z3445,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1386,Z4056,Z1386,Z1386⟩,Z2005,Z2674⟩,⟨⟨Z894,Z3715,Z894,Z894⟩,⟨Z1514,Z4156,Z1514,Z1514⟩,Z2196,Z2800⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z2805,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z900,Z3722,Z900,Z900⟩,⟨Z1520,Z4163,Z1520,Z1520⟩,Z2214⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u121 Z2934 121),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1053 u69 69),Z3904,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u1 Z1647 1),(R u112 Z2367 112)⟩,⟨⟨Z510,Z3211,Z510,Z510⟩,⟨(R u121 Z1249 121),Z3983,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u100 Z1848 100),(R u121 Z2529 121)⟩,⟨⟨(R u7 Z697 7),Z3486,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R u60 Z1391 60),Z4062,(R u60 Z1391 60),(R u60 Z1391 60)⟩,(R u100 Z2043 100),(R u100 Z2683 100)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2838,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z939,Z3783,Z939,Z939⟩,Z1547,(R u112 Z2256 112)⟩,⟨⟨(R u65 Z399 65),(R u60 (R u57 Z3000 57) 60),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1099 70),Z3927,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1698,(R u112 Z2409 112)⟩,⟨⟨Z552,(R u64 Z3268 64),Z552,Z552⟩,⟨Z1296,Z4003,Z1296,Z1296⟩,Z1890,Z2577⟩,⟨⟨(R Z763 u48 48),Z3551,(R Z763 u48 48),(R Z763 u48 48)⟩,⟨(R Z1425 u124 124),Z4083,(R Z1425 u124 124),(R Z1425 u124 124)⟩,(R u121 Z2093 121),Z2725⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2858,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z977,Z3829,Z977,Z977⟩,Z1573,Z2304⟩,⟨⟨Z440,(R Z3050 u124 124),Z440,Z440⟩,⟨(R u71 Z1148 71),Z3945,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1746,Z2434⟩,⟨⟨Z599,Z3333,Z599,Z599⟩,⟨Z1346,Z4022,Z1346,Z1346⟩,(R u70 Z1935 70),Z2615⟩,⟨⟨(R u65 Z821 65),Z3596,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1465,Z4114,Z1465,Z1465⟩,(R Z2138 u58 58),Z2759⟩⟩,⟨⟨⟨(R u7 Z287 7),Z2908,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1004,Z3878,Z1004,Z1004⟩,Z1616,Z2337⟩,⟨⟨Z473,(R u57 Z3124 57),Z473,Z473⟩,⟨Z1202,Z3965,Z1202,Z1202⟩,(R u100 Z1826 100),Z2488⟩,⟨⟨(R u6 Z638 6),Z3385,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1375,Z4042,Z1375,Z1375⟩,Z1979,Z2647⟩,⟨⟨Z872,Z3651,Z872,Z872⟩,⟨Z1493,Z4135,Z1493,Z1493⟩,Z2167,Z2785⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2811,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z907,Z3737,Z907,Z907⟩,Z1526,Z2220⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u121 Z2942 121),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1063 6),Z3908,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u1 Z1656 1),Z2372⟩,⟨⟨Z519,Z3254,Z519,Z519⟩,⟨(R u121 Z1257 121),Z3987,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1852,Z2541⟩,⟨⟨(R u71 Z714 71),Z3501,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1402,Z4067,Z1402,Z1402⟩,(R u112 Z2051 112),(R u100 Z2692 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2843,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z948,Z3789,Z948,Z948⟩,Z1558,(R u100 Z2264 100)⟩,⟨⟨(R u65 Z408 65),(R u57 Z3010 57),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1105,Z3931,Z1105,Z1105⟩,(R Z1716 u36 36),(R u112 Z2413 112)⟩,⟨⟨Z559,(R u64 (R u60 Z3277 60) 64),Z559,Z559⟩,⟨Z1307,Z4007,Z1307,Z1307⟩,(R Z1901 u69 69),Z2583⟩,⟨⟨(R u112 Z775 112),Z3568,(R u112 Z775 112),(R u112 Z775 112)⟩,⟨Z1431,Z4088,Z1431,Z1431⟩,(R u121 Z2102 121),Z2736⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2886,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z985,Z3837,Z985,Z985⟩,Z1579,Z2313⟩,⟨⟨Z451,(R u64 (R u60 Z3069 60) 64),Z451,Z451⟩,⟨(R u71 Z1155 71),Z3949,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1769 u36 36),(R u112 Z2466 112)⟩,⟨⟨Z609,Z3341,Z609,Z609⟩,⟨Z1353,Z4027,Z1353,Z1353⟩,(R u70 Z1944 70),Z2620⟩,⟨⟨(R u65 Z832 65),Z3609,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨(R Z1477 u125 125),Z4119,(R Z1477 u125 125),(R Z1477 u125 125)⟩,Z2147,Z2764⟩⟩,⟨⟨⟨(R u71 Z301 71),(R u57 Z2919 57),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1025 u5 5),Z3883,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1624,(R Z2351 u48 48)⟩,⟨⟨Z481,(R u64 Z3173 64),Z481,Z481⟩,⟨Z1212,Z3969,Z1212,Z1212⟩,(R u100 Z1830 100),(R u57 Z2497 57)⟩,⟨⟨(R u70 Z664 70),Z3417,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u60 Z1379 60),Z4047,(R u60 Z1379 60),(R u60 Z1379 60)⟩,(R u71 Z1994 71),(R u60 Z2652 60)⟩,⟨⟨Z878,Z3682,Z878,Z878⟩,⟨Z1505,Z4147,Z1505,Z1505⟩,Z2172,Z2790⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2819,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z925,Z3756,Z925,Z925⟩,Z1533,(R u60 Z2226 60)⟩,⟨⟨(R u1 Z370 1),(R u121 Z2977 121),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1076 6),Z3914,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u65 Z1676 65),Z2393⟩,⟨⟨Z525,(R (R Z3258 u125 125) u128 128),Z525,Z525⟩,⟨Z1263,Z3993,Z1263,Z1263⟩,Z1869,Z2557⟩,⟨⟨(R u71 Z723 71),Z3514,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1407,Z4072,Z1407,Z1407⟩,(R u57 Z2070 57),Z2706⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2847,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z953,Z3803,Z953,Z953⟩,Z1564,Z2285⟩,⟨⟨Z417,(R u57 Z3014 57),Z417,Z417⟩,⟨(R u7 Z1120 7),Z3937,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1724,(R u112 Z2418 112)⟩,⟨⟨Z575,Z3318,Z575,Z575⟩,⟨Z1317,Z4013,Z1317,Z1317⟩,Z1905,Z2589⟩,⟨⟨(R u112 Z784 112),Z3574,(R u112 Z784 112),(R u112 Z784 112)⟩,⟨Z1451,Z4093,Z1451,Z1451⟩,(R u121 Z2109 121),(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2892,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z991,Z3854,Z991,Z991⟩,Z1586,(R Z2325 u125 125)⟩,⟨⟨Z459,(R u57 Z3110 57),Z459,Z459⟩,⟨Z1184,Z3953,Z1184,Z1184⟩,(R u100 Z1777 100),(R u112 Z2474 112)⟩,⟨⟨Z618,Z3372,Z618,Z618⟩,⟨Z1365,Z4032,Z1365,Z1365⟩,(R u70 Z1950 70),Z2636⟩,⟨⟨Z847,Z3619,Z847,Z847⟩,⟨Z1481,Z4125,Z1481,Z1481⟩,Z2155,Z2776⟩⟩,⟨⟨⟨(R u71 Z309 71),(R u57 Z2925 57),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1035,Z3892,Z1035,Z1035⟩,Z1634,(R u112 Z2358 112)⟩,⟨⟨Z493,Z3202,Z493,Z493⟩,⟨(R u57 Z1223 57),Z3975,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u100 Z1834 100),(R u57 Z2505 57)⟩,⟨⟨(R u70 Z673 70),Z3433,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1383,Z4052,Z1383,Z1383⟩,(R u71 Z2002 71),Z2660⟩,⟨⟨Z886,Z3710,Z886,Z886⟩,⟨Z1511,Z4152,Z1511,Z1511⟩,Z2191,Z2794⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2834,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z931,Z3776,Z931,Z931⟩,Z1538,(R u112 Z2250 112)⟩,⟨⟨(R u1 Z379 1),(R u121 Z2981 121),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1091 70),Z3920,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u65 Z1684 65),Z2398⟩,⟨⟨Z542,(R Z3262 u128 128),Z542,Z542⟩,⟨(R Z1292 u58 58),Z3997,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1883,(R Z2566 u58 58)⟩,⟨⟨(R u71 Z730 71),Z3524,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1415,Z4077,Z1415,Z1415⟩,(R u57 Z2078 57),Z2721⟩⟩,⟨⟨⟨(R Z163 u36 36),Z2854,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z973,Z3817,Z973,Z973⟩,Z1569,Z2299⟩,⟨⟨Z431,(R u121 Z3038 121),Z431,Z431⟩,⟨(R u71 Z1139 71),Z3941,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u100 Z1731 100),Z2422⟩,⟨⟨Z579,Z3323,Z579,Z579⟩,⟨Z1321,Z4017,Z1321,Z1321⟩,(R u6 Z1921 6),Z2593⟩,⟨⟨(R u1 Z798 1),Z3579,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1455,Z4098,Z1455,Z1455⟩,Z2121,Z2753⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2901,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1000,Z3873,Z1000,Z1000⟩,(R u64 Z1607 64),Z2329⟩,⟨⟨Z468,(R u57 Z3117 57),Z468,Z468⟩,⟨Z1194,Z3959,Z1194,Z1194⟩,Z1784,(R (R u112 Z2484 112) u128 128)⟩,⟨⟨(R Z628 u69 69),Z3378,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1371,Z4037,Z1371,Z1371⟩,(R u7 Z1971 7),Z2643⟩,⟨⟨Z858,Z3632,Z858,Z858⟩,⟨Z1488,Z4130,Z1488,Z1488⟩,Z2161,Z2781⟩⟩,⟨⟨⟨(R u71 Z313 71),(R (R u57 Z2929 57) u58 58),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1043,Z3899,Z1043,Z1043⟩,(R Z1638 u128 128),Z2362⟩,⟨⟨Z503,(R (R Z3206 u125 125) u128 128),Z503,Z503⟩,⟨(R u57 Z1231 57),Z3979,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u100 Z1841 100),(R u121 Z2522 121)⟩,⟨⟨(R u70 Z679 70),Z3446,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1387,Z4057,Z1387,Z1387⟩,(R (R Z2033 u36 36) u48 48),(R u100 Z2676 100)⟩,⟨⟨Z895,Z3716,Z895,Z895⟩,⟨Z1516,Z4157,Z1516,Z1516⟩,Z2200,Z2801⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438095 ok2438095)
