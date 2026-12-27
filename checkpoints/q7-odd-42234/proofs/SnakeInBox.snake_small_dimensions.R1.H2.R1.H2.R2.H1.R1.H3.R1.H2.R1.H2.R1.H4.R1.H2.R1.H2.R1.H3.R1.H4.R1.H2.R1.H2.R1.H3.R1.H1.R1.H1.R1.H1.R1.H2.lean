import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s2477974 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 132507191877809) (lf 155655) (lf 155655)) (node (lf 837765199746654370) (lf 3473779) (lf 837765199746654370) (lf 837765199746654370)) (lf 128107132035271) (lf 140202699612367)) (node (node (lf 927837191354318982) (lf 141304224522429) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12148170899) (lf 1474695) (lf 12148170899) (lf 12148170899)) (lf 14966989007) (lf 64328208785445)) (node (node (lf 50031738724379) (lf 3416479) (lf 50031738724379) (lf 50031738724379)) (node (lf 139100906021045) (lf 14631207002) (lf 139100906021045) (lf 139100906021045)) (lf 52232641372183) (lf 132506789388489)) (node (node (lf 2617548835) (lf 3424585) (lf 2617548835) (lf 2617548835)) (node (lf 46734412128323) (lf 123159932829786) (lf 46734412128323) (lf 46734412128323)) (lf 68725718605909) (lf 139104127590573))) (node (node (node (lf 1089541) (lf 958547) (lf 1089541) (lf 1089541)) (node (lf 11879686315) (lf 3383707) (lf 11879686315) (lf 11879686315)) (lf 12175328513094859710530) (lf 106390194929471084095537184)) (node (node (lf 5570224147) (lf 115457138711704186634616894) (lf 5570224147) (lf 5570224147)) (node (lf 105015642841255) (lf 15301927012) (lf 105015642841255) (lf 105015642841255)) (lf 62128917192777) (lf 130307497435301)) (node (node (lf 1946378261) (lf 3326223) (lf 1946378261) (lf 1946378261)) (node (lf 12819325103) (lf 15436529766) (lf 12819325103) (lf 12819325103)) (lf 122060220711062) (lf 109412288176132714901618730)) (node (node (lf 8338730055520019054755) (lf 3490133) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125907840344261) (lf 128658162139236) (lf 125907840344261) (lf 125907840344261)) (lf 139103053766869) (lf 69826572574767))) (node (node (node (lf 1368199) (lf 8389566549) (lf 1368199) (lf 1368199)) (node (lf 3154468903) (lf 1491077) (lf 3154468903) (lf 3154468903)) (lf 5167996997) (lf 123709890896033)) (node (node (lf 99516339626131) (lf 70927023743073) (lf 99516339626131) (lf 99516339626131)) (node (lf 34638576115739) (lf 1491089) (lf 34638576115739) (lf 34638576115739)) (lf 8855446076609906966672) (lf 131407277777123)) (node (node (lf 12684861589) (lf 3522851) (lf 12684861589) (lf 12684861589)) (node (lf 12819341489) (lf 138550948364346) (lf 12819341489) (lf 12819341489)) (lf 136904298930391) (lf 62129722712165)) (node (node (lf 56628003266595) (lf 3408225) (lf 56628003266595) (lf 56628003266595)) (node (lf 56630687948871) (lf 139654083887216) (lf 56630687948871) (lf 56630687948871)) (lf 9298167940976408625308) (lf 140203907735727))) (node (node (node (lf 253969) (lf 8523833451) (lf 253969) (lf 253969)) (node (lf 1450033) (lf 15436128358) (lf 1450033) (lf 1450033)) (lf 15906480325) (lf 6913024035)) (node (node (lf 819742003734659206) (lf 141304224686305) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 855787295844221098) (lf 15436226662) (lf 855787295844221098) (lf 855787295844221098)) (lf 102762974726248130400632852) (lf 57731273498697)) (node (node (lf 14966595743) (lf 3309885) (lf 14966595743) (lf 14966595743)) (node (lf 5033730115) (lf 125358553464916) (lf 5033730115) (lf 5033730115)) (lf 122610379350219) (lf 110016382146554406048989228)) (node (node (lf 32438747504683) (lf 3391851) (lf 32438747504683) (lf 32438747504683)) (lf 8486466154191170060422) (lf 69825364418639) (lf 62129856946257)))) (node (node (node (node (lf 548899) (lf 141303419314385) (lf 548899) (lf 548899)) (node (lf 1053944579064422562) (lf 3252619) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 128107668971721) (lf 9371954918371161194702)) (node (node (lf 401425) (lf 140754468700348) (lf 401425) (lf 401425)) (node (lf 12550824099) (lf 12483354682) (lf 12550824099) (lf 12550824099)) (lf 16040714443) (lf 107598678058756990325784612)) (node (node (lf 10404224882845128286226) (lf 3383707) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12685058205) (lf 15704948842) (lf 12685058205) (lf 12685058205)) (lf 103367511432038939215151126) (lf 1117024664621465828)) (node (node (lf 3422871587) (lf 3195211) (lf 3422871587) (lf 3422871587)) (node (lf 55531042054213) (lf 131956025983066) (lf 55531042054213) (lf 55531042054213)) (lf 68725987057749) (lf 9298240007368015970476))) (node (node (node (lf 565253) (lf 974931) (lf 565253) (lf 565253)) (node (lf 11879686309) (lf 3506559) (lf 11879686309) (lf 11879686309)) (lf 129206509478091) (lf 123710025212121)) (node (node (lf 10403094675) (lf 141304358887647) (lf 10403094675) (lf 10403094675)) (node (lf 104465887019174) (lf 15704580202) (lf 104465887019174) (lf 104465887019174)) (lf 114912858317001) (lf 1062975421309026468)) (node (node (lf 6241394717) (lf 3227925) (lf 6241394717) (lf 6241394717)) (node (lf 12819292319) (lf 16912924796) (lf 12819292319) (lf 12819292319)) (lf 5973401685) (lf 130307900334251)) (node (node (lf 6778363941) (lf 3473751) (lf 6778363941) (lf 6778363941)) (node (lf 8412634141899923931268) (lf 139653278580836) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 123709890928845) (lf 69826438324271))) (node (node (node (lf 237585) (lf 8523800663) (lf 237585) (lf 237585)) (node (lf 91277957943850287122169894) (lf 13422862408) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 7315529805) (lf 8302034753247350751392)) (node (node (lf 810733704834072708) (lf 141304359002353) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 94905178124558541550665754) (lf 13422960712) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 6107603027) (lf 131407277777063)) (node (node (lf 2214846487) (lf 3506473) (lf 2214846487) (lf 2214846487)) (node (lf 17248542897) (lf 119860189937736) (lf 17248542897) (lf 17248542897)) (lf 136903762026697) (lf 68726792478821)) (node (node (lf 127005875364007) (lf 3514795) (lf 127005875364007) (lf 127005875364007)) (lf 113812943986883) (lf 69825498701915) (lf 140203773485263))) (node (node (node (lf 647199) (lf 8255266875) (lf 647199) (lf 647199)) (node (lf 11879702701) (lf 16107217008) (lf 11879702701) (lf 11879702701)) (lf 5436465227) (lf 15772459235)) (node (node (lf 2214780949) (lf 17249018097) (lf 2214780949) (lf 2214780949)) (node (lf 855786745484361882) (lf 16107315312) (lf 855786745484361882) (lf 855786745484361882)) (lf 121510599237829) (lf 7047274569)) (node (node (lf 12819095703) (lf 3547567) (lf 12819095703) (lf 12819095703)) (node (lf 5570617411) (lf 16644735060) (lf 5570617411) (lf 5570617411)) (lf 122060556427466) (lf 132507057873069)) (node (node (lf 58827831861283) (lf 3285391) (lf 58827831861283) (lf 58827831861283)) (lf 44535120453701) (lf 123710025195735) (lf 62129722499121)))) (node (node (node (node (lf 1597573) (lf 9445818464107210014896) (lf 1597573) (lf 1597573)) (node (lf 4094009387) (lf 3375485) (lf 4094009387) (lf 4094009387)) (lf 8560262138234951729288) (lf 9371954918370892693662)) (node (node (lf 1450129) (lf 2089087) (lf 1450129) (lf 1450129)) (node (lf 103915996995733) (lf 14228185172) (lf 103915996995733) (lf 103915996995733)) (lf 8781650092566125297862) (lf 128108474425541)) (node (node (lf 120409073885339) (lf 3260685) (lf 120409073885339) (lf 120409073885339)) (node (lf 139100905971885) (lf 17047126142) (lf 139100905971885) (lf 139100905971885)) (lf 122610110881991) (lf 1117024664621449416)) (node (node (lf 11476967587) (lf 3178833) (lf 11476967587) (lf 11476967587)) (node (lf 97926681115943859833552900) (lf 125359358771296) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 68725718556749) (lf 62129856929895))) (node (node (node (lf 1613957) (lf 1007667) (lf 1613957) (lf 1613957)) (node (lf 15906218149) (lf 1105925) (lf 15906218149) (lf 15906218149)) (lf 120410416439491) (lf 123710025179345)) (node (node (lf 12013756563) (lf 140754603065566) (lf 12013756563) (lf 12013756563)) (node (lf 855784546461073558) (lf 2031751) (lf 855784546461073558) (lf 855784546461073558)) (lf 132505178595529) (lf 61029942616135)) (node (node (lf 85837127663781805736280084) (lf 3424537) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 105015911309487) (lf 117660227125306) (lf 105015911309487) (lf 105015911309487)) (lf 53332287332425) (lf 131407411765419)) (node (node (lf 125906229502117) (lf 3391835) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630279) (lf 138553901154406) (lf 1630279) (lf 1630279)) (lf 139103322218653) (lf 132507192090855))) (node (node (node (lf 9887797121271134814212) (lf 17181909224) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 16040468655) (lf 14362386518) (lf 16040468655) (lf 16040468655)) (lf 14027432139) (lf 9445746396616225063072)) (node (node (lf 1237015) (lf 141304358969569) (lf 1237015) (lf 1237015)) (node (lf 105016045559963) (lf 14362484822) (lf 105016045559963) (lf 105016045559963)) (lf 5839151171) (lf 131407143297191)) (node (node (lf 4228112411) (lf 3457325) (lf 4228112411) (lf 4228112411)) (node (lf 104466222547104) (lf 128656283091016) (lf 104466222547104) (lf 104466222547104)) (lf 1117012018962530504) (lf 68726792478765)) (node (node (lf 1035927981531652230) (lf 3457381) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 127007486189767) (lf 53332690001951) (lf 9372026984762366017742))) (node (node (node (lf 1433745) (lf 68726792364093) (lf 1433745) (lf 1433745)) (node (lf 1080961229026328720) (lf 16912523388) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 5302214727) (lf 15504007363)) (node (node (lf 729111) (lf 3162371) (lf 729111) (lf 729111)) (node (lf 1423171021246398492) (lf 16912621692) (lf 1423171021246398492) (lf 1423171021246398492)) (lf 120960776315076) (lf 7584161865)) (node (node (lf 1318945) (lf 3260741) (lf 1318945) (lf 1318945)) (node (lf 15235326147) (lf 123159664394326) (lf 15235326147) (lf 15235326147)) (lf 120960977551514) (lf 139104127639757)) (node (node (lf 129204361732267) (lf 3408241) (lf 129204361732267) (lf 129204361732267)) (lf 99135754527527676485877828) (lf 123710025162959) (lf 111225344864161882050265136)))) (node (node (node (node (lf 1335443) (lf 9445818463007429755056) (lf 1335443) (lf 1335443)) (node (lf 4094009381) (lf 3473789) (lf 4094009381) (lf 4094009381)) (lf 58829979623499) (lf 70925010329681)) (node (node (lf 1812111379) (lf 69826975096895) (lf 1812111379) (lf 1812111379)) (node (lf 103366241173652) (lf 14630838362) (lf 103366241173652) (lf 103366241173652)) (lf 62128917192783) (lf 125909316706469)) (node (node (lf 120409073868947) (lf 3211535) (lf 120409073868947) (lf 120409073868947)) (node (lf 69823216705583) (lf 14362787926) (lf 69823216705583) (lf 69823216705583)) (lf 122060287959238) (lf 61030076801099)) (node (node (lf 12013854883) (lf 3375445) (lf 12013854883) (lf 12013854883)) (node (lf 117111747289283) (lf 16644833376) (lf 117111747289283) (lf 117111747289283)) (lf 123709890977997) (lf 69826572574823))) (node (node (node (lf 319495) (lf 111830139851395718072385586) (lf 319495) (lf 319495)) (node (lf 3288719403) (lf 1187973) (lf 3288719403) (lf 3288719403)) (lf 981897982156300482) (lf 123710025113761)) (node (node (lf 5704425491) (lf 140203706269886) (lf 5704425491) (lf 5704425491)) (node (lf 33539064487979) (lf 17046757502) (lf 33539064487979) (lf 33539064487979)) (lf 132506252353741) (lf 108202919607636519910162470)) (node (node (lf 14832345243) (lf 3522845) (lf 14832345243) (lf 14832345243)) (node (lf 140200551866527) (lf 126456320278586) (lf 140200551866527) (lf 140200551866527)) (lf 123709622509781) (lf 1071986469458493610)) (node (node (lf 1026919682631049348) (lf 3277151) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 56630151028807) (lf 138554169589866) (lf 56630151028807) (lf 56630151028807)) (lf 8265136760400524181660) (lf 140203907735783))) (node (node (node (lf 1417373) (lf 8523849851) (lf 1417373) (lf 1417373)) (node (lf 12819226791) (lf 15033475168) (lf 12819226791) (lf 12819226791)) (lf 14027432133) (lf 6778806339)) (node (node (lf 100615985488019) (lf 17249067233) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015911276715) (lf 15033573472) (lf 105015911276715) (lf 105015911276715)) (lf 1744981) (lf 1071984270166769830)) (node (node (lf 86441664369572614550798358) (lf 3359035) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 140750240481440) (lf 139651399532616) (lf 140750240481440) (lf 140750240481440)) (lf 52233044189259) (lf 68727060930637)) (node (node (lf 401445) (lf 3424615) (lf 401445) (lf 401445)) (lf 127008023044291) (lf 69825364451415) (lf 9372026984762097385646))) (node (node (node (lf 1695879) (lf 114852675792889672121417788) (lf 1695879) (lf 1695879)) (node (lf 1378133375235407890) (lf 1187847) (lf 1378133375235407890) (lf 1378133375235407890)) (lf 7449731143) (lf 8634112179769926238370)) (node (node (lf 32437673631771) (lf 3227907) (lf 32437673631771) (lf 32437673631771)) (node (lf 12685107357) (lf 12483723322) (lf 12685107357) (lf 12685107357)) (lf 120960574849172) (lf 136905372803303)) (node (node (lf 15100813471) (lf 3227975) (lf 15100813471) (lf 15100813471)) (node (lf 1017924579749298371) (lf 131955757547606) (lf 1017924579749298371) (lf 1017924579749298371)) (lf 53332555817037) (lf 132507057823917)) (node (node (lf 102816082649251) (lf 3506545) (lf 102816082649251) (lf 102816082649251)) (lf 99135754527527676485861384) (lf 140202833862815) (lf 132507192107241))))) (node (node (node (node (node (lf 286727) (lf 141303419347177) (lf 286727) (lf 286727)) (node (lf 1053937981860438178) (lf 3506547) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 128107668906183) (lf 140202699612319)) (node (node (lf 1187857) (lf 139104127525053) (lf 1187857) (lf 1187857)) (node (lf 12550856883) (lf 1490951) (lf 12550856883) (lf 12550856883)) (lf 16040730831) (lf 107598678076773038304280644)) (node (node (lf 32437673615379) (lf 3449251) (lf 32437673615379) (lf 32437673615379)) (node (lf 139100906021037) (lf 15033860192) (lf 139100906021037) (lf 139100906021037)) (lf 65427317907479) (lf 136904835899593)) (node (node (lf 2885984291) (lf 3457353) (lf 2885984291) (lf 2885984291)) (node (lf 55531042021443) (lf 125358956118106) (lf 55531042021443) (lf 55531042021443)) (lf 51133398294557) (lf 9298240007368016167116))) (node (node (node (lf 73733) (lf 958515) (lf 73733) (lf 73733)) (node (lf 11611234469) (lf 3408255) (lf 11611234469) (lf 11611234469)) (lf 12175328519692063694914) (lf 106390194929471084095471648)) (node (node (lf 3422773267) (lf 115457138711704186097745982) (lf 3422773267) (lf 3422773267)) (node (lf 105015642841239) (lf 15435874311) (lf 105015642841239) (lf 105015642841239)) (lf 101553310987325458780586000) (lf 1062977070778040516)) (node (node (lf 4093878299) (lf 3424531) (lf 4093878299) (lf 4093878299)) (node (lf 12819325087) (lf 15704965226) (lf 12819325087) (lf 12819325087)) (lf 1777753) (lf 131407546245347)) (node (node (lf 1351717) (lf 3359063) (lf 1351717) (lf 1351717)) (node (lf 125908377215173) (lf 131956697071716) (lf 125908377215173) (lf 125908377215173)) (lf 121510733455517) (lf 69826438324327))) (node (node (node (lf 1630343) (lf 7852564565) (lf 1630343) (lf 1630343)) (node (lf 4228243499) (lf 12482723845) (lf 4228243499) (lf 4228243499)) (lf 7315497035) (lf 141302345441489)) (node (node (lf 117108525670547) (lf 70926889525345) (lf 117108525670547) (lf 117108525670547)) (node (lf 34638576050203) (lf 12482723857) (lf 34638576050203) (lf 34638576050203)) (lf 8855446076609906933904) (lf 128108608643271)) (node (node (lf 14832345237) (lf 3375401) (lf 14832345237) (lf 14832345237)) (node (lf 12819341473) (lf 139650460008506) (lf 12819341473) (lf 12819341473)) (lf 136903762043081) (lf 68727060930667)) (node (node (lf 100617059360931) (lf 3440993) (lf 100617059360931) (lf 100617059360931)) (node (lf 98530627489893313900199942) (lf 16913465468) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1826911) (lf 140203773485287))) (node (node (node (lf 385041) (lf 8523833435) (lf 385041) (lf 385041)) (node (lf 3288719405) (lf 15704342533) (lf 3288719405) (lf 3288719405)) (lf 15906611405) (lf 7181459523)) (node (node (lf 963857191810515078) (lf 17249050865) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 855787295844221082) (lf 15704342545) (lf 855787295844221082) (lf 855787295844221082)) (lf 102762974708232082422267924) (lf 7047274597)) (node (node (lf 10671579287) (lf 3162431) (lf 10671579287) (lf 10671579287)) (node (lf 5570601027) (lf 126458065109076) (lf 5570601027) (lf 5570601027)) (lf 122610379350171) (lf 132507057873125)) (node (node (lf 32438613270563) (lf 3441003) (lf 32438613270563) (lf 32438613270563)) (lf 8486466157489772093574) (lf 69825364418591) (lf 62129856913489)))) (node (node (node (node (lf 9518817198302440767492) (lf 141303419314353) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1417261) (lf 3449251) (lf 1417261) (lf 1417261)) (lf 8560262142083443769540) (lf 8265145767599913156766)) (node (node (lf 663569) (lf 1153060608667254972) (lf 663569) (lf 663569)) (node (lf 12550824083) (lf 13422362631) (lf 12550824083) (lf 12550824083)) (lf 14966972615) (lf 107598678076771388835266596)) (node (node (lf 10404368998033204142098) (lf 3178765) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 16980091061) (lf 16107602032) (lf 16980091061) (lf 16980091061)) (lf 103367511405016791359471638) (lf 1080992019110461640)) (node (node (lf 3422904355) (lf 3244363) (lf 3422904355) (lf 3422904355)) (node (lf 55531042086981) (lf 16644784218) (lf 55531042086981) (lf 55531042086981)) (lf 53332555767837) (lf 9298226494919463764140))) (node (node (node (lf 1122437) (lf 974899) (lf 1122437) (lf 1122437)) (node (lf 12685025453) (lf 3539327) (lf 12685025453) (lf 12685025453)) (lf 120410282221763) (lf 123710025212113)) (node (node (lf 12013707411) (lf 141304358887615) (lf 12013707411) (lf 12013707411)) (node (lf 104465887019158) (lf 16107044871) (lf 104465887019158) (lf 104465887019158)) (lf 123709085573325) (lf 1062977070777794724)) (node (node (lf 4093878293) (lf 3227927) (lf 4093878293) (lf 4093878293)) (node (lf 17114325175) (lf 17047142526) (lf 17114325175) (lf 17114325175)) (lf 53332287348809) (lf 130307900137643)) (node (node (lf 99517413499043) (lf 3490135) (lf 99517413499043) (lf 99517413499043)) (node (lf 8412670170696942895236) (lf 128658296356966) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 139103322218709) (lf 69826438291535))) (node (node (node (lf 368657) (lf 7986798679) (lf 368657) (lf 368657)) (node (lf 11879702699) (lf 14227767301) (lf 11879702699) (lf 11879702699)) (lf 6241755205) (lf 9445746397716005191840)) (node (node (lf 954848892909928580) (lf 141304359002337) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 94905178124558541550600218) (lf 14227767313) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 5704933443) (lf 128108608413863)) (node (node (lf 4228128799) (lf 3195179) (lf 4228128799) (lf 4228128799)) (node (lf 17248542881) (lf 123158724870216) (lf 17248542881) (lf 17248542881)) (lf 136904298930377) (lf 59930565189709)) (node (node (lf 819750800901554310) (lf 3375461) (lf 819750800901554310) (lf 819750800901554310)) (lf 118210990497987) (lf 53332690034719) (lf 140203773485231))) (node (node (node (lf 647215) (lf 8255135803) (lf 647215) (lf 647215)) (node (lf 132503030849709) (lf 2031621) (lf 132503030849709) (lf 132503030849709)) (lf 5436465223) (lf 15369789635)) (node (node (lf 1543675913) (lf 17249018081) (lf 1543675913) (lf 1543675913)) (node (lf 1548349) (lf 2031633) (lf 1548349) (lf 1548349)) (lf 121510599237781) (lf 62129454227529)) (node (node (lf 14966579351) (lf 3178821) (lf 14966579351) (lf 14966579351)) (node (lf 6644392003) (lf 138552693194836) (lf 6644392003) (lf 6644392003)) (lf 999920078253801626) (lf 139104127639781)) (node (node (lf 10994520702001000833058) (lf 3309935) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 48933166964805) (lf 123710025195727) (lf 62129454063665)))) (node (node (node (node (lf 1204359) (lf 8892402629997261095088) (lf 1204359) (lf 1204359)) (node (lf 7315234859) (lf 3391869) (lf 7315234859) (lf 7315234859)) (lf 8560262142083443769480) (lf 9371950412022486253726)) (node (node (lf 1712273) (lf 70927023792239) (lf 1712273) (lf 1712273)) (node (lf 99517816152213) (lf 14362001415) (lf 99517816152213) (lf 99517816152213)) (lf 1712209) (lf 128108474425509)) (node (node (lf 102815008776339) (lf 3293453) (lf 102815008776339) (lf 102815008776339)) (node (lf 139100905971869) (lf 12483739706) (lf 139100905971869) (lf 139100905971869)) (lf 122610110881943) (lf 1925227)) (node (node (lf 12013838499) (lf 3211601) (lf 12013838499) (lf 12013838499)) (node (lf 112713432342723) (lf 126458870415456) (lf 112713432342723) (lf 112713432342723)) (lf 68725718556701) (lf 69826572574827))) (node (node (node (lf 1105927) (lf 811091) (lf 1105927) (lf 1105927)) (node (lf 15906349229) (lf 1089543) (lf 15906349229) (lf 15906349229)) (lf 129206509461699) (lf 141302345490649)) (node (node (lf 801725406134829203) (lf 140754603065534) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 1531963) (lf 16912449543) (lf 1531963) (lf 1531963)) (lf 132506252353743) (lf 61029808365639)) (node (node (lf 10805813403) (lf 3162395) (lf 10805813403) (lf 10805813403)) (node (lf 105015911309471) (lf 119859250413626) (lf 105015911309471) (lf 105015911309471)) (lf 6510288981) (lf 129207851638955)) (node (node (lf 810742502000967812) (lf 3440987) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 47833655337027) (lf 139653412798566) (lf 47833655337027) (lf 47833655337027)) (lf 139103053717709) (lf 140203907735787))) (node (node (node (lf 1286289) (lf 17181909208) (lf 1286289) (lf 1286289)) (node (lf 11745452199) (lf 14630469637) (lf 11745452199) (lf 11745452199)) (lf 13758980293) (lf 1859683)) (node (node (lf 5838659603) (lf 17249067257) (lf 5838659603) (lf 5838659603)) (node (lf 103916399648939) (lf 14630469649) (lf 103916399648939) (lf 103916399648939)) (lf 5839151123) (lf 1071984270166999238)) (node (node (lf 6375596059) (lf 3522861) (lf 6375596059) (lf 6375596059)) (node (lf 140750240579760) (lf 131954818023496) (lf 140750240579760) (lf 140750240579760)) (lf 1117015867454570696) (lf 68727060930661)) (node (node (lf 3288653861) (lf 3506533) (lf 3288653861) (lf 3288653861)) (lf 127008023060679) (lf 69825498701903) (lf 9372026984762366017710))) (node (node (node (lf 1695889) (lf 114852675792889672658419804) (lf 1695889) (lf 1695889)) (node (lf 1466419) (lf 17046683653) (lf 1466419) (lf 1466419)) (lf 6375989323) (lf 15504007331)) (node (node (lf 270357) (lf 3187075) (lf 270357) (lf 270357)) (node (lf 1423205656064000028) (lf 17046683665) (lf 1423205656064000028) (lf 1423205656064000028)) (lf 990910679573102740) (lf 132506789404901)) (node (node (lf 6509830175) (lf 3342661) (lf 6509830175) (lf 6509830175)) (node (lf 13624729795) (lf 125358687682646) (lf 13624729795) (lf 13624729795)) (lf 122060489179290) (lf 139104127639725)) (node (node (lf 102815948431523) (lf 3441009) (lf 102815948431523) (lf 102815948431523)) (lf 99135754491495030974873608) (lf 140202833862871) (lf 111225898279995991998988336)))) (node (node (node (node (lf 1597587) (lf 974965) (lf 1597587) (lf 1597587)) (node (lf 7315234853) (lf 3506557) (lf 7315234853) (lf 7315234853)) (lf 58829979639883) (lf 53332689952801)) (node (node (lf 3422724115) (lf 69826438225983) (lf 3422724115) (lf 3422724115)) (node (lf 99517749035156) (lf 15033171975) (lf 99517749035156) (lf 99517749035156)) (lf 53331750395977) (lf 130307766132933)) (node (node (lf 837756402579759250) (lf 3244303) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 69823216705567) (lf 14631223386) (lf 69823216705567) (lf 69823216705567)) (lf 122060287959190) (lf 109412288176133265261609034)) (node (node (lf 15235080355) (lf 3391829) (lf 15235080355) (lf 15235080355)) (node (lf 125907840311491) (lf 138553498501216) (lf 125907840311491) (lf 125907840311491)) (lf 139103322218715) (lf 62129856897103))) (node (node (node (lf 581639) (lf 1859763) (lf 581639) (lf 581639)) (node (lf 3288719399) (lf 1474565) (lf 3288719399) (lf 3288719399)) (lf 1053955576194228418) (lf 141302345490593)) (node (node (lf 46731190509587) (lf 2105473) (lf 46731190509587) (lf 46731190509587)) (node (lf 33539064487963) (lf 1474577) (lf 33539064487963) (lf 33539064487963)) (lf 132506252353737) (lf 108203214755541699262988326)) (node (node (lf 10805813397) (lf 3359007) (lf 10805813397) (lf 10805813397)) (node (lf 140200551833775) (lf 128655343566906) (lf 140200551833775) (lf 140200551833775)) (lf 119311441764553) (lf 1062978719843958954)) (node (node (lf 1368103) (lf 3318163) (lf 1368103) (lf 1368103)) (node (lf 56630687899719) (lf 139653681234026) (lf 56630687899719) (lf 56630687899719)) (lf 9298167940976811344028) (lf 132507192058063))) (node (node (node (lf 1679517) (lf 8389615723) (lf 1679517) (lf 1679517)) (node (lf 16040452263) (lf 15301640197) (lf 16040452263) (lf 16040452263)) (lf 14832771277) (lf 6778806307)) (node (node (lf 118208171532435) (lf 141304224751857) (lf 118208171532435) (lf 118208171532435)) (node (lf 105015911276699) (lf 15301640209) (lf 105015911276699) (lf 105015911276699)) (lf 51133264076821) (lf 1071983720075411622)) (node (node (lf 10805829787) (lf 3391803) (lf 10805829787) (lf 10805829787)) (node (lf 140750106263712) (lf 117661971955796) (lf 140750106263712) (lf 140750106263712)) (lf 104576584825608357357961290) (lf 68727060930605)) (node (node (lf 303113) (lf 3457383) (lf 303113) (lf 303113)) (lf 127008023109831) (lf 52232909938719) (lf 9372022478413690945710))) (node (node (node (lf 1433759) (lf 114852565098911132447113276) (lf 1433759) (lf 1433759)) (node (lf 12282405043) (lf 1105937) (lf 12282405043) (lf 12282405043)) (lf 7449862223) (lf 1876069)) (node (node (lf 50029859676187) (lf 3260675) (lf 50029859676187) (lf 50029859676187)) (node (lf 16980091067) (lf 13423247432) (lf 16980091067) (lf 16980091067)) (lf 1761367) (lf 132506789404873)) (node (node (lf 15100813469) (lf 3342663) (lf 15100813469) (lf 15100813469)) (node (lf 1613893) (lf 16644751446) (lf 1613893) (lf 1613893)) (lf 68725987057755) (lf 139104396091597)) (node (node (lf 129204361715875) (lf 3359091) (lf 129204361715875) (lf 129204361715875)) (lf 119310502125765) (lf 122610245099727) (lf 141303419363561))))) (node (node (node (node (node (lf 548871) (lf 132507057856689) (lf 548871) (lf 548871)) (node (lf 1053944579064430763) (lf 3539315) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 128107132035269) (lf 140202699579599)) (node (node (lf 139273) (lf 140754468831452) (lf 139273) (lf 139273)) (node (lf 12282388643) (lf 1491079) (lf 12282388643) (lf 12282388643)) (lf 13893198023) (lf 107598678076773038304280612)) (node (node (lf 50031738740763) (lf 3482023) (lf 50031738740763) (lf 50031738740763)) (node (lf 139100906021021) (lf 15302295652) (lf 139100906021021) (lf 139100906021021)) (lf 103367511432038939215151174) (lf 136905372803273)) (node (node (lf 3422855203) (lf 3490121) (lf 3422855203) (lf 3422855203)) (node (lf 46734412161093) (lf 126458467762266) (lf 46734412161093) (lf 46734412161093)) (lf 68725718605853) (lf 9298240007368016167084))) (node (node (node (lf 172037) (lf 1007735) (lf 172037) (lf 172037)) (node (lf 12684992683) (lf 3441023) (lf 12684992683) (lf 12684992683)) (lf 113813212455107) (lf 106390194929471083827036192)) (node (node (lf 82814444134824463330082835) (lf 115457138711701987074490430) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 100617327796375) (lf 15436144742) (lf 100617327796375) (lf 100617327796375)) (lf 101553901283135817486237712) (lf 1062977070778040484)) (node (node (lf 2214830101) (lf 3490067) (lf 2214830101) (lf 2214830101)) (node (lf 17114325179) (lf 16107618416) (lf 17114325179) (lf 17114325179)) (lf 53332287348821) (lf 131407546245323)) (node (node (lf 3020202019) (lf 3408215) (lf 3020202019) (lf 3020202019)) (node (lf 125908377247941) (lf 16644866148) (lf 125908377247941) (lf 125908377247941)) (lf 139103053766861) (lf 61030076833839))) (node (node (node (lf 598025) (lf 1675407238955302996) (lf 598025) (lf 598025)) (node (lf 4228243495) (lf 12483338298) (lf 4228243495) (lf 4228243495)) (lf 5436448837) (lf 123709622460577)) (node (node (lf 117110136283283) (lf 1729453183866994800) (lf 117110136283283) (lf 117110136283283)) (node (lf 32439015923739) (lf 12483436602) (lf 32439015923739) (lf 32439015923739)) (lf 8855446076609772716176) (lf 128108608643239)) (node (node (lf 14832607389) (lf 3408169) (lf 14832607389) (lf 14832607389)) (node (lf 17248542909) (lf 116561655005256) (lf 17248542909) (lf 17248542909)) (lf 123709622493385) (lf 62129722712141)) (node (node (lf 127005338427555) (lf 3473761) (lf 127005338427555) (lf 127005338427555)) (node (lf 98531217785703672605851654) (lf 17047683198) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 53332690034775) (lf 131407411994831))) (node (node (node (lf 647185) (lf 8523833403) (lf 647185) (lf 647185)) (node (lf 7583703087) (lf 15704563818) (lf 7583703087) (lf 7583703087)) (lf 8707854109071898132676) (lf 7181459491)) (node (node (lf 963870385950048390) (lf 17249050849) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 855787295844155546) (lf 15704662122) (lf 855787295844155546) (lf 855787295844155546)) (lf 102762974726246480931749908) (lf 62129454243913)) (node (node (lf 12819095707) (lf 3277119) (lf 12819095707) (lf 12819095707)) (node (lf 6644342851) (lf 128657088397396) (lf 6644342851) (lf 6644342851)) (lf 121510733373595) (lf 139104396091627)) (node (node (lf 58827831877675) (lf 3457387) (lf 58827831877675) (lf 58827831877675)) (lf 8486466157489704943750) (lf 105784551419033653416149022) (lf 62129856716849)))) (node (node (node (node (lf 1204357) (lf 132506789224625) (lf 1204357) (lf 1204357)) (node (lf 3288703019) (lf 3187075) (lf 3288703019) (lf 3288703019)) (lf 7969930299079227113608) (lf 9371954918371161194654)) (node (node (lf 1187977) (lf 139104060407996) (lf 1187977) (lf 1187977)) (node (lf 6863008549520194945170) (lf 13422878792) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 16040714439) (lf 107598678076773038304034852)) (node (node (lf 120407194837147) (lf 3195149) (lf 120407194837147) (lf 120407194837147)) (node (lf 16980091053) (lf 2031796) (lf 16980091053) (lf 16980091053)) (lf 103367511432038939215052822) (lf 1117020816129425608)) (node (node (lf 87650737709102135901454371) (lf 3342667) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 97926090784102505085681668) (lf 138553095848026) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 68725987057741) (lf 9298240007367613317292))) (node (node (node (lf 1220741) (lf 1007715) (lf 1220741) (lf 1220741)) (node (lf 15906250925) (lf 3211649) (lf 15906250925) (lf 15906250925)) (lf 129206375243971) (lf 141302345490653)) (node (node (lf 10403111059) (lf 141304358756543) (lf 10403111059) (lf 10403111059)) (node (lf 100617260679318) (lf 16107233392) (lf 100617260679318) (lf 100617260679318)) (lf 132505178595533) (lf 1892455)) (node (node (lf 6241361941) (lf 3326231) (lf 6241361941) (lf 6241361941)) (node (lf 17114325167) (lf 109963645616186) (lf 17114325167) (lf 17114325167)) (lf 6510288983) (lf 131407411962059)) (node (node (lf 125905692565667) (lf 3539287) (lf 125905692565667) (lf 125905692565667)) (node (lf 8412670172895966150788) (lf 131956831289446) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 123709890928797) (lf 69826438291503))) (node (node (node (lf 630801) (lf 141303956185305) (lf 630801) (lf 630801)) (node (lf 11879702695) (lf 14228168788) (lf 11879702695) (lf 11879702695)) (lf 7315497029) (lf 9445746397716005126304)) (node (node (lf 954862087049461892) (lf 17249067261) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 94905178124557991190806554) (lf 14228267092) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 5704933395) (lf 131407143526599)) (node (node (lf 6375612447) (lf 3244331) (lf 6375612447) (lf 6375612447)) (node (lf 12685025441) (lf 125357748158536) (lf 12685025441) (lf 12685025441)) (lf 1008925627905638600) (lf 59930565189677)) (node (node (lf 1035923583015338118) (lf 3391845) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 127007083520195) (lf 53332690001999) (lf 140203773452495))) (node (node (node (lf 9961593105864873607174) (lf 2072701) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 16174686383) (lf 2031749) (lf 16174686383) (lf 16174686383)) (lf 6376005711) (lf 15369789603)) (node (node (lf 2214780937) (lf 17248952545) (lf 2214780937) (lf 2214780937)) (node (lf 68723570860077) (lf 2031761) (lf 68723570860077) (lf 68723570860077)) (lf 119311307415701) (lf 7584161893)) (node (node (lf 14966841503) (lf 3195205) (lf 14966841503) (lf 14966841503)) (node (lf 13356277955) (lf 139652204838996) (lf 13356277955) (lf 13356277955)) (lf 122060556427418) (lf 130307900350669)) (node (node (lf 10994736874783114616866) (lf 3342703) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 48933703852103) (lf 140202833862875) (lf 111225898279995991999184976)))) (node (node (node (node (lf 1335431) (lf 9445818464107209818288) (lf 1335431) (lf 1335431)) (node (lf 3288703013) (lf 3416479) (lf 3288703013) (lf 3288703013)) (lf 8560262142083443753096) (lf 1843297)) (node (node (lf 1204243) (lf 70927023726687) (lf 1204243) (lf 1204243)) (node (lf 103915996881045) (lf 14362402902) (lf 103915996881045) (lf 103915996881045)) (lf 53331750412361) (lf 130307497681093)) (node (node (lf 120407194820755) (lf 3326221) (lf 120407194820755) (lf 120407194820755)) (node (lf 9298010295745849426076) (lf 13423263816) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 119311441649815) (lf 61030211084363)) (node (node (lf 15235063971) (lf 3244369) (lf 15235063971) (lf 15235063971)) (node (lf 117111478853827) (lf 128657893703776) (lf 117111478853827) (lf 117111478853827)) (lf 105181121531399715726917660) (lf 62129856929871))) (node (node (node (lf 73735) (lf 811059) (lf 73735) (lf 73735)) (node (lf 8707709976289488486564) (lf 1187845) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 129207314800843) (lf 123710025179297)) (node (node (lf 1220629) (lf 140754602934462) (lf 1220629) (lf 1220629)) (node (lf 34638710399019) (lf 16912539772) (lf 34638710399019) (lf 34638710399019)) (lf 123709085556937) (lf 108203214782563847118798918)) (node (node (lf 10537361557) (lf 3277083) (lf 10537361557) (lf 10537361557)) (node (lf 140200551866551) (lf 123157785346106) (lf 140200551866551) (lf 140200551866551)) (lf 5973385289) (lf 1071986469458690250)) (node (node (lf 1026915284114751620) (lf 3490139) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 56629748359235) (lf 131957099724906) (lf 56629748359235) (lf 56629748359235)) (lf 139103053717661) (lf 132507192090831))) (node (node (node (lf 1417361) (lf 16712007896) (lf 1417361) (lf 1417361)) (node (lf 12819226795) (lf 14630821978) (lf 12819226795) (lf 12819226795)) (lf 14832738507) (lf 6913040483)) (node (node (lf 5838725143) (lf 141304358904033) (lf 5838725143) (lf 5838725143)) (node (lf 103916399648923) (lf 14630920282) (lf 103916399648923) (lf 103916399648923)) (lf 6107586627) (lf 1071984270166999206)) (node (node (lf 4228112407) (lf 3457327) (lf 4228112407) (lf 4228112407)) (node (lf 140750240579744) (lf 16644636744) (lf 140750240579744) (lf 140750240579744)) (lf 1117015867454554312) (lf 62129722662989)) (node (node (lf 401447) (lf 3359079) (lf 401447) (lf 401447)) (lf 118211393151171) (lf 69825498701855) (lf 8855513644349823500462))) (node (node (node (lf 1302663) (lf 114852675792889672658419772) (lf 1302663) (lf 1302663)) (node (lf 3959840803) (lf 17046741118) (lf 3959840803) (lf 3959840803)) (lf 7449731147) (lf 15772442819)) (node (node (lf 10330573015638220111880) (lf 3195139) (lf 10330573015638220111880) (lf 10330573015638220111880)) (node (lf 12685107381) (lf 17046839422) (lf 12685107381) (lf 12685107381)) (lf 120960776315028) (lf 136904835916005)) (node (node (lf 6509830173) (lf 3162439) (lf 6509830173) (lf 6509830173)) (node (lf 15235342531) (lf 126458199326806) (lf 15235342531) (lf 15235342531)) (lf 1810525) (lf 139104396091621)) (node (node (lf 129204227498147) (lf 3457393) (lf 129204227498147) (lf 129204227498147)) (lf 99135754527523827993837576) (lf 123710025162911) (lf 111225898279995991730552880)))) (node (node (node (node (lf 1597603) (lf 1007733) (lf 1597603) (lf 1597603)) (node (lf 7315365933) (lf 3539325) (lf 7315365933) (lf 7315365933)) (lf 58829979607107) (lf 70925010313297)) (node (node (lf 1812127763) (lf 115457138711704186634747998) (lf 1812127763) (lf 1812127763)) (node (lf 846776247694688404) (lf 15033491552) (lf 846776247694688404) (lf 846776247694688404)) (lf 62127843418185) (lf 130307766132901)) (node (node (lf 981871590655615122) (lf 3260687) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1432179320012783646) (lf 15033876576) (lf 1432179320012783646) (lf 1432179320012783646)) (lf 118761685827734) (lf 109412288176133265261609002)) (node (node (lf 12013887651) (lf 3424597) (lf 12013887651) (lf 12013887651)) (node (lf 125908377182403) (lf 139653010145376) (lf 125908377182403) (lf 125908377182403)) (lf 123709890977949) (lf 62129856897071))) (node (node (node (lf 1122439) (lf 1851570) (lf 1122439) (lf 1122439)) (node (lf 4228259887) (lf 1474693) (lf 4228259887) (lf 4228259887)) (lf 1679437) (lf 141302345474265)) (node (node (lf 5704491029) (lf 70927023841393) (lf 5704491029) (lf 5704491029)) (node (lf 33539064422427) (lf 1474705) (lf 33539064422427) (lf 33539064422427)) (lf 8265082710607389065360) (lf 108203214782563847118569510)) (node (node (lf 12684894365) (lf 3522847) (lf 12684894365) (lf 12684894365)) (node (lf 140200551833759) (lf 131953878499386) (lf 140200551833759) (lf 140200551833759)) (lf 136903762043093) (lf 1071985919098699946)) (node (node (lf 6912532515) (lf 3342687) (lf 6912532515) (lf 6912532515)) (node (lf 56630151012419) (lf 16644964464) (lf 56630151012419) (lf 56630151012419)) (lf 9298167940976811278492) (lf 132507192058031))) (node (node (node (lf 1679533) (lf 8389615707) (lf 1679533) (lf 1679533)) (node (lf 16040583343) (lf 15301910628) (lf 16040583343) (lf 16040583343)) (lf 15906513101) (lf 7181492323)) (node (node (lf 118209782145171) (lf 141304224751841) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015911211163) (lf 15302008932) (lf 105015911211163) (lf 105015911211163)) (lf 102762974726248130400632900) (lf 1908841)) (node (node (lf 10805829783) (lf 3522875) (lf 10805829783) (lf 10805829783)) (node (lf 1597507) (lf 119860995244116) (lf 1597507) (lf 1597507)) (lf 104576584825608357357961242) (lf 68726792429645)) (node (node (lf 10920940892388130586632) (lf 3506535) (lf 10920940892388130586632) (lf 10920940892388130586632)) (lf 7896134315035445444742) (lf 69825364451407) (lf 1974385))) (node (node (node (lf 1695903) (lf 141304224653533) (lf 1695903) (lf 1695903)) (node (lf 12550840499) (lf 1187975) (lf 12550840499) (lf 12550840499)) (lf 14027448523) (lf 59930162520133)) (node (node (lf 32437539397651) (lf 3326211) (lf 32437539397651) (lf 32437539397651)) (node (lf 103916399665325) (lf 14228553812) (lf 103916399665325) (lf 103916399665325)) (lf 48934106488855) (lf 136904835915977)) (node (node (lf 1008894837821505680) (lf 3375433) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 46734143692867) (lf 138552827412566) (lf 46734143692867) (lf 46734143692867)) (lf 53332555816989) (lf 139104396091565)) (node (node (lf 129205167055019) (lf 3391859) (lf 129205167055019) (lf 129205167055019)) (lf 128106595147973) (lf 140202699612375) (lf 132507192074449))))) (node (node (node (node (node (lf 548883) (lf 132507057660081) (lf 548883) (lf 548883)) (node (lf 1053944578930204834) (lf 3277173) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 128107668906181) (lf 140202699579551)) (node (node (lf 270353) (lf 140754468831420) (lf 270353) (lf 270353)) (node (lf 12282388627) (lf 12482723847) (lf 12282388627) (lf 12282388627)) (lf 14966972619) (lf 107598382910851810972958756)) (node (node (lf 50031738707987) (lf 3514795) (lf 50031738707987) (lf 50031738707987)) (node (lf 12685058221) (lf 15436513382) (lf 12685058221) (lf 12685058221)) (lf 103366625961301253300994070) (lf 9150666052579048063176)) (node (node (lf 2886000675) (lf 3162443) (lf 2886000675) (lf 2886000675)) (node (lf 55530505183301) (lf 128657491050586) (lf 55530505183301) (lf 55530505183301)) (lf 53332555767885) (lf 8855504637150434525356))) (node (node (node (lf 303109) (lf 974947) (lf 303109) (lf 303109)) (node (lf 15906218155) (lf 3473791) (lf 15906218155) (lf 15906218155)) (lf 120410416455883) (lf 106390194929469984315408416)) (node (node (lf 10134659219) (lf 115457101795695841518534718) (lf 10134659219) (lf 10134659219)) (node (lf 105015642742935) (lf 15704342535) (lf 105015642742935) (lf 105015642742935)) (lf 101553901350691461298487312) (lf 1044961022799544484)) (node (node (lf 4093911069) (lf 3522835) (lf 4093911069) (lf 4093911069)) (node (lf 12819292335) (lf 2031798) (lf 12819292335) (lf 12819292335)) (lf 48934106603593) (lf 131407546245291)) (node (node (lf 6778298403) (lf 3424599) (lf 6778298403) (lf 6778298403)) (node (lf 7822338331541218279556) (lf 138553766936676) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 139103053766813) (lf 69826438324303))) (node (node (node (lf 79174032212100) (lf 8523800679) (lf 79174032212100) (lf 79174032212100)) (node (lf 7449600047) (lf 13422362629) (lf 7449600047) (lf 7449600047)) (lf 6241787981) (lf 9445746397716005191888)) (node (node (lf 117110136348821) (lf 141304359002361) (lf 117110136348821) (lf 117110136348821)) (node (lf 94905178124558541550665770) (lf 13422362641) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 5839167571) (lf 131407277777095)) (node (node (lf 1302559) (lf 3424553) (lf 1302559) (lf 1302559)) (node (lf 12819243169) (lf 117661166649416) (lf 12819243169) (lf 12819243169)) (lf 136904298930389) (lf 62129722712109)) (node (node (lf 127005875298467) (lf 3490145) (lf 127005875298467) (lf 127005875298467)) (node (lf 98531217821735768159698950) (lf 139654889193596) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 53332690034767) (lf 131407411994799))) (node (node (node (lf 647175) (lf 8255266907) (lf 647175) (lf 647175)) (node (lf 7583703085) (lf 16107044869) (lf 7583703085) (lf 7583703085)) (lf 1695823) (lf 15504023779)) (node (node (lf 963870386419851398) (lf 141303956250849) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 846779546229620890) (lf 16107044881) (lf 846779546229620890) (lf 846779546229620890)) (lf 102762974726248130400518164) (lf 7584161895)) (node (node (lf 14966579355) (lf 3350935) (lf 14966579355) (lf 14966579355)) (node (lf 5033746499) (lf 131955623329876) (lf 5033746499) (lf 5033746499)) (lf 122610245001371) (lf 132507057873101)) (node (node (lf 58827831894059) (lf 3342701) (lf 58827831894059) (lf 58827831894059)) (lf 1646665) (lf 105785658223678075989245982) (lf 70926084186193)))) (node (node (node (node (lf 1335429) (lf 9445818464107210014928) (lf 1335429) (lf 1335429)) (node (lf 3020251173) (lf 3219847) (lf 3020251173) (lf 3020251173)) (lf 8560226109437932765320) (lf 9371954918371161129118)) (node (node (lf 1319057) (lf 1153060608667254972) (lf 1319057) (lf 1319057)) (node (lf 103915996995749) (lf 14227767303) (lf 103915996995749) (lf 103915996995749)) (lf 16040845519) (lf 130307766132963)) (node (node (lf 120407060603027) (lf 3244301) (lf 120407060603027) (lf 120407060603027)) (node (lf 16980091037) (lf 16912908412) (lf 16980091037) (lf 16980091037)) (lf 103367511432038389123694614) (lf 1117024664621465800)) (node (node (lf 11208532131) (lf 3457357) (lf 11208532131) (lf 11208532131)) (node (lf 97926681079912863791333380) (lf 139652607492186) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 68725987057693) (lf 1957999))) (node (node (node (lf 1351813) (lf 1007699) (lf 1351813) (lf 1351813)) (node (lf 12684992677) (lf 57349) (lf 12684992677) (lf 12684992677)) (lf 129207314784459) (lf 123710025212065)) (node (node (lf 12013723795) (lf 140203773386943) (lf 12013723795) (lf 12013723795)) (node (lf 104465886920854) (lf 2031623) (lf 104465886920854) (lf 104465886920854)) (lf 123709085573321) (lf 61029942616163)) (node (node (lf 6241624093) (lf 3375385) (lf 6241624093) (lf 6241624093)) (node (lf 17114325151) (lf 116560715481146) (lf 17114325151) (lf 17114325151)) (lf 5973401673) (lf 131407411962027)) (node (node (lf 125906229436579) (lf 3359067) (lf 125906229436579) (lf 125906229436579)) (node (lf 8412670172896167501956) (lf 16644882534) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 139103322218701) (lf 110620845065368920025317422))) (node (node (node (lf 630813) (lf 140754200363224) (lf 630813) (lf 630813)) (node (lf 12819243183) (lf 14362001413) (lf 12819243183) (lf 12819243183)) (lf 100344827939109294114947140) (lf 9445746397715736690848)) (node (node (lf 954862087519248516) (lf 141304358969585) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 105016045559987) (lf 14362001425) (lf 105016045559987) (lf 105016045559987)) (lf 6107619411) (lf 131407143526567)) (node (node (lf 2080595991) (lf 3309867) (lf 2080595991) (lf 2080595991)) (node (lf 17248526513) (lf 126457259802696) (lf 17248526513) (lf 17248526513)) (lf 1117015867454570708) (lf 68726792478797)) (node (node (lf 1035927981061849222) (lf 3424613) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 118211393167559) (lf 69825498701911) (lf 140203773452463))) (node (node (node (lf 1302673) (lf 70926889492573) (lf 1302673) (lf 1302673)) (node (lf 16174686381) (lf 16912449541) (lf 16174686381) (lf 16174686381)) (lf 7449747535) (lf 15772475619)) (node (node (lf 270359) (lf 9482770506747171700960) (lf 270359) (lf 270359)) (node (lf 68723570860061) (lf 16912449553) (lf 68723570860061) (lf 68723570860061)) (lf 121510330671253) (lf 7047258185)) (node (node (lf 8191210140627843104918) (lf 3227973) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13624713411) (lf 119861129461846) (lf 13624713411) (lf 13624713411)) (lf 999920078253801626) (lf 130307900350637)) (node (node (lf 102816082665643) (lf 3375473) (lf 102816082665643) (lf 102816082665643)) (lf 57729796874309) (lf 123710025195679) (lf 111225898279995991999184944)))) (node (node (node (node (lf 1597575) (lf 9445818464106941382832) (lf 1597575) (lf 1597575)) (node (lf 4094042157) (lf 3441021) (lf 4094042157) (lf 4094042157)) (lf 1663051) (lf 53332690051153)) (node (node (lf 1543675923) (lf 69826975227999) (lf 1543675923) (lf 1543675923)) (node (lf 103366241173668) (lf 14630469639) (lf 103366241173668) (lf 103366241173668)) (lf 62127843434569) (lf 130307497681061)) (node (node (lf 120409073901723) (lf 3162383) (lf 120409073901723) (lf 120409073901723)) (node (lf 1564735) (lf 14228570196) (lf 1564735) (lf 1564735)) (lf 122609976533143) (lf 59930565173323)) (node (node (lf 11476983971) (lf 3342673) (lf 11476983971) (lf 11476983971)) (node (lf 125907571876035) (lf 131956428636256) (lf 125907571876035) (lf 125907571876035)) (lf 123709890978005) (lf 62129856929839))) (node (node (node (lf 188423) (lf 679987) (lf 188423) (lf 188423)) (node (lf 1433647) (lf 1089553) (lf 1433647) (lf 1433647)) (lf 129207314768067) (lf 141302345490641)) (node (node (lf 1946329107) (lf 1153061708313116862) (lf 1946329107) (lf 1946329107)) (node (lf 34638710399003) (lf 17046683655) (lf 34638710399003) (lf 34638710399003)) (lf 132505178579145) (lf 108203214782563847118798886)) (node (node (lf 12684861595) (lf 3490077) (lf 12684861595) (lf 12684861595)) (node (lf 140200551866543) (lf 125356808634426) (lf 140200551866543) (lf 140200551866543)) (lf 6510288969) (lf 1071986469458690218)) (node (node (lf 1026919682161262724) (lf 3342685) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 47834058006599) (lf 16644915306) (lf 47834058006599) (lf 47834058006599)) (lf 9298167940976811344076) (lf 132507192090799))) (node (node (node (lf 1679505) (lf 140754200363224) (lf 1679505) (lf 1679505)) (node (lf 16040452267) (lf 15033171973) (lf 16040452267) (lf 16040452267)) (lf 15906480331) (lf 7181475939)) (node (node (lf 10256777031044682629126) (lf 17249067249) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 103916399583387) (lf 15033171985) (lf 103916399583387) (lf 103916399583387)) (lf 6107586579) (lf 1044962122311188646)) (node (node (lf 6375858207) (lf 3277107) (lf 6375858207) (lf 6375858207)) (node (lf 1153025970829394080) (lf 138551887888456) (lf 1153025970829394080) (lf 1153025970829394080)) (lf 1794139) (lf 62129722662957)) (node (node (lf 319497) (lf 3408231) (lf 319497) (lf 319497)) (lf 127007486173379) (lf 52232909938767) (lf 9372026984762365821102))) (node (node (node (lf 1433735) (lf 114852675792889672658288700) (lf 1433735) (lf 1433735)) (node (lf 3959840787) (lf 139271) (lf 3959840787) (lf 3959840787)) (lf 6375989319) (lf 15772442787)) (node (node (lf 1269787) (lf 3219847) (lf 1269787) (lf 1269787)) (node (lf 12685107373) (lf 1491124) (lf 12685107373) (lf 12685107373)) (lf 118761551593620) (lf 128108608659657)) (node (node (lf 10805829789) (lf 3211591) (lf 10805829789) (lf 10805829789)) (node (lf 15235375299) (lf 128657222615126) (lf 15235375299) (lf 15235375299)) (lf 53332555817045) (lf 132507057823949)) (node (node (lf 129205167038635) (lf 3482023) (lf 129205167038635) (lf 129205167038635)) (lf 99135754527527676485877768) (lf 140202833862863) (lf 111225898279994892218925104)))) (node (node (node (node (lf 873787397950718084) (lf 958563) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 90673421238059478307651620) (lf 3359103) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 12175256455500821782594) (lf 106390194929471084095537232)) (node (node (lf 3422740499) (lf 115457138711704186634747966) (lf 3422740499) (lf 3422740499)) (node (lf 103366241058964) (lf 15301640199) (lf 103366241058964) (lf 103366241058964)) (lf 62128917192781) (lf 128108474179749)) (node (node (lf 1286173) (lf 3293455) (lf 1286173) (lf 1286173)) (node (lf 12819325111) (lf 15302312036) (lf 12819325111) (lf 12819325111)) (lf 999917878962077846) (lf 109412288167125515646877738)) (node (node (lf 15235113123) (lf 3473749) (lf 15235113123) (lf 15235113123)) (node (lf 117111747322053) (lf 126459138850916) (lf 117111747322053) (lf 117111747322053)) (lf 121510733455565) (lf 69826572574799))) (node (node (node (lf 1237127) (lf 8389566565) (lf 1237127) (lf 1237127)) (node (lf 7449485359) (lf 1490949) (lf 7449485359) (lf 7449485359)) (lf 5436448843) (lf 123709890961569)) (node (node (lf 10182981046450943836164) (lf 70927023841377) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 34638576115755) (lf 1490961) (lf 34638576115755) (lf 34638576115755)) (lf 8855378520966094717072) (lf 108203214782563297027211302)) (node (node (lf 14832378013) (lf 3424547) (lf 14832378013) (lf 14832378013)) (node (lf 9371806279240076607646) (lf 16644522042) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 123709622509769) (lf 1941613)) (node (node (lf 6912598055) (lf 3375457) (lf 6912598055) (lf 6912598055)) (node (lf 56630687883331) (lf 138554572243056) (lf 56630687883331) (lf 56630687883331)) (lf 9298154428528259072156) (lf 140203907735759))) (node (node (node (lf 918828892453732484) (lf 8389615675) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8781505959783715651750) (lf 15435874309) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14832738501) (lf 6913024067)) (node (node (lf 118209782210711) (lf 17249050873) (lf 118209782210711) (lf 118209782210711)) (node (lf 102816351084699) (lf 15435874321) (lf 102816351084699) (lf 102816351084699)) (lf 102762089264516544363790356) (lf 62129454243941)) (node (node (lf 12819112095) (lf 3277117) (lf 12819112095) (lf 12819112095)) (node (lf 4765294659) (lf 123159530176596) (lf 4765294659) (lf 4765294659)) (lf 104576584816600607743361050) (lf 68726792429613)) (node (node (lf 1400875) (lf 3359083) (lf 1400875) (lf 1400875)) (lf 8486430125394151096454) (lf 69825364451359) (lf 62129856946281))) (node (node (node (lf 1695919) (lf 141304224653501) (lf 1695919) (lf 1695919)) (node (lf 12148170915) (lf 1474567) (lf 12148170915) (lf 12148170915)) (lf 14027448519) (lf 59930162274341)) (node (node (lf 50029725442067) (lf 3350935) (lf 50029725442067) (lf 50029725442067)) (node (lf 103916399665309) (lf 14362771542) (lf 103916399665309) (lf 103916399665309)) (lf 52232641470535) (lf 136905372803301)) (node (node (lf 1335331) (lf 3408201) (lf 1335331) (lf 1335331)) (node (lf 55530236715075) (lf 139652339056726) (lf 55530236715075) (lf 55530236715075)) (lf 51133398294605) (lf 139104127590605)) (node (node (lf 129205167022243) (lf 3424627) (lf 129205167022243) (lf 129205167022243)) (lf 119311039013063) (lf 122610245099679) (lf 132507192074417))))))
set_option maxRecDepth 524288 in
private def p2477974 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x2612637c76b110d31b62a4884e98d70f04282847b0d6931a64d38a0b1449319e474885098cb246c4bcca0912f1318e52383bb07e9318642584cf0bae0f042824c5f8a76147262ec7b9102d316e185835a98b309ec1564c57919a3156185888698a728844ea4c5188be017a627c84307121a22626c6550d09312e06284f498930e94276829d0612311e183805e988b219c2648838985711546154c438a7a146a0f5c23903d531061b08441083e0e3c61fc987141a25aa61ec6a70d4a11843bc805e98771a9c3528461074d301e2468c0698731f3c2468080986f07fc39e4c358cae1d0438e4c338f621cf2618c6570e921c6a617ca1113bf28844ef4c0784ba02025f9c8cf11611c9e3938b9510b621845cd8b9d180e2fcc60cc8cd11612fce3938b9510b62e6c4308b9d15b2219c5c08c07153a306419b8bf2985b1e445c94c2388ae15c2603c727172a216c5cd8c0710c22e7461188a9184b0bec4444c23980e1c9c5ca8861173a216c5cd886717022b6454e8c2311563094244856f05a22222615c457110930a616a856c98471c9c5ca8861173a216c6108b9a980f1c9c5ca8861173a216c5cd886717022b6454e8a590b4a169c02f8303180e30946148c23116930a660c8563184f07bc1724c2586720cdc0404c238e4e2e5442d8b9b10c223345ce4c07980e0a2c54e8a590512007c3938b9510ce2e0442d8b9b10c22e7430084310ae60b6c610c8cd1169301e3938b9510b62e6c4338b810b4a2b6452c85a700be0c0c4308b9d180e0b841138bf4980f1c9c5ca8861180d307e336883c98371efc46488b0980b27dc4ed4bd797ae002a5f4c0b509c11c9e3938be91739300619c860711711c9e60d8b9b0e4e30040fe81ff03ee2b6454e8a5910c630145c08437086a10bc00f808100be046414585a718392fa65f48c010e4e306c5cd873117e5306e3938c0103fa07fc0fb8ad9153a296442c885d173a2e0421b8435085e007c040805f183604641458339028a0b8a60ec2e302da15b260dc727180207f40ff8ad9153a296442c885d173a2e0421b8c19003e303608c856c98070e0c3414919920a2742394cc1513451c9e60081fd03ee2b6454e8a590e4e1ca45ce885910c62e6c5c08117023204440408bf917ce017c39a85a5091e15a2394c727180207f40fb8ad9153a29643948b9b10ba2e0408b81190222306448c8bf900be15a45f7c4630e691ca66068bef0e4e2b6452c813917ce30345fa47278e5230046068c030ae62e044318b9d10ba2e6c3938c1b10fa2fa445b4c1b981a300c2b98b8110c62e7442e8b9b17eb23344434729953a2b646068c030ae62e044318b9d12320ce45fa47278e52223439388b88e530b6444687291079300e60081fd03ee300c5c08863173a2fa46068bf597ea0b8a601cad9153a29642b88c19173a21645cd8c030b4e017a606cc0103fa2b6454e82d7181a2e7417d8b9b10ba2e042b98c198c0618040404c178cde20f260ac9091331303e0d986a8981b300416b81f715b2296442c886317362e041828c14980716942b84c0195b229646008c0310760b9c6068c0f173a21644318b9b17020c141818c158ae230462d2805e981f30346008c0310760b9c1748ad9153a296419c83371232020439c8c13173621745c086010ae530366008c0310760b9c1748ad9153a29646028b9d06720cdc0408429086a303a601cc0115b22a7452c8c03173a305448c873d18220b9c17282890516303400f4c11953a2b646018b9d182a246439e8737180229646098c11173621745c0843501020cdc60482e8982b300c5ce8c0115b22a7452c833905ca0ba4144828b003e304439d8c13173621745c086030ae5304e1828be698232b6452c8437085a303e5c0885d17360c14181805e9807300456c8a9d14b221644318b9b1702300c21b8c0505ce3026144828b003d301642c8b9b060a3012601c73b17ce169c2b84c0195b22a7452c8c01026e302408b811917f2302c48c8b9d10b230145cd8be71805302e39b873d0466115c02f4c0998123006600811905162e041708863180f2fa45ce4c019732296454e8bf918160a2416d801f18022e04607886310ba059c5ce8c071735300656c8a9d14b2045c0888bfb086e2f9c39e8b9b10b23002605ca59153a2fe456c82e102ca302c39b873d08ae303400f8c0f022210d402f8081046209640d04c0f97020474431885d02722e745cd88c71111303656c8a9d086e10cc5c0808110c60cdc5ce4c0b82ca2b6454e8a5904ba02043e48489173a300c42c886317362e040888be698132e0442e82fb1735301e46388b4980b2b6452c885910c62e6c5c08303085e017a601cad9153a296439d87390cea19dc00f811902262e044318c01973a24663e587c90101243648c88f780a223dc4864bff8f221ada5fec8f100152fee33a84370e752fe633a8677003d2fde005805111e228344854beb97d6245a5fac27d16052fce5cc8bf1918e22ca5f7c8cd11112fb64c38beb941a26425f4c33516392f9e3b9877100bd2f9621a8be38c0215a25f0c27d05ea0b8a5efc3d30a312f761c48b4a97b7212c35a4bd988620de25ebc06d11ea283c48c4bd5923201b25e9c903142d2f461b8836f0e692f3e0d782810526007c1ce84f6979b2e945d786df17792f2e5b48b7b0a4a2e625e4c02d015204d408d806f00bd) (ReplayFast.packedGroup 6 0x230c43a4d97918e22126cac86110d22bd419a8ac49b27150c29e8ac907122b3247aca0f11e92436486806c98bb024c048805700aa1ee462e8d918f16204a6c7c7210e3a110c20f4d8d89d60a726c5c1bb0d6d31760498091119231726c4c90b00a136162e185c91b09361e1c486829b0b15a456a4d83991a1a0a5fec8f317f936061dd85049aff0bac1ad4d7d90322ba26bdc32b06b135e62078ac89aef0e246bac6831ae7322c26e4d7180da1ebc48f89bb13d535be0f281e90aba156c0808107083a10645fb4987941a261a6b6c36f08a60eb26b5c18f053532be4718d6b13421dec6574d6b9112221c2da8cf299eb12e467a4d69815e03824d0c30f1341359e22e84590d4535963de8d63838a1b526afcd5f1ac316bc3bf88849abf32cc44288870b6226826aecc2b0871356e45888b5065e301a693c3db1a4d3566231805f0b621e2a6abc45f074d35561ec8d550da614843de87bb01be02026aac01d07b21b4c36b87bd0395354e5c8854116e535466a88b4b0a822d1a6a8c5430a962dc26a7c45f075934de69b86f10dda2d326a6c08f01262b4456c85410c9d352e02a805701261e2c40c4d49917621426a3cb590dde2ea269bcd37174534fe69d877f0f0234fa6a2cae911822bd26a1c6670d4d350669d877d0ef634fe608805f1a7b0c3c4444d3b910a221c1868c109a732dfc29e8b6c9a6f1bbc5a94d358dc61bbc5a74d338ae615a429080ad0b4e046a608c5a7182134c619588b49a5f0c2c14c4d2d87a21b4a695c5f10c8d333e09f8463199d34a64fb89829a4f1eec3694d258e7e1a8a691c5c50c413486117805e9a3f272c3cc8909143e229a68ec1bb0559346e4398d19990a284268bc90913aa1aea685c7b317e5341e2e78ce7199331a42824cc59416269a652c7290a09268e51089a298c7314c4e549bd8dba1be437f89bd14bd008e0118a6a937b31f452d496580da0c7448e89e912c9250e1dd86b4924319a441e446f88da11ba47fc029004a342a447c27d0d1b0bd414b4501937a03c603688ff1241008e0688a3f004628ec64e8ce906563322011ca3b01a2329451f80f101de341c346890910a6287c0108c9d18b209ec42883271a2e295c0118a6f0616331414b863f031e223c34e8942804703446528a3f01e203bc683868d1212214c50f8d1714ae152c5238547149632741958a731092214436e8327062e09ec62c80290046210465c899b120225fc1fa8c630a02297c45086f9117a299a68bcc9d065629cc1948327062e09ec51a861519ce22fc537830b198a0a6409d817c9a0f28ec68388bb193a0c5c47588df11a623a452b8a6f14e6299c2e78ce7143e24244df86250c4212842c48a470a92292a683cd071475345667f889c9a0f215436e88bb146200a40118c9d18b209ec18b825911d6234c474834514ae29cc533829719ce063c50f81cd12121bf44be8d069a272754510897c9a23133c2e2855c99af04642b94ca5949e03c406880ef19ae28ec42886dd10a6150c523853d1496150452b8029004a008c68884df133624044bf83f90942299c37c8ca5147d34462ba85891a0229ba66cccd307f1335e66b85410a7a150c52b8a4b148e22ec014802511be23a45378a670b12128466c84de9a1f266c50a89c099af22ec014802511d6237c4748a5714de299c66b8a4b0b12137c4cd8901138218842e1851a99af00a40118c430a3a170c42a83b10dba343c52384a107ea189466b89809a1f1bf451f8ca5147534361b683de9a17162426f4d09908e1eac44e4d07948e12841fc4d0582320ba2681c77700bd34061858888928f282c4a34cff990a272a67ecc8d189d33ee2e988a498fb00a40138c7c99f30e8c3514cf78ef6206267ac777103133ce3bd8cce99e30cac64e4cef97a62672676c79919d7195435a4943846206d23f4c6550d751a3651d89cb12fa250c0148027004609ec62c8c9d10a606ec19388510dba07746318a5f0dfa1bd437c8a4714b6299c1fc87e90d0f1a1c40f868c98c728c4014802300421ab40e68019031e0a5c14d8309019615246314ce9863e32f2673c5cf10922282672c60519c71f344584ce187a61b4a66fc89d19bb32144df4c959166325445a4cdb84b2020266cc99d0c4e335e48189c2982b305450f446f88de227266ac5e90a35334e4bf8cd1942a2732667c77d00bd3336382884e99971e8c35f4933873e13c2273ca0d1265137e26f882109cd332653988651485331e14182fb05c5331646f8851146a0084185827b18b20a5c1ad818f045209c437f81b49987141423c889c99831e7c44e4cbf86160d5265ec283055532e60148025197132ee1d2805e9973131c2714cb78bf632d621a857299671e0402f4cb18f7222ca657c5b3110932b650a8a1299571504654c8eb109d329e29e8854994b28c4010827b18b2327412c81cd0032063c14b829b06120d140658ca38a7a214a650c543109d327e1928be0993b09ec1554c9b8bfe148264cc4370ae5325e2cb856c992b181c3e0808099271dd440c49a1861a017a483c9071341324646f8852991f23744294c8d89c6322e4e889f7133d32264bf8c87942a266a642ca21143d320e2fe8520990315ec43b4c7f87721ad263ec6550d1131ee1438285003d31e646f885092b324244ac4c77919a221263ac3d318bd31ce1d1841498e31bd44274985920e)) (q (ReplayFast.packedGroup 6 0x2ba26f0c38909b9376646188729b9b17b43264dc3898e13726d1c23f0cf6015451c8abd1b3a0a6c0da8da1832a20f268ac8cf10a131763c9889c921716842b449058cae1d043c988c11a2a1a12478c78f11611a063a4868111b62bc211fc0b50cf6024c048805700aa241462e8da115e21e2c5768dd9047e1b7447888190dda2ba2478cae50cae23c46e18ad910b6242c2c48acd0a922b243758dc69217242c5688dc315b220fc29188731426285c4808903138226744e7868b1a962b342a48ac90dd60fbc574861f119e173c57a4d4b898e1382485cdc315b220fc291853d1b262b3434585891bc108fe572865711e2370c56c8af1107e216c02b80550cf61e2c291809301221a144e589cd139e2424480890313aa287c4e089f1142e36b4439812f0b12163456685490a7a2b24568823f109a242c57488131b46233c3c78dcc921712843f6879311e7234c57a423f95e22b9453c8a350106352c57484a11b8a1fb411f82170f1e1e543c9805115ea242c47988b1122e170c0368ddd82e618926a5c05700aa19ec3c58ae50cae024c0488d4b102a368c37c878f12862b826ecc091011e22ec1ad4da1920a19ec6ec8aed00ae01540298a39118e221c444878709d6033c065801900360a0441e8da10cf1376662e890511e22b9432b8dd91bba378c6ed88889b9f1b7437c8dcf15c1379e0e386da9bcb071c36b4d798126023436e86ef1af1376e02b80531bb5378e572865711e2241462e8dd91bba02d4291807300de015c0298a39111215d42758acd0196210c00d80a9087615cc3088aed1b261a2c6f0cc8b09bd377e2cd88889bbb02d45768dc38a82151c6e18ad09bb713ac2dc4dd991be2bb262ecae50e921d045788ae918ba375e46d8aec9bab10ec2b94c5d920a1cfc5728749110e2bc24e8c8c9110d241657680b511e22b9432b852300e6015c0298a3918ba2b4429e8d93159a033c06588430522006400d80a90876375434589d1120a267c27184df099215d42b88ad49bab19ec572809301221cfc3a4874115e22ba446d88190df219e441e4dc39b86210c5664c5d85d631746e9c30b157937463ed88169b9f0eec6e4c7a30d69317605a88f115ca195c33d85230126024402b805515e21e2c42d883f0e92370c56c8db9159a15245648dc91422285c4848903143e273c34286dd0dd61b845748ae11b46204c40c8c5d0f1e22ec6e6caf51b97173c44e4dc989d61d2441f885b01260244047805700aa36b443d88bb118622fc2bd8ae915ea2b5440a8359064a22bc5e4856c9b73131c2c48db909c1370e291854b0a8e2b2456684c7071232343454db999de21ea478caed11e21b743768dc710a123c657281a30cfe240457688f1157a223c5628869144627c46dc8851117623ac4698ad915ea370c6e3c8e915d1370e3a087930fda227425085cf1592150c5684db995ca068c33f890115da23c455e888f158a21a4511867b0122023c02b8055109a0d6c1ac830b15e21e2c6dc86f915d2370c3c98dc115e9371625088c30fed370e18b8ac106562bd445e889e9b732bb442688f10cfe24044f889d715ca024c048807300e236e457488150fb637061958ac09b732b843a486570cf61f743c8870b0d6e152c0e98ad911861fba478caed03462b946dc8abd104a206c32b8dc115a2150429e8d9315b223c456682eb06162bc43a485890d0621ec5e9cbd3139d3706048808f10922b0457a832b11a60d626dfc2eb1b7b09ec14b4dbb89421fb26dccaed0cf61bb45748da315a2150c3778ac89b6f0eec35d4db58f461ada6d9c3870d0536c61bf83b307e936be2688bfc8cff19fc5764dad8e9221d26d5c58915b1367e26584cd17ed366e13f8281003d35f632b874b07161a0a478c05314720a5c14f8281019519fe55e81a7035227f44e6899b03462b9432b85230cfe23c456885430a7a2b2456686ef10861a0c39f87490e961d045788ae91b3615d426f84dd09963652478c67b0a4623c4566854915921bbc6be883f15e236642758d9f1b530c2c14b4da78df2369646d88509b3f015c02a8291111a222446d87869b330c2c14f4d7d95ca195c33d86830e7e1d243a08af115d2366c6d185a109d62b5414d84cf1b3123c642184c71b3a138c05a829a8d03024c048873f0e8235f233fcabd034e06a44cd81a30a4629e451a808300a628e43408d9315a219fc56485490a962b3456c838b0706131c6ca84e10b16014448588f311e2002c04a80cb0536367613d8ac09b2b29e451a8083017202f45fb467f9b2619fc340837b157a069c0d48a1313fa068c1c4838706fe2b346ca8ae90a8e2b64568867b00e601bc02b805500a636742678d9f15aa1e2c2d088db111213e41808291018a046c2b8843b06ee20f26cec67b15a2368c572865700e201bc53e805700aa36746cc878b0536236c06280e315820ab4428883d0df2066c0e64da39092212c57a8ae11b431be462e4d9f94f228d4041882f09a6133c0058ad511e223cc48580511b3e2bc42d08d9a9b3f0244047858f10e621ec45d8d7e9b3b151c56c8ae500de29f46cc829b052e13ac06282eb01c6366c578885b10ea22fc57a8cf11581366e46d88849b2b0e245668d930cfe1a0455e8a1303462b946ca8ac09b3309cc13e883910d22b126cac54715b201bc53e827b05360a5c06282eb01c632746ca830b15e2) (q (ReplayFast.packedGroup 6 0x39de60286b49ceb006c0568dd49ce7218444f47338e660ba2738c7990f262b843378ae49cdf01bc0298e6d8162046a63dca3914fa31ea735c06f00a60a0c143811a9cd3199c7324e6780360f6407085209ccb09ec41e4e638caa1d4c6c34d9b947229f46cd883c851f0a3c5764e618a0a1ad472fcc0513513976049808d14fa01cc2098415072a0f9272dc28d10790a3e72d8c5b051d396e46f828e9c0714ac7014e519bfe2272147c28f0c26024c047805300ae394272cc78f113d395e56483b100e201bc53e807315c20f7c3cc86e50036007435a80e113b209ec5058a25113e073472ac3170551394e37a86d49ca316f432788eb15d931ce3818c729c9f1a4c41e4e4d8f2638a462e4c73812602346394e4b944e1fd4724c9f713e9391e1bd83a315921b9429583bb1c3312841f84e1380e201cc33486670fa937e6140883c9bb71dd4049809111b61bfc40c4dcf90960eec6d3c6e319d535163cc83bb0c7b332444e428f95da015c029828f0a8e16fc31e8c5b957a02440478c5a938f1c0440c49838cae1a1248dc91b00d919fe37986a2851f2b5402980570b7216f46ed8ad90a46184c2ba8aed0a9214f45648ad1099e17141478af510c619fc6d388db15ea2124291809301222b841dd8505135226ac4fb89c913b628a44c18909102a1bfc3b28add15ca19546e7498391b62bd4048808f0f1e229c18b83588cff2bd442488630b8a133c0388055147229f45748d450942187c4e189c1138e282c50a89c9134e26c451485050ab6227462e8ac10776105c3c78ae515c219bc70c883d0e7a3024709428f8a7a2b442a48ac90a46231c458867f15d212846fc828f15c2212c1dd8505135227dc4c18d99808a0fda147c8c710a2015402b87c30dea1b043c3883d110e2af41478d989bf315243788ac88cff1e3c04980910f7219fc570884b077614144d489f713b61ad436e86e11bf127463ba89d09c8b23346984e439392271a720c85b0e8621ca71fc01b0232375271ec40d159138ee4698aec9c7310dc5fd82df0ae538de71886208c27184c5768e359582240646989009c670bac43b4e31934626fa480c091011e35ea33fc7b90f662b8432e8ae48c27240433f807300de18442cb8612920324045604e2f8f322272700c859012602447004e2d913a37fc35e4e2b98a62842714c7ed143f287c713ca2113dd38963ec87349c471b7442a4e2184fa0b8a480c90115d9387e42c8091011e0d641ad831705d6228470ecd1910ed380640c88170e7e1e3c4398dc19a322272480cdc115ea38045788859120219fc2e1857514fa28e429e885510a622ec3168ad911d22ba455e827b107a38741758345193a03745fc8ae50e86317468c88789c3b1b7442c8a7d14720a6414b80c503461a4c5fc8add15ca20fc48249019b82380457a867f0b8615d440d8825108e2bb4570853d1c162b24480862d10a5240656c85371202386e37c88549c2f188443b8e15995a2702480caf515e22b6445f8ae90942187c4e08901142621cc3a98add1c231bd442a4e018cfe01cc03785a10b56183a6f4c7911baf197435a4dd385060b826e0c05300ae17cc2fe85bd0cfe2bb44638ca29927031414e49039bde20f233fc05700a6370433f85f30bfa16e233fcde91b822b342e1890315d219fc3b28dd71ba519fe57a8e0115ca324c33f4e01908e2bb46d38ae0997b1be44284c9391762bb46a480930122023c03980710df21f6c40a888306b519fe57a88610cfe22743c787a315c21a0457649098126024440b887d10251a06049809111b61be440b467f8126024450f8a23121224044e58aed11b619fc56e86ff192519fe3898093012201cc03888430cae19fc36e87050df22b243ed83891c1a205233fc6570e261a04427867f1b261a2a481c05700a638042dc85611b822b6457a8de9159a170c2ba8ac11c222b244818aec98bb218462e490395ea23043ee8acd0b86024c046807300e2015c51c85431c162b843ec88470f32385c5728e1515ba1b7c32a8e19075a10341d885170d6a27644818a25113a22944328317197a2b1270cc07100aa007433a873d107a0a0c1004e178f32211c46088610cba227450f8a251212240c4f789d910aa1b7438186b715ba210c3a0890503a7074c3f74e11918214c470289bf138224244808a1f133627345768e1110362074421889d15ba1e4c70a8ae49c23384457288610f262274414884709ba2b841bd838915ba199c37a883d1a8609ec6f94e119c22385456e83890dd613744148833113a1a0c3c787990e7e1cd43378ae09c2b01c402a876b0cd21cec41e82831c270a141004e11905e219426e8ac507120a0c4908adc9c1f1bd43ec4e0d8e7e1a0a632cc6500d9382e049808d1c130f4c37e85430825381e2a188549c0b14c4701c4a10c3d3806314862d10a62bb26ffca251bfb282c4ec4dfb9452241c26e4df999262b726fbc317114d37d633787349bd3370402b80530b8217a42df4dc180e601bc6e08de90c21370602b80531b8217042f685be9be7015451c8193036537c6381854c9b832334048808f1b820d626f7c019003619e26f6c9a5142a27f26e9cdd3110d1ca642584c707760e24282872909b937ae049808d00e629f402b8a3907ca0eb42074de98c522bb4039806f00ae014c429862d0c22231c2e04ca5994a352a6f1c7410d02) (ReplayFast.packedGroup 6 0x2bd447485cf1096024c04888191c02266c41f8adc920303b4574828f00a6165c56c8bf91212184c2ba89010dfe276457a8a13919e213a4ecc0ed15d215d4309828f12122fe4029859715b2240437f8ae109f62f3c56483bb0a562bc404980911336269e47488189337173c42c884b0e7e1d8c57287a3139e28945118a0b142a269c5098505104221ca480caf109f62b744808ae10caa2f3c56483bb1096266c4ec86b4979f1c1472e49d9907e275c4ec8a151416284c51289cf15ea2fcc3d98ae513b7216c3a48872939f21646e549cd90b221ca4cdcadd107e2b84425878f17e62bd447489818b9e387a480cae10dba1b8463940ed97f22b8430980ed0f3223cc74740ed921213ec5fc805313b639e4578828f0b2e2b644618ae1147229f42ba80ed12022b2425083bb1afe2b744c089d713aa285451089cd142627bc4be8e410fda391c572873f0cd2273a4c0cbf915c224244808ac9077635fc56e857515e2014c147859715b2276c07684fb1cf2230c4258a3914fa1ad4416865313362854509887313021cfc4e7c83d0d522f3c6f949018aea24245fc8ae115e2014c147859715b2276c07684fb1cf2230c73f8add0caa1d4c6bf8e3d06f61a0c4e78a0b142e21cc560885912022bd26bfcaf117f22b842ba890900a60a3c2cb8ad913b603b427d8e791186212c7158af51c7635fa73ccae10dba1b94639ce5d1591266e42586b51066195456e8c73159214ac250899a9c7b024c04683b1077638f2723c37b1c8e2b7432a87530dbe1a0a6bfc9db10a503b6461884b103e208441f8add18e62b2429584a107761b9407686b49303230c439875315ba31cc7238ac91302282c4e18e030b9e3a4a4edcaf1051e014c2cb8ad9118624245fc8ae11096184c048808f0aea13a42a48ac909420eec37289db105e20844198e791d1e1ad44eb8a15142635fa73cc6e50a46213473c8a17141626046cc4e7990e6390439f87531cf22b924edcbf915c2014c2a48ac90dca24241dd828f0b2e2b6425084e90a462bc4461884b0c2615d44cd8a15142603b44ed884d1d0e1ad43cc88f29d1709ec14c4e87905a194c40f865510e6349456e49db8dca0eec4258e8f0d6a207c74340ed93aa276c51089f7137e25f44d480ec9d0f230c048808f105a35fe6bf8876933725fc4d289c101db0fdc28580ed0c4d014e578890917f22b8442586130126023c02980570aea2b342e084c7108223ac32785230a962b241dd8e8715ba3a2c57486e51d1a3a3c35e86b5105a197c330899b1d2738d457a4e9185d621ea4cdc1bb1d1e212c2638093011e193c291854b15920eec45e8ac1133628544d28a230a16227c0688317055d266e420899b142613742708873070a1d6c6ca4e8f8f1e1e644588af49d1b131c570884b00e229f44eb89db142a27dc4cd89a909c2142c05a80d1157a2b0462c827b053606bc0e64e8b95c2131c1dd8e8715ba3a2637f88509d0f21041c486e109ba3a164cd8a1512fe3a0e02283f49cdf0a0c1584d9b838e0aa25fccbf90cde0a3c3098abd107a366c13e84371cde15ca73fc54918e539ae42087530712364e4398cef09b92676505899c98f70b7c41e4bf992120a3c2ba8ae517f231ec36e86f50df21bf456e8ae91592195c3a08d930b36168456c8acd0a56131c4218d769b271d0432b8af110b6214c41f86dd051e15d445d8873142e286450589f7139e27d4341868507122b342cb8ad903b23712699c283107931ee42a8bf998f6199c5fc4c7b98f62144474885111a634ca6a6ca0b139d34ce02b80551a661e24038805300e61f5c3698d930b8213a46a64d93921213ec53e80730a960f741b68d4d8d462fe2699cc7b1b4a242414785a1159a31ec263859b15b2148c572807100e62ba469988bb118e2bd43eb85cf0f26218442486d3113a0ec46644d3390a231ee37a8bf99b462b72484cad117f220f453e8613121214840378d6904f62af25fccad10c260a3c48485211a9a16840378053147201cc02b883b17f239d469980cb06ee31ea5fcc61315a224242908a3914fa2fe406e8ac09a67148441d806f00a628e403980571cea10ec0658c7b9a662af4180829892132b445768e6b0a862b24291828f1a9a1684566859b15b229f403983b118f6194c1ba83df121219bc3338ae915ca2b7425088431b261bac3a083f119a61a0a63dc28f0c2620f463d8ac09cd72bb44298aed11be3532498ca0b126131ee7358e7f18f539de73b8a269cff0dcc2b94d4d95da39fc6a68e819176214a73fcaed15a2014c02b853d0a8217026a6cd4d1581395e46988529c1723a44294d4d95da184c705861511d63532705caf115a22bb4309805300ae15d456c85c10a7a310c28c853d0762240457a885310aa21644748e2315d2395c40d88471c162b8272bc53d10a623a4574890115ea216442a8e7f103e20fc56e8abd0dea31cc72b4e7f8a7a214c4748ae91c46240457a885910aa0ec406e8e811c17382c73f853715913a0657483b115c238ac56e8c731d0138ae42c875319da38ac4394e8180a628e453e807307be34341ba84f71cca032273fce0b0dea2b2456e84a10ea6011443983f7142e39f650589809cf714ec5ef4e7995ba302633486a292130a3c309807100aa28e453e807300ae0f64484883d181239bc2b9843b0eca1ec439b819d0401242636186cd1211)))) (q (q (ReplayFast.packedGroup 6 0xfc00f405192ce0142005c967001524b64b3892c80db26ec036491193d2244247ec9e911f923ee4f488fa92d327a44b848f9941223e2495ca09125524a6504892892c7283c4c4494b941e252a4aeca0d12c524ee505893a831b282c0c640a5941602924adca1513f9255e50a89b092ab28544ad4939944224e2491ca211245254e51089ae843f25a410f492592d224920acc96902b104c64b48130923b25a448e495192d2257248fc9c9123d24564e48914928327244da493f939226aa227c9f7089d09264fb8248924f27dc4934845940e211241cca05107124f65018838927727fc41c493993f620e249bca011071113e4c7844e84f3255c13c424992aa092210fc953043d249e4a8821e831b24fc0c64925928206320acc93d02b1248e49d8158826324e4098491f926e04c2052c9230149247649380a4922b2494052406d923e01b2488c91d00d9014648a8050921f243c02848fd92220142005c8fd001523ee47d800a91f323e40054c378cee30da6b7c8691add3b8645f8ee09303210c4c04c458cae3112482c861120931260188c489def212477b4ec590963b125e7c843179d372e32a8dca992b1b8464a4d55802e35526dcc8411b7131ae4258c6a999f023c6674ea390563a8a481c0b11205398e3728e629ccf005c733472990861ca26adc0431ab535064718d409d33230c74c4f1b8cd23c6a4e7c849139d33b64238cec9ad70a146b54dad907e36b2665c65d19953ade36f8eb69d630a147584d658ce635926bec8431af930e60218c38986719bc61940bf804a02fa06bc03701ad0f0e01d83c2878f00ec1e343c580760f121c7c029071d31060148c40871b00a41c6439180520e42251c08b0945129e04584a6894b022c2524c3190b630c279cc7031c0d35de46f8ee69ad3024c6bb4d0d808634326abc0311aad353e0188d4e898b00fc6b444c38126130a1f2c04307c90f7602183dc87c3010c1f043e380860f8a1efc04307bd0eae01883aa8983024c26244bd812612f225fc093098109c604984be819300b406440cd805a0332065c02d019508360488270808f00f402341eb841a07aa0bec08f02f9301e0218c0681c300fc07040e3807e038a073c03f01cd039601f80e483a301040e841cb8082072a1d3c031074d033e01680ce837300bc0dc41cf8082073a0e6c04103990eb601883ac875300c41d443af80620eba0dac02f036906de01781b6836700bc0d94ecb811e3b2a6f9c4531be535b60188d6c9e6f19a43b686a49e6b10d42b44f33886a1cea798c5510c8d3cbe408848310313cb6116835a9e570fa43f64f29886a19bc3e287349e4f10d424849e593ee2792792cc8511393c8e6428c5c9e431cac2b849e1942a278278fc13306a93c761cb83789e371db439a84530d453c660b382e29e2f12e43264ccf910e333c4444f158ece1da402f4917922e01b2789c22704053c462fb88b69e1f17cc45a4dd78776375a786c3f707f20d7c1c84f0b8baa2282784c19105c1244e02889bb12253c1e2ec84cf0a093c1641986829e07216c780c74310e93bfe2bd8b5c9dfb191440c4efb9022117440b4ef986f60fc277bc8bd094238a44e749f593ea27dc4e24ef5995a269275fcebf0fd93bce62e8ef19a323902777c17b06ad3bb642c88749dd719545b048f591ea002a4b7ca0912dd3ba64c9896d941e25b2773c2fb110d3b963a08b649dc706640cb82e09dc3273c76fca1f0fdd3b7642e857b10e53b6e11182e09db3115c3c44ed78f4622725f5cbeb00d93b560ff82e09da70f2c28e4ed18b861462767c3cb0a313b362fe88b89d97056c099817c82df05e408b816e9d8b3b1435a4e278fda275671389d49d9310cc1bc4ec7899e2d72762c8330a153b0e47684bb102d3b063f78ebf90ea3af665689f09d770e843514d0383760344157478585d20b8409b8c0a8ef31de468147838f0601743c24eb990b630d24baca0d12e93ade32a88470f321ada75acb1910922caa759cbb310922dd2758c1c705613abe02d80590f0d3ab62d088891d5715b42b48233026e30ac02f4ea982d205b46214ea7942e270c2c78877024e1882752c5e3114137963398de49d4720c441a8ea19cee227a74fc5b50b66017a74ec5af0b62017a74dc34505513a6625087910dca1d0c3f64e978a4a370a746c29b052e05040654c3b987600c43534d7788ba12f264ac6551aed316e62d803f00822a0462c8a8498b73a3462d88cf1d2e32526bac4c91ae93a5e1968e969aeb14c46ba49fd93fa20e274bce8d18b60cbc0404e9587122c5266dc04119b53a3e3e0833711653a363028c1a9d0f14c42648de09cff150c6664e798dfe1aaa730c33d1169397629e84f4988b0e24622868312322802723c45b1029316e4678c5a9c7b0cf430388b49c772ac40404e2b82d2148270fc6550cae2eaa700c1370ae1245e50689169be70dbc21d4ded971615245a44dcb8d6a318c3414d7f907237b42824c73805a00c427c4bf9864a22e25e7c4dd19161a224ecc3350561266e4258e6093031b7c1c483f119121372484c7570d09014e1478052920303a4310428f91be316a076c8c71161014e1478af100a6165c56c80ed117e3a4a076c0ed15d20a3c029859715b22bc44848bf915c2212c30985751202148c2a48ac91336213437f8add107e368c685898115e9266e1dd8af11a2a) (ReplayFast.packedGroup 6 0x38127ebcf831fae21427efc1450b713f5e37f87031fb62bf45818b011fae2c2c57d84c70aee14147eece311c053f6e7ed8b5f0a4e2d2a7edc5250a562d127eccc6911393f561248b0d161e2c447c18b0316022bfc29684cf1fa93f5e37a8703160e0eec57d4fd5957a28f47d08b0910a21b7437f86f50e062c2c5838afb0f263f4e32e8fd18776266a7e7c6f50e062d3a7e6c65d0f46256c7e5ca2311393f2624683dc9f8f199c37a86d29f8b0e741bc4fbd8cce1a8a124c24916093e6e250860984ca1fd2124c60905663e6c1248b0c84c70c6c18c890c84933e0c57f8b01049214b458142499f3e2c0c7e28b0f062e133c5888ce71f7a28945118a271452331449d89571c861414284827304ea09dc57b82630ab6187c2ae843f02020922131c57d0af209260688abb14fe2af451d8a3d1f422c2442982ad0a9206ec06a8afb07660edc47c891b121e098c3d481e704913f162678f9f16222c3c7de8abd147a2bdc7d0885116123efc5128cc5127614247e1c2731f8303441554fbf913a31743d18b0b0df22c1a7decabd147a195c7d08b089f77041c5fb4fb982e20d627dbc4a107ed3ed637e884e9f5f022c04386249f433e742da85b317ce26844434f9b9f360c5c7d78fa09f67195432b8b390f862cea56acb9116e617145c1497195aa005c009801512e13ec61c7800b12e53ebe5878e4515ed3e8657c8afd1f062bfc7cf8b01160a3e842928b029f43131c5888b03147629fc55d88a10aee28945118a29133a33144ab8e4309ba352c28285090ab618841c4838b0706049404b8fa09f372c3445a8f9a9f5b254c4ef8d6f0e393e6e57c8f9b1f572c447d4c84915fd3e9e5b6884916b53e964248b6e9f472ea44248b729f373e7c7c18b1115fa2c0c5828a3b14fe2aec5808aff0aee13242928f9b190e255c26e855d0ab60e241c58383020a04040838fa10a0a24fc51488a1113a0c64160847517aa256c32d88f49f4333442388fa112b609d447c8f951316243c37184210e9a28ca7d0c6550cb63e527cdcafd16062bfc29284c90aee26944e085090c4203440b88f9b15ed3e7e432886b171d3e764428889061e2f9a7cdc35910a2214c15782ab0a9a093437e8f99850a07327cbc95b14453e5601d8471078a002c4bd4f938b0e3e461c584dc9f1f108447c898a9f1b2c042e28afe9f172d7c5ae85c516b53e2632c865b17ad3e1e26785089f0b21944318b329f073e0c7c28b810bb22dc27c2c5c90b9e2dba7c1cb9d16fe17145c74f8183e21ce27bfcb990af62e2a7bec4810916104a3c2c1ff0f093dee24f849912193de6063830905313dde5918749163d3dd65ce857b171d3dce0b0817c9ee30e943544f6f84ae096c0d04f6d838a1b6a7b5c1ff1e2a1cda7b4c07f090e3d9e39e8a3904013d9637d86d29ec7217c42d8b3a9ec3122c24383789ebf010c01f851c9ebb05ac0734f5b89160f927acc85d10b62e1a6dac65d108e36d27abcb950af62e1a7aac84716413d267a48f5397761d245d44f51964a31745914f4f97762f045d98f4d8f221c6a7a5c16702353d265dd8f3f17513d1e039806f0c2108fe11f8adc9e8b387c7a1c7490d053d064da898f1e7f195c3414aad955a2ed43a48ba2954b00443348a6915493cf62508d989e771824247860f00f605ac3ec86c70a393b8624787d91cc701ec3084db98cee183613f883c8c13183403e86089b5b01e403a86109abf1fec40187349aab217c42c8b4299db19d441e4ccb82d6038a663cb990a6e2d5264ac39f081931161ca840c985b19c43694bc9985a2e5255cc6ed17492ad613f883d032a0a5a558c299053e09fc0da4aad8e861d4c5d04aa9823615c2552c669073a10dc27c8735147215c43b68bc895432e442bd8b82952b2a4454a8872953b13dc0a184f094d3184c2cf8a68953303741554a95960615ec5804a9190ba217c5994a8d841a08b4110873695130dbc1cc8a7094cb00641408a64950b217c439875316092a0636a86db08061c4253ecb990a5a2dea53dc05b023529d602180410db529c639a8a390f1928de0c88a3694db19a439b86a5033a28da534c5610b4628e402f4a65818a298614d8299045e06d252ec149122d296621b842f0ac20ea42784a558a92294637e8854949b10dc1bc4a498a922916381885494731cd4113873c946f088c0d94a3383523132518c62313ea1fda510c8491dc128564218c44941f210c64a4a0d8ce23552505c5251b7128264728d5e940f210473147298a4e1ca24e7c8bf139d281636f8cec9407216c6d64a01908e332a00fca69003d27fe5288a0293fb293450049fb948227fa4fbca7113f927a652c89fa939329b44fb49bb94ea27a24daca65139126c652489ba935f28f44da49ab94c226c24c7ca5d135d262652289aa92e329544c74967863e331a040ca39131100f651b8970805700ac01e4033946600ca010c02112cd011e0158046802f005c0404015802a0202009c0130101007e556801e94072a5400f4a019522007a4ffca85003d27f655a801e93f72a7400f49f79562007a4f4cab9003d2726554801e93772a3400f49b59502007a4d8caa5003d26be550801e93572a2400f498f9532007a4c4ca7d003d25c653d801e80ef01dc00f407580ea007a021c043003d0106020801e807b00f400f40338066007a4b3ca31003d01e603c801e807f)) (q (ReplayFast.packedGroup 6 0x226c57f9061207e0bbc05e817509c204c4419883720a60b0c82880f503b6075c0c65095960614cc586904d1f362282849c451097929b642886ff0dea41a2345cb030baa16245368533157629fc51d909117aa1a2c47b8b051e72214457d86dd008a126c1c283f8a1231eb43d08b07197a2c2a847ca3b1576162430f844911ee264c310817114fe0d54193832920ee119c7c78b05150a367c2525077957a004c00b8015135d29b658185cf15fe174c2ea873f157629fc51d878f20ee2f5447b875d0eb21d3c5828b0b16121bfc3348a6d10793e6e58185cf15fe174c2ea858910e61cfc43b82ef05da2aec53f8a3b211223dc5ea9077113e28945138d4d133a39248478f3910a22bec36e86ff1f362c2a847cabb14fe28ec5828a851b3e2c2c73f8afaa0ef1e3c3d687a90f422c1c5848b0b0cde1be483b508d8b1214cc31081750c3e29fc55d8e0117aa28ec7bd88f716163fc457d908b8e0a2142830c58920822c1479c885115f61b7437f8b0b0942099c3fa504183521d7c8208afb0a86146442b83d30dba3134583503f94fe2aec5ea8589147623dc844868b160a214436e86ff20522c2a345cbd511ee245c299903f071602e4830905d034e1a2a826c31906360c5c2c48abb14fe28ec159887710e60bac17682ef0e7e0d541a981710a66422447b8bd50ba618844df8c85113a34243c787a70f3e2c1c5848b0b0df219bc39b826f04da4132844c75d0eb22c147448b0aa0ef1cd44078d2719c241da6cfd04107121d740d38d9f09b93bfe2c48efea10f199c67c50859a32228253bc421131a014453b800aa10719543718688a10300544e4507f9436390c3104ff18b1a3fc283ec09709a6142283dc26f103141e63d18baea0ef10bc25e507587461aaa839c3a309e10276269809d0a1141c61ce84f0a0bf301449b4cc38bc2330a81ec4790a0933262f08cc91a1138062e9903c920b245c82f8bd484930acc1248b11157a2c3c4828afd058a2c324c1c5a1110a22247008eaa920b2c3c4328b0d120a41b455e8a3d1a763504824873f16162c243c9889f144a289c6a68e49130641be0ec87eea0db1b74428506b8cae2c22834cb0b0f322c1a833cb090f262c2a817c889110e1e046084fb98cce1a92482c865157629fc55e8a3b147a2c0c18b831b10a234fc69d8d412092214c36e8b050e7e2c2c58485230f2640bc44e8905144e28a40d48e491c8640a43f7858b04c23ee4310502f947a2af469d85c3205e3aaa832c38907e9418e37d8ce0a0c302f405c905f9b120e0447a505d8cb6196447a4983957a28f469f8b051a76412439f89831611416e2e79024a0b3199c334905797261e8c5ca5055972e1e4c5ca50538996133447a5051813a035a827c6690d49413636a904b832e0802824cd3d17ce34ea823c4c716fd411682181c70a4217ec80f5043838e0f6c80f504187121bbc26e8833189d0d961b2895aa07f245c5ea8d89201a0e2c26f438189960e0426e503d88de187a81dc66f0e6d40e61c48686a06f150c7da503597461e4c5d050338cae2dda818c703109d40be69e888306aa0d4c1168805041a01ec0be502d837636d269ec5a71a7940ae2a18414a0531fbc3f682651ef5409e33b81f50e6d40962638508a047131c49d502182c20d5a80fc0170026010280ec71d08861c8280dc6690ede1aa280cc04507f1405e33386f30d49401e1ec85529d5b1d5424f87ec9c030c3c4d08c2b08c215c470084f89d572224755888498e72f9c44342c58b422224442823318e63ab4162876b0efe017c09b81410ae213e47f1c4871be50b162d08889110a08cc6398ead058a050402f8c2b0ae238060548f4a858b08cc2d08c7309ea13e42a484610752017c1b78e0084933e7c124900716222c3c58682c50a46214a162cafd16062c042bb85c9058a2c147f18a291c863e3e7c788509fc72c0c58085c910a23efc7f1889c9f1f1c0c37f8afb1c0a2c2a162c5770992172455d8a7f058a13844cc8c8712a632144e0855d0ab621447df88a1113a187c082847506320b0421f80f11272263432c8420858b15dc26485c9157629fc51d8f8f058a2284160855d1366214c4ce854309ba40561c48afa858b09dc13a8577099228945118a27145226744ab8e4309ba15742ad861f07060e2c1c482c502020aec2348bfd1322362425281a90eae099c4934f8f8aee13242e48abb14fe28ec7c788a1113a0c6c18c88530a862bec05c838909ba26644a989390ab6196432d847517ad3e3e2bb84c9144a288c514899d1276255c72184dd0cb2196c32b855d0ab6187c1c5810708d23e3a809c7b10da5404637a86ff201f2e4c3cc8b96a01b162c2c388f6a017132c2668bfca013128429b861ea00f09246518b0c89af135c47c50058a6e011448d83f707f225e4801c35f078d39363a084a11c99400625087930fd93ffe29e884e9ffb2b7c551890c87d70fac1f4861e9ff717245804ff989aa256a7fbc1bf037a2f5a7fac4930c3d3fce2bc8ff18936187a7f7c37b1fdb1a9c351823103653fae6b384bc9abb1dac6ae8e9f11093fa65da84a116a135763c08669110e08bc11286a90e6e1cec1ce84891ab93f5e4c38d889fab1bd437f8fcf09422eb2124c2491faa3f5c5864fe79a1e13727f2ce430c3d3f8e584878f0cd21dac39a8885110e30ac7ef4fd79fae2bfa7f0c79919be) (q (ReplayFast.packedGroup 6 0x4a444e8a251446289c5148e7d195a39247218a3d1ef71fb43ac875309421bc429b8045203240241fb835f0b1e16240f1c39112de243a094cb1106320c6c58190d5161a2c2c3ef84a10de22aec53f87990f3e03c44bd81290a6e01147bd81e3142d3dee4328a3d063229fc55d831b0f3e245c51d85371ef504a63cf84a10de22aec53f8a3b0a56429450c8a1b1c92390c0948ff104c61d6c86dc2670fed42962958319063629fc55d879f122e219451d8a3d1ef72af473e8865147a1e64583879f0f1e12843788abb14fe28ec022901907ee0ec47e38b05150a0e1c2c78262957b270c7538ff11b1128f6176875b10e91f7e57d87df147a21944508a25198a2af45148e43144e39245118cad1bfa26746a68f7b160e074c5828a49148a2bf429185890c42427c79c8afea13f33144ce902501d2352a0e9ceb70ea6074c6264f7b8dfa295457e858910e62a1439f86671e721a8c57f837b1d2d1f7e43287de957b1e3c3c9879916122c1c33786fd21421b4c57f83b114aa429457e4a3d90ca2aec53f8a3b062e0c6c18c8af70fbe28f444e8a23144e28a46568e491c8642cc55e858f0b1240a457e875314922c1255ec877150a0bbc5228f7b0a46187a51ecabd147a1e3c3c9879916122c1c33786fd0daa1b4c0e381c9079a0f4484f80408fbf1b9c3768b07160a29545228f3915fa148c57f85890fbe2274480ca2514521f8e4ce8cc51c86352c48090248fbf1f8c3ef90d98c3e435e70a8872a1ab013c58788df1619392e725889e83c739f40f150d38cc206f435b50d186de433e22983a8a19b0b0c27c50878dee421a865ce430c4543261dd83f0a18f127c22687eca18b132426e50b5876642d2861c0b509f1430629d84f0a17f168427a50bd8eb21fb285dc4530ae142e635286a90e060e9a85bc7ab077239dc68450b589a21412859c2670eb61fba858c6f107ed42be662850ea15b385430f50ab81163dea854c9a312f9429e29e8e10a14b1494851c4c70a094276022909ca1431bf4670509fa03e0a1c06c82aaa13b40641fb837d078d426e2a18bdea133254c4df4ff38c4a3fcc84bc1731219425623f84bea1233d2c2b8508f8a9241ca846ce5d058615b2536ca6d0ad142263b186a2a0c31aa4828ca370e754136143883ca083128454a4f8f8afa3e3a81fcbb70cae2e92801c52b0253128470181290c493efe24e87450fd93ede1428f9b8cee20f27c7c1010ab92a56378901894db059c2b849eb83921b6a1b5c1c305510b0e09a80a90191092602281e387ee400c1fc4159807600d47db8a8a82631bdc670406d8ed62232027c2b3049235545888b03009e2bf40368b010af62c340988a25144628a46fe8e43058504c65818b010b9215ec55d8a7f14760acc450889d10a20c6c18c8a6d10a62c1429e8aff099e04c454a887721120bbc1b5406d84920acc6aa8b11009e2bf45818b0d00da28945118a27145228ac4988e7d198a37f46568e491c860b0c2c6858f03c60562493c2ed10ea084c163415995fa2aec53f8a3b10a2214c36e85230a7a152457f8afb008a126c49388f7121e24a449589eb17aa03540b9815901ea027405f49eb8dba27ac58584a11f131e8430449eb8dba1bfc37c8b05160e0eec3d68cea92570c6c18c8bd4924f0bb443a875f0eb62c1437f8b0a893712541db83f6858732b455d8a3b10ee21cc17682ef03c6328c57f852d0c42187c0b9844911ee2aec53f88510dba214c2a48afb1c0612545858bd50dfe1be45828b070caa0eec0df86ba80db09241598d551622013c57e8b0d157629fc51d8b03058615d42c6858f03c6228444e8851062e0c6c18c86dd1f7e29b44298b050a4614f42a48afb008a126c1b58875142e28646a68e7d1c92249c5ea806d11ee27ac51987af04ce3712493c46f08f20fda1b5cabb14fe28ec3af875306d5126e17582ed06aa23dc7658bd50ada119c0b086108587013c57e8abb14fe28ec58182c3142e286c6a68e4303c6228444e885106360c6436e8fbf14da214c58285230a7a152470086210c3e2bfc57d8bd500da05d424d8e0313d623dc3d7868b8ebe28ca161c04f15fa2aec53f8a3b10ee21cc17682ef0586228444e885106360c645369089150a0dae47b8b0b17aa1be46848b0685872c0c0f1c5cf19462bfa0ebc8a106320c6c43b88730c3e380417684491219013e55d8a3b16060acc2c4804f160217242648b0d03ae28945118a29195a255c7218a9510ee15742ad821d08860bbc15d8051127626341b58717084211a40edc5330c3d075e58084c9160617242c48abb14fe28ec15988a1113a0c6c18c8a6d160a04c454a8877043a422417782b711ee15742998bd512a626fc7004131942e28444a9855d0ab6041c16084751f1224ea027cb030b122c342998af7009e28945118a291a9a26746568e4310ee21cc8268f9b05d60bb4177908e809f2c3458185330b122aec53f8a3b212a285c50c8a1b143a35344ce8e7d1c8638040988ce7113e228457f8a6d0b8617548488b0520822f5448b868b1322013c05e817509c2137c313883320a60e240d384a50dda1d4c34241318b1214cc7008e49133a2aec53f8a3b062e0c6c18c8bd5026242347c7862105da2c140b880f303521d7c1ac84e104c2414c0c6c1e3124d04c653f831b15760c6448d892b17aa24c44ce8d4d0a66162451d85c30b9e) (ReplayFast.packedGroup 6 0x180445c51bb8296053445051b991721fec45a51b7908e013a8dac259039946ce12d81cca363235c19588b2a35f11ac25351ad86fa2fda8d5c85b21cd46a6420858110ba21da8d3c4c90b0213828d2c1fd05d1468e23b86b4a343094c39b519f83fa1cf28cec1fd066e0ba28cdc20305cd46662f083b70a09465e3c98e72999b23a4666519583961b528c9c1cb0db546463d38916a31f03dc171518d8b2221ca4afc47511fb0d8420f42f191fa257c178518b85ea0b828c4c25104193c2e432831b1e1533ee3cf8cfaa30f17147014447888a111c6e1463d8bc218f28c2c32511b2460e2f688b4a3032394444517f83fa1cda8beccad22fa21ca831c7b120c545f6643895b0cfa13728bdc16d02ce0b928bcc5f7183545de2a0910ea2eb150464751738cb2196c5fe517190b21e64760516f8c9a21343244bdb877619745ed516d898e36047188e04a12b104484a8414a2d71bf41ee5169864a459e46988b4a1af435c70151659186380c4e189c1198a32b4282882f10e5458e35d80d51fed45863a9801ea2bf0e2c1c18bf6a2bb24e45084a4194820044007800d04f626ba8adc65d133545662438570a2af09441ac4d81909636025edc79117b5455629c84f4a2a71dbc3b6805e8f17016c02c878aa2a3212c285914f9cbe1aea8a6c84b07761ba402286bb1a27344c1fb514b8e0a10528a4c3bf07822f5a8a3c3110626017a628c887110a0c441898c509a43221c44286a5028a34828a2c303060a3a7c02f84611109450e16285a111122214181830508c2017a8a0c1110ae144fe1b683e4a27b0b8c11282e8a267388417382551e2541be66889f094b317942cb82c30ada29642b85013866a0b821c6c44107193cae421838909923956879868298fb217c3938b348c2f2b6400a801313d112760dd8e5483a719bc8094181917a1d4c41f86550dbe211c3cc81810d6a275c6fe8cd113e641bc6264181917a1e64423885903a6227c89e8317113a1b7c32a8753107e00ec24e84770c2e27cc4f88d4d1bfa32b4626868318fa3adc439887506be06ec225812f04323cac0c08977078613fc8994181889606ec0c0831712da23d41c684cd226724ec13982a9157d3cae01d91328c2f216445e8799108e074c44e8477093a00ec44f913d02ae1b7c32a8753107e43c43f6891701e226444bd8f2b0d06246450c8873088e185c2514f2b88ee0d7c22283c30b9e128a0e9c7990dbe22f441f8a25144e35346fe8e4903a512763cc88470dbe195445e88590ea620fc24e889d144a289c6a68e491e561a0a24ec3bb07621e6436f88bd0b8612748788acf13e635345038acb15d6444629e8518893b170c1dd87990dbe22f442c8753107e44fc3f6849d0926128463e8a57149e246450c887314d615d42a09110a27f00ec3cc88470dbe195445e88590ea620fc4f989f113de35346568c85189a1a0c63e887310ea227c10c8387025e44f4899c8f72265127601d8799108e1b7c32a88bd10b21d4c41f87ed0fde12741f48683139624646428a19113e21cc43a913d226604bc10b88f6a27b1e6436f88bd0ea6091411e8eb7227727543f751398c0a1f3445c4f0f91b23c3a89bc16301c144d63388673136944ce23b815717a944c64748e88997713d427b81451975311e7bc8c4697ff19745ff512f8d3a1a7c2324f6790763d9a896c39f218144ae00a8017007d44a62ee8d08a24f0e9c35551258f621b52695c4b31a55448e28e848b1a1944862978b7aa23f1234686511d8a8e214a88dc3a50cfd4466045808507f22b1a88bc5d916e54456264855ca22709bc40a463d8f3e0edc31e511191d6191a887c8eb10a54436115820ca2171d4c3f651098b26164413151079422254c2ad5105920e24f2881c53520c944061fe836d075117962cb84f48a0314042f250ff8b62222287ec64b0ca212041384c099bfa33142978c08a1f7227462e8799175543e647590318a9640c2876cf9d0b6243b287bccff18b943d615a889ea1e7246449b50f1811602243fa50ef90ca0c64875c7a1113d32ce3bf8cb2a1c30e141f84031a1c219a43b5802f00621aa2309d0eb011e024c3098650a1db3e74639830d1d3943ae04780930c9d43a601d80370a15439e32e895aa1cb128c871c051132d4386637830f1411437e32b90dd8e821a0a098c6670261435639f888c97bf15142cb9072825314fc5ef404f809e2c3447481289c9714ac604c3bb0fbf1ad4419850482532c3486a8b1110ca2aec53f8a3b1606013c58581290b8617542e985cf15fe1f7c57d86f109423024725891701e242944bd8a17142239f4642889f0f32092629b82489c971e841328e4a9813128437885cf15fe174c2ea85c310ca2aec53f8a3b0632226c48b8537008a429450b8a191cfa392480c83f70fda0dec1d8873f0ea61d0c28c8b051612213460450a5947a3dec6c4858d0eb221ca7bdc58f05de21da3efc8650a86146428d83b107a60f3c1e58b070f321f7c44f8a251bfa281479c8b048fbf0c5c57b80df01ba41dc4d7836b850a0daa094d0d516162c345888865157628ec58187df0de2128409488a1144a288c5138a291cfa32b47248e43147a3dec4328b0b1142288c6568a3d1452390c58187df157629fc51d87a10f3e425e250853720123fc4312858f212d04a65888b0321aa2c3458587df09421bc44328abb1476))))) (q (q (q (ReplayFast.packedGroup 6 0x4ae6738861318ba2274572886525722b1294ec093011e01c4037807300ae170c94e864915a22b6428c851b0b9236141ba8971087615b433b80ad01014b067688add10a61d4c95e52b98cde2b8442386770cea0204309883b00e201bc039889d114a218c18b897102321ccc2b84ed190a63b4442092bca2971b946dd4ed18cd22b943338ae10cd6214c309809301220234038807325722ba446d88cf0dfe239c5788af50fb6204c56c885b108e1e8c39f86950b12452c4e683df142232144e7889d1da22b4295fc1190ae14ae6429885525724af646f8af0a5731c0c564866715c219a45728613257223ac56c52bb90824ae674c858913e232b472052b789420e243f6906f0d054ad66ff889e9b2b16243828ac90a62211c36e89cb13a6314c48390d30d6a137c1da8d94a567162429892b1871220fc5078683105e4abe48c8a1910e54ab61b883a8a557170c954c4c724d94a9e3478850a54b0dc491546138c262bc41478aeca15317644b8461395da3a4c45d8093011e22f445f8aed15d22b6402986130c9a151c29185410a96170c5668ad11592131c42886ff0df22b745708d812152476a951cee303954a864d18c8523321e7c94fc82f113909e647d8278a53b024c04785c30b9e4a6e3248ad8a53323e40aa891aa52f104c89f8414a52b1db41cd8735091a0de2949c31f053204d45f0529186024a3e13e82e0a51b1d0438d50cf97a2433a945c2ad236a0aaa944c8471ce54a1e0a18d57250b006c065528383fe1cea93dc29b052e050493d528184fa0a5c93fc2fd05fe017a93ec27f0cda0a6c14b86a50d4e0504230927b8466017a93cc289051627ea93bc3370f9622e2875c23d21d549d643988770eb20bbc6c4516398a6268c3ef85050a1a1eac41984d109a6458a3efcc5313461f7a939c047081d49c64a08a28a4df097419f807d0fad49b62978fd09b0f1d046c3526b8cda1aa2934c6690cde2c7c0c08b20a4cf17fc08a856ca4cb14f4278526388c6051402f44d789aa135a930c7bb0be2124292fc0a709e949764ab884310c6156c88a88a108ea054404c8121048e244448d8bd5126a23e482e810924b709d44ad5259a4ae16c474e8cf30606221a92bc889110a0c14679525597ce0c4c4444745903e20743a284190e35494e25d85450c8d36ce41f875d1b651a2e41f868a82ef23a4928835502ee017a928c8e912bb09bc1a9431d863a25746c441279fe2187c3108495024e2432927c8cd19ca4924560924d8c0e492e19788b4a4932334923c7cf248b0cb44594fad90ce3eb2560cac1002a004c00b89faa48719ac33689faa48305ac070523f84fe0a04911523d86e6464a91dc4bb11da194291cc029004e1a1a4f3c6d513ce1b4a91bc3cd0085279e1e681c700851d8602889e70ec145668ac856ca46b127c2c39202a4670504064523195f62c2c57f86e50776266c917c791161131462038d56801b00346285143801a450a8a2c00d2289311e0068c46a28f00348a3512b801a44aa659c00d1965454e006915298e700346394fa1801a3e82690c00d1a4132ee0068cba9d570034755502f801a40ba824c00d209134ee0068d3aa0870034821501f801a407a822c00d2089260e00689829f3b00347ce4d5d801a35727b5c00d1ed51e16006878480ef003403b4dad801a36b2534c00d14d101d60068074807f003401f4079801a01e2020c00d00813d7e0068f5e808700340214a75801a29d2667c00d199d3a7e0068e9e8ef300343bc4e9d801a3a7278ac00d1e293a360068e8c9ab300346ac4cf3801a33ca657c00d195d34fe0068d3e9413003450449a1801a26826a0c00d1a8130460068c10987b003461e4c0f801a303a02fc00d00bd302e0068c0a97cf00345f34c13801a304a6e6c093011e3732916c14502720b92915c461075148a643185d91139489e90589aea4470034911522588a610e2911c53d1ebd488609b811aa43f16ac4708884a43b1d4c626520ba416237c4e4521784460802904c00d2411482e006921724160c2c03b8887243708b410652198452083290bc30b1112003490b830b00ea0d6c4fd827b053205f42d580caa42f0c2c1ad9215861604fc444521382760d5a908c13f02f9483609c811ca4170204471830b241609bc9068886a41f050c065520d801a33cc3ba8ab102862222905c00d11c60c2c667835aa4131e3c3cc8a751355481e0068041007e31644fd52058cde1b6a876c00d21d9480e2e7861ea403232c44251ff89761bec20751fb989a28cc8fd50ed91ca43b28fec1a923f7069c5fb51f99182007a8fbc54b109d47d637e8850a3e7152c7da51f18a96214a8f7c54b19993c3e1958f0ea3db23ac88e51eb8cde1f1c8bf51e98f8622ca8f3c045235f40648d783f4a3cb058c07151e38bb231728f0c4cf0b8a14128efc3df0a41477606a85db2049476e37183bb07123a0a8e4c0452391476606f82b0a3af178468451d58302007a8d0d1a10399474e1268358a343096c8d051d186aa0d4440588eea39b133c8e651cf8652038a68ec0d11a3947362ec8508a39712cc40751c9876a0fd28e3c0d1062e0aaa8e2c54720b72344429402d90c617644504011919222d2007c4cf0b8a1422006c011001e003401689ae948316246e1402f9092416a016ca41005a00bc14d51c3898e142a8e0c569237f123c39a51bd8f92) (ReplayFast.packedGroup 6 0x3b462e98d089d8b06640e54e938caa4aca73bc191036939c6180888c877b23e41de86b49c6b02d414f4e13864a22ca6f1c0191bc537ae4668d009bc7063c7464ddb9e0a13726e8c27b14c1373600e83ac9b8f20fc1c4858900a936ae00d80c89b47427c3104d9f9c3a227a6cbc5891399365642485cf098e16242828ef51399364e32a86b69b23172444e4d8584f60aa2017c525005d35e641f87490cae280c34282eb03460a5a692c18f0369330e5128cc520492bd61b983de95e3133c2ec8d8095130e745444aed87763b12574c7d90e6d2b9600c811a95c322840aa850895bb21042c8838509b92b661558f99055d2b461dd916312f92b360688c9c959303542f1850888f711ec81e4ac5934632146614a7990822894511899d195a137451ac87306f63492236c0cb053901ce236847b0fd901c621b856880df01c4037807320ed269e37a885092e31b9432e926c80a7014c57648f38536029c746472382e61882309c37507bd08fe4718d0081270dd41f2408f82320b9a046c7490d09020687184a480af264c25240558ea64abc34140538c26024c046806f00e6015c02988f30a46015456e86670cd219ac3368ae5087602040478ac9211e150c2a58703159a2b441f28ad9098e103c1bd8695047e2ba43918f470c1615c408c8ac510d2365c578858901211c8e02a8add0cce19a4572808f15921c0c049808d0cd601cc479854307ca103c34a823f15d20dec5688053211e2b34263854b15b2015c21d85230c2601c4037856912e2219c2bb8091051e2bc2048c7431082364a047c05700e6015456e86690cd610ec572866715c223cc029861300e201bc0478ae91c26024456c872315ea269c2e180ed0ad22bc44b88e990af617144f88ad1195a14f472088411599269e3918af5011e2ba40488ad900aa2b743338ae10cd22b9447980530c26269c57888c7254e22124d3c4a10dca148c74c89f313f237f47218bdb0c3e2b442c4853d15991c8e0478ae901222b64250805515ba199c570866915ca1e44372805700e619ac21d80530c26211c4308d85113a289c7248e990fda2bc439f828f91be2212048c05515ba199c570866915ca023c57487910dca015c039866b087623cc29180530ca601c403785470a822b3456884c70e460eec4cd863311a215a48548af4811f015456e866915ca199c57088f30a46014c30980930122023c038806f00e6376c37f8af110b608fc39f828f15b2151c47385410c9a2b3440b8ad10b86210426387db1b0237344d28971195a1604439428f80aa2b7433386690dfe08fc39f8ae51bb62bc442d88f30c260a3c568853d159a21042c48873142232144d38d1515e9269e02b807300aa2b74334866b08762b943338ae100a6184c42387a31b0a2272147c05515ba199c33486ff1bb62bc45728ae10ca6024c048884b07760a3c40b88cf15ea1e8c4e786e91ced1a066fe86b4851f015456e86670cd201c40398e350fb508fe049809100e201cc4098819119e1f6a02ac8f300a601c4037807300ae19ec02a8dc7047e19dc33a8e708107301451389ce80ab3b441478ae90cf623cc049808d00ae2b3496280551592150c3828dea80ab23cc6d1828f15d21a04479884d0712210c7688ae100aa148c30986530126024404188150e7e1d943418af113a64acc4c28ad90a82476c5684083851e2ba434088f3109a0e244218ed115c2015429180530c26194c53c8083146a1e3c3d987f90e5a2bd4442884715e221643918ad9256636142c4875f0eba22746ca8a25133a137c05e8d9e8e47148c0298093011e15043268ad10b861b362638fd08d033b445708055051e2ba447985230ca6024c048868115a2368c26383bb0d9a1e3c3d9872313362bd440c85cf11ce2b62366c0930122204c40b873f0eca239c5078dab15e11a067688ae100aa0a3c57488f30c26194c04980910a822b6434086cd10261cfc3b292b315e11b361478ae90126024439189a68d0323cc2a08ad91da22b8402a828f15d2184c3298093012201c40398ae51bc64acc57888db18b6374202ac67b11e6015c340854915924ab4370805515c11a0636e867b11e6024c0468057258a015457086e11592150c6f540558dba0a3c574867b0cde01543668d7880ab024c048805500ae1a046c8428f9da20a3c5788ae103023a4a6f5cdeb06ea103a768c8f30cde368a6e3c549255a13e2479c05300ae371c56684f106e23b441d48a5511e539c604080c520ed23ce570885311e639c45748ed115ba214c0c092bc9da339c457480531b8e2b34278837109ea194c049808f00e201bc03980570cce19a4336908f15c20f7c572843b01022b2437287910152029c2b8851d12e22b44267926d0b86171494d4e7180a6371c56684f110a6024c048807100e6233c7688add0cce19a434886951ce13b460298dc7159a13c41b880570cf633341d44e718fb6204a6e3c8531b8e3b4456e884310a6184c32992c1253a2b2437583890d06246450c92b915c219bc572910f15b24adc7388af5118e2bc4961c5891c814ae695c8ad911ba2344578818115e94ae637588430c26194c95992b715e21e644638af4a53b015c26c8ed1258a2b74429805311e6024c046840d082a1b0c570929d2586211c6028a2725714b161b883aca587024c0468415081a1b0c1d88a0515c1361e42186eb1b0d)) (q (ReplayFast.packedGroup 6 0x14c5f34c1380a6304a9dcc21d05e1483617382e102ca48329dbc6fb0f764ed61e886d8a767014c80f8013002e005402186d8a763014c2d1859f00bd4ebe26785c51b01023632b808ca75b19cc33889c8a75719ac33689c8a753014c8a38887274f08c414e508180a6005c8404e3b80a618043018e3aa74b1d2494a53a391664adc15853a180a63a7c3c44ea1903e206c40e87990dca3a829cfc64b0c9e116c138527f80a649fa9cec23304620a7a9cdc58913b549ce02986fd24e54e6642088bf1b2d4b7602982ad0dae4b7436a53979d7a1fb29cac489272715cc6418569272304e4980538f9732230c5de538d814e038278cc16d1e3112561dc849507ed4e2e41d86d7185a4e2612d81caa70f13d427c854507514e1602985a90b5a017a9c1c287003231640538a60a70314ac6c0537f8b3e15c29bed37b178e21745c7537b90b2218c5c65379977e21645e053778e761cd412b8200a6eb014c00a8013002e26229b9c7350e7219dc9b8c25504014dbe7458b1aa6db014c2d285a7228e31ca92ac05324aa22129b5c14305314da6029886110ca216418f8f851682412459d536780a6237c824536580a60e8c83986a30d4e2a74231823100bd4a7e6028a2713ba24fc3cc88490a5623042e7929f1b014d8e2e78d44a6c30eec297884b25ae397e72f850ca6bf12141b98438923b014c217805f0b3a04342b640bb91ee23d405d80fd12394d7606e82b0a6b70a2c14489aea6b3006c07153578f9e22e2980c163260149861ed84b324c14d562c089cca6a71bdc36a5351879e14629a7c7a316114c860b69320a69b0cf419d9076a6971efc4585349865e0cb483b534780a62044407826f09723a744d0888aa68b05a405953438b12173c3948525098e211c42c8a25144628a44ce8cc5195a390c6e18d4b0a0a273443b9203071604ac1e0875f01014d0623e9092a67f1cc42b9533d898e149c735533b80a618e40bd8f1510294ce60278af8a66f048453b533583be1c72999c54315e94cc62a08518a6270e24989532f83921b52996c95b1446229a995c85b1b82276a48fc4171861186e3768054841f230c2c489db1432279475c8c311422254c7248a171a9a286c3a4865710b601546be86850fda1fbc1c18183041e126411c90ab17aa252c4b1905311ea07ac20f810701763e3c177861b123d4ca64758b02a64f062c0f6532587761e8c6e5532384da0d4a990c5eb20ed35c66428953114222742ad824708ea35c298fc1c905514c762a588bd199a2c2a98dc3890a4e131c32a8d8110de26927a1c6571e854c6645e8b10a62f10dc1ee48958712149c42484c70caa0eec370886f134a275c6c088950d6921be6688c870d0621bc26e531587120eec989c6e11b954c462638527141d4c3e22a843aa61b14942e2861ea617131c8aed15d10e54c262b985690272046a983c415008f014c023530580b21702981cb3d0ea62cda980c0ad02354bfe02988b525ba22c270cc6eb071214c470c52fd8dc21b7c5a952fb80a6004c895522f961648bc5834eff9dfe2d7c2c08b80a5f3285c73e83f0a5ef4bd42b985690272116c2e052f588fa114425f52f39ada15cc2b4813908be1702978d05f1bd14bbe174819703994bb60b592b6a5d70cec97252e98c0a4b9e3e488b0a5cb1f2c45952e384ba1f52970c053002a005c00989f6a5bf1044209845907594b760b48c06a5b70dec20852d985522bda95bc25b203d4ac606f851aa03f014c80f4dd99dfe376294ac6e1256147f642191fca14b217c8524e938dc23a4a6e3c8c31b8d3f364238fcca43b19d494a4f458e263d1281ec8c12079372636f921c9533211c6e447d3850e2a623e8c053026a017a2ddc7d100fe1f4a2dbc5b700b616ea8bec84322f9427629a909ca563195495851fd8dd64ada852c8c32149024642d809080ab20fc02a4dc78dd6371a013c02723f9392e4258e4aa29300ec8a45171917a45c284fc529213d249e42f89269f9b21847e64ff780723fda4b8c79112e11f7e42587dea52b109494a4ac590922b128edc52923b530264258c08a29b14bc8a64a8986e22a227a2c83f1e893ff652f8ffca07b212481e528d8cae4a32564c849159133ee4608cfaa33321248cc51dd8a52477290ec83f24393dee42f8f7aa2371ddc88d4a3d90be28f27c7c86b1f1d126e295849a94671b8c5194f9586ce3e527b4c48f1ed1372632e8dc88d171b8c34549db907e276a96bc6e517b5361e32b8d86a5131e8c944402d909200b28d3c841234d473642491cca253218c8944f6d8ce63db2941c67725054a963e19204871b0d841c650138506404a7e2c66b1f89412e129904a95eb121457a46958d2a4a9290bc191242d44de0569136a26b19bc89a52d5882211fc20a52d380a600540098017135534b669692d0a3cb02b48f252d180a6004c00b801514e9336e0298cdaa03f005480f52cf96d62f1c0178b7ca59b20b444e52cb91420c5c64e52c986560aa2963c317113d4b0617580b505314af62c48e96a57300640d78e8ca567072c36b52af816a137a953c28910794a7643b8621043a46ec093529b8b9215ec30f50a9918e214281ec5cf18b94006141833505513e660c7928a9e8f00640644f0584f63a34479801925151f8e50b87e3143501be378900080a701bc029883c9b3b22fc4e6406f9b3a01ba77ac8d31161) (q (ReplayFast.packedGroup 6 0x538e58894e1030252c6a588b72a9c32e4c2e78b74a9bf2f045bc85cf172d537644780c8a94f525ca5354db87762ddaa57d4af16fd53665e38b7d17722e6c5d8929f25ad535e5bc915b97822eb45da94bb0f46456aa6acb9d16b22db45d9858922d9534e5e08bad1ca22ed2a5dcbad07762d4aa57cb5917822eec4b88bb2a94f52bc192801d06f61b741d68d6d0756016c22c83fd0dfa529ca5d54d1908e3acaa67cbbf178e2df45dc8ba716d62e6c3a088430d0633fc81e4e1f9c3e2e8432e8b9ea94f17ac2fd9283051215c41688da10b860a2400c92a70ca6223406594a1053a2c3ca5394cda98e2f0445f8b96a98f22f4a6354c3973a2db42928b7ea94f5314a518aad062e530ca53831f257a22845128d4d29971a0c58f54c99622060458254c791862e7295ed2bd16fd531642c885b1775530e41494bd293d530617a8b0ca95f525ca5754bfa71e2f0ca4ecbcb293a2ef295ecb9d257a2db2a4ecbb716d252745cc54bd90963acaa5dd2830b7612420e8c1d1034152e65bd85cf173152de339883ca96b33fc34154b38f263bdaa58c5cf172152bea548708a95b16245c854ab898e2deaa54c673254d529e4cc899f190a24647a48859114152966b68568a94720fc4208b60a9435284294852d16bd52865b8853316b5527e5b88b5b16f22ddca4ec5890121526e58c884b1641526658a8b2516462c8474c8b1ca92f19b4953538fa71e2f0a904d2090f321e4c89a89aaa92b09f41615493a5c247568ea898ea92305a40b182e8a91f168c72e548d976216045c2548b80b6017418a54898e0233e2a43c28b05d152164f089d6a1ff2394504d0ff1411520e333851d0a36122c30947a5837e1e9435b542d802a50b2a40c45908be1942978c65d25e151fe1938358a8fb0c443be88869b07210c6c1547ba2b237cc2b854798b4240bc442876b196604dc0a091590ae237cc27c54779b8613742648b6ea8eb117c9f754738a8a517aa38c277127151be3e188b8a8db20f413f8281008551ae41d829aa8d3199c8c954678db61b6433387109f7704047dd54659ada103aa31c6730ce227ea6f0c829103637829e4c667279151861438285244d517e33386f726c951760b3828305d23c641128202a8b72efc79e8b9aa85f181c302945b039250bc41d828528961b6aa17c1c9056250bc28b8f6ca8b70a1c00981c926b9516602082b0a8af0a1403a545598ee2224187c30f19654d4629d9350a8a705f41ac545186760cf400b544f89ee2a74064544d8c6618b427853b58f9a4ed2a25c3d90085510606f93fca85f4764158935d27fa502ca20803ea3b30cf48ec542ba85650baa24d2b70dad511e33986db0f761ef400a544581be0ca4158542587b60ca41939424a8870114786544187b21b6aa1fc28703920c9c9ae543d8ca217c4138543b863e0b8aa1ccc7501ba502aa1bc24f102950d67e2869f11e550ce20b8378a863105c2ad542f82da123c12e942d8026005c4dd542b891e05b412e8014a853037429054278652336c13d832725f60ab2a12c015282d508e06e82a7283a5086a0586daa83f1f1c3e292faa83b1eec3de92faa837181c06f86d10a41506621b9376a66b4cd4170541787b20f6c0098042a82b005c009801513fd504e9d992d10d861482788c1c9203e1f3478854118392410c290540f861205f286ac57521a9503602f83a509e1502e3398671007d502674680cb00b206d2a03c6d5039234b2a02c47f07b9500e2a984f4a80306bc14d53ff83920cec15453fd8f9a1f3c97d53fb85360a64530912f27dd4fe60d8927b0d514fde19a88b8923b17bc48e53f5849a08323b2c8df06a6118c116805f027248b4171824b051208343b28202a3231ce439a819f040143863d49190888f111c87053f38b02157a9f8c80b100608d29f7c309060e017a9f6c56d0ad204449f5c42f00bd39fe4748e7ea7d321a44338b32a7cf15243828a12a7cb221c44285b3228d3f9e2bb83891fce4c329f1c22504094f8637e8c789ca31e8c7288db4a7bf237c7d053dd911222143bd91469f931b547e486d6a7b71cfc6dd53d9944a288c4f0893b05721c729ebc047081907ee0fd8014a7ab182c45c53d38db61b5437b83dca7a31f3c45953cf838e1c3a9e6c8090c954f2e17c82f700bd4f2637b8d2ca78f0c149e2c30300bd4f0e20c890ca4b3238492c53c183e60b829dfc83f16094ef616e9370a7771ed43db80129903155c5488c8082ef2e642bb8b8a80a7014c0bb526380a6498a93dc05324f54a060299280a4b3014c92c525780a6495a93ec05324f943b602990ec801b014c006514380a6450a8a2c0532289311e0298c46a28f014c8a3512b80a644aa659c0531965454e029915298e7014c6394fa180a63e82018c053006134860298d209977014c65d4eab80a63aaa817c053205d0b1602982c4a093014c8244d3b80a634ea821c0532085411602990449307014c4c14f9d80a63e726aec0531ab93dae0298f6a8f0b014c3c2401580a60052009c0530025005e02980169d3f014c74f477980a61de274ec0531d393c560298f14941b014c5064d5980a63562679c05319e532be0298cae9a7f014c69f4a0980a628226adc0531ab5268602989a09a83014c6a04c1180a63042624c053189130e60298c38987b014c61e4c0780a6301a02fc05300bd302e0298c0a97cf) (ReplayFast.packedGroup 6 0x2ebc4238bc4aaeb22b4442542180f635b42b8951f2ab2101c2b485c32a7e0c5c1bd86dd294655d4abb832728421bf4a9c955d2a8222ecab88651068605ec08d80b105324c745945421864e01ecaac84070b86096412e8aa9062e0dec36e8bc328423ad4abf957d0e1155fe5e288bd177955f65e18aad1ec6096412e8aa92afa1b6aa8fc0a92a3d55f6a51831706f61b743298bc5114228946a68683174950862f4957129ea14740569420aaf731649c180e2aaf321245bd557780f6556420388ad0bda17f442995769ec73d8c5a08869177155de1bd949caaeb01ecaac824f04ba54fc18b837b0dba205445d88ad0df61c14a7a5573815a038aab8d4cd178e2efc4608b9aa1bb2e9c5dc90dd177d55be5568874aadb211c583556b97522db45ac8bc717663d4c7498b9caad306045de55679e922f1aaacc3ab075e006c53d553f880a11641d7553388b22052554c3fd06da0eaa102caa9040a558caa75515835608d2554c2052a2a558c00a824f04aa0974aac866d0d3e1cdca998df328f62aa409b81332a7e21341ad553f99b6005412a866d2a7d559628883dcaac705b4aa6556182f6017aa99c0192a6651eaaafc5470c2155761938b2aaa7b2ab4a9e8ba6aab733444f88b1516462c740378b2499b314dc66c408d907e0232aacd5590cee550aaacc07b2a2a007400c947b0236547caabc05b2aa3545c1d45515840a0074a8a95510cda1a7caa99557002a045c0b6856f1be610bc0ff83a70e6e1bdc38087d8aaaf0a2412c955583f20682aa9c33706720052aa8d515040a35b42b4816d2a9f0c8400a5541a98a387c5958b1f114228946a68683155a54f65dc8741177d53e644682d10ae15316a6294f8aa2b007400c95150d220eb46b6805b212215a2a8ac2052a2a54f434f87032a8237ccaa1801502da550c00a954d82ca15b2aa5cb6910822f0aaa4c04f167d551e6aa886516815516450889f29be1e64a70554384ba095439b55418ad205b400a8cdb04aa54fe0d0827f161954f600e83ad1ada016c55454f9a9f22f1aa9dc0cb053154e67aa8b2aaa6f1c24a9ac8ed1029528ea518ba710862daaa8ac01d074e016c2298aa99552415e0b681650add2aa600c8aa8840b415c1029515080e01f400c91592a67547c27a5531961e54be9df804f16862cdc59c8181167954961429511018e06ac02f551f826a046aa8ad0572a2a5494a8f552d8dfe54ae5838aff16062c445858afb253e541aa94c4891029549e5aa8b7b0a562e62a92c07d00fe0cfca91c66d2a430a1441e551f80fa415c00e80190752016c08d91589b6f52f45bf8bb31b6e2d62a8ecb03117e2c42a8dcbc7177239445d85519a97a4efc99c5515840a415c03e80190c0215a48ac8427090a122408d81352a2a545e20384f4aa2b00741d4866d09ea52fca80870f109a22c2a87d2d713ab275474c5507960e2bfc58492d715f5540636d8199107952fe46b88b0840b415c03f807d003a0deca80866d0d3e08142138485086a11f424390b9074e101c37b87012a0e0cfc14295110a32544ca5f864706961922a83c5192a0e542e46c8646aa0f31dca4e55038cba1adaa55d50316f552769c78bc3293a52ac5b4548b96ce131c5bc53cf96ca19745b14205aa021a7c336905700fe01f400e801917c60cfc142950b279e42e402d805d023615bc2e185fb0bd6123c39a8205034206ec14794bd0e061bfc36e94d91aaa5334a69948b052e3554a5e94a129aa541c420804f165a2cc459c8b3b2a1225c2a83cb651ca22d8aa6ad4d516fd4f3e82b950100fa01fc5f1833f2a160a1434f866d06f6541ca8785fb0bd6123c39a93cf07425444a5f951393422232a5fd4bd271e52fc410804f2a1154469f78296aa132cc42638b2ea79f0a1400e83a7279e5422a87c07f00fa007400c856f0236016c02c813702660e9c20384050c92083444688ef06b515ae00e80190ad6046c02d83a72a1b101c1fe8518aa170a1434f866d00fe007479486f7038e0e9ca84c1a100ba0812a83c07d20ae540400e80190e0253fc1d35505a9da2f12a45d2b92915540e4258baea95b52b45b05501a0ae01f46b68019003a0eb4a7fc05b155153ce4468345110953ae6b68570a94f2f14a7694f2a0af0a2460f94a7051200741bd94eb0e0a0ea42298be31b4215a42fd86f9297a17ac2e192830e0a4564168888d062e1b7418f888f1652531459594fd144a228445388bf20ad53f66a68dfd29ee53ee5d08b73173e2d341dd8a98a9ef3d1458454bda97a53445bf54eba9d6456416894a702220b74a7b54f990b221845dc54f7a9521c341cf94f700bd53b6a768bc2a9ef0a241378da1046953d65e294f3976e2e945d78bc3251233fc7a25079a0f22edaa78cba10f462e7aa75d4a7003a53ac38286ff075553aea4b94a7003a0dec36e8d6d07561beca7554ef8d122e92a75d2830ae215a416885c30bf617ac3008317111a0c7c75a8b29298a2f14a7594ed917e2e62a75c8a1144a3534a6ecbb71e8a2e92a53c289183e0a24a5394b722b2044400c870b080e13d46d094dca9b32d5ca6c8bbea9d3387c55694c529ce531c83794d121f628946a68dfd277e1a0c5d08b73173e4b5c5a6506f975220fc5ce8b5917762ecc7a4906f1d31539e5568bc1175a2ed45d18b79297653443d1883f1b95538ea6f94e329cb2f1c5be85cf1735)))) (q (q (ReplayFast.packedGroup 6 0x581e42088a1144a288c4ce8cad09c621d4aeed48b098e5772b02d5392ae257fc4509603944e3924a4c8b28ac0321dc2c48b651e022d9aaffd57117762f1c5b68b5917822ecc95d8b9cabfb2c3c4208afcabf74c8459355f9a7de57de14f951f0ae157ae14d8b0cab2344dc2905417aa0a17acac85321864e4d34a7c8c4b0d3e0814a0b86ff0dea1c0caf595f71e0a4c84a9655f7864e17a42fd957125c2509ca7555f58fae4b42a0bc37b18961a7ca0b94f92be62c3413d9427052e17ac247848106820d1440a949cabe70c9c2fd959eabe3577c5b6557faafe2f0aaf7d067162157b6229836f074d56ee28d95bb0a3157ae34893faabd34c042b755e7a7de0a7aaf2d3ef0539578e3008ac0abc3575458655df96b2149c5bf55dd8e862ddaaedcbbb16b22f045bf8bb30776131c32e8791133557661dd8e82abaf09ec47982acab8b2f145db8b5516f62ebc94483bb2b6737fc54c55b197761d0c5e0534da82e312c34894f90c0237cc102883d0ae202c4a8f8f4b026e56bc9a6828cab5f1a7c14f54f980fa37cc82b54eb96162c1c57d8b0316124aec57e54cb978e211c5d8541798961a4410293fb907a15b42b480b119b1312e10283170dba4fecab18c4b28f6046416882db111a33642b48321063e0c9492f941723da508ea758daca82f505c2f59080a82f53142e1837b1e85497e2fd8ac099b337cc1b78078989753cc9fd9563040a53e4a0b8cd9067e56bc92f95b90e22101c1ca807718962c3292fd56319b20cfc03f861124be3974a11833f00fe18441bd94cb0e1541be5e3906f1781532e29e95712a7a1b74ad88b112ab62be4ae8881b104e532a92fd56319b20cfc03f86112b5655c4ab18cd9067e0c5c1bd86dd0e220e5403b94f524be31d2ad8c4f5271a0314a52d44b0a393366ab183272b6633648f694a499b356cc2e19563062e0dec36e95c52b62101c27695712a7a3d8c5568cd9114228945138d4d1c9257340d195d32bab09ec14d55b1aac656c2ae9caf92ba3013cae7d3bf161d573634395cb969a2e845c8806f174533665d48bc7107e572a556c81b2b9621245a38b7316fa2de45bb8b71008a2ab479f84a119b1572e5bf8b9d16b22f04ab384a10a56334e6699018ab6756ccae584070e15572e2b484f51be60dbc03c8287014e4a2aad9d5b30dfa56faad9c5691be60dbc03c8a651619505ea7c9563282e23b4ae5833f04ba093cad795b310a657329a7d34f160d5736ab194f92b960cfc03f825d04b256bca0b824f0bd223b440a840508b24ab4ae6870ca64b2e945db8bc316aa2dec5d7874926495736adb86daab97505c9fd9563064e47b4a5293fb282e23b492995beab932ea45e38b7f16b23d4c5d995198776372aa0bd4f92ac6505c19f807f04ba093caa8881511d22c9aa11c3fd072a317c0538076a82f53e47b193fb2ac6081418b837b0dba0c9ca1185c3282e101c27695c50c22123c2408f430df223a4a5e881504de0d0455895192a3a2ee45e38b7d17622d5c3d188a72b8f30245125519aa322c3a7a1d5051e85571619385fb2b87509c83b54179ec6505c70586dd294d57062fd801700263d7aa0bc5c30dba1be4a8294171e872f14abc88a1144a35345d28bb7178620fc7a154178bf6505c97d851ca847508c38295bfa1a215a2a11c31706f61b74a8294f52ac6508c37d90d10ade547ca015423864e508cade84070e1956f628d851925f656ee06e83d50085508ea0b94230a4156e62a395b1ab6213d2adbc3fd2b4d56d64738852ab6718c43198814ab63547ca3d55af80fe56b66f98568ab57101c38855a786da0f72aabcbb90f462ec2a7cd3fb28f60594a8f94f90c020cb400b80132aae046aad2c4070aa555462028459097953e69fd947b02ca547c2b4845306de5542a52c5eb2b3d4fee9fd8d6d29f25292ad0c1b704691c9e64289a3114220bc393886116a22eac9c08b76ab1715c408c95759ebe36b2a52d57527f635b482b8aa9040a0c5c1bd86dd2946562cad095a5294a170cad395ab002e0dc42fd85eb091e3ad4ab891932a8156ae2e194a306f61b741d586fd2a7255045959571165217ac45e8013003d569ead0828329d6569aad4c53116e1569e6b683ab0dfa0a0c2b88119007e4a2aad2d3fb2aea56846b6870507560dc42b895a385b620f2ad0d58b298a35b482b83170ad25634acfc0132101562e6b69057066a2f8c5605575a7f635b4102857102320b6c03b94eb86e220f2a10c6db0e154fee6b690572a7e0814a1093fb2aea0cfca7595592a3e29ec203958b0ad217ecace828f2b37566c5b4559d84f634baacdd59b117634eaacdd5812b2f55e4aa455759ada415c5f18a7b2aea15ba9fdcd6d20ae54fc18b837b0dba3d8cacb833f29d65564a8f8a7b0ad217ec2f5958d0e0a1bf4ab894cf297a54bc13d93faab3300fc02082acab2f35b45f195958ae229ee00b801314f60eb2a67cba71772195ca67549f90522124a4f559397522db45dd8b59178e2f045ce86571b8d564600b958f80262722ac6c5c30bf617acabc8bc529da22845118cad16d22e945db8bc327362e62a10d53f155235b403f807b0ae215a4aac8407284255d4193958b2b0e1842ac5c8e5111656261a18650ab0f44dc28e558591c62052ac1d221111956064218ba4aafb55f44328861167555f65a18869177555e6abc8bc4aaef) (ReplayFast.packedGroup 6 0x56dc66d95512c1e214cb08561391860152b08c8af115a38ec12788152b35583e32986db1c3d56160a795852c17006c1b790ceab0b312ca53814f276216842d1859708be0dec1d483fd080a0cb4a9d95850dfa234c45884890ae6240c08d55e3850a0a1c03c55859ec615d436e832b2b0a566c3298e1f0f9a5632acdd38f21090b36a9e82ccab1b54048c9558591ae1efc889555d974a20fc5e1553ba94e37cc00990cea94f01f40b28df30ae542165d28bc300aa2ef2625c14f08be35b4554953f1a9e4b141d7801b080e0814625857319224212151c2a309894216842816d0b4e166c00d94a7002e0cfc2fd89a12b3609eca9d554d84de5612a53c25d04b2093c36d95850e11421600e801b115a1804a288887228e396a68fc9d3120e2da46e18b7a9897053c22f83af258a353ca9f8aa91ada15d418b837b0dba528c7b18c4b2a9a05b468f80172b1a17ac2fd87050dfa55c4a5e94cf2a7a383a68fc5c31ec6528c2ba83170dba421438286fd2aba387ca5395e3177e437468f8bb0abc754f47b194a3062e383c45e83271649529e1939538a10b2f0c127825d00fe05b42e194a30aea0c5ca5386112af218b440a953d2afe21cc8428bc4a94f096412e83170dba17a436d94a6aa9b053ca15cd6d1a9e49a600d90cf840a15ca707ce1f10e6285c5088d4d190a559c34194f1113d312e00d82050ae605b4300832d002d0b366688cad10e64372102c13902ca046a0a7c2051896053c16686912a86383c1ce9563285649a4a7c80792b3e1bfc37a87d9219d50ae93488af0e6e0b6441e52698ada0b6c4904e0f98960b343489543029e0814a15816d29f2383c38183971391383ea15816d029e312c16686912a8649a4af688ab091e383cacf542b98960b3434895430d3e053c1028071181a15a4aa68079085e42e48405269859a1a440a78c4b2c1e22bc867c73705b2248285dd27f05390b360a782cd111a0c0c18282d12176017a166d2692c16558c0a790cf059a53e462582050dba50ac1ca898f00f226ec4fb95e30e0a1bf400f818125a5578e03c9080a857558ca7c85c3062e434445585710f1e123ca1582dd002e4b8442c873b1362567c329866f25a6211c4538a251bfa250c9119414a4d3558c0a790cf059a0cd4af142cdac16053c625820504ba0cdc12a83312a860b34455883b023210bc86882e7080e49fc27a80c300be0c0c586870516522c449348b24a19f558c0a78c4b040a01c460693ed0ada15a403b898f00f207dc16890d1111a4b84b0789bb219e1cdc33792d30302007c3829080a19f01dc867560f840a312c0a78c0d00e201dc03c9563066a2b02b05c14f189608146b69057257e15a416688ab115e123c00b83ab219f01e484089898e0a1bf43ec48ab8e720b742b842cd84ba2f4403b414fa19e582c1d29513219e582c1ce82050746558c62586912a860dec34f83a511563da400989f72c1e582cab18c4b219e1a44aa1820506f61a7c1ce83a3074a22ac7b4937510be004c4d88043006600f40108cdb0b860c5c36e88ad115e17f42f692a50e6e27fc41e95510c2e4b4c0ef820110960eec139852b0416088440a801f118612841f8897f12fa34a44aa89a30fbe2714166850d0f361e747f89003029e2432455d5430dba15b42b48f3501ee547c08d8435131213d408f8059026e04cc2919371111a1cdc4fb88ab2c1f0cfcaec90769c1f1bfc70748ab90be1e3c79a89b1007e01040218033007a00842b48435062e320c45592a50f6627fc9698271003e20f442583bb0c9a09cc30b88c309420fc44bf897d1cfa255462987df13e60b3416486bd0b9a17443f682410422245c3ac8d88ac17312c86786912a860814b05816d1ed2005caca870302da567ab05cc4b219e1a44aa1820500e25654381954d13923cd679a8012ab2b57b4b0583a6aa6f01c434f86910ad210bc85c89c8a19f54dc1028c4b2b2a558cac4960f0036004c8ac848f2a3e545c867560faa6e081462595952ac6583cb088407072a570403c8dad23da4202b08d0d10ae2046c02d8059255a4ddab07c20518965654ab1953717ca005c0099589115e22b4867840710a62722867d0cf2c1e0ea2ac4c5690ada4344a8f9516aa6f081462595952ac601fc12e8255049e550c9908bd1219e19bc2178077080e0ff420284f52a3e031405380c30ada317c02f832d0c2254dc0db823511d65622a9bc24f04ba54daab4cba5178a2f0cab48baeab2b35b482b93212b2a15a47b4848f258a583e02e9372ab2b35b4aca560b80ba4dda990c25d1f024dca625cc4b26421a44ad1947aac1337fc94455b9981a33642b454f98026121c95f54f3a57e27229a6c39b25014c86a7994f918961a7c102934d26420e741d183a52c121bd4b05833f00fe01dc6f983df0ad2583cadc8610ac1f397429e80a70a3958362a3952cac171bd419395d923da54b429e95c12b795826625869f26420e94102839d269a53e4b03833f00ee57dc5864de9877637a2b03c69f2bf70e94aec8b0cabef4fbc649c2811925576613d8c47052d4fee5a88bab2bb22dda990d34d18961a7c34882050dba4c84afd86ff0dea1c0c9fd95f715ed5816afe9571009e53ac5a055f78b8654e4a7c833f00fe37cc7b1831706f657dc17593ef068a0e6c42980770a460a0414d80b52c0a17a458b8b292bb6581c45e948b29ad)) (q (ReplayFast.packedGroup 6 0x5b458695f32bee0a6c13f8077067d58e6b1b814f2c660a842cb8c4b02da58e43088b0d1cd254eab1cc2a10de658dc625816d0d2217ec66d95f504ba1b6ca368b0cac6f053cb1984e905420e8c2cb8c4b02da1a442fe88ad115e1804adb8cdb2aa21b6c42988ad0e1e05b4a1b959eac67053c150869f0d22117c85c9632ac6b0cfc69f89a10692095411a5633ac5e2c32b18c5fb002958be41e962d84f609fc14089faac572dac2638b7cac5309fc1408f5eac4f17b4a4e560b80ee567a625c14f2c16312ab0ac4c70121563e5a28b6716b62db45b18ea187763a828dacb65236a2db297ccb0b1c822c22937d511161946d69448b629e87050c0a2829c98970a8434f814f08be15d4ac78597074613bc27485a1236a3d0c93786f525f254ec62583df0a3254b297cc6f52ae20e8c34f831706f65764a96851907624be45888b0b160e3a8457d52f98dea55c497c804f16762d0459a8b39167a2cb4b138e40a5f31bd4ab894cb16224be44238fcf0a6e2e4a97cc6f50dba2c444238bad17563f3c5c98fd525f23902937c3a324de1c3aa9dc07d2c2949be277869f0d22117ca9d926f161a57dc14d827f14e954ee277869f2bc13d0e0a7958f09de0a8434f845f0dfe2c34afb829b040a09fc7a151b5829e563c2d182a10d22529c8da953b107a39b42b98df309123bd2a9dd53b05420e8c38756279d7a3a62b12d5071615585e5dc8b5716fa2ec496b8bbeaa77053c9d882a10d3e1a4441e832d2a76338c1a48345046a0674104561384ba22c28dac14f05421a448da86ff164d46d619d91b4ab1f0a8434f8691029e117c85c845f2b1e584c57b93ef052e02acaf5561395ee312e14d8c4b2bd709fc4fd558f88be563c0a180cf2a2309eca885597834201daac7c3272a76578caf55531919a34faa15c32b164d46d6a9d95e310793d0e66c857298970a0414d42a1829e0a847a1816d0ac24c846258bd11e67123c00b4c4b8542053c7a18561264205b48da93b11e66168427785971896117c1bd86dd07521014a15958f0c2236b4ab88f29091e52f439c92172bee54c2ac7c5a10b2e05b42ba88af0c0229a400993750c2e4b84329898f003e217cb09542b82da3ccc38286fb2aba52aca158611067e505caf18a612a9150ae45688af222546d622f8d4f258a00747b480169e87312c150814f08be440493484052856165c2d184ef0b424ec41ca8f432b1e55c48da8eb52c2e1bf4acb807d00f605a40b28989204e01d405982812a61588e027952f1681585e2cb85a12aba565c0b481652c2e01d4059962185022c32b0bceb52ae236e40278b12ab2f4ec419f825d204e585a8dad41d2b2e1bf4a5e962104ba262479984352bc646d42b9930105595886ab88f27064e4b84a13952eab2f565c12e8f331392004c79487089e6707d400a86771e65565e7938cdb240a1c22ac7d3b10b42165c382955d2a0a563cb1087b7067e05942b9872d29ea565ab10c5970b425414aae95792762409cb0b807514ca5522b0bd617067d563ea82955d2af2563c3db87b506524dd400a8dd1009d50767db941cab1f54147939027283a0c9c8899375068a3a2c027541d82d2059403a828701653d0e0a782a124d250ac1ca93b10b42165c202845f220215d41bd86dd1e860cbc196958f0dfa50743e4801525c2004c9ba861725a6263c00f885f0caa584aac7d6210f920054ac756219e4e409cac75617aa864c8403b80e7107615940595585961a53d66fc94e99b7201d2a0ecf27204e22c4970801326ea4b4c45d801f131e48fe42f865500a93d0e0a782a124d2101422f87b317a20eb49d888d72225312e150814f08be4404625816d0ac217ec990801725f60eb462f83a89897053c22f91011896101c28c4c4b88be0ebc86885a309d25842150c14f08be44042ba831706f61b74625859709de13a42d093b12b0a585c2e1816d1e8648fc308807f0902123c19f961910a655c41a282a1072a1bf4af194bd05325882150c37b255a20f413d82a10db653a4a6c523f9e86585c0b6814f2b0a312c2d084e909de165c22f91010aea0c5c1bd86dd0bf6336c28e92fb04ba5074ab8832729ea0e5437e95392c4248fcb0ed3ef053153d688092ad28415076b0b85fb02da053c22f9101189613a47a1851d25f609742cb95512c324ec27a1d6170b8656140a78c4b0b423d8c2cb8575062e0dec36e950529ea50747a154f5aaba54f45e18873142e28446a68c852ace22844139084a83b1b741bd83172b0a053c62585a12c2e165ca82845f09d205b42fd8cdb29ea440428e86fb283a4ab436d543784ba50dab0bd585029e312c9d885a109d213bc2cb845f220215d418b837b0dba1464b0b961d072a1c1437e9571297a58849f78a65053e0a640d5827b13f55886ae78f63009e2cec59b8b410e92383ab0bd617029e117c8808c4b09d2561428c85a109de165ca82955d2af22cfc02793ef1d16529c19f561faaf2586ab0ec14f24d3117c86892690751586eaae95052a91585e0a7807f1be649a4b0b561991d2444ab0bc14f1896165c03f8df300f6117c88085a309d2561428c85a10752585c38286fd064e15cc08d8a65297a55c4a978b28ac2f01eca82955d2af22cfc2b9804f14ca046ab0ac07f067d584628f93010ae556160a78c4b0b423d8c27485970aea0dec36e958502da22b445785fd0c02) (q (ReplayFast.packedGroup 6 0x134c72a5045acce22b4a10814f0752016c8228b26acdb37fc453561f8f7a09b4a9a50458bd637cc2f7870d0ae24c04736963903920ac2456d667059e053c822840707fa1bec593966d225622b4b0f8a651b5a332c157818f053613bc0638f4b28f544ae2fd85ff225559b66a783ad1ada15c402d8f4b2602059c00c851d0c2201fcb35c1cd055d411686883a90756016c9bf8f4b2602059c0588b270e1a0ac436281c91bf24114b0f512b8a3a0374895836b007d59a65cc853316d1599e167965d2cce23b4a109664accf599c593556797522eec5e3956717a6276ab33d65d25e60e7c1fe84070a3222b4b0f93ef1c1e13bc14c5665880e10143235663963e2c8c7bb8f3eacc314e466a565da1a20ea422f8568ac9716846a742cf859e10140a788d7237238ec3e0964784da2052b1dc15b06b158e6009811aa9273b2c1ab54218b2e353a799c27f1391383e2b4958919af01f46f94c4b9a9a3d145db48ad850a312a167c14f0e1a1ee4150c8d71165053e0a7845f054222b466b836f06e23ccca5382cf0d3e0e5c1ce86ff0dea34cca498e0f00b2508400b8d770b8217acad15423a8461e643c98baaa8472eb43d18bb4a843093cb1d519b9bfa5892707d5390aea0c5c608805f298a04440a1859d0ae642ecaff95710b8657f44508a23195a4be459442cf8542335c79994a706e20db41b7801d003622b40a7845f0aea0c5c1bd86dd2336165c27485a1072a34cc16784c12a7a524cab894c52842005cb218eb52c7216eca6c84911c1e508c13e93beac7334cc8c9883d091e5972a10c25d04b25082167c2a119ae053c8cd93b109de007417b82cf2c7a0a640db42cf829e466c9d882a1115a335c1b88f33294e0dbc1b696390b2e591c13784e92c86007400d82cf2846592ab23c24f107a58f41675639866e591cb278bf30906005a8cdc2a119ae3ccca53837106da0dbc456814f08be0dec1d7953f0e0a1bf436e801d2926466c02c85bb1aee170419080172a8317ac248519b862e304402f94a3022216740a28573233655c42e195392a81524eb2795a299af22b4150814f08be596cb1c8cd70d221a7c37a90b927620c948674cd7ac72053c22f88ad2cb60a842ba831722020eb41d485970b424ec437e81f7064a433c41d867719ae10d42b0856522220b9c175927f2cc20ccc198942d25a6004ca495661ab9e52f4ab88b291622216470e954499af1ce412e8989091e335c03c5639854258e4348965f9a6649e441e5643a222590c28e565d85b615cab1dc2cf107958e60a7845f115a596c45782a10aea0dec36e9101075a0ea42cb84ef0b421bf4b1c83252ae2531470f953d062e573c1668a232cba0cc4b1d94bd2a8a383c5e3565dab9e5314a9c8e0f165158f613e963cacb71bfc38283a8acb309541278234ac2b2da45db8b55177a2dec5e185272c294d369a68b0cac9715cc16e82d1046a2034b25519b86620a0c8cd56578ae604e42e04f3386e20dbc39d954317a20b742b9816d1e6559565e590df96d2560468f8ba5176e437c5de5653aafe42165d28bb70cae4212b28c6831232334450c89f10fde2efc4ed8bb4ac9f0cdc3008016ab47568c2b9564d83ee1ceab25d3f1046a50dc3ff96498922005ab23c3370672005c30087bf092159165bb85cf1729566e81f959aac8717ec97d54a782da529ab20c83d05160a247af5033a0662dcab1fc119139158f614481b6ac770ccc28c85fb002a5702b1cc27d24fe0a62b19c6010f923c9aa0ec5fd0a3142ee13e90ba915b22b415050cfaa8607dc750c7370e7610d43ec48ad863e2c9a440c16925f50b66591874316490b3e16c82cf04690a8e0f989c88543053c22f831705421a4434f82a32a8622b486788810dfe1bd438190b90b2e13bc2d09571283a0cfca9c8ea929ea2c4c0278b1116162c1c57d8ea115fd5076aa1941d1cca20f4af19076a19f00743158f6902da005a628c5610e6a123c3ec48af89d23142456c2a305421a4434f814f08be22bc31588ad217213a472b48af8ac222bc39a4c4b850e2722456c14f054618ac440c2a305421a44586883d1b720a044e4462b803610dc86742a385421a7c348814f08be312c1518397073a22b431588812c6618b631696358c52214ab19c6f502da1844a9d8e652a59571646f8d3e910305b42fd85e9002e220460883272c6956beab68b1091031bd437f85c12ae2050c0a2829f2c0a53aca65462b915a0a8415183971896053c34f845f2b8a2204387926f02da54ec19f861104ba093c3159534910322b4ae295772afa0a84151839d072e312c0b6814f0b861a7c2ba83170bf617a400b955104aa093cad78c11046a2204a1b96332c6f2f145de88c1173158ce5b48bc516aa2ef45cc88a119bb337470255af961a053c15082a3073a117c62585e90b8205140a195aeab8b22b415082a306da053c625869f0d22117cae28b0d02da39a4a9d833f27de184412a824f046a57ce2ce805eab8b05b42fd8cdb002e097436d48ad85420a8c1ce801d0036312c0a7869f0d22117c2f688ad0c0220f4a28828d001a17040a18145053d0a8e625816d029e0a8434f86912c66165c1d184ef09d258dcae286f505461844a9695d52a750a8e0b685fb107a0f7c151851cab8b58dc0a796330b420a841d18597062e1b74a8296392b8a58dc0a7963309de0a84625869f08be) (ReplayFast.packedGroup 6 0x10141fe84070bd2192428f817b2a1b4c042b6512ba2565432af0c0ad007d49be15086910d3e49bca9095a52bc149be150814f0d2231d40fd959524de578c38756b7930a27e2af1d6b72bea578c15556b79d62072403b8287056149be150869f074249bab5acb41166a162459755ab82d656aaacac1fb2b295acea5c8bc4ac77058c2905607939e2cd2ad5c1630add411e8238b6cab2b01f46f98a6cab0b5a7444e41fb85421a7c34895ab03f60e948e095952b0a5ad43db8ac0ab0b561415055958542581c0fdc2a12b561c04348814f2bda565439a873b1abe1ffc3da81fb2c765acab5ad67d161a57dc4fd56ab826639b28e0c435238158861348234ab570a84ad58691107a5884af58b0cab2f07ecacb51bf886a46fab47d68f2a3d56aead582a10d3e36f458655ab85421a44b5586f72b555ace2b7816106b156ae79495ab074a5a4aad5d5ed14da56aab58c1371cd95abe03e968f0bfe15b2b53d6a710795aaeb55870ead5b5a2c2f7968f0ad95aae15083a12d274fbc586568b886a17ac2b455978e6e4adcacb87d8ad0f4adc15754db97562d447f494db07e15a0e2b685710c0237caadbcb9312862d2a63ac2a12a6231d2ad6cb7b0a522da263acc75054256b4ac2c6912b0956b6301807d2b5931d61508691029e31d41d295b70bda15b4b418be52d0e004c087968b00bd5a0e2f69682ad0f5a4c84055b7ad5a31d4b558be505420e8c0a796af0bfa56dcb43870ea1932c5458e8b1909424322b57d46f0e1d5ab6b5582a10d221ecc63a8be52cfa0e8c0a7883d1d9a272405594029e3f04dc78f56ab854231d41d1947b2a3e13d40a796830bfa154ab52cb151b022c82864cb1521922c8263acc750bda15a4af688d92cc9582e5b18b5b16be4e045a25537972a2ffc5c952138282484a63ac2a10d2231d45f2883d2d4a54dc454967d2c42582ab54cfaf15ad54de348883d17ca053c2b688b901621f2ca9b56a7850a0a1c4d756a597ca053c45987cb2b3d5a865b8858916b554de00a9536ab5757b4aca96a3002931d663a837b2b565272b05c6012c155a166f996270c0222daad5c2a10d221c04af683a70ae2016ca89ce6d107931d62fe85692a1a57b2456c30b16191cc69688f6d14e90a86398964b054201f45368df3085e544a150c2a10e121cc4b2595ab111a22b463a9589110a18cc2f29675085e451c2f585e92b6e5a8483b55ab915a0a84b42870898eb0a8463a8708ab4b029c01f4c75915a1cc4b2582a1029e3ca4b4287112b12101c1fe8c752d0e1842456c7312c9622b453dc8e5110922b615087090e62592c15088ad2b56383a456c8ad0e62592c1d683ab1ada2aa45b4805b080e15c4980851d2af25604442888d11760c2caa448ad8e62592c45686010bfa37cc2b8967514f6569485f4a7ba49229eab3bc589172507c6b51842f2cfa1cdc0f89676ad471cd412b873aad4319bc3e387372d3f094c36d569d96421e6459251d580264b84969801523aa50b2b4dcd4f075a35b402d805d0ae229b49808f4b0032147477086112d331ce4b4bc07f04015a563e58f80ad271f2cb48d67d00ed5a3e03d87d92cf159ce2b4843509ea5624b39968d80f61f62b45c7cb03e21cdab44c11500e948fe59f8ba517862ebc91f8bbca8af0a1ca2b47318e620a84b445687ad0e51bab44c7090cde2c34b388df913915a1e3378f2923d2180c45492a50e6e094c9684c758cde3ca428c8c750bfe4beca0f87370db607c482556858cde3ca46a783ad1ada017439d8a6d03f64ddab41c8b92c4e15a2167c37b059d5a062f48518acf72c7cacdc181164933fe67f96629b971a0ca5647319ec60a840a7837b0dba1c4420387312afe372cacd8e0eace309fca5b4e0f9c1e51eca6e84f4ac4f12246f9559b8aea4212ab0c2250539372e3848d4f075a35b402d857114da4c047368dcb164d37d60e48b268e630a8438884071ec60dec36e87311bea15d4a10959a9beb383ca3d84f50c06547a398c711080e0ff4a0e837b1a9e0b3e6b696270ad10a866a082a10e62117ca1083a90df6558422f93ef1a9e4ec413782cf029e37d43fd83529beb117c6a793b109de409c6fa8737107629826fad3ef04460a7a398c2a1059e37d4536842f1ada434420386fb2ce21ffc398923b2ac259ec27a523b82f248eab3dc0c7018a4fbc02f951500e959c61678df514da434437d8407085e35b415096790ada13d42f79561018e0314b385561aaee586a9ddd505009d37d61678df50f6e4eec3da8015139137d61678df5080a0ff420382a12cf60e7cac484f52cea10d4b3e967f0c2223b491d91132ac159fe28e80a71ebd59f633b81fb0e6d59ee1d68d6d00b601742b485710e6a1ce47a580ad0cee080428e807f04da54d43085679821a0454b38d67100bd59de02f8201018601dab3ac56929ba15c26fad0d10e1a1ec46fa42a1859e1ecc0a782a0ace715b4ac487d1015259c68138074acdf547c14e504585560aa401f81c325f50b3e167964b115a41142039667075a35b42b8805b1e961bec4815667a8f642fca6ec1672a3d41161678caf0755372e41e86c5056122b62b48e0f1ad90b3e16786dd2cce22b482286fb1c3e17a4abc85c32aba55f41bd8bc514d62abc5758b3f174a2edc5e18baf16f653743a487a31396372c6428c5313be0efc1e088a721a61c7449582bf11ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x53aa8c1c8bb23064e3ab73c07700f201d4afa56bf977e1e4c5e34f3191da3cc2b06c191161956aeb5f8b66ab0f278438e4f41ad4a2c6276dc8d911690a8e0ff82e8832307ec0a7827d03220a8c22f84ef276249fc76d90ba854706440fd827d2dce0a8c20384ed07520a6c41e805d2c190a8eb7681fb03220a8cb738e7104fa0dec36e84f5018a561c37e86f9107a52dc00f866f1362263c4fb89e90ea6128429b883f19a63d02ac3c19109ea0314b7681fb2dce09f40a796ef21a20ea4b2e937f2de6561cb788dacab0f17ec1ef95ab2b0d5bc60fd96f12dd15bd65a88b950a6e2b465718aa716a22eac5318ad127f55bce27a80c504fa180441e95ab13f65bc60ca888eaddf031cb73827d073e49fc02f82e1107a07cc0fb8678addb06448f682a2add7239c38542a383f60644151840709da5bac86892bf0e1a272413e94b6add71a7c1d290ba854707ec0c884f5018a0a8c9d696e984fa20f2151c19109ea031406381fb029e5b9c151839f0e190a8e13e927f00be0a8c17056e78d3e0e94940419183f609f40c8845f1a9e49fc34f8296adcb16245b256e388da0b82147c28f17495b7e7a28bd3140511b65d282eb051f2edc5e18c4b142e280a0c8d6df075a01740fd814f051e09f40da819123150a3e0fd814f051e4afcb6f83ad00b611b2b70c1170bde15bab6fc1fb029e0a3c95f827d0d3e3a32b6ecbad16c62eacb3b8090ab573274ad59044ab1f592ca1194c5297a563c44f8841144a37f4b0b56db962e2104594564b978e21045b656238f262c92aaad555002911b613e82f508d944ae941807915531cd4b5187d8851f09f42298d6d24fe1a7c1708e21217604643e881f703e633620fdc1fb03e22aa4b25828e955307c436081fb029e2aa4b11912b0dfa1be486883a900b6117cb6d96dd0a7a573cab896df1d6a4ce2b6fd5cf21a2016c22f95fb00ba55c40a7837b0dba0aa436286c920961cdc5569338adbb57ec27a8af705560aa40e395a4adb71bf486883a900b6117cafd967309da52dc53055cd944a288c5138d4d195a3924ae681a3052e0bac43a883f2b955b660378ba0adab56ac071512bac4607ec55481f10d8244ac382965b21a2016c02e845f2ce614f42b4857114da3d2c3088019120601fc3da96d49cc701fc73156d7917e2c72895c1f122561c2ab6ac2010e7159ceb3a84f4a257588c0f886c1029e101c1fe96732b9e536ca5e912b2a7159ce554839f03e21b049f78a652ce613bc9d8829f03565b4e03b807900ea4752b39caa9080e13d4b3996ccad8f20fc58f567f83022cdab39caa9073e101c27a80c700be03141fe962303e21b04b3996c71b7259fab63cdad1dc2409ab4dd0d12ce9588e0fd91ed1551536eab89622955307ec0f883ab0dfa1c1420383ad00b62aa46b68d4f0d82536c2b485712d36240c7a556afaae22ea45e38bb317822db45ce86551aaa162402a56ad84f60aa46928f04a9b707ec0f894db075558360ca81b4a9b7101c88741f183f61a440f896c70b4251e444683a5107a21348a384f5028202ac06450c99cfa37f458e94db15324324a5d8b78a19339f486455dbabb62db20f8c69f0d225b1c1d281f109de579cb538af6abd755c4588953916262bfcb568afb0a562c0a0f8d6c7074a07ec38186f50dfe1a4436086dd2bd607c4b0696cd09e907c6b53953903e2148c29e8547162655c459596ad809e208440e8aff15f62c2c5839363160507c6b5384f503e22c44b47cb0b117a2c3a0f8d1c107be07c4b57938d0a3907c68e0968f0ada170c0f895391626013c410881d16162bfc5888afb160e2c0c2958d4483e34704b47856d0b8609c447596ad0ca205ec064801303e21e3c58795391aaa2bfc588889d144a2bec6048b06ad9b59d4a3d8df300fa547ab06c7030dea14f4b0655ebad8e0e9434f95f72a224fbcaf582969c4b5a8c8e08e24ab5f56bcb0248af9c925262360c1fb029e22bc37a86fd21a20ea41d5805b08be57ecb3a883d09ea1b04b6948af829e07ecb6688af2d9243441d4965d00b6117c9bf86030c0259d47a5963909ea240c3e596d3909a22cab68d5a525155b3e13d95d5107a065453048af83f65b340a786910d3e0e9441e88d32d9e22bc72b568591862c72457c8d3115e5a14afd8f1f0ae15b3e42993ef09da0a7ab42c84d116a22ccb4286030c021f2cb5e8013002a0a32b66c1fb2d8e5b2e1d596c9880e395ab63c1fb0d221a7c38190b91aae57b402d95a9abf620f27edcfdb168e56a45ad56c5acee2d8ab50d6a116f95afe5df8589172d59deb3b8bb0abf715c45368e6cabcb23448c14f33abee3cccaf242a19aaa21da0fdc1fb08be0a8434f8b0d2a222c9aacac28700ed51866988b26a4df01d48404c759a821c3a456c5e90ad107ee0fd88ad111915aea30883c83f72c9c5868c75054256540fd814f0d3e49bc38086f30ad655261d295108ad755dcaa5856b0bd2541478295488ad70e9c02d95ed0ad615bc9808e6d0a420ac41ef807f039907ee150869f2bf631d4150926f0de61c040fd86dd2d7e2f14b5996c3aa4e2ebc5db8b5516d22dec3d1865d0d995b065dc8b77172a29045b256bf854249bc38083a708b257b4aca869f0d22053c58695d52a3e15bc2f5827b2d7a09b4a9a92b71ede569415756bda03e4bec157526fa4de2c9ab5dc48b07bd5ae63a187eeabc7) (ReplayFast.packedGroup 6 0x17aacbd71d0c0217b4b6b534da82e4f2c405446d83a20dbc1b883050ae20444536846d0c0217f42f68017269a5c24167d597059d5c260e8836f08da17b453686012daf005caa8970aad8758849f855db872a1c329a6c37b073a0e6c02f949d03de1a7c135823505aa5c12236c1d106de0dc41828571022229b4236934d2bb65b0c1bd970f002e053c02f81ef161a09f4b64d27f05c15b0e1c98710ac4358f417055dba69a565e1ca8710a1ef2edc5d28bbd21ee3cfa9a6c69f26994c7617b880b83de5882236c1d106de0dc41828a6d0ae211b44058c4b85aa20f2405c80b0ff604441b8836d003a053c586827d05c2312c02e969f0405312e13e805f04460a5a405c111029e0dec36e8c4b05d60b5c147957710161feca6285c30dba0e5c1ce839b2d8649fc00b959704bd312e0a78c4b178a09f417081df263a387ca62837b0dba2f0c5db8baf174a3d143a487a31396277c38e558b898e3602625d31d003a0dec36e870d036e0e4c1ca805f27e207bc00b85eb18954c7636e869f072e0e741cd96c300be005c0f793f088db07441b78371060a15c40888a6d029e11b4586827d05ea0dc4170931d0496520298ec01d0406005ca99822105c20a0c76296fa88db07441b7857114da0dc4182931d0222053c236827d0e1a0e4c02f927f05c207bc1109533002d11b60e8836f0ae229b41b88305263a04441bd86dd2b1610141c9805f08da00740db95db002e07bc1358234abb7123c889558b83a20dbc2b88a6d06e20c1498e870caa6712042478814a90307bc12b953300bd4c96aae9324a63b044436e869f072e0e74379839b00be5b0c00b81ef04d642fe9e58234860b29b48e096a3002d07460a781fb2c1a0c1445d888503a230342b4970908a6596c45a9571263a5994adc8df321a20a24a5b81f300fe1a7c85f531d83f607dc0a7958b05ee3b520e8c1fb2c1a0c1445d888503225c547f192bf14da074430089af051252dc00a97052dea5b2438541d183f6583418288bb110a5c547f18a6d257e170c0c8814f135e0a24a5b81d12ae216ec2f585e9002a07e417093cb2bb61c2c2039481069a097c0e18b29263a2caaaedc6dd0d221c0c1d28d3316162ca445e955fabe2576a0e8c1fb2c1a064418288bb110a5c547f192bf135e0a24a5b8571022229b40a786ff0e0a596c1d5805d03725c4caaf807f0bd607440cd82a92dad5c4e0fc819f002a34cc2f596d796524f06b6b8b2a94b3230c00f472d8a8e2962182c1fb03220c149e0872d181a15a42b695b92e1230a46f982d7296e08bc03f90bf2cba5c4c6b650bf8d220742396d3c1060a58340fd8191029e170c7f192bf0ae20b543968885118e213446d88dd107a5c143299575296e066c154953906f61b7485f8b1128462c7c58b971710c22c22b8bc843113a28946a6868316161d0459150bfa46642fab65cb73169a2e8c5d494fb253e2e42a7ecbab17762d445bb8b95176a508c94f89428e5b07ec9e083051fc615c416a8a6d257e58340c8872d296e53f430080152dea5c14b65870b2e27101c91984f4ae0b1a4441e56f5919e3a3aa7ec1fb2c1a4f041828fe30ae20b540c882eb0e5a52dc16b85c306f61b74a7e96f52b9e531470f97132846437444e94cb108e2eacb6f8b9ea1bb28945118d4d195a55bc86e56f5a98a170c36e86910d3e1bd469981a12a72565e0dd9596aa375314a8d559796222c1c7288b08a9fb0c14a62814f03f60644b0693c105d61cb47f1857105ae0b540888a6d257e170c1bd86dd0dfe1c1437c965b2b9e0eacb89805d0372557c03f85fb0bd652f40e8819b05522ca4a7e8a17144a21d444e94f10e925bd45bb41d19a660742aafc0c909ea3974aaf53c1860a07ec0c8814f2b2e56e4b8482892781565e396828905c255560cf883c8e5b3f8c95f89ae860b58340fd814f2e420c1460685690ada4fb4b828c29022e0b5c117955511721cb441e555588a6596c21a81fb2b1619dcaaa9596ab17114cb2d843500ee5c8c39b86912e510c16b90960d03f6053cb8d9715060a0c0c442805f118e213446e84532b155c560a781fb2e365c7cb9081912e2a053c0fd971b2e4a5c9c95f97172e5319bcb695727ae4a053c0fd971b2c1a121c39990d10dfa5c6441e5725829e07ecb8d960d0d221bd48e0971912415c860fd8191029e3b544469721181a26bab91c7d913121bd48685721829e07ec76a81912e425c56b8a89aeae435c840a781fb1daa5834b919725257e15c4b69866f18f731ec39d57258ace434417186fd05165b4ab91d721029e07ec76a960d03221a4437a91c11c4a159c17182e5051607f403a9076ae43053c0fd8ed52e3f583437f81fb0e0a434495f8191135d5c76abf85ed271d5c6e941856705451cce41d85670e653b561448ed4ae330a2c1698ae980ee2ba2b8bc57105ae1cea151c28905455c56301828b02324674a7c571397522eecb6f8bc698972e945878c4b142e2edc5cc939b16d15c462638fccae1f17ec2f5949cae1b508c44e570b8f82235cb2356c38b8617ec2f596c317895c262b4856d08a6044402f5707822e0ba2b82c1fb27da5c0e181888cae0317bc83b56ff85162722b7ecc5d0f263b7ab7dc48b091e1b6ab7cc2892aab19ccaaa81c500295bde14496e6ade70a244e456f1a8463702b77cbad117a2eca9b1cb51176a4d8c5ca56ed9176)) (q (ReplayFast.packedGroup 6 0x2c2c86e8827059a27c43f6961f00aa2e6c2508b56ac3f2d34b6c8b90a1bb53140278b09113a2cdc32b90dca6b73dcc1a851bfa7960b92864c1d1276217ec9e68563029e1bd4b82839d1a1a07ecb9b8aad051601da316d3cd1b9618b2837d231160d397e6eb83bb1cbd1b065968b35165e45b459c462d8c5a053c9e695e52dae074422f86c119ff170402c813f028a33fa360c62d029e4f340e8845f20de1b0437e83a911a6587a360d6d70c5a41bc0e893b1029e158c86497250d81432689e827d0e160e549ad506fae0a0e740fd819126b518b69e68dcb0c593eae57e88431609372e46f8d3a8c5b5b5c9e681d10b86117c0a7862d2192398c7d583ad258a0ebc2e0801d0dfa01647708c51040648b46e54faba192398c0e8845f0c5a4404b6b86dd09de4ec4b79801d06e20e5483791bf2e6a464cb9396cf1f562c3a8dfd0c903a24ec4b798371029e2fec8df822504421844a10c16106a141be86481d127625bcc1ca862d2dae170c2ba837b0dba52f477094211c3e536483794fd28464cacb65d6cb173d5bce0e88563029e5bcaa10c1d10ac22f4439c81f703f5432631696d7279a07442b085c308be15d41bd86dd2842165c1b89731075e528cb5186fd2ace387ca629717059a288a316d6d7279a07442b085c308be053c34886f50e0618b47708e630e6a5bfc1d390c91b955bfe0e88563029e0e749d896f383f62ab489e828b1b5918b69e6862d03a15b764208b16adaf07449e686ff08be1c141d784e91c155a7e12b969eac3f180430193d1002d309e1818c26abf3399459353cda79a0dc4ac0c83d161a54be13d8b26a96756045b4549f9abe221a9e6c1d1029e07ec22f93cd075a5c1414596f2a79b158c9d89279955a5bfc89e4aad851207cc17442cf850649e20e8c1d100360dbc1b88aad059e15a28c4c6dd0e163eac64e919288db151c2364aad911a15c4536883d05aa4882167d3cd03a20dbc1b88305059e006c0a7972d155a5a0c3018f4b244201640998cff91a60d5c8c488b2955b5cb49e685c303a20dbc1b88305059e007400d814f06f61b74556807b293e52ccab895f9294654bc37e96af19fe581413d96ad00b2032c5305605aada536a67fcf632a722ca467f970ca69b54f49a68bbeabf30dbc1bd869f072e0e6cafc95cd8dea57fcab896052bfa5b5c41488471f9e2e4c5b185312db955666c582a8aa5f01ecaac54cf9c3e5c6aa59c36f003652cc2b8519ba3362892a59c8eb2c3d527e1b7801b073a0e54b99839d0a8e383a556c5c32e625cd455695d31b971b741bd94b3299e55c400e8dcb293e1bf40e694bd1b0a54baa4fd4a306f6533ca9e95711ec60ebcac98fdb1f560174a4f827b036a0a5cae682eb10ea285c6a6899d2d82317479f8ba2aba717ec2ff8016a967007437a81cd072e55c46e58d852a592ab6b98837106da007400d837b073a0e54b9b97352ae21b74385919319962ab464e95d29f57573ca9e95711f562c440278aff16122c2c59694b316695cde2ff96438a7a590ab9ac48f0fad5cce1bd86dd0ae229b4b3a8f4b2442523c02c957115622ab4ae957318bd617bc00b572f9722230c5d1572d83a20dc4b95cd33107a09f457b57299a6609f4a758b28ae4f0dc41b6801d073a0e5469991930e155c26b84801d036e1c2c1c9880aae4b0e543855721963a162458b534d97722d5c5b58ba7269a2e6ab72d6e5172943261b88d331b970dc41b6801d23262caca62837b0dba5c5c5128a23145235346568e4316524324a9e94a31c3e372c4e650c98dba2c741bd83971fb643245d68fcf16c659dc702571f84fa0bd4b87571b9a9a37f434194faae2f52f4b8657159e7e2c22b89c1ef0e1620f416a963d046a094412686daae1f0b841258352ae131a7c1cd880ba796202c02f566f84da0d5a9e6c14f03a2006c1b782cf279a59bab6bcb412996013ab37c8e92cdd424602d9090acdf15c4b0fcf1f1e954f369e682cf03a20dc41b7814f0ae2587c41e82d5109a3b2c1aa561f9c160b3aaf1c283055157264749597a79625729e6c1d1059e4f341b785ef0e0a1bfcacb9559aab215c2acbc5472ce5560e2948535168d4f360e882cf029e4f3431a95b4a79b0dbc2b885ef06e220f416a95c8859f07441b782cf0ad11926910966e88db4f3432442cf83a20dbc00d846d059e15c45369582a82f544459542cf859e5c7423681d106de006c0a7857114da3d2c910959702665724a8250f783465442167c1d106e20dbc18290f7282e17b42fe82cf06f60e74a4e5417a1ee17b4300955103a20dbc536970b002d43de0e8836f0ae211b41b8830514da053ca0b961f00363d2c09980592442170c1b8836d06f61b74384871121ee578c477835723124fd436d50f7aaba55e487b561f829e0744236836f0ae2006c7a5813314da48848e895c991da17aca40c35704da005aa0bc01b06de15c453692210d3e59d414f8b0ca78b1d049a6c6570f2647f287bcbc5176e2e945de874121ed4c964468399278911b62368e71161911b60e8836f06e20c142b8811114da00740a7846d11765c74acb9505282e09b4992961f08b218e49e58356a64b5b5caae95972a0a17a4abc801d282e5c7413688bb06f61b74b84953f102a1e3c9a68393264a57229a6d71d282e22ec1369481029e017c9e5962126995c26aed96d7ab2e007434f839b269a) (q (ReplayFast.packedGroup 6 0xb340e8845f029e4ec4277960d16190b360f881d108be0644316857506f61b746b692c5075e1becabf92f31786167402f964d24dd07c631681d1029e1a440f893b1073a07ec16685652b9a07dc86e42cd83a207c40c8839d03f61a449d886f30c5a15ccb2681192dee5c120f8c1910de61bdc348862d03a2117c2ba814f06f657b41d3801b06da15cc09c805f03e24c0408d815b19360b34112cbfb044a0eb61108350859b55fcb0a41f180be15ccabf8d332c9a045c733961483230b346e581f10e1206440f88d6d03a2117c1d6862d059a15cc00d85a70ff6046c03d859b22020ebc203961118224b142ba8c7517f60894a4f4c75979652cc1d6801d06f61b7470f82091a3e2c34006914727e2068ca7747fb83e21c240c881f11ada074422f83ad0c5a0b342b9811718220c0ca9f9101029e31d43fd95db2d850b360c881f10c5a053c16691852bca4bca8c2d1850322074422f81f1075e0b341d6801b080e54fc6b6862d25e615cc2ce811b02b623ac32751858322074422f81f1059a556c1d6953f258a35b4880862d029e4bcc2b9859d022e017cb2685bb0922005c475971f2e110b360c881f103a2117c1d6801b075e101ca9f8d6d0c5a15d41bd86dd25e615cc2ce82cd230a046c0ad864f1176235491f5185829e074422f819103e20eb431692f322020b346b68573022e4614384526fa10a216c5db5185ad5e235400b87c1116d0b360e8845f032207c41d6862d25e616746b6857300360ebc203953f059a046c0ad864f11da1c22166c1f12ad2074422f819103e218b4979859d05992ab647683528fef44dc2b941f183e2372c3fb43fd8b9e2d6a0f8c1d108be18b40c883fd03e20dbc3fb801b029e15cc09c811b00be17040ad88eb155a0d5263ac00d16191fde3fb83fd03e20e5c63a4aad84560d623fbc3fd03e20e5c38783fd03e20dbc316801b03a206440a785730272046c0ad845f0b82017c476826f06b10ff60c8862d03a2117c0a787f707fa1c0caf288b52bda231cb2b43fd8fee54c41fe480b96be12845a243fd8fee538c34881910c5a074422f814f06f6550420383fd080a0e5ca0e880b2c662ab42e08111245a4cfc45c4aada4ee167402f964d0aca2ab489e828b24dd202e8c2949c8fef538c34f8691032218b40e8845f029e0decaa88703217257b41b68d330ae604e408b805f2c9a4a043fb859b2b2254aa3fbc1390b7615d436e85c1266257f49e5880b002e1244249864106a22c941308b0f26324fec3fa87f7284656c29fdc9f313e239f46568e4116a22ddc5b2852727f5554631681d108be053caa8805f0222051491682e305120a2c2b98cd9086e10d40fe926eaaa3538c348862d03a2053caa083fd080a0e5cb1a85bb2aa212442b295ccaaa3053c0e8869129c655041cb963500b21a7c316845f1c7e202c8408117155a01d2aa0d4e30e1d539e3208356a9c71a7c0c8862d03a2117c38095ed074e0db42b98139022e017ca718303205e20243fd95db27e1538e0c881d108be1c04af6862d0ae604e42e082cd80be053c1664bd1aa061af41dd8b508e0f12ccaa042cd91da565a0c8c7070c5a06440a7916683231c1c31681d108be064488091110b2e2f44b0285a10b4615d41bd86dd059a07ec00d836f06e20e542b9811b00fa2aa470f94c529b2539c02a96ca859b1c1c31681d108be064488091110b2e2f44b0285a1276213bc2ba814f06f61b74b0695cf2aa2387ca629567059a288ca719716aaa34ec4b2481f717f5064638381d10b2e2f449d884e90c5a053c3488703073a07ec0c896352b9a0464a95851f05125c125e8c7070c5a074422f86ff2cb6006c38290d10b2e4ec42d1814f0ae62f44ae4811b00fa01ecaa887db2c31583685d827d04465b229e6d3cb06a52f4638386ff0e0a4344316857303a2117c956965b2762053c5e88bfb2d461ed43ff8225002e056c1a852798caa250a383d279279a1c1c1ca960cad5f1efc45b880909214f369e6814f0c5a46e2b24c5a1276258d441d8677227a0464b695635ac9a07dc2b28435155a44f4b8c82e4abb707bcb24451f808600fc28f53cda4f2576c0e885a124f2165ca8293b10c5a053c1bd86dd03f64f34ae6811913920a240f996e2ab9b15cc556913d051633629e6d3b103ee437441d86772c7e44f293cc39d2c1943769d8873b0aca49e285fc26f217d33fe37a86fd075d18b6316814f03a24f34af2845f21ba556c6e58cfe9cbf212c72f462da79a18b40e8845f21ba556cae696059b9655c2ae6c8bb2c69556e37f8705075d43760e884e9279a3a0431650c9844a1cea316d3cd03a2158c22f814f06f61b74b6b862d0bd217f42fd85ff2192437420383fd0e061bf428e92fb2ab6372c2e094a32d5e01640a1814515625812aadd55b184e3042aadc5c1027e0514916824b06a14376864862d0bf617f42f493cd2dae07442b0845f06f60ebc348869f0dea5c145548dcb0dea17040a181452e520a7cae650c98c5a17f42f481d10ac6053c27493b121920e540fd913d155a0a2caba50c983a216849d884ef0b464f3431685fd0bd25b5c2b1856108be15d40a7837b0dba432488083a9255a5cdc00d801d107a5a8ca9e870b2d3e46fc86e95cf2d9e4fbc14f81a3163e20fc343955b178d4d6e5df883f17454376134953d298a170cab3935b05d64fbc14689eb0f1e) (ReplayFast.packedGroup 6 0x55745e18b692aee1c3432a964717320b2c0a793bd167e1b74bba8aeb155e29ac1f385c32d66173c2e985d518ea07b402d842f0ae64c04b794c758ba62bac5578a6b062e226cbb18a1712972c9c6fe827b18ea364a0f6c8590caa07b43d692b52eb107b65ea891b12f207b2165c68b0ebe4c9a0f6c94b0e2623dc08f8f7b05de170450b8a110ada37f44ac80f72e9207b416553bd84fa0bd4bbd93bd2ee22f84170842f2c7e045c0fe8675253a005a9decb9916d22f0c42c8aeb14d61f7418b9779114210d43da9343250622ac39c8b7b1cce4ef465b577b8b865accaa097772ef25dc45f0842f2c7d5de619083232b3d5dde3da84b1079e3c9ab23c4bb11da5ddc2f785eb2b3e1edcb23577789765d4c9f788ed293f527cbab826f0f6a1edcacf817906b558fe941963eaeeb1d74ba3932797a6365a0a9ccd112aa1a2c48988f7129e2f540a982cb264e0b22bb9d3b127d954560fa9514aa8319d421b9540aa2f4ec4b6580c72a2d5dc613e927f2ea95dbe3b3842f096e0e7c2cf8464aedb0c5c1a95769a76207dcbb48738aed7165c4769252aed3159417357678c42187c8dd8917132212941c584490d055d968a3888c8d671acc28257639ef6098abb0c99109495d7e1778262aebb4fbc1aa575585c60b840889754aea71d9c0a79752aeb709ec1e783cb284e1f4c8224a4d8cea2932bacc1bf0f5a364ababc4bb11da527c3b49112a93f017c0bd949eaeab07dc02f57538ece10bcba8c59908c95d3e01d80390d755d3660893ecae9716343ae8872a4df15149374e0d8dba0dec70681909cef088c73b5749801206f41e186baae8f0e2c3ae8682ae8b11cc47e4fd790c2227451189e1195a28946a6932b011a3d145018c310896086409784711fae23f227fc96312ed11de6688cad1af10da623b84ff06d20f0aba1c2fb11155d06470888aae7f12ec29f8646ae7b165c929546993c232b44ed94ef18614f6651193d928d15cee06e83cb00855ce6a1382aaae6f01749fc573396721e8c59d572d89422d62b94c0c509f15c9eb9381b1182201b2b93c22f0ed619a40d79147085e4ddab92cbb5172a3fa43f6571b8bde15b2b8cc4170e355c562c985911b115c4e33484372b2e01c4b84c5730272454a15accad13c20ad47804501959e2a4c28056d184f61aa414d866b0cda5b42b7fc69d0eda49eab64c65f0d693a86039847713e637f454c41c3a3425b240e18ea0ade71484201851aadc759249d890ccadb337e44d556d79bf227eab65c0c72aa15b0e07889972d855b260cb91a0ad870fd41fb8445094d5abe2f188a6a03b2c34b378b26856b0bb417782b5203a098ab37c27b1cca19ac33686932da251aa681c3171a05596e7108e64acab1a6c0c85653a79650ea790cf2105cd59467248e98a8770a0ca1d5649a76215b2b22d61b16ad58d62638b16ac372d142c48b4aa10b42145f156158c024d2ab08cb5707762df2af9c0172bb70b6c2188572ab9b1efc45b55cb895a2052ae4c30318211c9e642872729c24a24b22408f8516023aacbc43706f21cd42468aa8aacf346c44f5551a76213e2aa0c3cb06f154fe2b68569022210ac02f54ef8aea105c2b454e38232303489e82e30ae64ec498c814508aa1702a4fd319286951a66568f00a86b1934204864a844b28dc11281b2a83b2c349fdc27d12414cfe91685c0a2ff1edc8bf53198b3257ca982caf50a414b1600b92fb23bd4a7621a87b50e6949de190966ea4df165c278523f8a4e3f428c4c8a1113a091cb548aa714c62ee45a88b65172a162494e8d96a30b154c27851678f5a245a710d4291c41437e89e93b0a1bb1e8c4cd5085886201e2840c431002d399e02e93049c4307c42904d1f9c420b9c12a820298eb06ec154462d83624a02112c22f05c907c6335866d007d07465d78a99176d053e0f8862d029e459c0c881f10dfa074422f8cff0b461bd4868862d0ae631d498084ef0752006c08d815b00f601f4956801d220244442cb85a12762053c11286f90dfa1bd43eb919323125b3c5874c75832207c40e8845f19fe1bd437e92ad107a43443168573075200742cb85a1276213bc88086f90aea053c1bd86dd18f634ccb89960d2c7a0b5416f953d2326101cae782350f1e1f3413094c52ae2559c0fd887317722e9c32b965083f7285c50c8d4d1c925c54ae541f183e218b40a788b5119a053c0c8862d03e251bc45c96270f9a22d48dc935703a215d40fd8c750dba0dec45d8f63210907ee0a781910c5a07c4a3788b92c4e1f3436388b5117646e49ab81d10aea0dec37b8c7503f64e4c1ce961498eb117c71f8573022e4202203c017022e15ca0f8c19103a207c42d0845f18ea0ebc37d859b080e07ec1b685a70c5a0dbc2b993010036046c64d8bcb02b630442ba814f06f61b7486f8b0d17f6451c1d64c7583a207c40c8840703f60db42d3862d06de15cc00d811b02b601ec03e801d1822117c0a786f3161a39a48a394690fae0eb45fd440783a207c42d0859b18220644316845f0aea0dec36e8c75220235b496283af2c9a101c37d85192ca931d63488d33164d1fee2508b46859b0db4a1a41f1832218b40e8845f029e07c416681fb00360dbc2b981390236017c0ad822508be44041b7857302724c0400d811b193655e40ad85750ff6165cb0d93ef23a11feeabe837b0dba0ebc37d9652859b)))) (q (q (ReplayFast.packedGroup 6 0x49520c8d01d03221c22bbfd541137604648e88cb706460c84a16577b94725dca9b4c27b05520c5c9b4889eaeef06045cb49b7a7de0d422cac051136e1652b14c13b027a0a62767cecf2c515cf65b3818116d55a4e5bc818116f906460c88bc4a12720548498738a9df57ec2b68af52eed527e6c49471a01651c45fe510983e606ac9f8502185120b9a0c8cd410321100e0b6902083db09541714191a03a2e940f695772aba54145e18191293e1c342f485c305d62ebc36e8403176e530459f9109161a4fbc1cf926ea2131e8c3a48b7b10b219545758aaf14d62da4ad684c7286a266c4f18a17144a0f0438e887b114e0794884549f83da4074abb88bb174a5574a8281910e1a0bac5e18859175e2bac53586dd2e7a2da42018bb70e921e8ca608b3f2ef62decad6943513c6285c61894ef10f550de2ba8568a86b131c32a8d4d198a37f449d8f3f18d62b246da827707063fda99dc4272efe1192201d66b2d2506460f695051176100c0c84d6d84da1edc99d419183da54140c8901d11765cf4386419183da541445d8191080717ac2f7959f04da2c9c1938352832340743868b0d03da541425d88bb203a5574a4f977b164e0644a1a817b02f2191c20194371ada0d4aa1bc7ff04da09bcacf805f084e12426b6c1ed2a0a12ec45d901d2aba527cbbd8b270322191c201943502f205ec1a383272b3e074402f9437084e5dfa0e8c27b00ba15a42449535046249ea0c8cb7b0aea4c64137835b0c7e05e402395ad161a09bc25d8b690dba0d4c193959f03a210340c88d6d2eff1fe424841d184de0ec424681d12a6a275c9ce8c872efb02d46a5577b897614fc3278179161a14fc593975b0a31527e0f695051176527c2f585ef2b3e09b43db933b06b5527e0f69505203a22ec386966b293d5de631a93d6aeef4c0429054378972053c2329535286e109c3ed571993be5c62bb8c0170c2d5dbe9e5832106ad5dae00c80caaed337bcbb3c28b107952e6a5c872916f53b5e4308ed6aec72d1c2e78b4aab67022c04386269faf291c5638b510f4622747eb95b29c970eec2ba93b104165d8c5128a23145233146fe8cad1c86392c28682a10c421eb40a48126aec7216432a90b711425d5c4e08ff10c4205d4131575799a232b46d9967caea7022c0428acf07760fdaba5c283063e5d269e59754acfb5454bb1566b89725d4ab23c58d0eba27328b3c8590ba617547bd97631b12459c44f55158ebe0bb477654e380f210ea9ddd3bb002938d60d18e34a833007433a9418a7771edcb3e53458cea10dc51c4f2193fa16244f44ddd8516538c9a280129b2f19d421b929d22fe101a1dec143053d07b66a0901d174a55dc36e8557178654546ee8b3f17864074aae83bd0ff22014401873f174a2ebc5758a6b0e1a0f9c3ee95770dba1da478a8767023e07b49dd8b99009e3c840b88d972a2e2da26cbc8590caa365c2c497750596284450d88f7190a390c4c986231a1212929ddc17b161a3c86184835a83db047c59f85c303da545cbb593ba83db170c59f8bc30caa2bac5578a6b07ce1b745b48f211732173c2e985d52eea0b2c13181ec9e43170cbab4ddd978640745d295770dba155ca8a83bd203a1c343ee87691e2a1d9c6ee951716193776abb901d0e1a2ebc5d2955d1786591c08f88590e7e19545758aaf14d60f9c36e8b691e422e646cb85892eea0b2c50b8a11143623dc6fe8c851c86264cbac8d091bb93c860889319161a09f493f8f20ac8f044408f873f0caa2bac5578a6b0dba170cb248b692c7e2e642e985d51b2e5dd41658a1711ee37f4bac8bd4ac7f4c649f643bd9a8240745d295770dba155c5e183bd2a2b54545d78bb70f4621645758a6b1fae22746ff81d0aa2b40745d28bc30dba2c342e18baf176e2c9c9dec7a304f651a44eb8a231b6a127624e9288a56b278c61843bd877a2c32941c117227a59228e8c1190516538c65b82e90bfe07f400947858cee0a243c24ddd97aa12948dd862298eb4a0c76a842f279522ae14594e2877b2f0c42c901d2aba053c5d28baf0caa2bac5578a6b0e1a0f9c3ee95770dba0ef4bb7926f173222ac59f8c75256a2dec53e91d1144a288c5148d4d1bfa32b4721868b2eb23dec993974b00a223dc4cb8ddca64f1eac1e086b49bbb2f542528ddca3a355dc5e193ef10b2228418b8b2704f63de48e8829902fa0574a92807b2cd54ad6bb793ef0a76550486084f7276203141379515139131d693785c32d6614ecaa084f7018a252e6dc851e91575dbc13e927f2ee25de421a87b52ed222aa1decbc310b24074aae814f174a2ebc32a8aeb155e29ac38683e70fba55dc36e8b692c8e2e642c49775277a2cfc1658c7512960ef45bd8bcb2686339c684889d048e5d8c50b974914350ef616586552eea162442c8aeb155e29ac1f387dd2a8217fc2fd959f0f6e59f44e48095264e28945118a291bfa32b47218f7b00a2243c4cb92b50f56434c1de532791420c5c3e98b2692972e64165885915d629ac1f387dd12962dec9a18d092ecd252e42c83e70fba5ddcb1f93270f5634244a58a24a64f2e6416586552eea16245758a6b2ece288c5148cad1c863dec0288997264d5d9e32a8b992eea162442c8aeb155e29ac44e88a10f5a5d8c50b8a1b0a665d266a68e432ecd58fea138b26a64f2e6495ac4a503b531d65d7901d174a) (ReplayFast.packedGroup 6 0x2c82ae1c3270652570a519c6ff0e0a165c64b97a502ca28cab0ec4fb297a387c7b194a31656247c58a8b2912863014513889f162e225458f491f8f462c8a0e8c5951a7e1bfc38286dd096647b4a5181d12c3a2dfca5e8b4716fa2ddc5ad8b730e920e24a6789e316ea2ddc3a4943526260ec448f8490ac3b150466a8519090a4e42a1acb7f0f462dda0e8c8811a7e1bfc2ca91ed2946387c7b187050dba13eca5e81d121ef2e7c5d58b63169e2ec43a484c70a4e0e2472a8d8304e602d4b0e8b0683a3165427d94bd110234fc37f953b23da528c70f8f630e0a1b740e88bc717722dac5ab8ba72aae375c4eb8cd1161e43dc62741d189f652f44408d3f2a7647b425983170dfe387c38286dd03a25fd4a1a91b516a22d6444f9469144546d627d94bd1c3e250c4eb8c0519a2289c44f91b507123d22bfac4fb297a2ea45a68b61174253ec1dd84c70a4e275c4ee91ab127e09cc582850b2a2203447cccf9918b150d68f6886f16a22d645a292b5263209bc889823306b618fc88752b58e922cb45638a470c8e148c2b49435082e4ad2437d1ed128621bc4eb8b6519a202340d1951115f9074669f953b23da12cc37f8e1f0e0a1b74bdf84c729e25f44293886f2fea15d4326817b068e017c0e8934fa69e2c42bfac389274a2f3c87b8b08afa32d443d18b5890df131c293838910de25fc8ed54f1a9e22ea2bdfcb650f462db2440c599084e15a22cacd3f119e22d4b0a88b10f821fe40a785952f4a167c2d1832f1ba916562ca8d3f119e22c43e088b52c2a220437f87051a620cbcbdf8b21282a005400980171e4226c44c789b513fa1d2498845959a7e233c45887f9029e165469f88cf11621f043c79615110222d437f870529465f7419797bf29364b4ca0a80150026005c4d8898f136a27f41dd874926255ed660c8c210f925fc2bd6c229045e0d5a73ac7b3116134fe73a88bb2fa25ed469f87089d57168475555599162556445a47fd8efe1694442459591621ff4bd6412d825a1652bc6d7df2f195f46be897b5832239d445d97b4afa339d40c897d9271d55669ca92e29e4f165c2b44e75a4d23c9cbfc97f52caa064436e870f2fa25f7caac93952de639d49d59580a72315a49c88572aab32ef4aac97a30b3e4ec458697fb836257645935559976e2f0c3a18baf0f222cfc434865d2a965f645b48b7b29562ebc5cc8589261621cc1398a17164e37f41959558aff35fd4a9881909e4f5fd40c895311e4d5fdeb7f8b0c9e4f5fd4b2a81911e4e01c45f2856d0ad210bcbe887cb2b3e045408689c900be06b480d57d183224f5ebe28b269e4f5fd4b2a926903223c9c38797d127ae5f66bee8b26a7af1f24bec93d6afa31f2c3e496552fa15f669d8901b2caf06c45864f27afea19a4b2a926903222fbcbe4870f1e4e595cbec959f151a0cbcbc688d90b82051409f8350afb319a4be4832d116e23649ebd2f72fa60f949eb5657886a5f64b2b4f27832222c446c8f26afeb49a438457f3ad1215b2bf8c32d065e567a985c5892615408ea55902316f55fbe3c081ad0d515fb6244843a9bd32ce459e8b2d167637a45984e5b803a19ac72d57eb8b425e8abf4cb750f222de2bf3ceaf11195f9603e801b0862046c2b957e3960a195458357e1891a12241bc8078afbf01f403d87d4afbb236469857db91b2492abead1530e4a1674bea57d98f9210d4bebd7c7263215a2beac10d0add4e5624693949ceb02b473a857308aa15b2a89ccad091201f47b197d50ae615a409c9512afab20ec34985730ad2547c2ba887705d60a7497c53d78a9e4f5abe9c0711cce5c22be8c6692a825bcc41e92fb02c6036c01f857303261c9435457cfae121dbc80d97cd84462feab84c43700e25c24a0c57cb9c822eaabdec83b0d260a5a793d7bd079e4bdc7935645ab565914b5096c525ae5e7abd0c6692f415ef6bde81909e9b19747a657c98b464ec48a9901b04461cdabdececd2f7a4c1419696f325895f1e21a8a38af8b0cac45c57c3886a29c28b0c013002a45844c757c1975a2e7c59c96c50ea6217c4394bef885e2fbabdfc32d065e4b82ac4d5892f455ef6196930525f55eee2318568af6b5854bda57b983d22412bdad7b5164d5ede3e0832d116d5ed6bda91b9067a567abdac33b23715ece2a98a9caf630ce44558074a53b19a494e57af8ada19340ad81332c715eb62cb8c9709f21934bd5c15b2a3d5ea60d893b123095e9e22a8572af4b15b427c81652a3d5e8e2b6951f09f15e8639b92170d5104be6688cad13c204ba340c681142d5dee21a977aa2130bf48845269832249a48dc8e3b0f825e6e8d88b26a4d350ac0c84a33a4d256224afc015002e263a440c5fd11025e6a10cc74d146504be42d89db1e8a280c3a4808d0052112c175812f04320b846c481df130e1c744af871ea1bf158c86f579fadca2ee2440d78f2de658548dc87c111015e7659c8b31165a54246c04dd5ac72005c6ea579b8bfa5e3cb0a91b90f824c149625799867622ca982c5fd02d205942b996f326095e5e2f6859d2f2b05ec3265793866e1e1403b43058cea10dc18257918e6e20ec17456cb80b25b2abc7c5fd11615e361978603116d5e2e6028e490f3a364c11d87eeaf13168444488850602451c23084572f0f59d427c578583ee023abc1c11900f15e0624487d8a6db23946ef501da6da)) (q (ReplayFast.packedGroup 6 0x3d4e69f8f53236b1c148b3c54d10a5411613d942720893f0ebfc851a9ea734fc37f94a3030e342c423870526723a466dc81d11d222bd42b985690272399c78a81b528324ddc02180a928d53a466dc92f30a42564452693910ada56942178e670b8205145584ad19a7e1bfc0c38d0b108e28ce59b8b91117e57442cacb1f03a336e413d96cf107a4a2c33a95a4830f34fc47485951a7e1bfc70f8f630e0a1b742ab81d1030e28cc59c8b9f17262ecc5d58b4f176222fc65194bd29c25744590883f0e9222fc6518b750a562b7c5518a5f04f611dc022897f134a27045118db109363fc46738317125659f415589631432034420f89e50a121c7c26981e911e928ce0c381d10b2a34fc37f8e1f1ec61c1436e8ad1178e2ee4a658b571736555c65194e516fa2ca429589431cbe30140688a27114e0c5c5194ad1830e07442ca8d3f0dfe387c7b187050dba3f0c5688b5917763d4c5ce8fd716fe0eec8da8b2b162229945ac8b7f0a5609ec0229167107e275c4ee8cd1195a261404683f7034618747488296a36b2c445958a6504f611dc4eb91679b6e06ec62c91cf05513f5e29e8e0a95a31b7469f87050dfe16540e881871f86387c7b18557108e328c7eb916716762ddc5ca85cf117e42dc45f8b770b9e14ac1dd8ae3154e298c423883f15a2458c1c389cb14221a2cb3e8f7b19ce36245128cc51bfa1434bac80d5122d459e2ab86dd1a7e1c147b181d10dfe16540c38fc31946459c7ebc84716965d8c45f8fd6a2cf1e8c36e8d3f0e0a1bfc2ca81d1030e3f0c3a48e1f1946211c41f900b22ce22fc5b895b72a32275c1bd8cd113c2023461881a32a3a105c53296cb163a4626aec859f0ade5b5408d81651939459e3d188472ba251a49de89d724f22c62805c8471662250c6028a272c0d3f0e5d48ba11722211c45f88530a7a52c4a7d8dff1dad061e0e885951a7e1bfc38286dd2946061c5cf8b9317662eac5b18b4f176222fc3a483891bef4e6c5e98f3e8c33068c782418783a2165469f86ff1c3e3d8c38286dd030e2d045e38bb92aae2ca45cd8ba716ae2daca658bc729463f0c5878531071209ec78281a3189e272c4e98c8518a626146da9019037618646fb82a89f87013c78281a3189e272c6428c531f85061e69f86ff294607442ca87050dba4da40c38a5b153e2ea45a68adb17422cdc5c894ad29e2211c29888bf163e013c13d918927320a841758299016a1d3c9cc8751117e3dec4238d8922ce28944ce8dfd09c2434c8055167917e211c8b38ed6a313211c50b8a111bfa32147e1d2b51b69061e36e8d3f0dfe16540e894a30e0a4da40c38b5116b22d2c5968749108e22fc9cc804f142e2c546a68f05034602320c3c6dd1a7e1bfc2ca81d129461c148da93691c3e0e24a1a88471ec61f740c38b3b14c62a9c5718b950a6222fc02782cb2eea2c8c78281a3189e272c4e98919190a390c50c91672311061e1c487490f463d1498989cb13a6246401d83b107720ed462989df130a286428c8db518621c749cc8523030e295c7e18b34a86b34fc37f94a30b2a3d8c38286dd1ea63d245ce89d31232162429889071432137c43d80b505d62c44558829900b2399ca77536996be2cbc5b28b6116da5efc45f8847009e51a44eb8a231b6a2c5c95ac1bb26d146d6a518f63297a46d495a8b5116b22d2c5a6961b2fa25d8c45f932aa56b3f6c70f92b517522dcca7894b10d994ad6a5e94a307124ad4a1a8b77172a5e7c2e78728a86b528c3a487a3299e546450b96a11b3a2dc295ad2bd19163d228dad4bd1c3e2d7c5ad8b2f14962b2c5478b4516c22db4bdf85cf139e22fc85b8a232eae46d2096cc87025a370a15cc2b9163149462a08852a1ef0e24a7b4fc3a03251c448fc43f1322129a0e8c5951a7e1bfc38286dd19aa074423694a3123e2dfc5ba8b4716fa2ddc5ad8b73286a1d241c48f45299e272c4f18c5318622c646da841703764e44157491fa94652f470f8f63123e2e7c5d58b63169e2ec459083890e92131c2938e551b0609cc05a82a9160e35ac530446d8b2e325c2a3846d2f5613d248fd4bd1c3e3d8ca5182b9123e2dac5ab84c70a4e0eec43780d114673274587491f9c3e247c5a88b59168a2d342638a3304e60aac1548afb11e634941839250946724e48d589cb13ae02346da81a315f606ecaeb491f9c3e0eec48f894313ae2774668893f1466131c293895b1f86142a519cb6516c202340d18f0515f9247e1dd8e1f2f7e53c42638527071221bc0688c9d055653dc13990f290df454428581bb134a0aa4139895a8573528ca5e8e1f1656247c58a8b291286275c6689663162e0e2458f41d18b2a34fc3828cd50dfe1b74519961d00fa54ec0e88b7f16ea2d1c5be8b7716b62dcc1c48f451396314c6da81bb2af62bfa0e8cd3f0b2a1b7438286ff19aa28ccb0e8881294652f470f8f6321ee1b7469f87050dfe165466a8a332c3a07443c78881096654eca518317297a18547b1855705722ee45378aef16d62d5c5d38dd7098e149c1c489d72a32321c3a5874d09ba04b609684e2857334fc3828cd5297a1bfc70f86dd2fea21bc5a88b59168a2cb43a484c7256a15d4bfe89cb1232277c49c8a190e3a0ae443d57fd811a068ca888afa90df387c43791b4ac3b587458c83270652505266ac54119aa5fe628c8af52721587618b95c32c3a) (q (ReplayFast.packedGroup 6 0x344c805d1772ae22c545928b23162e4aec58e4d13acde03e24d6cd130d69111eabd8d3f01f21c0c0c394bd088e2dac5be8b572c2e131c29383bb13ba24fc28580d120162ca2223d57b1ec634fc07c87032caa061c36e8557088e2cacb6e8b15297a2c4ca118b2505b22c6487a8b22888f52f413d84471782411c5bf95f116b22eec1dd915b25ad1406068928a888f09eca5e8f6328464d8c45e8447148e2a2c5638b45165a2d1c5a88841098e19743a193d9113e475c18b82b50552275c81644479ec652f45769363117a508c13d89ad088e207c41088412b1e2d945ad83171cbe0eec15480d10376443c2919150888f22f430a84471662293c5498b5b16ee19742808a251446289c9ec8dfd13c2392426684cb1532434c7a68fbf11f20ee44c5841e8a03227444f90ef1d420c6c2804447917a0eec2238b3b165e542432e852725e250d418b8ea2888f0eec80580d121ea2d942938446a1eb22f432e92d713ae301465689e1144e3c0487a871c888f22f45318aa715c62d94263863d0a1626944d48cc5190e32b46948a25088e28f4776975f113d402e13d900a935b22f4a11827b0e7e1d6c3a187592da22cec5318aa715c62d945bb81af2bba0eec293863d2516034428589a9135a33146028a2521a6250c44f88350cbe02ec4955363a84609ec5bc8bb516ce522c5a994bb0a4e375c8adc9dd127e142c068900ba5724a2a576d4bd1ec657fcab88fdb2846456c9b187431cbe03445768b4b168a2d1c4e78d1927312bb63a1865d28463d8c8058aed10822d7c77b8b5a9cbf316464e81bb062e58245ff4aed8e86508c7ed8e5f1c824e5c50b84a1198a37f45768b709cbf1d0c32e94231fb65a84b228ef71cbe275c6028a5715362b5c2f082b5144e4a229b1d4bd29fa2ddc4199362a2b73f6c5bc948b29be456aaecc6692e2653d441e946d098a1482aebd6d72b3709fc95c557b81f253ee0c394faaa77039c05954fba5fe19a4b2a97131b725b5aa67c6690d52565c0d881af26ee10d4a678df900ed533e3ec97a0a5ff19a473240f9a99e2e9c32a8187177e03e497f8bc70f32532c69f94a30dba1c2c76785432a7a14641d88da713ae334434281a31e0a2ca2a67c0f925fe533c0c38d3f0e16150cb798b1f24f21462982cfc3109a22d4aac88b1260a4ba412e92c4a5ff34fc0c3870b0a865bcc28c88d325fd53deaff957103025cf45a98e93172d53be1c48b58a99f061c07c94cf164a060459554cf830e34fc38585430a325bcc93cc0df2eb53b3e3858d3f0a8614641e58ecf2de636e43aad5a514c104b6263884b0712149c93c951913ae1d5c3aa812ca86b3274068886ea77b10bc2cc8568a72f4e5c43940f99a7e03e40c3939b94661c2a725ce4b168528ce2a5910e81f3061c69f80f9174e28cc9b4d339165128ce5be884b17362efcab88bc729ca551c3cc8149913a28946628dfd259e3adc06881bb18b22ca207cd4a3030e1b749b48f632a7a03e45218ac3167a2cec5988b2f2a122a1c59b8b352d6a1e44107884b0a4a230c43985d1142e286c6628e430a12052431040f99a7e061c51991cf2736061c69f8a33239e4da47b186dd2a7a387ca5188d3267222d445883170f1e03e4b428b2492472d7c4618b6681f3526c58b8b1d16322c942c4930b00aa21cc13b802907060e2c50b8a1116462afc5418d4d041e03548fd85d102e603e4491495f8026257a8e7d4a3239e2ea29b4ca331a7e4da45a1933916254da65198d3f26d22ea49cdd339163d4da60c38a33294634fc8e781d111a622d4458832d065e1f24560533991a634c28e7c85f178255c45b69047173a530c3a9858910e6285c5958d4d133a37242708ef1834602d4aea4a33830e1b742368a329c9759fc59e4a33912255c4a518c471466566a623cba317422e44a568b731de240f2519c181277a2ed2236c1d12cf5061e2368187160d21c65d98b93117e013a0c3cd3f0dfe11b40c3859583a22c82236c1871a7e342c37f846d16220744595446d830e34fc37f846d161e0744594446d9a7e061c2ca846d108e342c37f8a331a7e061c2ca846d1a161bfc43888bf2a3a074458e48719a7e1c140c3859515a211b44238d0b0dfe21c459695d103a22c52568c53d1f8521c669f81870dfe21c457c81d1162521c669f88e9030e165423688471a161bfcae881d116322994297883f108e1b7451f8abf15062c742e78e4b00e215b4ac4856913f63b2c0b2842f04fe311c1aa45959a7e061c37f94a315a221c469f86ff239e165295ac6ff163d473e69f870519aa1bfc38291cf03a22bec57f889515f9473e3828b151632225458b48719a7e061c37f88710b2b2c1437f859490e334fc0c38ad10dfe528c685954710e13d4e49f893c90e3195469f870519aa59ac42386dd10e22cc45979509165a149c57c89bda7de38d2438cd3f0e0a3354b3587130dfe1b747a98afb15fe054e42383bb0a5e2bf42638cc9098e0e2432a88470dba476c4bf897d19a2321c62989a3137a36cc3418dc314fe2aec93c97591b02164c438889b02a53d4e9f781d1162a3d4c297853516b53d4e58c88472c6a195458b8e35871233f41398939139626646278e3509c533f61c48299052e02d40d18cfc9d23063c0204ad19a7e23a469f86ff2946061c685870515a23d4c45f8b4b16be22545b88e912a39341e42383bb1a0d) (ReplayFast.packedGroup 6 0x3ace6e588df1a7a0c2c568cd0118222206118939d1e020a5a202c8dd23e103e607c8b07080a03e4b2a8b2108a3344c7324405830e34fc22884050e1616562a48e56880b03e458384051a7e03e42289655088e2e4c7e7818717622ecc5d686dd0b2a2eaca1187431dee2dd4590926504f6344c5684595a9f6101607c84511a7e10145c98595160d10162cb8447080a56fa2cac0f917622e7c41f8187175a1d4cb778bb31a7e114459c885f0dba1c2c8c485491756508c3c1814f09e213dc02385750b3e0314a3493971446124c81e840d16ea2c841e595251ebd114607c8b0708a234fc07c81870b2a595438193051d9e579446888b104ba3acc971888109065e5c9f7805f2f7a543c9fc8f018156032a759c6690f924b4c1f197d51d653b3e07c8d3f0b2a3f3c2288bb116c6210459c885f030e2eb436e8b932d8a230c2508ecf17561d0c9cb878f1de93b3e69f80f90b2a3f3c0c38bad172612845d888c32d8a114438193052caa2d8c4208b3910be1b7433490f50f1e1f249cb83e30e7e3ace52686a9035e5b622cac18708a234fc385859511a247c22cac0f916c62ec40c38bad173e1d4c4208b3910be1b745c996c5118621cc50b8d4d0b2a575c5d5445181f22c1c0c380f917625bbc5d98b631672217c5d68d3f1d9e2eaca1195eb27363f3c8bb910f1d662dd429184c70c7a2c847e7804516c645dc5ba84c7221e148cb2a874310821b7413d8d132e6e4ae498c928b22b6185c0689573014e15bc14c82eb27de3c04760843d08a2285c133826522de24c46628171159203d405e8ffca73734fc07c8b39030e2eb45d98bb12dde3b3c5d59423273657ae5d8874316c6210442f86dd17265b149cc9397142e3f546a68b9f2baf02340d18f0516413b3e07c8b21030e03e497f8ecf2b2a061c69f92ff273556565d896ef16c6210459c885f2f82285c5088cc5190a5562767c18725fe3b3aaaccb9317663acc5ba9545005e275618b8acc83872c2c5818afb2c4a275458440f99a7e070c07c933915ed070e69f95592caa03e40e195950a7a575c621559581f2070c69f818722ee4bc6afe957110df2be48db8b10838734fcaac87032caa03e40c381c3088e54b4af586692f9e5a9a0e1c0f9161e03e457b818701f234fcaac87032c0e57f469f910f0a463554a5e87032caa1b745888b0b20d22bf457d8aff117a0eec263804510de4bc458481c30e7e1dbc8a9931902f645bc24987ed20bf5adc1fb41c38cd21aa4acb81c3146e1cec39b84350fb20c9c1b5959505513a8e82f894290df09cc41a8ea3062e3f044375607abfa52f47ed95711622013c5858aff166a5ad42e786c0abaf13dcac4c0a7289d10162cb926f080a45bc64b815b2b114c169828d3eaab303e457b9559267234fa98ac84b2629563e1c48b52a9ef55c4a7b95ff2b564d340c094acaaf715b42b48af52b2150a60388569107a2bd433b8521285200faaacc18701f2532658594c9161d53f65bc8b6717464c445a954f7aae254f4aff934d139a53dc50c8ba3169a2e44b288ba0a86b2efc3cc8bc6a2772e8c3cc8ba8a05b01f4b464cd591d60d4a309c67727221484309848d2d310a46231878c840b09a412f40f99a7e03e41029655052250d407c93b1040a34fc0d8859f22760a42568d73727610a4610280f92caa34fc223951315a25ca427884f90ada5e94bd1884d1d9601d4335883d05220d52568cd3f01f20814a8981872caa5b2c3818ad129fa1b7466a84471ec62c949b18b290b3e4ec40d8950f018a4fbc9b497bd2fca1aa41f1873f1f8a105caac8f4d13c240b2aaccbbb16a22ddc77b8b94aa2719b4306550f836251ac9ce86a8a9fb59548a994cea86b13c4bd2884d11694da603a807900ee375289dce5727de13ac14f420581f234fc0c3870b0a92395c07c8d3f030e1c2c2a491890f06053c27b80c509e2167c02384472ae25b2ca9e8e1f19aa54e436e93ef156a5b4cbf284bf081a0ec41b985731d9608141a88261164a4d8c89d86b4a6c7508c3c88bbaa313061c3859189029e0e7c1ca878d046608c464996d304fe49ea8c4c1871a7e1c2c2a484f7018a13c49d884471b725b4c33a8ced0c5610dcacb82910ae608b4765835099ab03e469f8cd52caa344c13d973727625ca493296cb00be456c0d786a908ae46228adc27b2516185c0714d138d261a3cb684cd59a7e03e40c3827b03a21e0c0a7870b0a9213c427b8a650b3e5494945861701c65d6c888461784f601ec19481cd0551111e2cb854709e103e669f844726d2111c69f80f90e0659540c38d130c2e456c66a95e511a222c4971848309122204bcb910f27de017c2b497bd036218fc79686a8a2b734fc7e1884d2ab1335669f88d3030e2c94b428d3f0e06061c4588b2519aa210445a92e32a2640b64f8949899ab2d948168b448c2f344c2238d3f01f21c0cb2a86690c2e335446888b10f920f8c52695d68c2f03e43348d13088e185cbe9883d28da53d42628c828c2f344c2238d3f01f21c0cb2a8187164a43d43e587c907c629348ad88bb118622d41978616a2b7111c0c380f91a2643d43e4878f1a7e595459287030dba2c5c5898b1d162a0f8c526885f108219a42508589272e1cfc35481af2dad43d669f88b1109a395a727c27b1c9e3c12816cb5f2a1e2d6a223c4471a262ca2223c4472af634fc07c8703030e))))) (q (q (q (ReplayFast.packedGroup 6 0x14e4b4054f9a9f23032315c62b00e14ebe0b6964e9bcf19cc6f353538cce4d4a9d0c46327414a4e29593aea42b09ec949434b86964852821c1c920853dae33b8f6aade7235cbdb56ed8cda5fbab58c5a109e15aae2209744aacb122cab2540184fe500247ec44111f94a1e2779286a237199c88d403191ca00c216ac2d52d61551e4489546a9a3056cb55526391225342912c36f2449431e1199262838323dc6c48bd503822ff2827d0c7071d1e763b5904e83831e740e086b6adb3173c76b568d867a4dd294ec7632539596e334876b0d465766b4686a4aa1b19a43b597270d49527e5cf8b6326672e4c5d68bab20162d3a978c51b266614828fec3770cf1412622b87869bdf09ec41e82991bde032a0a4d04911be05228efc5430a365cec28c500b8e8247f20a4c0f9293e32ac0a449ab96be22fc5b64149a93e052407c88551e72214445d89ab24fa556447492f12bfe402c5d88bbf16ae532c5dc86e5165209ec72f8f051e02145401f81b103e2477c76cc6a31db20de2805d49f029203e442888e925e2556479c95ff284622ec6aa900b16c65b145c98bad17562d3c420874329f712843789396a017402c978d49f029203e442888e92ab226ac79c92ff2fa655ec6ab95d8a0175564a4f814901f226ac93e8855201609ec94585152cb5477eaf6839b27de017c14c8135028615ba805c85111d23ce48054c3b8dd21b9c5a949ab961e527c0a480f910a223a479c96ed293e052407c885111d25b5c79c86692fa620f461d819323be4bc44d551df816202bc65b91dea93f03e4b3780f902925bcc93e96d7297a5434ab8949f17622e6c5e394e5286a551c44e8a25198a4b3c0688b2904f64a2aa4fc0f902925bccb6b950d2ae23554280949f2d422cc458c88550a462dfc5ba8b790f322dc45498acf149e2104a5e867b0aae153497f83e716ee1d0c32e8e411432284450d89e5190a390c38d871d2a8a380462081e91256414c048549f81f20524b79950d293e5b648ebc8550a46140426388412dae3554ab894bd25fe508cb0394fb172a2cd45c9865d0e862b5c54d8a5704f652f49ec954523ae0c5c15a82a913ae06ec3738bfea9f7215429184c7108235542c489cf14f228945118653133a24ec65694fb05d60a82b03c8412ae22e5cad594df2c0d5b66a4f80f902925bcca86850110825b5cab896dca93f03e40a496f32a1a1404b6b8d552ae22d0cbab93cf973a16245e094c315e62adc5398bb3098e2104a5e92ff2db22eecad89363106a09d47208091142e2864508899d13ca352c38d871d017a11041b081e5293d1406b6b8d552ae249f4a5e8b6316be2d6c5b68b670b9e1e6444e8a25198a4f3c41096db04f652842808508a79f2d8c5b3879916b62d7c2e7889d144627846568a8f1596292c5978b17214a4bfc5b293cf0e861c740f493d91b5f134c6d7527d835e49f2b6ecb21294252f459287992dba28945148e43163a5c84bafc5cf1b455d5e07c973dadae2caab89c45f0d455bce5878aff01f2052442888d3297a215429188eb117644c4afe8afd16062c4483485890b9e581ab4ec525098e162453c969d139d5b764e78b1cadb32e74ad88bbb0cba4c2ab6bc8d310a15b56a8e804eada319a43b186a30d4a4146af69050ad6f19a43b186a30d4a57b40d881af26ed5a9e2a68854ad3306bc61d568dabda5a16b51967fa42e1cea72dc56d0ae6115421d915b1cb505260a480f92cdf23ac428565187125b7ab22c8eb23ed57ae473885082930524aacc8d320910526a8681490c272e6c5c88b932eee2e720a4d50d2ae2528c07c814917622d8c5cf96c52f82285c5088cc5190a2c1c6aa8bad0c2621542918543169e50a66e388331cd5184eaac8b2082930524a5e88470c262c420a4d50d2946536ca8695710c2657ac5d38bc729ca2efca1a95470291184ea8694a301f221542a194f70c2655ec13d94288c2736e407c88550a865434733829128325b4c140883d0c2611542e093ef26d557aea868e4b2ae2528c8e795d7294257acb0ec58922762dcca5896079202273aaf5d50d1c96473caeb8d552ae2528cb4981810b9e299c573934308da5c32aebd73d16c156fe117805eaae7162457e550d81f2319aa7ec0a9026a032aa7dc8550a462fa6139883717d20a629fcc65507124412824c0f910a13b3e00c8a6090e32ce44388bb09a7f153442b40f99a7e03e46ef82c50b42213427a856d09e204d40a78be72d99377e69f80f91d9e231c6ef904893030eec2508980a7372c1c57e8b0515fe4c4457d52e3a9fa2eb295ccb050e822c22824d2b91d9e03e469f88c7116a03b46e58d3d20920cbc97184890ad23044441822d02fa0d6a95cc0f91a7e3b3c8b3c8c70e0a316c8b3515b80365fb42b9502f8b4a30448a38231110d3b3e07c8d3f2b8a3b3a780c0dd25151ff681787fd228d1146b2a84509d9f34fc07c8ecf11ba377e6ef859b134230ac2b44ecf9d9e54e4780915b25713b3e95c87dd1e0234fc07c870b1d9e10149cd4ecfade6150c06e93910a320dcc2428043050a20f433b8ecea73752f48adcb0522b621bc59c8bb317262304027486fa2b62c0c58888c110dd441688284dca60b456c43752b99e0234fc95c870516154ae607c8d410e1546261c48bcea2b7210c57e50f596b22db48fe8b9c9e0334fc75980f89d9f10ec02d85a52a19) (ReplayFast.packedGroup 6 0x1bfc35186112d6e0e840b693ef00a54b6632a8e570292180430196d7300a37c458f51d790de5fd441988270ca620b40a485c3160e2be457f8afd16065f8cb6a8b0f0cba149458585891612230c8b68afb0e0629e483f8b1120d2273a83fc6010c06234c9a492e520ed21be0a485c310de2e4c5b18b7516722c1c2638eb31762217c420907f297a2ecc45f8b21236a56545d692ff17565c34a1193d8a0ff18043019805164121be0a485c310de3acc83f91b52ae2475c5988b2f166a2cf45a096b51686210429286c11c96581cb6e51d79d6641fc8da9571297a05242e192d915da2e6c5e38bbf286a219444e8a25198a37f496780d118b206ec37386b695db09ec0a48ee11d6655c4a5e8e630b86217c280884115da2dfc5b88b792d425a4c3cc8b73113a288c65693990542390439f82eb16ee0a5c33497f895db1404759957129aa4f3cb0391d70dba2bb28ebceb323ad581e759870323ad4f3e42f93cea9ab140475986130a4a473c4209571297a58740c0960708da508a280ceb316da575cc0c8500a5b33acc5948b1920fe46d4759957125b22c5aa07d40f164a351458a540fa9aa2f0296cc8412dba2caa8dac8e9236a21428abc7050a9941fe75981490b86395c300860311a6148c96c940f2faa5fbc9ba8b3d16821c4c196884120fe22cc0b89156afab6014b6b8e57281e2c64bea870316522c7459288c30b12603459257d5a9462ca458e97d511862c92c02c8d306563614c0296bcafab2ca45928b1f0b12217c42585230ea61f8c439540f91a65e4c19688b304a20d64a078352a5b30524301860130125f24560486f8292170c57c8aff1606212cb6a8b0b25b22c444328799118222745128a291c865f54ae2886f16095f564608afd0a4a57f458785891b454b660a48af915fe212cb6a8b0b15fa2c0c26386010c06234c9a4907711664adc3e58b0910d24b64c0d8d3d02fa5f52c0dcafd2bfa2c3c49c85891186284472052d984e64b62b6acd412bfa2c3cb6a86010c065f2483b58198dba1c0c576d2ff15da5362c0bc1cd0032332ac0aca25302733140175811a5fe0742719cc87195a256c7198be8b01f0a1c071580da2da2c52c05c18f03996026bdb92fb203e3162bdbc33b2f6d601e0dd8d84b00b096c45958038dca250abffc7052ffd60065bf88bd16f15ffe2a584bb008e4a5abfec833105a2f1c5df8d4516ad5fe690b8736afeb57149b38e1eafdf2cecbed93749ad3205c6b48810a0ff2cec59a8f6316825ad4461874320fe21cabedc32d25c95f56469832d22ae22cabe9c57112064882be7c32b2d795f2619697b6af27004c00b9792af6f233cbd5c7c111655e863c8900aaf2f004c00b801513615e4e00a89fcaf171e445b2577584562052ba3c45d097d134626883bf1afd33de25b8cf683af22fc0eb525d8992497215ac8bd056904b6421812cacfb20fcb3e51fb8dc647ea9ecc74327b14d0e41f9342a9ab57c4a6a552d8dea54b293aca3d24e9551644895449fcf14947f342cd86de0b324c0c4c7130154663709518adef20fcbba42cb917e0b2a98dc6e126354a8642492a09b2b21046ca4cc990963322780c0191e01344e3488d12ab830a2cb7b55018b425402a17c5ff2b814fce19d942e9ca305b4728488390c2220a3b2c7651aed48d64609234a6c7211cba34a418a4a29029aec4c927e548563ee9362a1ff0a1c9ae42ff85fe48526aed4791ab93ebe3e1978f0cde47a467288b10c0e3eba470c8e128fa3a749ee4d6191ca43fc6b089a0aef31f0c46888b10bda19bc2fb88b302da3ebe66d86db25a2095439e954308ae4d7a0ebcfaf03ad4976012925c856b216415a4d7190c635c2093cfaf024d04b6375812cacfb22fcb3e49bd908626f20fdcd3703f502ee82980baa2c7212c8b151fba47247ea84bc8c3212d40a68789028a7b321a49ec5343917e4d0a107c841041d3b663358ed89c1f383c27854d5a98e5352a96c7032a5949d642f9274a2cb14ac8b24ea390963a8a72fc8471cbd4c2e420930a9bbb04646ee4727a4c61c9aa6dd5cf29b55516a5e95449fcf131c7f34d45909235125f4c82317d12606298898083871ab40e14d078a56341ab8bc8912e2d54664259518aeeb22fcbba42cb90820b2abbbc0592c7d564ea629592a63720fc98d52a18bc24a826cac8bf1b2918f6424863ca2db14c48b64cc98782332285bc847216d3c061438f00aeb318e4bbc57238b424332689c6671a255c3e36f978a97a3212c5e856f790765bdab6cc4892e45599e190970e9a3f09f468f5183a30655faa80d6672d61475600b91d4a85f1f3ca17545d8ce65402a09d2fb2825394603d945c9107211c728476591061d92989c843262501be460806ea75301749d448959082225291ac5252469472637491c8a26709f48994a85a77e2a1298ac8492db1458642193149adb005c8b0463b8c7635b2babc6692f91545641f9514a64f2124993571f86425c7a6ebc84b1bad5d1e3719758ae8b20fcba34f9390863e4a85fc05d217d583602e960cad9b13bcb6655dd89b25772520c84114811e9632e87a49287212c4a153f390ba4fca9aac84126a94e2e00e938aa53722fc94d530d8aee4c329c9c5fd27254d1e4769346a577230c95d4ed7908e3b5aac5c5272b155cee3e59792ad0317e4bed53638d5a4d8aa8bc0592a2d55363be954cac9f)) (q (ReplayFast.packedGroup 6 0xc9446987658eca309283fcd1b19723eaca5e907f2a7a184c15c9571161e53142c4887314223214b038b10a0ff11b446f8c251b9630441168d3d11be0bec1a9835b064605f265cc46d1972234c192907f116932e668d936705722c3c7d5846d19722c44b3d8b0699734d9c309957105660c7c1418ce92e92034421e8b110b12149442c85cf005e26946628c87195a270c7538cb9273221dcb5493b89a3744c468d8df191a637c268dcd1b08da09f417a8299111e06c40d795c52bae4872b03c5cf2e19575eab894bd016a0bd413e912b2eaa017c3e8831706460c84a5081432bae4b84a1697712f26305642088590b12173c4508c151a95575e21a85709a3744c4aeb8d1b11a611b419288b511665e3430092b720022bda68dd5d72b8a57f423695711a36581c5af8b6716ca2db437385cf110606ec58b961d863e578a68dd571298a2e4c5d68bb317562ec4b62903d0e86346ab03d5c52bae52f4b038b029987330c76b5607aae2531458895fd2846173c44e8a23195a2c3c2c492f8abaf11b463a8af6ab9304448a94c758cd20c7c1418ced209a33a4154803f1dc631d417c9152ab2b322c2705531aa622e8a8fec2d70ae247f441e5531973e2e445d38b4d25762e82a86c29505cd32962638ca4a9ab39dc0da822f011d0ae615c8b6298471e341488c2298a310dc71295972d46314497954b98eee3aeaa10c05b00b21e22a07c27d24fe4a0414c81b1243b53f468f4e33908238ca6f8c8531be22142895c6690eda10bcb518aa91c4a314490e8573023244aa9e7c6a9029e1a929a4c56505c9276680f801725f62b0416789d8a63744f4101530b90960efcb644f3d87763cf2972c6a30e7e4e5a96cc6ff0a014b3e2c591d782ea1882713c79109424b5c3728e26a3a700ec01b803922a1473e44295c9110d467619c91cea307460c14581192339473e08b82a300f6180cbd891a1886e101a8c1c7cb03fa5cec33a84370e7945f66208f4ca113399c1484ee1b026270a6efc8a1113a0c5c3c7878482a705242f785eb0d8217b40a98b211d6626f45954aedad262dca520c52716a526f6b3d8b288573575c5b64153829217bc2f586c1164205242f785eb0d820ae40a946c191d6443c13d9427055218d48e996bc857305242f591ef1d6617b447585ef0d822dcca0a8b470dc20ae431dc26d0f6e18ec1ad93ef2cd63bea360c1490bd647bc75994a30bda1ac4a5e85ef0b861b023fed3ef06b51b063608655163d1b062638b29163e2b0458a826d2b160e243708527134a26f43668cd100b612e43c796631e2a54d20a9c8eb2f2609b458b910f284e18d41ac412d829217b4a5e85c3160e2bfc57e8b1110ca04b4ae28b0f22622c2c83488bd113a2894662958b0d8104b60a485ed16222bf457f8b07157628ec2f585c30c2a155c5828153161641a40c0812d0d8328cc57d41539f565f8c582886515fa2bfc58388eb1a825ffc587852915f64c6c37086cd0f46054c42846b391ba1ff2358c85f10ca2f1a236c46d16d22deca558baf167e2c345cc8bcb098e29045e281912d66219457686b10ca6207c32a865d174a2edc3608bc30b1228d453c89a50d662272358c46d14822f145bd8b69167e21945e58b0d15da5acc0c88b9929561ac46ef8d412a1a5c345128cc5005e0344593827b24fa4a2a6efc86516d2131c5d7954b17861624593927d1c662694511802f113a228498a80d10f320c5c5db82af177a19a43b191a08d6321945bd8b69098e2f2c5d794ab174a52cc593827b0d622f0c6a0830b2b3a2ef45e68297016a1e640d1889d144a35344ce8c4d21aa1382358cb7b098e21946648b99155e2bac5358589030252e49a1889d1e1622843d689171322377c4d289c10a0a480c35896f70949377e6438cad1f2659f2576cbc5173254144608d41177929062368bcb161a52ac5bd8aed0ca657e251ac589190e32b451a8a4095db2da45cc8b3f15da54c45e1858910be552c2638b27065609ec678886f0552460c0688e33134a14242e18ddf2f8a49f48d94aed96d2131c5d78ba529661954593832b04f633c443782a901a22f340dd915115da23346f5830b205e0a5a576cbbd0caa131c5cc8aeb14d62f0c8c1885f0b121d4c576887304ee09d450b8a19198a5c3c28485d1229121be46b886f2c2a38ecbf897aa95db2f0c5cc8bbd271e1d4c985486f91ae22d4b0a97f08d831dacb93950d2caa1aa2280c669211111b60a485c310de20b4329881f104e20cc41a97f523ae11b45c98b6316ea59dc5d885250a022ecc45f86c1190e32b48be8a4127322e7c1bd873f0d461bfca6797cb17591b064d28a23005e2c844ea88a08a035fd45d8881f105a180430188d32dae4b4c36e97c9065a2eb445988c30f1e1f2c5d58e1f0e863f549cb446da3ae21bcbfa88270ca620b40a485c30caa197496c846d16fa2dac5cd8bc7174e2ee429292e52ae250d4bfe889d0e06289493e8cc51ed24b3c30880d102da3274594446d90de475c96c86552fea05242e191b52ae211b4576850116622cd459e96b516862cdc29296070d8111b6bfa92d92ae2197432a88330ca620b42368b31165e2cd47708b3688db4b64bfa95710cba20cc329882d08da2c6458b8b1d1dc305242e18525281e3b84731870324fa5a745dd8a8d1ed23c6c30893ef02da5082236ce1f08da473a972c763253a) (q (ReplayFast.packedGroup 6 0x31d40cf81490bfe17ec89892ff0cd255c4afe883d209a0a1416996550a3e01dc1938437149a145c0ed451fa6ea50b48db92d285a731d4334883d050a41349b392ff2bfa44c4ab8819f029217ec42a8fed0a2657b4554876d074e0c9c0edc2af04a6096c39e419f98ea0b4c2e1819f0a3e1fdc0ed8e7f2ae23ce4a5182b90c2654f48e8d4c52a722ca42c48b2b233f5bc46ce42d398ea067c2a1851f03b653da0cfc1db0fee147c0cf85c321ea23a463a919f05a609f417a971f107a2ad4b3b42d383b631d43fb851f033e170c87a88e90bfe467cbb485fb2a722ca4a8e9257039e27ecae9832104da474412f82d324225dbc2318e4685a70c848fe82d306a547f68fe9666a3a30c843c7825723a20baca4982e4a4af0a2400a883d064209b40fc819b04be0b843c782eb23a35314ab596dd1139467e0ed87f70a3e067c2e1913121eb5314a9c95712bfe580cb864ed394c62a9c571890c9d97296c54f8adb1219067e76588e90fee31d40ed957b1cce147c89897691da60074144883d032a067c4478b2921ea0c5c191832101c24b14978852108fe15cc1d88c0702221704231880f0dba2c84a8e956b2c122c2287acb2911d20b8417482eb2796431cac8845b07be123440786dd162e2c0c87a8b9f17662eac5a788bf2ca143d6a8e8e929da731eca86883d1da60c8c19095f29da731ec474951b2422038497885210ae60f5416a94809d971fdc63a81db2af6399c28f9333292e365c765866b18f6046445585730642115410193cb011d3b2ea4b883d04fa06cc3529655181d365e231878898f7010c01f85208a3f31d43fb8c7b0a3e3b2c2ff854303b63e6c769451f8a86146428d83cf07963e6c28f95a523a20c846ee4c7b8fee076c63a8c7b1b2e467c7658f9b13f53b2e2ff85fb23a20c840094d9798ea4b7c7cd8c751d9610bc3b396a11b2e010a63dc7f718f6076c63a92570bf617fc7cd90f4a4af31ec3fb8f9b24ad31ee63a81db0fee525c63d912b12420a2c76585ff0bf6497c1908ac0a4bf31d40ed87f7292e31ec895892105163b2c2ff85fb279619a492f92e503fa01dc17284370ac63892972c7d9002e2a34aba884d06a5497e2fd892104fa57f4ab8828b225619a4a4b8fed074e57b40fe8aa91c4a48b48a94ecb98ea3b2cabd47f783b631d49b395c50eca5da4191832124be150c76996310fed497e0ed8c750eca0c8cae293672ed2038419092e50762497c29052e59a8230ec3b283171d664d9c58192e516c62d9c5b68b6511825822972cd4118761d9418b8dcb0e7e3accae281db26ce2c0ca9c92e5164a230458852e5a6f2508cb03949f262658245a850f5a3aa0c840fe91d12da619d421b8bfb0e7a1cfc3c78b212ae226f45e08ba90caa43d21d3c5ff0bf6574ca1692e12f2e4b4cbb8801f1e420e9c42c86e5094248249725333aae24ccaa8dc07d00f6045c03a8407040611548df525798ea4bcc0ed957b2112495cb6992dfa3a204641918321196e4b1292bd50d2b2d3b2e2e081110ae64bc421b803e83b731d492b831f0eca57f418f8765050631d402395e303761f4c6748d3303e2066cacc81cd19da0dc41ba824d04a6531417082e905d63b2c1ac88bb11d24ccc30982b90a86477c96f840d0b861b74249951b2c02162450d8e4303b5546ea65951a8ecb237c3b256b78dfe3ce4b5b56dd9a325b120f6c1ed05cd467e33a84372ba61edc8cf550d86ee0dd4b50525784fa20f47808f05032a566433596cf1cee53f4a8651cf91b6473c92b85a719e55b563a48b08ad93037c97d4ed39ebe038476956c5a94621dc776979f0e9252b2b50d5910ae53a4e58f8b1d162a3ddc7494f9b85123e6a631cc631b6945fe29b8533168931ee33492d90ec657b48bf8c7b0ae615c4ae98d569d9f03849c684c51d9d5a76209841108b212fab49d7c1176159ee5c88b971696361c5ca5531aa623162228d66308a22152a98ccdb193930ee61d8bad0de22d3a999d4a3266553de28c851b079e0f2c89b930f8ae64c3c2b653338572387cac9953129ee508c9995677aba619e2a4fce1f293d4de69bc8b6c8fef146c3fb913701c215cc2b6807d261d4b7e208837125bd4cd65cf8883174121fe39f887f2669598e3858854ac13582454c5607973e2e844238a991bfe39ca95cd2b91615572658f8b230e822c929bcce1f17662ea45ce8bc116b25e845dd53498282033a90ec4850ae51fde28c851b06e61fda611c233184538963348e252b9215c28dad3492c9932e61ac8353027a05f263accb908da31d457f827d111e0bd483fcdef053131d665c846d20fe09f417a8299111e06c40d7921d18ea2c6283fccb915fd305645f8c149bdf53f473b82e69a3723a48454cb9a36a11b465c888f05ea346c46983252e3e48641a94d1b997211b413e82f5053202d468d8eb32c0e4de417f907f1bdd581e15c86130a4a528c5cf8bad17662ec4b6287531a9633bc9cc53799a3632e475982b90c261494ab894bd08da09f417a8299016a528c44781a30566581c2c48d4b1332267c643899d190a268c48c89c1142e598c6e4937910e61d74a6f8a170b1221dc4398525204a5aa40118ea72771598e5d4913b139d581e65c8eb3165141fe13e82f505320c7c64e8ced1daa569265cc46d197241fc4698325116a5e3445986010faa0944469832506a60d6417c817cabaf) (ReplayFast.packedGroup 6 0x5ccc36640e5839e039413e888f05ea0a648988dee81cb073c63a925911ce0394191831f0642081c594907721262c5c10287b519aa43ec0b742058c5e4d3c16b416f896617ac40b826f068e4c6432640e5839e31d492c80e500fe01ec1028b0f0e0e2c5c0b7878f0f6e0b5c317cd351e062d3216bce1f15f62c1458390f71396314c4a18b1882df073c072820518ea01fc03d92590e0e2c5c58783e304da239c31786dd1b3e05bc1a98b110e7e4f2c863845705ae097c0dd934f15f618e45828b0718c643da31ccbab16ee45845d042d785ae15c20b7c26d2a6a12e49e5976f02f618e4320805f04d205ba383d25f19d222ac071462f84da239c77d88172ede1914427420584da31d447386ff19ea5dbc0bd87791dfa213a072c1cf18ea496447380e5212618bc83b84b309122a343fc87ff029e5d449e6416fac4242fa072c1cf18ea49644738205219e424c45580e502de41dc87d8805279a01742cc8706a1f712cc4739619029e4c64a9f864d07c205ec99d805ea19f0a0c67482a923ca4bba383d53f084e1c1a849c5eb2e013c0e3748b9e9d8321644508d191dd9367e0fe966b1d82556cbc881191b3d3b063b38f15075e0444a438d9e9d6747941744d9f8f0a293403b470787c21c1a66ad7771e292a3610281ce935f21646cf462f80fa3cb43ed45bba63254fa19fc01d1fd909a660681f903de54fc03b42078dfe0816af58c74839f31d410281490bd617bc09686c1039e054c7598b3716722d0c59e81811681073e63a812d11d605242f785eb0b8652f4ae2959b18762c5c134957d2126508c96f8b29039e081c1308cd5062e229c5128cc5219d081e84994bd040e2de45bb98010e865bf2103d093284652f4263852929ae22f487d8a25144e331472496b924ad073e58b88412126508c2dd957d1876073ca5e82eb060e081c19f826104be0c5c4538a25144633146568b19098e14a492b94d7117a3c0a19fc84121260cfc5ba8b7916ee1d0c8b8433f9082424ca1194bd098e14a4a6b88bd21f63b045128743198a495a134c66904d20cfc317824f2a860d6c0bd91528c5f19a41aa835302f6094412591530e6d0cfe19f87d9151a0d4a134c66927de0c1c217876d26ed04b60968af8840b31d410285eb0bde23ac92f89af0c5e166498c8ac104d25dba4d7cc75040a17ac2f7925f11d630948228c7511d6309410285eb0bde497c2e189af25be5c7c84994c5297a2ca458588bd233643ea96fc5ef0bd62b02969c13b06b5497e475910f063e18d41ac95e3049a5af292bcb651756562c5a850cf963214a426396a4a127411ca5749afa7f626ba712c6691a6526be4908f9b1c4a0a2c21b89ae840b31d410290ce95d34124351845700bd08165748c75040a1664849831f15ee566ca07509398ea081498c859919ba22ac316909315ed490eb1a8b18840b0814191831f06423034a4b8569210227ea102cc0d15d216ec92b924304090b7ea42871a840b3034a4b883d0ada15a4adc81cf04fa045c08882df24be017ca7182052101497e02e8457181d495e6069092a3fb22f4895c8592acd2ba663a8ae9219f23ac3fb4aed95da2dd2574cc7515d244ac334859d2632454c0fb90cf2c9a15948df51d5a846227a8dbd2d7162943d63729608a127525c1418d330cd607c4a2c4ae980e23034334968b0ada4fb4a4b892105be1dbc57450498d4e08c43515045965626f45904f2d9e36045c45582a300e93c6e03d807d23413a4e0d8829c99bb23742cd8c2498eb31d40cf85fd197345a40a443a7864a22d20edca851615067e63a819f029217fc2fd85c303b60e9c2a18e7f19723374ab882b923aa184ca9e8783294621540a791d11e020c9c023836b2da60f2c20692f5097e116ca7f4cdd98ea0e9c2a18c90997331d479c83a783b60e9c6a08cb919ba2ca49e08b29162e3a4c5904cdd874e31d4474819f029217fc2fd88531e02147c28995d3002a54c44d74cb9a2620e9e0ed8c75033e05242ff83a72666237c6e58d3d1ee632e460890c71e5932e6444830d20925f4a3fbc70b10a10e9e0cf81db0292170cae290f52b8a076c63a819f029217fc2fd8f012b5e4114169c66b1cc9076e63a819f029217fc2fd85c326ce076c73f8f3905a62ca45958d552a72528cab89585144632b44de969283b74d9c63a819f029217fc2fd81db074e1fdc4748cb91b72319c70585111582337441d828100ee10dc52696a308c2556a66ecced14c21edc136807701823c547b9909304aa0d6265cd539161e5474a518871009e4c1459b47f7a6ce0e9ca5181db033e05242e195710572184c8bf8b291aaa16243fb969310e626f45e0875317513146a648b068fef54e45088a1b190a390cac2861f2e5a2f021d3c19f18ea0e9cb5b86ff2da10e9e63a8669107a076c9b3819f029217fc2fd85c30fee36e414083a72caa533c8a9869d06120a7c0a19675086e01dc19f92e4874f31d40cf81490b864d9c0ed8669107a1fdc1408db90bf6215428883a700ee10dc5268aa907361a849f7829f250e59d21d3d5710cd217fc2fd87d925c25e4c78d8841074d1fdeab895392bfa2c4457e8b0f1616013caa38b032b0a162466e8b2c83b74d9c63a819f029217fc2fd81db05a623a40e890770a3f09b41938cb885a7475419387d306d65b4c6768675086e314484495fb00b601643c641dba6ce)))) (q (q (ReplayFast.packedGroup 6 0x34fc021872b06da0dcc98c84070ae608d4824804119ba1e0c07286d504a24c640f796e92b4201ec16a423583de01ecb74824d1fda1e0c0db823505ab0b5441e463b96a61e4c5a842dba06a2ea20dcd1f901ca06e437a804119ba18ecb1f96e905b645c460697850026431c8f551719c7e1f1c83b4e3f94ea10dc53842dbac7e0164b748cdd05b506e60208cdd01ca18ecb1f96e900b206e416dc07b1e3601d40678ddc8373301c455917113121dbc21b80170f8e29c2020c0e505b61be48e781b90ce619bc0208119181a34fc2b98e6700fe109c96f4041a60a010269fc1191c7e30320dcc0e505b61be49538d65037201f43dd8d271a5a23a469f52a781ca0b6c37c81b90f763414369857307ae5e0a0dcc2db0372039437c8323180d3b561b9938a85b7039416d807f1daa19c4339866f00f20464606857308aa4a9c73392df8b82080c0a2808ea54f0b6c76a80e50ce619c403c81190ae6303422a866f00fe4f1c0478f131aed458621a9160a3f30a24a5b80e487fb3ad4a9e94c52bfa55c4ac9934d188e21cc50881fb190a4f3444f88a107120ff482a51618f8a30da76ad2a71da943de24484851bcd422614485a518224f1c0f9c1f305cd3b560dc82db2ece20f4aed807885b7039416d9571211219bc76a90f7023238febd38e3ea11306e484483232a9d42260dc80e506460c8460395f501ca1bf437a82db037247e408b811905ba4584038908917f54586ab89160a3f3039437e86f505b655c40dc85730ada115421b90890b82550c0a18ddd00ea458663d9160980f37bc66d8c070da90b6e0dc80e505b619c433992df06460c84bb8942d002647e296fc0e525be1bf416d86670cde43dc4d885a51c7d4b7e0dc80e505b619bc7b7832306424eca16dc1b901ca52a416d4f6f84ba1f5a16dd767107a34cc16d857326ce5b9c1b990bf04ba3c2612c86da83733bf40dc49ff87122d1a020c6710ce6199c89a89bb13d227f402089ff008627dc4c785890b9e1b6442488bf0f1e4caa77ec0e51a9f1be463349898082010c36b472b8ad215b408b8def06e6010a0dcc0e50eca22ac76a81b90e5601f41ed85211a660382395c0e529521caa3c2cb95176a3bf45d0472b81ca1d940dc88ab1daa1cac3c292f326f24bdc2b647859156039499d90890ad201c4392878518f51cae3b288ab0dea525c97b944b0ada1cac8da41b981ca1d944558ed51312399c0dc807d00fe3c249788f6f1a9e335437e820d21f6495e90883509a9f00746a787651dc64f2c22d90fb245b0f4493950fba98a55c4a0795929edf3b5407296e725e62f661eb8bd89e1301fc73386f519aa3c246cb86a50d46063c22f8203267d3c263e287851f8e0f5c53a4ed5aae2039433886730cce43ea0dcc98901ca1d9473388ab2ae248b4a628d971e123b5400e828903721bf4ac983dd281e402c17082570fad06e614480e50eca399c6cb8f0920a21f5c7b7825705c20bd40dc4ed5a45a03943b288ab1312399c6cb8f092a7a528c2ba95712dce5ba476a86fd1fb6564c9a68c47139a284450d81fb190a390c9e6838916b62d7c5b3880b24053b56a9e94a32ae246d41d883cd1fb6564c76a934d188e4fb44ed4f098dea1a9435191b506da117cae0804327963c22916c98901ca1d9445595711e5a1cac844917123d61bf492b472b8eca1bd48b89153022248b43958572931303946068c252ae243dc4c492df25ca5b9c9e08568a81f528c9a68c472a7a0bac17a96c527db28440fd8c85279a0e245ad8b5f16ce40f45b253cd968e2d2c5a9903d16a14f0603f8489084e12146f393cb25461b6a87bc0e50cce43da76ad3c116c9262660680e50ad215b408b89892bea3b54ae094b72dcd4f065ca8b771b2a2ee276ac269184a54fc1b982f7236a0b8437a963d0f064c724c4c56d022e3094ab88c0d01ca01c49f682f71daa01040218a7500ee1b5c4c486f522c1309646f8c24a6f3399cb73944b06f211542e0922d2d3e080a99dc8ab1e5a47ac999c017002a31ea982c6710ce631ea97bc83d1a660a24a259590a5e33ca47819088a5df40e45a852e580fe01f48408568a5bf30343e280710f0a01e287dc9b125e64bdc87d517191563cb48f58017002a010c8b852599066015292bc01722c146d636b86d304b61f5a8cdc7850f8e00528b8d4490e6145867ed83dd0e621f1c00a97932f2e5dc4a16941525c2257c00f8589098e216473550fb808649ca87bc0e50cde19cc3388c0d0ad256e44d8804325ea49ca867c3cd271542fe3eb9192a1271e4c5b25055a0aa2e72828c6d5038a065cb8393b2a0171b6c39881972e0d3c0e2d293c71822169c5f381f7236930a641e974d18521dcc44649b18ce619c432991351376007c4f489fd131e26c43c9900a9dfb38645a84efb96c22dcc5d494b1214537be36b92b70da5367e1e683971499341624484850da5335636a848d0dad32e6ae0883c98c741443514a8d87ba010436b40e581ca31d42f68cb88e0f1224a4b857302320524bf046cdafa22d3a31dc05d0b324fb2072cc7522ee31d451980e48c73197438e42d788561192103ca23195a4be2102c1ed011e073e144807682df4d240f641538cd619b403b41498cd619b403c412d85163412072cc75039e239c0728149025a170c2f585ef2262054c5988b39165e2d0c5969375166e149c37086550c76) (ReplayFast.packedGroup 6 0x4564458859f22b541464698e1d1e2620f40588cb505160b14055904d1bf2006c4fd8013261e0cb42fe85ed116609440e1cf3d109e15240e14f3d9e7a59543c1814e9e7b13e49088358996b5f6c009860119693c4e70e8f130c0201e4218916926113c4e6658f129e3314b43738f3c999738744699339065617f44598ccb2d0d3c4e4fd8e1d11a62b0419680772bca22d445985fd04a216541f18f099e1221420e1cb2903862c1a784c70b1f8a59542b084f91df7484ca2949fb9c3a234cb0a97c9002a4bec00b80130db227ec728c32b15b11b6637c86d89c3b234c301924a9b5b1f14be14d6d87ba37ba6b2c8dd109d33763c98b77267a2d42625cb2d0de22cf2611cd0506e637ba4fec0e513fa053a4fbd40914c127a621b930893771cfc351953c93631f1c39e498f8ae615a409c97e487fb00841fe860322d11b663dc93b287fb008407288d3064a45a49e8860113b1081600e801507ba1f3c7b641fb8ce60a2400a95530f9e41420b7c33727a1039e3e78077079a30b2047c33726ad00f63e683d70da500860728021007a19c4339866f011e045c0b681b8811f03946a780e5007a19bc33986711076023c18f931f2b32046411e408f81ce039401e86670cde194c010816f0dfa023c2fd81fb00260c843b294c52ae2263a0fdc6670ce619c44d889e9003e23044dd408f81ca05bc37e80e7007a199c33786730ce220ec0108e631b5a0464a7c94d5047a15d4447831707fa372c17d8f13011d05be072803d0cde19cc338802102de17ec10281fa82df039c072803d0ce600843088e630916123c0e586d881cf039401e86670ce620ec01085e90bd6497c07394630232535400980b3111e05ba4c7d593269a2c5c58e8b25162a371c58f42d598564afa102c51110a907ee0fd8cdb1ede1b620fdc1fb27661b6403b8253025907eeb9a8257025a01da01ec0e51a9e00f20dcc07b00ea0a2c11e40419aca005201ec021007a05b408b8041054603943b285ff0bde06e437a86fd107a0a2c6d6843705aa29b43638e6705221cd20dcc021007a34cc0b6811700820a8c5f085ff0bde03940fd8921051636b40dc938a83f7008401e85ff1a663ad4020816d0eca045c5f085ef00fa170c102898f07620f741b98a6d0aea399c14887350f1e07ea4c7c021007a34cc0b6811700820a8c072807b25650b5621b837905aa29b2102c021007a05b408b804105462f840b5820500ea0a2c05993491e310ebe42c8e1d113907ee7ed95fd2ae20ebc5878859113a28945118cc5195a308c0fd8efa875f2dfc5ce8bc1178e2d645d4875322c90b5622f83ae840b010421b8021007a03940b68a6d022e01ec1e686d706f2117c9e59653254507ee3a989cc8083008401e816d0bfe0394020807b00fa1f5c00e828905aa45ac828404181ca008401e816d0eca05842ff85ef00f6010437a86fd21f645ec1a880cf8442080a020c021007a3944072807b00fa337201ec03d26ce00840728041019e1bd410281fb22c200520fdc0e5004200f49b38041019e1bd410286fd0dba55c4b7495fd03f65dc49689793285a4b8400b80132f2e1e3c2c48d6d10b2007c3c2c4a1272d07ee9b386f5040a42fcb7d40cf99fe37bc30883d90a225902020c0e52dd24d9c2f580410dea081483b40418bd6301c6f7919b0bd6033c020403d8042039401e8765184a0c7c19085632bea5cd4844848b232500f607294a901ca5ba401e86f50f06053ca9e94a30dfa531401085c3189655c4ac9934d131e5704b738119212617ecafa89f7064207b4a1f83b1025a0bac0ef96c5142e286450881fb1cfa279464287851e12209cb11871c9e13227462e82db2b1e402a4fbc9f71e11424eac99571298a1844731940f2df650ec0e5498f80362f6400b898f28961842625c0e5007a1bd4b7481b70f061bf401085e90bd657d4190931d18965b9c1ee8f09ad3e04b2625d31901ca00842f595f511d600f437a8783029e263c1b985710222017c232863110a5263e190969f06f2159c21591be807b0394a5480e5004233fc60395f5006604b401e8def0086263c1b988eb18960d5c31a884e98974f2c2cc8c4b0ae133fe245848f0da533763eb91948f0b1e145b24c2396f2522c28249fd88c233fa102d1eb0f8e07f439e8567086e308c10249f79ede3c224c7c611289637ba11ed31b05d106e61b68fec819f1f1c0fe873d025a10dc02140418bde5cc40098988807b094412686d48067094c12b86d48043039402085bb0082337407281b90cde531433386730ce220ec0678d3f226a4c1403b8075003e27dc0108033007a26ec4fe898f282a1f5c90488bd10921bb426393b328d21bf44f88a232f2e5ae4859889f18ba149c99e863d1f7e08f40ab8cb98b262432067ccdd01ca01f465c8079023222ac60694d5063e167444780cf2a7506e602080e50b7606e2805d09316cd06e607294a9037132e61ed9330837303940dc8041201633748b886f50f06053c5ec8cb8a2e303940dc807f19aa42fe69981caa01710d43e297d68373010407281b90b771be4af542d58512007400c807b06461f5c80541b9a3f206e211ac08d25dd06e60208cdd0372039411a86f50f065ba469f81b72dce16ec02e931d05ee57d408b96531a7e5b9c37a96e9036e33743c185730ada0dcc98c90bf03de596417242358372010466e80e5236a)) (q (ReplayFast.packedGroup 6 0x180c53490d7154a0f743989233015613e2102c98300820814a3784f38c565974a3797a505a31f0ca37866f27625f1c8cd832f25a108164c187c30cde01040e186010c06097c534820505a213cc8f542d18f8619bc168843707ba4a9466d825323d2200c39b42d18cde26c46af825523d108163008603040a260c33787c314d201040e18a6507ba0b4400d8437212238fa532c7111bdd0b461ee836d05a25ac24c1c9831baa29948dc8edb0b2e308c87d85689db73b6c5328667107a37544c18041233643ec2b485730b464ec4736904900fa0e74ad394571d8a1b5a87dc6671a0a37cc351942115d13b6e53286671baa260c0e185a10ad246146828df294cb260c0208a650b2e15a486897a51db529966ea8983038648742ba85a114ca43ecb2e9195185929960e1921d0b4215d453291958f1e1ee49534a65a43a16849d88dd51306010445888d704110d2603e9194841322e4458878323360cbc1a283491d1e4ecc104930900f219cc682420980322994104521d8386260c2b490d12309473e338867300e93aae4668eaa9bab260c02081c30dba473c33386f3107a48cc94185a30b3e466c8c987cd0d8e375490e827b16191e169c78b5517322ef43c28bc2a43b165c9d8883d243a1cfc35497a9035a396c058828ca43b1e3c2cb85a1271e3d8c2cf857516aa2edc5cc8bbd178612843f6939713e2207c58689e12f52544cafb871b286601d28c9c1c3233622e419591931d8a3754736921d28cd4a0e8e79233130601040e197a309e25a042a9523d803a064cbf684570d5148ce34d814ea41315a403f807b1be65e8a8e7c983151a46e63dc94bea32701f40b2833d232546863c792a6a3370cb49ab4c2391963aaa279c671184630b4b3a836d0aa613ca4c1c983038638ec76ac8d7248d260e0e185ed0b8601044c190d71daa26262ba85a12e3a3d8c4c450d78c02180c1028667247a0e748f54ed5838617b402092332d9a500a748c5532a01260e0e185c30bda260c2ba85a12e3a01047b189891c1f199cac04989aa7a55745aa8b7b17322ef486b8bc29307070c71d85ed0082070c4c186670aa6383a4c1c7cf0c02180c2f681c3151a20f48e783dd0e6202ac058898285a355941b683732cea4822020d1a10081097e300860325a101060e1804113121ee412f808f237222c419c8803029e0b449d8859f1d1e3a443398ed50aca538c58680c521753b5636188090922567a748c9890f72097c02091b90672023c94192d11d221214ac64e919312097c02095a323713a3e3388bd9002d0b462b4856d181a044416882dd275a42049688a75090a109ca23805f1d224fc212fc0411312070c3008603040a3a3c9d8856104be38ec19b919b00ed097e3dc8671275e44d465881ef04d6200c12f814f0d960de2747c5ed008226240e18e3b03863a3c401814f230926260e18989011e3b543339497107a0a2c95693b10b3e2fe43e689c925df20f413e9497073a005c19c8117044a46fc11386a8a55b20f413e828b2b7215b427c81110191489e14492269313070c71d8ed50cce20f414581c30bda180c3008205066e01dc4c491cf873a461276ac041151b070c3884989a762167c2b181ef237d0106546898921a2473c30086031daa0104ad387b91bde4ecc61692ad00ee04649bf49898cce0e74a4b89891079473e047965d21a200f42034ed5951a070c30086031fc607ecad38def0ce2199c8e794f2807b19c401e4a8d951a3b54941c08f27ee0cd414187cd2506276296fc667292e1a8c824883d274254fc4c4c28b13114216682867321093b5654681c317f21f340478ed50ada4ace08b959e9dab0c9454681c317f21f3404793b12b3e045c98785731daa44f2953d53d271e55745aa8bb717322ef45d28bc310b61bac3c252a3897a204a92fcbb7174a1d245e1523d8bda070c33390490d4e5ea40d94a8d951a48ce0e185ed23092a3619286010c0607ec9d8859f0ac6437c8df883b051607bc89a8a8ca427154cb5852098b4213e28fcd39108764c3c02d9300a343305c3e1866f1f36460c145909314ea44d48d051eb8c02180c6b651cf8b3e16849568783029e37ba8cdc28b21bd42ee13e90bb05fa088c173519591720594987857306e630b28c9d30f0ae60074338923ca2e3233c65e516b86764f428b4c285296d082610495a0a2c31b14156515ba3ca08f289fd13f2d39450e14190dea26b18043018016a1f70db4b2e50bf9a9a3722849c6010f9210d4bbd85730cea5e0a844c85b0f223afa79ec66926c93c4e41f8b728d2b434439c90d10d2a1cf277dc695029d332e8a196b0996b1684bc48889228648cc27c4983ad0613e20e1c8d30386260c4fdc60119c5260e46981c3248e38740098ccb1581070e0e1860122d255620e1c1c3130647144fd8e1d11a6004c19697db1166094465a4c6d8e0631b265ac8511df63cf20e1ce1d11a6070c30091691e25070e0e189fb1c3a234c6658ac1196a01dc33690518fee3c262a48852996b070c4698e1d13f6332c560832d116a17f404988b304a247142ca8f089307234caeb898283873874469883d196a006414481c3002a1804789c8b109124c220e1c8d31c3a32d4789883d05120b1413f8285003227ec19695e5116a22cc2fe82510386484c0644f13afb6005430092e6996b20f470e88d31e2602c465a90510c02) (q (ReplayFast.packedGroup 6 0x37d4540490383862c32058cba50c06180495f81111392017c05882eb278e08bc5e196f9179a5b7a1c6c38d187e23f2324c90300ee09fc41e81950c9249fc05840418b425e244428889008208cc3c34989815a358a4c1c0ad07c12356bb29147274d1e6e1b98f5a8897112c222861e8acb2ee432b8ba687c30f341bc42df8ca620f2115c709040b011c20740ad8ce219cc03b4041873e115cb918570807b00f402083e10f6602b446a88b0807b01041f087b3007a02b416f80f9040a19a43b1929d1fd61cdc35288130496485a102c1c3008202b41f087b305be00f407c820504562c32102c1c3008202b41f087b305be00f407c85650b464ec42cf8f15040a263c5864205840a567a2b2c041015a0b7c4c143e1815a0f8402082df277a165c5f282710aca01ec46c97ae8acb0f8402080ad0b2e2f940e1898887c302b402081c307c25ed49c743e183860b7c01e80ad01f201041f085650cd21e6c2d193b122a6595c352479b80e215a42b6842f021a045402f9153035a27222b2c1c316aa2ef45cc84a1007a2ebc37282df167e02b45d285650aea16845e1955d10be1d4c9cb878f27ad159601e81c307c201f4056804100e21594b2e918487c3070c16f8a5d00fe0f843cd8b0c94bb070c05680411313567c3e593d685bf02b402081c32ee6460c39582df097b4674acf422b80fa26242d193b10b3e3c5481384bd10260884115822917f6324c03a498fa04e01fc21a898f00f21ce47b380c5242e55824c4c0710ad215b4217810d1e2a59e24c1c0712cba5e8a454c1b120351e6e02080ad007a3f0c96292e917ca32dc8de85a309d639b41a282988e6319a4824472b8f9210d461b90928acb01c42b683df02c6320a260d0cd0ad90f860568041007a2f9421a898f0b3e0f84260963285bf16843b99702839f245c85240ad838638ec02080ad11765f6a056c5ed0c0200f40e18e3b015a2ef493481ce815b070c5aa803d175e17f45bd83bb008238ec3e585ed173213cca9385c30dca128416f88212aba360433489a914d202b216fc1c316aa17b45cc84a1007a2ebc37280411c76460c59f85fd16f60eec11b84f317862bac5578a6b2a4e52ac2e1856507e20dec8c285752762158416f91648acb25fc4be8d29195a268c3ef89c5214a14343cd8a5d0c49134632f84d089e723347d042df8e7e5a52056cd291df24612020c1c3008202b445d9460815b010405681c32fb10a3e32e885b0f221d0c16f92d6815b010401e81c316aa2edc5cc8baf0cba0a3c5e1885b015a21bc5de84a10f221b943a18e9913e627c46fe89e128d23d345d284170ad215d49d8859f272e206c58686b52a2606c41d895f71f8a31ea056c28f038600f443780ac8693070c437428f80823aaa135cc9326d106b633681ad0d4908261418e9b2025081613592a2808301042f686030c0200f40e192692b3e073e3e088d704da35a2058c289002a07e4aa982e08083070c2fe85ed007a01042d080b08083070c2fe85ed007a02c402081c30bfa17b474840b1ae3a02b65db8bbd17861d0c0584041808217b42fe81c3292e46147f1839d29e501062f685fd0b86070c0208989008217b430185fd007a070c1a4947b040a240c91097e71e9501060e1803d0bfa17b402085a1040901060e1803d039e2f34020883b04120d241bd83710cf207e417082eb015a5c7414740ad838600f40e78041107608241a483710cf207e417085fd0bda451445d80ac8693070c2f685fd230908263018601226a005433c40ad976e2ef45d28741016101060e1803d039e17f42f680ad115201041029145111101060e1803d0bfa17b40208205aa7a5c7405841cf866e38ea056c1c3007a17f42f688b3117602b4a9e80b0815b22cc056947b02223f8c95f88bb038600f42fe85ed107a489c992873f01632d545bd8bb717322ef47138bae815b070c71d81c30bda17f401e860107c602b441e9769039d02b61bc8567085646fc0f797b300bd01062fe85ed0386484a01ec041007a02b42fe80b105a251bc3378be50ada5e940b29233180d02c601e80410bfa51bc27980ad8f8619bc2fe808f2ef63004a09403d808217f401e8667015a1ee43798ecd1a4e0d2460340ad807a199c02085fd015a1f343e7820501624ec42d0820921f641249c884e90a350826020803d015a1f343e782050bfa02c49d892330d8e4e4c29085190aca5104275950f1cb502c6333883d0ad215b4b13923d01625e8ca25963a840b199c41e85fd292e0a2c13e8c7b073a101c21592ef2dc502b601e8667107a01042fe80ad040a168c2cf9192840b3b34333883d0bfa15a42b692092f4a059405894132466421201ec041007a1ee446b978e81570454987403d840a16840e18041015600f42ba91a0840b00f410280410bfa15a42b690d12f46499c0b1930519360f6402197ed00ba20f413f96e2807b08140208a8d0bfa3b341a4872b007a5974bd297eb04124ec2395c5fd0692466ca094205808202ac54685fd038602b43c787cd1a7e4c1410285750b424a9a102c56d0e56045c0fd40ad8bfa2fe2055c5fd2cc2325cb2780ad02c60f6c1ec8c39008647e4aa98ecc8083260c02085970bda325c5f2807128de05941ee8cdb254901064c1820501560b444c18041015651bc31587c30cde2f94bd283dd24661b4a055c983182e1f0c33780410c02) (ReplayFast.packedGroup 6 0x17f45bd803d2492552c3e78ed50bfa2f2c2e180ad1ec612bc5578aeb176e2ef45cc949d17861d0c2c48873142e286c6a6899d198a390c6a58e030896187c3108b550932049404b80e7012a07ec5d28df526a507ee1c186ed004e0232073c7cf1312039a04bcb5515d62abc53586ad0dba1bdc5d2808d070606a40138d89012e25d41e282d6815b00f4924954b0f9e491c76a85fd17960cb430186010b8612bc5db8bbd173252745e1874310b616244398a17143635344ce8e431a96112c3108e03024a2d5405681fb01ce04b4145811904a60b8c74d8b26815b0dec5758aaf0dba1bdc5d2808d07062c340d18027015a5be404a9236815b3db413e8be1023202b2257c03d16d102b605680770db60de4129856705d1102e1fd8e1086932cd42928b3085af131c28342d184f64ffa135c9a513ae40945ff80d1037639bc59341c390162d9a0adcc110ac6309a08dcb5b16ce2d145ed8b62822b2e4c5af8b4b2b162dc206dd67b16bd02c65af8d4b16e100f61a4803c811f23542b9404184a60b8201ec08f0bda00f464b8545008202a42f240418082023c2f68597038600f45ef8c23192e01c45f285450162056c46c864a8163567c03d87cb023601dc33b826a811f01040e1808f09e64e3a047c041007a023c1d1839f12061cac16884af05020314279840b01f2130416b879b00fa04542b680b309d2036c058479b80263cd43e4898f27610b5e020872b0f960b5a260c4c10f191cae481803d011e0e7c1d180410bfa180430184af00320a0406280130f9637447ae80b30ace043c02f8f81098308cc1188c92895f010401e808f072a240c6dc92068817460c25742d1807a0e7c1d1804105a251bc33787c317ca558c66d8c0722021b6a10bd083174d02c6023913e811f010401e81c3011e085c9d8859f0b420b44481840b00360a0406284f70a76130407c87310c1a02c43e4898e816312fc058460da18e4e9a260d1830e563772205c903011e010401e840b0a7655044a5440b807a240c020808f042e0b442d0859f276215d40e184c101f20e3439884bf0c1a567c205878f0f3655745e694ab07622ef459f8ba517862ebc42f86818ea6195434088728f371cc411546cf974e33ac5d8440ba762168c9a2807507ca19dc13f81ab03ea102c6058d8c8c1b01ec4f480b08983168402081c323061cac25e44af8e564674009438d80fa10d498442d7865a22e210bc08f00822f94038856d042e5b2cb94811b05ae53a4bd142d783864aca08dc07b2306046a10bc08f098102c61f2822a811f010404780b10ac2085c9d885a30cd25d5c8a9901b0f9659fa10bc1c30c0202c42cf84bf0bfa010401e8e3b0f9629a43378093045502c604785fd008202c448196cb09f259d421792f50f36017c454821684d7016c02c8a710f1a10dcb484217807a070c11540b1808200f433787c304be02c448197291b7229d2058c01b086e260a047c6030c0201048c189d8808300f40e1808f11760104b8e938f0b2e15142b48647095e37cc9374041a8f20102047c03d011e165c2f685450ad202c46f984af2a1502c6047926f0079023e01e81c30162023c4818bb7177a2cfc434821706f60e8c1cf860d174a387c5e682d7175e1d045e1879100aa3d142ba89cb2e3215a210bc1c3011e2cfc5db886917322ef448180b1007a0f9c26c85570d9e2ebc3c8826b042e2e945e685750b421d045e1955d071a12649cb46cf92065b2c04780b1115609ec367883c9157070c593460d8c1a5f1413d9627107a15a42d186ce8c1b00f41d1839f05ae466c3c1814f2d9a0e5453285a30c1a37cc4558a808c1b15cc5468115239e183403a4a8d8ae600f4984963900322a060e593b494cb15a46f9908527de0a0414c42d7ad9a16842b6856919ae0b5a367d7c523361f3433886cf261e47e415881652c7109ae07c96cb2a26085c9d8859f03624124355866b218e09aa10bc56d042e5e8a52ec6f70cce412246ac48506e64c3a455c01d08765fb4242945c842f5f7c0b288b882a7016c21580750235023e058803d0386240c04783a32d96085c0a94707835e49aa10bc5a1196639c2047c1c3176e2e945de874117322bac535890304fa0b7c15980b1007a0f9c26c85571d5655745e1808f179a2ebc3c8946913e21fbc3f68ead09320e342ba858f0ad2105c324821705e1054e59388d5007a0e8cbe28283066a20f438387d51156054a46ac03d07461bdc96f438d90b6195c7208055143227941c68c30811f070c5e18bbd011e2fe43c787cd2b3e045c2b685730aea105c7208c2f1861192642d871b185e55ba058c1c30162240c32493b10b3e5fea324c03d0746070cb9493ab2bf104be333883c8163070c5db8bbd174a195c097837b016215d42d08bc310b6186a058c12f1fc600f41cf839506f6240c0e18bb71c76180c300947b01625b34b3983fb0c921f3ca2e8dd1164d0b5ebb28eaf0f0e39b446a412f838638ec11b8ba517322ef45db8aaf14d617f42e18a7d025e15d49d885a104162f0c4ed8a1b1c86187c310817503f305cc855412f920600f40e185fd1c765ca427884f914ba04bcb3a92f50f3608aa097c1c3176e2ef45d78791179a5ca4b658ba50e82195c71d8aeb0aae0cdc13e8deb17861e0c09789f10fda124c0fc82e905c2159c232927e83f307bc0fc805f05ae272252ec7cf275a))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e6e02d914705311b667bc86d184f62caa363c61516fe3e0c8b6460989922e3a301c30b11be221a300c8dd110e22142fec5af228d17b65b68b7f1a72499442a8e112ca900ae33386f519aa00aa1b9c6690ed6596c1b9848d0d8e1f6457a96a286e719a439a873706e657b4354946d146d12f60098b32833314f493290d12ce500560cc883b19aa1b543e3872514da0052236c0130e7a06747b3937100fe01ec9ea443b8cd2454c35481b1035e4ddc22a805e866f5f34a0c425f80260644919926501c9096600985fb0a2246d20fdc44b03c5056e5b694ef175104b619b8b68807b195c3a094b518b9004e0ad80130bda234401e80e513f6005cbbc83fd1c3a04b20b2c1b10d49056e00985ed2fb104f63a18d7d03f63cfa096c0130bda04f2056c3351169025e25187ec803f1d648c640178f9e22c2009c03d003e22ec009801701ca47a43e1866f1162096412f4017802e004c00f88bb012e4e3c71d8e74812f004c71d97b4802f02b40ad8013803e22ec00985fd116222d412e8165097a0c949ca4013803e22ec01e8097025a03944fd843b1c3a004c00b80152ee21b6452c92e0887722ec923412d812e02b600f886f271d025e00f88bb007a04b421d809701ca27ec8b597ce812f350400f812d1c8a180445d832b1166025c3ea80ad08d910ee3018e6087bb1f04bcc412d803e22ec01e812d01ca27ec70e9249158104b61ee843b025a11b601e846c8877007c45d89fb2fe222d21eec03d025a11b404bc6030c02025a096c03d07fa18243008603015a567a04bd2492b3d007e01e801f025a039404b87c31de9025e0968e1d012d0e361b983dc82a7528c5b58b6716c2070c0a98b44812f04b4469812d007a0ff40728097003e338c09ec017002a04f20a9c6eb272d04f6009930f2612004c0a9843a825b007c096813d0da21e6c42d803d237a1f2421a8cb717ca0e340878e670b825eec9b9485b825a025cacf8b2701be33c4586479b8f3604b409e801f272a50ac766479b825a025c00f959f02ca3b3459380df19061e6c43787d48f3704b400f803d027a0f4c1ec91f90aaa146a368c01f1c8a2c9a09ec03d16d22e6404b801f164e4fdc3c786092a962f0c3688bb710b604f43df87cd177a2ebc96187430cba28644f2871d03be5304809413d803e025c59386090da221bc09e478da836476209ec01f17f2025c09e87d48f0b045c987472f8cce1bcc36945d186f6137a148c291283105960b48165011e320a25ec013266504f6096801f012e34fc25e8ecd007a04f408b930f0ada0074733951a897b0ce4aa9801718f504f697d8c39190504b600f803d027a04b4236946f0f8619bc45884bd086a3ca4be385d10e7a5eec8259371033a1b5460c97f70f1912f609e812d003e00f42368097097a2c9a2e8c4350cde30ccbe38d5f20961b522e6ca3d2e2a49d225ed46f0f8619bc19e92d0825b04f404b801f007a04b425e87c9086a30dc5f185731cce044408c805f0e5e2722096c5cd2b3e3c6c19c812d0ba11cbe33a8bee8da30cd48de8f2d13b117363e485cd116104b608b82a30da201d4397812c8da33c0c61445cd886a2f8cba6887d03ee1ce209ec03d003e17345cc8b691786162409e846d23722ef459386d1161904f62e6803d0aae0c943c294ab175e21bc5e18bb716f62da45cc954b177a527409e8743258601ac50c89e52e1e21a23c2c01f064a025c45c88b50f9a1e6c59346d19ec646e4be287cd0f1e0cac01e954b04f60aa42a780470d921b44734969d2a7a2ae43c2479b93b20cac14181170f3608f40e38e9a90d3216c95d874322f9217e3398a608f37045c19c82e28c1323341d345cd807a025c59385cd08da0cd43048b0c8e572d9c0088c1b067a5e4a304c301252236146de81970446080a2e8c3391171173600f88cd116a338cbf845678f2e1822260c03b006e470c54944af8e8e099c3f743c595722ef219bcb5507122e92104cb5f17ba2e4204bc03d012e039400f919a812f01ec03f801f007a025c5cc8b7b16d20cdcaa58bc3065a21bc9ab88b511722ef45d787cb256e095c5db885b25861d0c50c89e51e9a105c593820921fe4c2219bc01f065a308216bcb2f166a2cdc70c8b2c85172cb46c38b36812f08dc00f803d0aae13ec04b828b29562ebc2369183066e5bcc09ecbc3176e216c5b48b9915d62abcaa584fb177a04f4a4e92c30e8617342e88a1901e227944c688fd1e990a2e00f935706762c9a04bc03d09f64924236801f066e3082021d2f528c900ae33393d2803f00f42e185fd0c02180c04b9793226a505480f80132ee2005401584c70086149416b80e507fa1b649529375003e26d443483c512be210c25792e11e42390499e809114365e5c1bd8e430dfa0a2a257c6030c02025c00a91350026482c83b43c58dea199c6f742d7812e38ea145cff5081d025e01e80970516039412c88d323d1096601e80e50cde1f2c30186010bfa096412a8c07254a1cf437e93168517025c8c185fd007a11b404b8b27161a09ae13d8c1682b72334bed4097807a025c07288d3248d025e19685fd0b8600f42ab809729562ebc23680ad10de04f65db8bc310b6552c5b48b7b17322f2c5de949d0e864b0c95d8a17143232b466289e504d6428c7a686df07823102073c35306b24f2c9f78233027a0c52056c8cd065a0bec0ad8888812f) (ReplayFast.packedGroup 6 0x1552440cf8511391e1e0b68e2a80f33abc440878680ef1e4c5de407580ea01e403b8ac0a3f31c9436951eb821a15c28f0c58128ed475e42193f88f7b1ef43dd8ac0a39f193432584bb0aa1470e2ec8b8ca38324acb578bd4a37b0f447b251258cde44928dcc8490a0a14bc2948b44a3432f0c1d78bc4a33b1bb45c1519b91b2491a8cac221041936b6868856914da182c8e084611b59464eb3a94950ae146362a29072a307091c093517d8036513a8b2c18f03954516264915c98d300b463491cca27f412c39e47178af620cc40f882d195a255c6ce87170ab544d642591e0a2474ec4bc34247913a091c45050ff8942230c2bd9396a1cf133c75150d7ad022344bed8df3958217dc9734c8f81ca2c6c58a8b210dca2c5c3ee8b2b0f3237cc58e90d7163e411464786550a8243fa86bcb1701ca2c6c6f98b1d16422cac3cc86e50a6a439c45e8b2922ea435c87fd0db1631439e58b80e5163637cc58e88eb16562c847c09251163137ce59584a1118215dc2988df2a1bb409c42850db8992176491f50d78cba2c8c3b5860115ed43364ee89851d0543262ec90dc9a4319a43b588850d46117c69050b5867a2b02855c8890b6231ca84ed78b16cd424e23084f0a10b211c45188a110c61e645c448a591be0c044449085114a004c848c5a10041421618088871112118c13e801926d631cc02f913301524ea2452c301110e2224231827d241a089c9b5805e9147229441288a29efb3df4b4e5077908615dc687d0091a1e3a1a830c27d0602221c4448c6f19661e0409c8f43035e347a823cb231b0e2c7a813c8c70c060c2c72b8deb203e35842a5870aa03f407c1aa88b5027e3dca80fc32f065a484490d835aa037234cbed92e9202749345604ff5918620fc3a98edc9fd70c444434ee59dca2d827f2c44b09b93f6643390e697b71dac334906086072f6c1814c1397ce22325edcc1317b53f0e42491cd0bb23f627c0c4cf10c617646a24cdf8b92337c94d4f6d86560aba560cf6d15813dde2a48ccc9edb4bec80f8c5920ed3d8e25a8c949ebf12ec2064f5d89e215841bc4f4b9cfa331424d90b517ad3cd61dd929f14093cb622f8e5c9e532db42c48bc6925b30cc8628b8c81ff145c0b58dee81f737ac3018eaf1295035e4338045094215dc26490090ab644544e189c50832106c4988e7d1c9242744bb897b125a3c6c47b817501fe02f407d80d701e93c6e3a390da9db715dc264903722fe1f7469b86ad09f63b6c52d8adb169a2ea42508863118217240229009138627044e289bf133a39f44ab8e49190a40641fb855b070a0df423883c712ee258c210806f18ba1d1c40d88f71df302f42704edb9db61f7481b8d370aee210c264917f16b2291c54588631182172478d86210c3e2a040b98b151e420c5ca128f29144a288c4ce8cad09c202d477c4f2984f6230442188a11146209c3c787a10fc2379c8558a61035202d4aca86849e4309ec6c28c9d038e33aa781c8631e053c6e4608577108613244e189c1133a32b427080b51df22c52781d25d11393be613d959d05322d5c17591a89de30c5cc034edb8a6615dc42184c90de20e242508ed589ba3b364cf8d292031334e1c486ef0a6612846698d8697f309ec13f84c528962fe2763cb5d17022e34534937d28513aee3758b5d07122e345348a9124b239aa755c3d31c12428424191b49d23199c7e38e75a7121b5a737c30b0eea238c4434e6d891a104a730c4e116d9396e86381450cea1aa422f836f2192017a71fc39d09f2431c3544e3b89024b9271acad300262bca239c85d000e02649ae911508e6108270cc85d1c3138762e785c51c332cac0098b1a9beb37e4a8996e91ebe0e7421d90709be72cac6f985c91fca28a26f9cb21165654e446087990b92218c44e4aed95da3c626eec8590f32230c372852b0106173c4198d449bab48cc22340838106250a2f2c5470bc9363602c85bc9ad30bac1d74d658dde3cfa6b1cbc70b922e326afc18f19d534fe7ba8bc69a732dc45be857b16dd348e0b48d8499d7298405389f699af39f480c4cb796be082453284dc992f2dcc4218b5a99272dc42638b5e990717648514c7ba08e004c611cc2311562d6a621cf77165130e65c18b8d0e922e1a61bd1a709c630ce5ab8389174d309e5c18b5d170e309c5a44c2f8712360a614c0cb0286222a613c65707121bbc6c14c2391563b1a610c4cf163530665988b2f1b2a2d02605d37d178e50d444e4c0190b2273443b844302464ee25ffcb1d0b922c6a5fcc16b0a312fbe5ef938c97cb15d493241f3851207ca5f1c53d2246310a5efc07d02d634348884bdd89ee513c053801b18865aec28e4bdb91121dcc74e4bcba5262e3a576c97d13464a4a552c5471ac92a360d8805e950315f48eb417782ee2da253acb61170615dc5c84a699dfe2e345cd857716d529968bf853516950c0e443888506063a7252cc3b125b527ee05a8a6093d3210c71a49d99de2138a4e4c16b0c1526d651288a0931f0f341cb840e9313017c6598eba930720ec1bc495f96d62df45c685771a45182e30580130c21252e23185b892072ef45d78bff176d23561e4840c8323004c0c8486f915621bc27048ab8992131c5b744a987a212a4207486f9dfe15dc5c6486995da2dfa42dc6670dee1a8a3eccba9208e2db40ad95df1b051f5604d812b17ed)) (q (ReplayFast.packedGroup 6 0x172462e8a271c9212bc4418b17037620745ad884511be57f4a508c5901a23f0a422c45316ca206c46085c918ba28946fe881f264e4c2c51189e10e8a28a47218cc514962b2c5478821103a214c2918fc315022b2406981c082372da44b88b5f0e5603945ae845310362d1408d8b6716c62d9445d88df11a62dac5b68e990b9227bc64292a282372da45b1872b16ce114c3738b6510a2214c385884502362c5c7278afc908b2da43958b6301ca2d745b38453213a25c45af880b10a21c2c33d88530a462d143738b651496275c4ee8dfd13c226144f987451d3201147868969108925c647591f127262db40728b5d22ee2d6c2ec872b16ce2d8c2298b65104225c45a2539391d62d8c3958b670dce114c5b2882110364eb4afe94a3221e45dc818852327262d6c5a289dd077624fcb6d850b275f0cac56653ad91d643746b08faaa753231c9d3c8b511665f7c9cac48f0c154e4e2a5854102351cae474885301ca2d745b1872b0a822d7c58b938d18b62db42e49395180a289c9c991311f563c0413d8f05031e27da9cac72b0a822c5c9c68c5b16da422c5a28b630dd2114c5b28db503764e3489888511f563c0413d959d06165114907888b1ee220141ad539388a65efc5b6881b103a229c18b8d8522623eaa395cb17103e114c5b280e516ba148c5ad8b6321162d143748821077643245b6938d0e5615329c6ce8929451cae3ee917907ba2b042fc872aa717287c62e538991be528a9b9ccad10f1114e22994a32bfa19a47328b16a693263c1e684bf09063f1a99fc07501820a621b7c27d05024ddc1b78074a66704ec85cc35506b6093c106445391be114c72d8fab24aa451c6398143110e1dcc5584f3782862ac272dc6690ed631bc442814500be08bc72d90b898c719bc37a879dacb61e743b588a518c5114e2298f371f56237c992c771110a30ac22f8bda9e6f4c9422949898e062622229d4a30eda19a422983a10e061a8a229d4a32bfa19a43b68b6b266603945ae8b63103620745a2933f1e6e1aa437f845307362d9c9a48b5f14d2248c9b98b6d0f3217249bcc89d258a28a29b9c6692d461cd43e494f515814d26a519333267e3cdc37f8b67168a4d2486b8b6ca6d717e4560534996c61ba45b580e516ba1e6445e934922ee2d6a9b4c5b708ca130c03f848326bb485c39c52718b92156c9388880a693207c40d89431bfe48a299fd4a32bfa06bc334876d269210b499f53498cd25ba4b42533f9bf201d2999c66f266657f4a51876d0dea1a8c3528453073606bc03a97672d094cee66b89c2a6674ccc37a88df1a414cce3b886031f554c963b88602a63b122c0b58ac0a6372f1c5ce8b8f1a7e3b747e4ce15230d3cf62a48f3c867f335436b8fc92b4e0cfa3dbc7b50f6e2b0298bd3171ac22e7298bd31706162c4298bd5c5171e171427d84d911be31bc9878b59134e2ecc37491312abd4c3e46f93098e062142883d10710e54c1613e82e6a5f71cdc244873aa5ef53f414c44578e6e1cf422b8438a34b0cc48d252f595124d149d892649eeb15d42f68f748d8f039436392f18aee2e3a7eecfdd2525253632a8383071600a46fe84c910c6211c75b8799140a24ecba7889d0312288c513895713c2392488a855b21e2028c23888f9129a262c21087412dfa30d46b781ea9f3f343c2ab8b3717523e7c9788ba31fc22d32687cb9f1086343a978c81b25e117f692a85fd21551f665e08ba917761d043ec40798b5e01e2979c82f106613245c08b89171a2d246e38b82a583270c4e0899d195a30dc96091a8a5e3211c68752ef96a62d5c5a68181169d3b1e5c48ec71705343e5d68b4f1a1e2e7a973cb531d0e2e8a970c79924514b7e7578886a5b7339445a93d125a3181c56049f593ea187a962ce4320114afe2d180e4a567151c92e84f520e24ab60618074a54f0bec17041cf8baa073a606c071181a01d2951d4c52e19302e6058bb0822b33144ce8c231fb60454437960aa53b2db45af8b5d03864a6a677d35519de469a053d27d04f65754948928b014e569447981f1073a1a9a948c6671a861a94230927a9ec33d8458e8e4f8a7a1bd472751ada7ea0d627b8d62902f93d863788dfd1cae214c58e827b1a263dc40dd82ad05523a6ca138297053206bc34f95a507aa3d8428c4f718dea3c04689827b17262e7442390112a6e1af4b7f83b11ee206bc34f861700ea0de452685190866183a7b8cf051ee25442810c841099214d48d384dd15ba02f405c91ac83ff07fc81052838af6441c76e527591da5e527fcc65f1ff149be197832d158149ae33883d90a3217c407fc51d01fe1462934cb7b0a5e2d52933cf6f0a46517c5aa8bf9224149769c2940ca4b31a9435181b1074a017a926c0c70b5a13d291cc667003a0e748da4bf98cce04bc6fc8bf89edf59a491b95ad2472148c28e851902d617c42f9924d1582502c0708bf9241227ac37d87c71ede4c7a926c523247256b428e80dd164d48fe11881b4a41333fc6f74bf997f2482291ec66f0f8644fc9525239ab5a0f4c91bcb690a6a2d528fcc66f08ae4d7c8fc5227978e592c43952218b922d7a90ecb4b0b922d6290dcba9172217245c15213a472296a906c32305c1482e1918ac0a36b512c36997e123691e1ea2586db0f0e336a3ebc6d519aa1f5a904c27f2949481e58d8577163938ae290851b07a6) (q (ReplayFast.packedGroup 6 0x3a42e88c970a4e210c7d594a3061a1f7440e830b11be25445c18f81173e214c51590ed206a3f0c58f80d104f63c8462c8297064e071c90c923f06b618fc4454a2b87ce15324a8c8df061634ec9b693670e7e2e444b88ba08ba30f9c0748fab2946229418687dd0236210c2e88ba922ee0c2c46f8b911182254476d8b831a7634f456849518c2a03945c1921b14ea3e7a3a2d2e925d61a3e71e8ac08ba303a418687dd203601e2074c68f2bfa03a42e888c715ee34c4429832b0c0e181428982af256e22ca2e8c5d10d1e2c4407495fd061a1f74515906f160625443a2878f2bde04c46314745861a1a3c588906f1606230451595fd103620743a2889c92a30c3446087dd1036207407290691b222c022e8c68f162203a418685d1117623049288b028ba31a3c58895fd0ba241bc58187458b921d122e8c68f2bfa17443a2d5c51601174608d868f01d257f42e8857722ea2c0a2e8c9510d1e2c44afe830d0fba208440d881d11be26dc58495ef18ba288c4ab89e10ab6157420d80f70ba22be44b38af68ba30c343a2811b14762aec53f88411dca04140808c6e81d31a3cafe80e911be26da074c68f20de2c0c7c695fd1cb642a408d868f20de2c0c7c68e5b1612011c57f85292bfa0c34410881b1622230481e8a09144a28a44ce8cc51c8614141d895c5160215dc98690090c42124c57d80e90ba2103a7c6caff1f1a173c0098b10a0df1a3c6b095fc9cb7046c3478aff0a520c343ee8821103e1bd4381906e9413605481e49b7a64a396a347c9b71e721a3a4f3c3b114111a3e4db959b21f21a3c4db87032dae046c4208b7d061a1f745cd957129ca1a3c4db87032dae592c08d852910822acc5778a6f061a208440d96db04f6279c5128a23145233144aa89e11c8614148128ac9259e48d41d880d1251632746748fc7284e2d043c784670f8a2ee47728c6e93cf26dc381868f061a046c420881b103a339c81e889d062e2ee43c787991b0a32743348bb10392279c06c8d2c936f483c4db92a310aa4b4e475854ca41f4a8c42851b58b8a45b24dbc68f023621045ab830d0de24a8cb6b868f023621045ab9177241e2ec4333830d17361284b2587dd2ae214d480f881b103a2ca413d80a725fe06c45dc879325a6227c18b8c9d0fa60aa406f91b500ea4fd47b8839b136d4b4e3ee8a25144e39f472490190fda4b1e1bd89baa41f1ab4072964b061a1f7408d8841103620745cd8a692ae2483a951c68f24025b6a907cd631fc11a3e3478c789efb3c0494581f183e23992704cf7d0a31120e2a187031c120f4c09884832d39407e00e866d2d311a3e80f868f0c0542767028b14a03f20f4140830b11be3404301920f0d3a0a7a614c29518512906689883c94131e3c7e342f3944625544ab89e11f1e156c772874508360bca359cf832abd180646e860114120c4c659430d8236210c4208821061a2ef45858ba3177e407c5cb86b311ba21145c4800d178245dc5bc85d910a22de436e86f50e062904a6b501f823621041868bbf10862e8c5858bbd213a185418588df2b8a2e242e48bc11bd6407c301509d861a046c4208bbf16162ef44218ba3104214cc84e86dd0dea1c0c46f9027001a535c4298e4f164948066898e64a13b0c3408d8bbd108231e45df430d861a046c4218fab29462e9446d8c671fbf0c2c443877d861633cc3be880525a62ac2186c30d023621045e188e9023621049c68bc2861b39bc1864775910a3f7c443430d961a1bfc46d8775110a221c4d0830d08be39e43518f958cda06ca791c8db1d1119fe333867e92c30a0403a42f391ee24ac48989611046207417982c9020a31ba772c81f103a1d1c0f2871c98df208c40e8d891226098c48b896103ce0bcc163484598de0c441898cb3108931be4658a08908b3a74900400da0c21dac92a8c6f001a051421d40c1818201d2229c78102c9046e5b4811b08a6353c5b3480b8bee4daa229c7dd16d2046c2298b65108a2db44058b5b1dca1bd4791903d2cde2d7a791ca2313c228946628b6902363b9437a880b16b6114c5b287dd108a2db43c986ad1496208440f881b103a21447088c7911d6148c5b58b5f0a9a1d0c2e783e70e3a1c6c28285092db603440698ce91f2a07a45974ee590162d6c5b4845316ca1f744228b6d0f26046c5258acb151e208440d881d29462d847d58ee511be2294185885110a62cbc9f086dd0a462d144b88b5f26da2d742ec80451e46229c5128a231cfa33144f08db1233214245648c3501a607a40f38bd69e470c5c7908b1692e3427481e480b96d2114c5b287dd108a2db43c9811b1036207440594a31f563b9446f9177206e2d7c5a288c100de27bc58b8c85258e3c82405c4fb16d2114c5b287dd108a2db408d86ad15962a3c40d86f519562d7c460897116d61d0c79c917f168a202c7918021165e4a8c2ea85d300de27cc4f78e7d190a43bc078897b0de20922951cb450e862d7c460881b18ba42765138e4900dd3c8e5b68b5f11821f745ae929d0b923c3679189be92e32da408d89698dea31e2422cb6908a601e408d872b16d101e600994a31f5603ec1858deb00f2180a395c8d3134d046e5b484530e5625c408d884516da395c2a18b172dae0cac38193a9294521164228f390a864e24429484588a62d8c395909d16ca2d9c4b88b5f11821b9c40d80e516ba) (ReplayFast.packedGroup 6 0x9ec8b489f7107a1b149c1459b84fe34f2010c0210b4a166c6088dcb11be26847efc22d1c4f0d6c1a9815f2421114e37a845298572d1c5b98b7116ee4f145bc42c58dfa381a010c491058a039400980212b8a372c46f8eaf111234044d08c2b0ae257ec9808e2710793d667ac804e9f572d9c4608b5e9eb32c0c4608b0a9e472cec5978b35167a2cdc6698b2c9e0345844284e2790a21b141568af6996b19c43398074984b0f646164bdb96b2389c5d942c597b6237c1624bdb8b42309219cc33900265314abe909118490b56009909107fa22249e382d519690ce664b8bdb114a0ce44338b088673325c5ed88a51601005e45a8ce3002e0ce45604bdb9eb22f6c5dc4e4797822f1c5ac8ba90a6239aa509c6ff1425369603e81790bea4e7a6bbd6ef17613506302934a97b7219c5c64ad190ba43fa3cec7c90f962b0221dcb0b15a22c121b9d2f116d90386a1e864a815f1244334876b0f3a1bd405780e501c226dc463884d11ba06743b5866915ea2f6c88f8734833b146428e816b1e76183c243873481c302bc3ce86690922229400688c7109a0dcc4908e650a3214741409240815f1e7437a876b092214f46ae8921118e02bc9328bdd153a229421d40af8dea19a41ce8be3015e488c142819d01c21cec39b807b2db11e7665386690f3934f613d828128960c3267dc6f1144625fc2508cfb2009333e20d93c2892332bc24848db95fe4d3c936449191b6124457e4c5b8a6e2cd2614c3bb229e3602248c49115ee236e6d28f2311b63f7a3fcc2ab302e0aa2248cda511b6333c443888509221dd62d789a08923236c6d28ccf110a214c26c8d410df2391c28f87751856116c3fc8ad90a26037c28a8ac1242212443ff83588ff33c8c6d287051a7a236c72387f909b21be47808c29162235046678d772ada22142ba88530a460c5c62d878f1f563fec5814fab9f0a136403c88a7144a267426e90151609333e3bd88051342333c1ad4e4789b2236c42991571b49316e26c8d4111b6221c44287750682391a3fccda50df2236c62d97c90ff24ce48d8877f1ca21efc4e447f99b4a5f243fc8ac109b245e48b34cbf8a9a32423fccda511b632fc3fc860315ed34f66a08d3d1f56132458d4fab995e2c5c69ecd41195e236c6118da50df23c8c7808c291a793e7e9108b5c9e6f2e142648b629dcb2d242648b449d1b2e0c2648b609853567413d877d18523a3273ac0d51fed396e6518b6e9c7b308458c4e1396fe133c5c74d918aee441269ecb0109922bf269dc07d00f61f6a059c0b300e9343e8358b04997f22cc0b688b097e72b0430587c117e5036659c8b2d141e2cba01fc0d9007d325e9f48b3b10d62e1a304c60916d931ce5ba85d9170931be88b8b8298c7096c126881081ff150c37e83d32136123c07f4bf591a6384a568cafb1b0e2bf253ac8b514570cbc56042cd81be037413d82a70392071c8218ac100ea28ac369872f059a5cdc1bc93f5084a4fbc02f962906a128ae515807515821ef49fe86c90f8a5f84247929124720e6c28c921903624fbc02f855502f60d42515c07515824f241cb97e08a3f01ec28f49678e0252e2409c27b055632fc0ae8f708eff0f74179434f90260d3c4074773a72a22ca34bc283041a092c170466184da51fa179c80b1a610626330895b03121aea08dc5ab2e8101e603c954b161a046c1858dbd05e50dbe93e8074861b39d4369430184fe0dba08dc079161a52cc179830102361a5c732430180f22c34185954a823701e408d8bf52a950bce03c8b26840339a4593417787b251b208dc30100f252cc08d8b0d035e06c43b98b992a960c34410881d178a2304179878f0f321e4c5d78bb70cce1dacb9396850e6e2e2c0bb8417040217242ad807f12ae48944e0885b1c0a2d52179c30d00f21dcc5cc8bc511820c04586954b2966208440d881d05e62edc3b586692e4e5a145c58177082e49c2179c079178a2c34a978079161a52cc0d8954b06160c041798b8b1822223403c94b30d2e20f20fcc62103f2187a179c30d00f2046c3b98b9911822cfc5578a6b15d62104410881b103a155c2bb85c905e62202180c07929662c340d781b12a960c0413e89670ed61dfc89987d10531259e03c94b32a962c348308a2b036223345e28a7512ce2c9a53ac0790ee62e64aa58b0d1ce230445c585c90aea52cc83088bb061a208440d881d01ee04e42ae805f12ae1154511889d18ba1e3c39a8bb6945706c418081af0cd24eac68f80a91413567459349518616252e472888a8ee701e4aa58d61296503a6444894b110d032e18992de80f3046c42180e91f56528c18687dd0ba201e40658ba88ba3237c1858f9d0c0631cc3b98f36819703a408d88431f56528c0658b4d27c22e7c46f830d174231e442986dd0a96150c5c88c971182282458f80d11cbd032e074811b10863eaca51830d0fba0f9c4a888bb061617445d488c1172231e4429870b163e09ecace8f21052e0c9c90c835b069618fc065888b003248fa2e8c0e9294617441f3830d0fba01e472b90ed0a99254608d80e90ba2325c29383e7061a1f744218821103620744a88ba900262e0c5158b9115aa29d4250916d0c3e343c4e189c1198a255c282855b0762105c07494a31f56229418687dd00f2180c3b9923c945703a408d884312a22ea4a51830d0fba43b403c49518236)))) (q (q (ReplayFast.packedGroup 6 0x67c3818c8f1649067ea9c807926fa214445d88eb14d221cc5088c85033e2caa127c0790ed600ac9be876d0ec61cfc33496ff10aa214429188bb27de23ac14c8a69016a39945948873142e267412786091cc1093e534937d00f221cc5088c852a72067e5ff9584820752345b140c386b6093c1aa402b8ede004c857802b002a09c408180c3033d040e1388015005642bc3b7866902061bd40618df91c2249f403a8d9f0a9909c600a86692bf1043e7948b9c818719a413880c2820719a408184372e120f64ae9810dad3e26c2081c669018720f4a898960802b2c343348103122a1dbc85782711d4a4ec4015801322a61bd4847883d115a0054146810f0186592427a948f021a1842752d04d1f6e01d248acb0d0ed62c3c8578af90e7e004c0158b111606316c48a8a1698b74e6457e4915933a004c3b58763005655c403c804f105219a408186f516062bdc57e85890a6613748b48fee915b10d43e2913f19a904368a9810d23d615b439295651f8d136e3e2969c82071d8c585810309b513f662d8b2c89b70394586436f8f3255c45cd94e506dd040e0818b0c86df2df45ab97fd253e600a081cb070ede42bc13891532762004c3b58763005655c4358873f02062c420e2cb43165a2cd46ee8b308207211c3cc908f0206289c7248b0322962bea081c89d0b8615b4846810f19b2548c03a402b80562c343b790af020609c401581c50322454c3b696cb0d420dbc140927a820700ac3b18bbd00f222b40158013038a55dc0c8876b0ec655fc3b793190c2a42bc3589153023e1db439f866917862abc5e28a6b15d62cfc5b48baf16f61e642638b0d27de1b9c8808edf1d4a22745118a27145232b47248a3d0fda1fbc0ea90e5180a007c439890f0d7a1adc26d930b21a623dc47c83c109fa20d45ea8103122943962638cc914f216448724edfa1de099476f510196f6131c0098bc522423514752c5c300e22c9c13d90fe9c1f3a9448b48ad8ede4c648a988ad0bd2383c2b68437021e01d287fd27d267d1ac63588d551681383e0e2876f26325a2c70785e90ada007489b851b0a4214fc1ef4e0f8cd2548248ec1af161909c621b839d22450716707802b8ede4c648a986690056006400d810f0ada5a2c95985e90bde039437a8d6d019b23ac8f9402b8ede4c64334802b00ea01c421b97312566039437a8033136100ae3b680cd005609fc0d7927a819b1dbc98c876d0cd21f442f280e50dea005441e402b8ede4c642b8856d2d16247439285e9158200ac07280cd0bc900ae00e81c5005503368a9813b0ede4c64b45876d0ec60334847854704e223ac32850afa83a0ff48a981110ede4ec42b8843721370b3c490509189de3a4c9d8502f861634044438143205e32cc1188be708c635649d085b8a0df41bc18393f5055141be1548353049a0bca835c46306aa0d4c09f822d00bd32d627d86150b8a32d4a6f4a398cde28e491e506190760ab40cd928a849f093c90c4d9b8b6a32ca6c8cce9167a2c2c43292ca996b004c5c44bf7a15e2892544d0d1151248ac39a49f78aba156c090836117ed1e1e5da80210cae36445c44515803a0f6474840c981922c2a152d42506521e1a064c2a501922d9c8308b530a6a2f045928847175a2ef44148827103609ec28a866718222e8c69b8851068a33f23c3c6d724120a9ca0845159cca2c92152c0c917822c944248b79108e2eb45de82a50a2a1504585827b193a36143e988f3263e037c0e38cb500ea48645608f7113ee3f1c0d897e10736017c365c30906a114560648bc1164a21245bc8847175a2ef4585885504f61bd43e98d9b13ed0a965e08b25108e2eb45de82a5161621543658d84854b2f044248b79164a145464e8b0a81932f04592884916f2211c5d68bbd0a7a41ac37a906f054a444436587871b0a513c880805b08be032427a47879782211c5d68bbd10922de41529111284a2c92152cbc1108e2eb4835906f196a2ef44248b790a7a2c943c3807d00fe123cb7d83db0be2121c6f3851d00ea0a9c152837907322c2c7b893ef2a2248641a84787978241ac8378bbd108e2eb44248b790a7a2c943c390910a3a037c5e08b2510922de44238bad20d641bc3c38ac1039236145855091a896145c7584787996a05b4560825d22d21e1a837cbbd108e2eb44248b790a7a2c9406e82870a3a1b2c156506b978221245bc8ca71779301e0b68c06a0c3418481a8bc0a0c341ac5d6884b16f22ef42a1906110a541ae7ae8bbca0c3234c5de5035977a211c4248bad058a2de27aec6fd2dad35d62bb83890dde35d22f6c0e510aa48cc0098dd5149217b45ee952c8bdb039442a923309e24ec427b801310a640d437f88bb0dba17b406283070362508cbde82971b7a223c354827f2a7203e4592873f00ea170c7ae8f51076228945138dfd1c922c743f6972515323f522f6c85510a640d445d80e509b200840098bc7173a382cad88bdb0e1617b49d8859f0362505a81ac0e51baa5baa80ad3b109e213d4a3d839f0fa1401670f808315f53fee4f08cad0e9211dc4ed871b04fa15d420b95fa9e273c4c5be4e1d975220fc5e34ce19dae338454c4dcbaa7a387c5ed942325de020c77b8bac9a7b37743758b9e97b72eec5ed8bc099c3170c1d8911099b32c7470e8b18815702ac2b98cd9289d03fe07f8ce08157006c03e80aa9823) (ReplayFast.packedGroup 6 0x3945998b2f166e2ce45968607167a45b406c8b4110e215dc1798b3490e32cbc2648a0f0e822cec4388b351302406c598487190e22c4a06ccb2f09922cdc981858101b126062bb8980a2db14d45964607965a2cbc59b853501ca2ccc59784911682160484588cf165a0e2426480791672283c26e873f0e92266459d89a312a6342c3d985c31166156cbce84172642181a88bc5d90caa1b8439492a90b021e6488b8b40a2cf17b407c825f01ce19a42b09157ad0a4f3a0e2cb4311822cb430a8b31038a14ac5a08f811197047459942f39196455c1799249167e458686e8af885e7232c1798b12a2af124459f5155a2d6202c671968d11690a2e33d8b2d05160e24890c52713a6241c6e14c97a11643b48908c96a1172d04358801315211d5eb16829c88e71bac3ab81a9207111362ba92548257392c5a040819486132426c80790aee138442e887702561374439844d158608746c4898709ce156c1b084731c822cf459f84d900f213242bb84dd01022cb41c49131166d020630a84c909222d0442083e7166a15ec42e87dd14862b0c8aa908b1332321c4ce89531382285c753855b0c3e21dc439844308d2087404051558e0a3522845c491168221042648b350af613741f3885d0fba422c8aa8a111436254c721855b0c3e112c1b084691dd30e3c77484a4a2ab2d0442084c9166a15ec26e91a710ba290c561887710e604ac22693b8a11712445a084d9211511ce264885d0aba156c239810900d21082845cb2f00f2353c0728b330b02132454888e922aa285c4ce84dd0712422c59651558b0213245218ac310ee21cc4ed875d16764ee4095812309c226644a991150b86342c5a185d90b922cc48a7d1771669181e302860726e9452e0e3803ea26f35545a18b3d260622f443951338baa1c8a890c0132af921c64658870a23f202c45a511789222cf2880d15324b143f603a84f887db1d0c3c985c915a236ec40d938a87d30fa41f684dca1cb471429e860aa1931b1441e508f8caa30a2846cb9b09422efa7eac6f51faa2e4a0e0d74f0381075e42c81d693ef00944fb42b58f260ad246dc8db160d04f641f813ca09b22fc8cf4cfd908633f2818c84923813b6e26c8eda8c931c4c3244cdd917a337251ac84114690dbe1b78bc6822b01e408a4fe191823f82437c4d910dd311eb978c46a04f004cbbf4fef8192534a7f3c181268530a64258c288fab00943ea4f418cba432265bc079196d173642085cc9bef20fc6fb4f3d9eaa5612661c84719853ca603c96009d0f01e4b604d75908635d2730c491204d02c603c80b089a3212c2684755ac5a1d5271cc8431fcd37e603c92bc9bb301e46ec4915922a4e3a6f9c84725c128e63e18a389be321248f14c839092320a6cfc8431d0d007e420801e837321049614113822606e26cac533259d336e2928d94834309fc0d04c6d909248a2605c0132c091f4e71c82ce850f0a0c8d2411da6ce0082062c285023901d606280748227044c03a40dd81ba01d208cc11900e902a60548074823b0a1c03a4095812a01d200dc01b0239006600c811c81c7006407141f1a0323b920a4c27b0292181c3028cdb03e105260a482cd04f607c615587d303e10b3619e8cda829301fc03e959b1816037403a814907aa07349fe8fc70599302e03e959b04f65044945413b943e36ea070c5ad22aa04ec070496191b221c248ac8bb2afe21c697582f28fbf2e245c688bd171d1dbe5c68b9b0b8a2df234bcb4710962d3a138d4cb1ac6302a127cb89171e2e145a48ddd16dd067e5df8bc717622e345ab8b7d026714bc7c040e78ec61dac3b6915304e22454073869714ca067c015876f0e7e47b43ef8133049e2c3c61d896110e1093e29e824f1539258640d8b0b160241a457d8b030b9236ec50f888090e352f40278871038a2c2a34bc8bb2ae231b44b040e794ca067c3b587632d1e1dac0cf80e7161d04ce18f9653279604cc34b835081cf01e4532876b005609c49be819f0eda1d8c39f8b0b16022c1c8348afd0b024d5442395670dce286450883171c9232143f7889d04c2172499480e6991f13246998b3294cb09c40cf8b10945722ec818957092c323ac2d6854702f643f248ac19f15ed09c61388e568e4b45fc5328b5e84e3406c138846d8e065b5a219c8d32fb622c445a87c9145509c613890d70a9909c68a9866904e210cc41e853d050a0a1c54e839d244510ce72b82710fbe435c0cf876f0cd234cc41e8fb7050e01d41ce8fed109a10cc3e4872507c63f12219c46d116610cca2847df8e063cf2138c8d321ae067c8a9876b0ec61cfc63682711876245445a88b30b861e3c5948b0b15fe2bec2978b0707761f7c4f78b1d118636ea48ad15304e2435c3b78669064a5f6c1978ac10f9222c4243846d107922b62918e5685034bac19e8df2833f067c86b82808db316b49594281924209fc1408075033e1dbc8a987630db2031c1ce84f9218e04fc3e5c8d321711b660cf901b1be106860d781a08d37234445a88b30f96202a308ca9110e50a366fc8ced00e9067e3b5802b26fa454c3b687630e7e067c06386d91ef24fbc13d8a49053e54e4350869d09f22a7442885750b5a148c29e88bb1f062ca4ac28a2514463314656887310423d02138c53d1ffe1a6c54e424f8d3621520cfc24f04f61dac594824f04f61dac01587630e7e)) (q (ReplayFast.packedGroup 6 0x1a9223dc4fd167a230459680310dea08bc59781fb2cb62cec0108b330b923c34702445380620d2459b8653162613f42fe847b15f21bd4229827b131249f4023805b06264d2499f447b845e2cbc1a48b370bfa2cd429984fd167a230401886f51066209c329882d03f62b0c5438b4114f23ce459885cf19ce28d44e78247134a11ec56489648bfb0d2487c8b36869300c41a48b35019a0d2459a8891045e2cbc59683890cf6195c59d883309fa01e40fd8af90a6a13744ce8a17226e2d0426dc8dd0bf90d2627e8b3d1182185432b8b3b0cb2196c41988270ca620b41178b2f00f207ec0188a4315862a1c76a8b2d09b62cc42e783491cea138446589c3137e33146428ac5005e41f467382472531232e1178b2f03f620cc30a803109fa194c32b8b3b1daa2cb426d834900f22a1c5618b3d11822cc473a84e11f3a19f41bd85cf0cb2209c901849324e60ec48518c19134a33145128f03119539d62e78833104e20b44cc8c8513462b1473a4f9d8b9e20cc413882d09ba26646438c85134627047008e75805e339c0aa8e7489b71bf42a183d32142011c26d4ed589fa2cf4376822f165e01e40fd8389094214c476a4d73899235ca7cac11d168138262a1903707a623ac0238e089e5b14c4a144ea591d2269a117c22f15f138c63378ea499830dec1fc4ca98a8e32a236cc6a524b206c40d786d8845f2c4c01887470062330413d82992baa38c429e857d045e06d41d293ee9c63575413d8299045e295470881b5003a15f479683a8998300c46608e310e8e13e273ac24712c9392e13d82a918b205a49ac457d84f6071c2be4e31806229545968d4f167a151c59a84a10a7a2cc4291827b03f613ac14c95d505d6051411793b11d3e2ccc5a0908b0b8a230c30f89c1195a21e43a1930316761bd43339100998300c427b874784f645a441e867100e915f61548c590af305a407144bda83e1ce20fdc4bd165e47b40fd45679b7201d20fdc1fb167a13f66a7803083f72cd427e8b430ace07ec2c68b410af2232a2b3c58f0afa232c5a044fd966a15d40098b330af62d046f58af883f712f4597803119822d0446f81fb063b15247da41fb897a2cbc6608b4111be2cd408e8b330b9215d47ce8b3b11821f745218ac3165a312c27e84a1008a0c7480c83f706f60d7c9328b3112e240f43a087471452390c0fd431d8f262ccc2e488c114862b0c4be8d291cfa32144e289f311461894257856702e60c72660ccc1097a2cbc52a803099832c4c59684bd165e2cd42bd8b330aea00c4660853d1cba4994708969a99832cd42bd8b330aea00c45988de9167619bc7528fb700e210dc7b48cc09bd31d0c4b84cc194da182a641c18f036512f626c84bd0c2a15dc46596b496731bd4b2d49018dfa03fa25ecb3511d600c457c89a709b221446088b12817f17846604031817e12f459780e5166600c4480857721f22cd2480c0bf00621c0cb2284bd165e2cd42998c83017e00c438180e5166601e459c96d71e722d0c5988f83297a23044808df299072cf489880be81f71e9407d42818a4e3e02040c5310aee38144e189c1133a32b44ab8080838b15dc8da4031817e00c48988b3c806312f459c8e3100622cd40e2854d1cad00c65898b39165a38c459883bb097a2cbc29380e5166600c4641958b1686170cbee403191d62ce47188b3110962cb437287dd097a039459980bf135233146028a251bd200c41408b41168638de45e8df29c632cb48a78b39097a2cbc0728b3319be2d0c80d8b3b167212f459792bb168203945998cdf1686234c3ee916099bf15dc4238f850b923f8225ec0bf167247b48988b3514922cf459684fd094238c425e853d1cae214c6488b4311762d0484588470f32459c66f8b32897b12f45964e31817e44c459e8a4923da2cd459c8ca72dae071268ec70319f10a06140869a93030e8cba384bf19f21aac02e8f94897b2cc40e28aed097924a64258ed7144a33146fe850d1a3a28023f1c66b00e9181e2bd80d8829738c494940d98b8a38dc94940bf96722cdc37180bf00262ccc06c86550296151c29e8549166a2cc459684cf0b8a2bb49368b3d0f1e46c4589414b9cae02fa07dc52f0776133c425897f134a142c63080d52d8502fe589860716622cdc07d8491168220fc8458b391686211c06c84d90caa290c5618a8723da23a47bb8b350c5e147c27e8b2d117e173c02283bb010642dc8b187ad139624bc4be8db30d1636c40508a251d4e2af4673890f122e0c5c0a58929028e035456c80f526b2038c04a80be814333146fe85050a1a1fa40508e748c0f03ec7eb80d881f72ce47258b411196036407d91ed166904ae46e911c81f72d0c4318b391c962d0459e8799166e1b7c42380d90b92230444e8a271c92237c7d08b3b0e8236ec7848b2c81b3039459980d90fc62cd4597857701f62c4c59c84c900f22cdc32a812b165a1b841c48bcf03463c1457c412b96862cdc09585431662181c438c5c90aee132436f88c11be628944ce894d09b904ae6488ccd02551f8e06c80e516662ce45198b43165e2cdc596911722ee2cc207dcb2f0a4614cc8878b3481b303640728b3316722cdc07d8e570a46150c598884b0fc6152c59a47e396622d04597807905e6181e68d8b3c85e717142c088c30fc63fd207dc0e505e6181c24880fb15f1181e2e88af881b3) (q (ReplayFast.packedGroup 6 0x1e8c41f83bb2a32020c6eb838706fe275c4ee804513c224fc4d6871b15e211a420f84a797da129a610c7a316962d1c45f89cf200a288c13d847684330ce45968b1f1646086427ec5471c1508664748cbd16421b8c5908b1d1eee2c5410c89a509fa2cac45f8c4a89fb23a40098b1b2526328c58c4219963a2c847bb8b150cae20fc5418a3f157e33444ab8c43011a1a0c10c8db3117e068c0d3837f15ee2cac7eb888f00262c6466c84fd163630847dd857b0ab9312e51189d719c24c5458c4c43963a195c41f8a83157e33446568c190d0636cc4398edd163233641bf858f163647ec00984d316561e8c93640fb808a03ea61cc5c32221306641f8cd1195a1a0c4398be586f62f9207dc9d701f5215e473854710ad2d0e73687da9683133c2ed80d50a112cee2fa92b0967312343ed4b37829e111a27fcd8f09fe0f0a59ac60525a12ccebe48d4120252cc6667855a965f045c5f046db90923c1a153cde701ba0a9c33886da965b21b40294af98bfe17ec5604ae190223cbc3ed4a8791da1ef48e587bd158209b4408495d87b2031247dd3ef0682572a465c5e315c111ee13d973888a7020c5b9405398862574543827b24be54f439f88e910a2382c65e86dd0e0a148c70f84ad1b0a32740dd80d100a611ec2298d251196147c17a8f050e9214f45d58b7711f62d42029c05d060e014c4c448cb92ba497ca9e8c4311d221443828b4d197a2e7c543873f095a32740688d850376387c70585230dba09ec23d84531a4a147c17a8f050a7a1fe44658b72950f5b5458244ad864e0ca456088e9197a382c13d84ac92bb310ca9e873f161e497c13d8d4f11d2214c4ae9427065212b64c48a431b7a0a6ca888f05068212b427584ed2a521192521c27b1b4206d24c4c8e91a9e09ec02e830704de54441ad81ab1ee24a2c8f68cea92bb54f492f88e9161e2624183895c9313310c92f8b0f193a03446c281bb2a7a23a4428870516ae214c29186dd1a9e2ec413d856508f6114c692851f05ea23cc29e8b7d11f71fe4465c3bb030e45442678c3888f747b4b564453988636146928dbc869323b49f7835506a605ec137805e867b202c45b416385fe0c7c6748be10037006c0b18018803757840b1801a85af23646bd42cd8a720f6c28c422f9a121eac8d141fba5ba0aa206bc031167d02063d58c7e806300c404086fd03f65b5c06b41fb8062033404040d7968608bc03c82cd05ae2d040fd908b01ae13f498188731436390c50b803101022cbc59a8a510a66150c59888492ebd035e06b82d791be02048fa8030859b00c404086fd1a91035e01880810dfa352401880810dfa035cb6b8b42851728d44e040d7a1162d0404080310cce1bf41178b2f03f62b0c54380d7166a14cc5288543166254244248a350b9e29e44d289c119ce091c5648e0112c9035e87c8081851645dc1178b2f165a020459b84fd167a2cd40188b13059a3c8c76a866f105e323c6e38f94810313f459e82d716862cd44608b2d045e2cbc018828b0a6a13ec0fd86ad14862b0c625808116822ce459d80211666172406b90991c09020627e80311626312c19e88250cce1bd45968b3d166a128416b8b43118208bc03c81fb01022ccc2fe8b3b0f261d0c9cb433d8062199c37a8b2d09fa2cf459a84a105ae2d0c4608b13045e01e40fd847b1682422c4c4808189fa2cf416b8b4311822cb41178b2f0b920202145c2d716862cb427e8b3d045e2cbc03c81fb00622cc4424852705162cd446085cf1c0a270c4df899d198a321474b90a3207a0e241d88b3b166e3f1c59c878f139e2d02145c22f165e2cb4598852705ae2d0c4249509059a13f459e807903f600c464b833d166e0e241459105167609cc60b433d992e23ac19e8d6116810cf61178b2f165a2cc4293950905ae2d0c27e8b3d03f600c445e8e6b134e2cda16bcb1300620b5c468915485af2cb416684fd167a08bc5978031166a0b5c5a0908b1b8e1cac59b42d7962613f459e822f165e01e40fd8031118e45ac16b8b3b06924dd419e92db16620a2c59b854d18e10d2627e8b3d045e2cbc03c81fb0062339467187cd1662122c1458fc7166d0b5e19591e8859b2c4c27e8b3d045e2cbc0fd803106922d0c0098b3308a62cdc32b8fb316765de459a88cb165a367c4cf899d1a52285c16b8ff507622d0451c92a517e203b424382cc91970d245a18f5d0061114e1a48b430e5600c21a4c03106922cdc37a88cb166a23ec599845319562cc247dc349166e00c437a8653162617f457c445380620d2459b86f51a92114c596822f165e14d441988270ca620b427e8b3d00f207ec5218ac3150e23ec2ec8b3b2cb62d0453c889d0f1e3f1c1d891b9134a32b44ab855b1802157247dc5d90cc619943c98833105a37c47e18a2514460354069899d12ae23ec270855d126a02f40844af99676114c596822f165e0d2459b8b1300621bd429a8833104e194c41684fd167a07ec0108b4121f622f453c809118ba465c1bd85c3062e1a8c8248d97284215bc9808c9d15f1232e2298b2d06922cdc01886f5104e194c4168b1309fa2cf4117807903f62304250847b1682232c2e48989966617f459d87430f26312c9cb48cb89fa2cf44608349166e20b44198453165a08bc597853103f600c437a8653104e11ec5a08a79162631740408b3b166617f60158e31066e) (ReplayFast.packedGroup 6 0xe248f041038922224463d8013134a5a942e18d0b16462c5403c86e116362c5c5668b2881d72c8400985410a96151c4488c7b164a526c29188d125fa040c32a8079162e2c541c483bb0a1605bc4bf89d707e20fd46e780eb0fc230ba0b7c38919a2321c503904728ee2bdc2268b28820719542a380790a96148c4d289a919a234a46028b17162a0e241dd8dcf07e21f8434140fb864a005e2a085470a96148c468869b0d8203ec00b88b3188622d4bef880b0bee095c081971f112231ec45a85c32d4a26a4602962482070a0c75993a281f71b0434d88910a82151c63d854b002600c407d862902062a14583833900f2212c5808a7f1612541c51d8abb15fa2bec62589d682071a6c2a3854111a2290c0818bab164609ec16841038c52151c2a585410a462344009816f02050b464288c9d0afa1bd4675416f80f221444d386dd1e422c7c58b8ce51629040e08185470a8223440b7949a8207290c31480fb00621b0434d8339112215042a38c7b00f2152c29188d100260b444d28c87195a0cf43a18a85169e2a8c081866524b50cf64d28c8700f22eac5c38b5116ca16046e18389134e2e82081c86d00f2297c56f8b8516c6040c64b82ed10f50b4646885230a8e22442a08c7b0d820cf434d8b2305a2234429185471122150463d86c1067a290c5908cb910a1339663f8581163532e646885230a8e22442a08c7b0d820cf4314807900261b7437a8b1b162e2c7c566c58118fd08360bc835506b20c1c106433d9b0a09ec64e80d111e614240c785c319d622dc4d391b285a3290c2a588d1169e2c541688d8510a21b2419e4a438c5203ec01886c10d360ce444885410a8e31ec2a5852311a2004c356884b14862b3487496a50b8622dc3c78b231972275c8db4cb993c2321c03c865d0e8646ac38e827503ca2c6c58a8abf147e2c5c64bc58120412b364d48c05236e26a460289a5195a321c4258079154e2b8c5318b8716a22d942c083bb0dca062481082ed0eb621ea521c6ad0a8e23440b7cd8504f63274479818f0c2e073403f816e8c5303ec3ee86c10d3622442a0854718f6152c2918a851486212c314961716ae27741dd893f0a162c3c5668b288c53290c07d87dd0d3622442a0854718f6152c29188d1116a170c3148deb18b72c2432e923094872a144688bb117e222d4405825b1642361458340fb8062234407d8c5b14862eb263fc3890e9251dc6458f3e98b7152c5a980131712151c5b3869b176a1b042a088d10d5a197462d8ba30dc231fc5df953d0b024b8a63fcbf1116a1e3c9554c5b8d362ed432e86c11096152c5a98ae714ce2aac0098b890a8e2d9c19c88910a8231ec03c852311a2316c6258bbf0c022c2a62dcb530d5a26944eb8d810b8622dc3c78c3b1285312e2c08c87195a3f6413a902105da1d4443d40fb8d821a6c2a5854711a2004c2488c5b01f62ee45d58b8716a22d942c08e8917422cb498840fb98b6151c46880fb160e31fc1398b2110a2361464e8c4b1e0931fe62d869b0a8e2d8c0098b850a962d3c2488bb106721504468885122621dfc36e8e1f173e2cb4a4d8f2a98b7234465840fb8d5a1b0430a88d10a82151c2a5869b01f612440098c5b0dfe31fc6c2827b193a357c7824c7f961e2c0457e8afb160a2cb42c0931098b723444284c4b8dfe357a07dc5230026212c248807916522c5455f8a8316362c5c374858101f6321ca3b8389256a2142621c8d12dea447a360c54111a222d440586c115fd2a164688a43a7a2447a360c54111a201ec03f8b191b0a05be360825b116d005e468801702de202a0ccc89118a22c2c1598a4303322c32521cb051122285c4ce8a430a462c3429e85430a822bf457d95d1160616246f04a43961a443c50d8e431432392450b8d4d160a2c2c37687531122314455d8a7f1476573cae88b0314a2209c57d86851b7606a43d0879f112e425a0cccb050ea600c4542857522ee2c0c2bd8c5b160229540cc4875ab9e2c2c018886511222c3c5828753147629fc55d8aff0dda2124ae88a432a2a21d4542910f23da0bbc291854b15fa2bec26385910712173431e8263184228948778e0e984335344ce868309c602e48b94a4380622c2c5828aff1092219450b8a111a9a331464290ef157629fc51d910f23da148c2a58afd15f6131c99e859108e646645648cb8900b19bc699461d943e31b21bfc21923da319c7058f770dba1be429e84ad06fe114e70f8b9f29e22d345d4845317210dfe10c91ed18ce382c29e84ad0df2387c29186dd1eee0ce4596883f06fe2a9c5718a6317562d445dd8b9516ee22fc2e783bb22c6272c508868510ea068c6df8b08895b1be4474851f1ca24ce48d8848f13910dfe10c8c670df2382c29e852311d247b428f8f770fba0dfc588821918ce1be43ee91ed1eee23a428f8e0b0a4614f41bf8bb316b22dfc1dd8b9d297a387c36e8339165a09ec5f684ad065220144c48f7114860d6caea82eb0c3a06ec62c8e4b01c601d230ec3bb107e45343f489d7195a11dc30e887a97db09ec5bf8bb30dba361464e87f9037607340c780d1111e454407c8e1286ff52f436e833906fe2e4c5ba94e1117e2c1c13d8477134a288c45083171b0a32743fc81cd031e0344447800f01f22e121bfd4bd1c3e0ce45968c2106fe2dc445f8aff070f09ec23b89d7144636d4778928886ff))))) (q (q (q (ReplayFast.packedGroup 6 0x4df403c837917822d9c2e4844b133a469c58580b51d160bac8d48a1b1c8603cc310444b9386285c512887710e6087428843798a4614f42a18541015212f400386c106f621b49be807909f612842258b6d02b618241c2838903c6170c1bc89c3142e189c43b887302e20bac39f95b10cd21aa4351884d01850de637880450a7a2db42508523133a39f48d383f7162202d41d8959b1d16388429080dd06f2393c1848ae883c701e480489c31382267473e8cad12ae21dc4398e41043a078a225c4a100f2172494d89c3138226fc4ce8e7d195a255c642887710e639047fa821d0eb2078c41484d50992227437883910f321e7c4b589750491078e17580290aba156c091836108962b2c0f1444b8942469c05a8e8b1576014402286f1131a0fdc2388420800f21b42db937d00f22d4c90e8b591dca2d14003844b138627044ce8cad234e21dc57d86cb816a17da003cb451dca2d4c04880068897187c24c849f09262b1c5238a8b06f61b2c4ce91a715f602d405c827b1d160a6c17582f527de068c8d48031142232144a9855b082e119439f844b0f2631744138fac88970d843658d4d089610843768685131a196c00546cb9366285c7208ff50895001e436937d00f21b045458b53243a291c5638b591dca2d1426e8999190e267464289531382285c75391150ab6187c899887710e6007c23487e1043a362445184e7130e098c210800702111b0603c86c103862d9c94e86f126751b06436937d099213744cc899f190e26746428d291382285c43b8873043a14448208bc08a2344cc2e490091556299c064918283e302a42a085430a4612f4ad9886d0a7a01e45c48b8f14a62a5c5a486f11d8e128470286690ba607c480c897f1cfa321c65689f309ba3e240e78c8e83e315042a18523169221b429e8ec706f62c040c6c66910da4df4054853d00f2393c3518d330e7e21cc0188d55097a02a429e85410a86148c50b8a191422286c4ce8e7d190a390cad9929d11fe144436088290996133430484c91dca3c2c7008b89152e128487786f103e2189c727891717aa0dec1c281750d4e1a8c6c488f503461cfc13382ed03191b0629185430a8214f403c80a9097a285c4ce8a1b1c864a7428884e109ba02d41bd8e8b1c9e1b02225c5c90ab64a6c804844b06c211a41c785c1987e1082288cb0b16222c0457d84a125350a462a0853d18ea14443f18e311cce17f414844bd8a8214f427d8b970b821d4c3a18d53172a19a425e8b8118ea0ff43f185fc897b1504581853d0a822d7c2648b970b821d0c5ca84fb0ea6354c33487590eb61cfc54d8a5715ae2e7463e80a90a86148c13d959b1a6600c436584bd17264a2c782884701ba06c472786a314f20e6c894889f00be047c13144bd8cd234cc13d86f525221a8c0d895ed054a361464e904b01be12f2365cb97173a1e3c3cc90111726309436980dd07b611ea2e0c541172e2e7429e84fb1aa202a42a185230b821e6482a8b93108a1b2c5c045c18a8214f40548b9709f635445ce85430a4617043658b8118ea21163148b028d9731f403c8873142e26745af84c919de137465b80b516060dec3348e8b1ec21b06351830922a517062a08b9718fa14f403c80a910e6286472484fb1aa21bc43f78261272e285c6fe899d1a9a2e745af886d0a862e5406d85c1170213241f48b03153209ec0978b928b83150429e8c750cce1bd4581859b24fa0a9405388d1193a06c46cb80df01ba1a8c7b8839b0d961702054c86d0a7a15042ba8eff0d822114b9080a916062346468807d1307037c23d48d184f631d47b888d11303570c98f8ac091a309ec1fe807f0bf60f6c29088f32432234415384890ade53f498083091d1523461fe8f210d961bd487d95e8908b150429e8eff0aea5c84288c53d0a8231d43f185110f8e2be40388e308fc714f42a08c7513fa38c41ec8a4c8a2319bc36a8c250da6071c28897f320851b0629e85411dfe1a6e6a78c748c5319bc41e962d0b3610dc1ec89fd130502a643685410a7a043c77f8c750aea55cc3148c1118ea09ec7909425054a570c6f2867110be17ec05446298b1214f42a08eff18ea150cb0d8d4f16ce1bc40e188bf10b215d443680790cce4bfc37a82592dca43ec80587430ade3afca7e85f785d63a2a054c0a90ad9175e2eb81ed0ada15c42438ac08baf045c60e445990c21e4c946444d8616030c14b42e585ca06c465d84f705320fc61ce962c85cb0a6c172829e867b175c2ed891a864b37cc6ff8eb686270e8c3818549082a104423f89808623068c84142e5907638fcb1642279d3e0c4411342d1818e0c4c27c86a1073a1d5a12bc66d0fc5089e2da8e9f196606c40b7829d107658b41ce86a882df3a7c0d885b5196613bc35496ed0fc5040ea1188a281f7089c17240eb80be4e14323845909e1005e82d88d101d6005c196880b065e338c56040eb8a8203ac58c832b002d03ae00b832b112215042a38c7b0a96148c468949b01d625fc4d289d72d4a170c0098b17162a2c6c55f8a3f16420eec2ed85d70a16034c374804507ea0df47fb88f10d7903ae0758541293603ec01888910a8e31ec03c854b162e2c54590810321ae2c8a081c013163621ac5418a3f157e312c57b88451651003600689b681d72c7c2a0854700f2152c291801301d612445908103190e2c5458b8b1b1652) (ReplayFast.packedGroup 6 0x20fc5c38b51067222b45dd8975172a45dc88785472016160466e49758af636742e492c5143522b638c883f170e0ce400b8e571eae2e544398a17143626747218d9f230e2d9429e8b768e33230c45e8b95002e2eea09ec1250dea54f4505878f027a2e345d3856516ae5afc00b8b9b1aea0f1c5b5444b8a6e17148018ff2878f2c3c72b853d12ea2ca209ec44b002e049437a953d0d5a282c36e8339027a207c41986570e322e0c5a68ba315b62a7cb978b9125061e543cb8edd0942172c2e28a1701e239f44bd8248827b1e3c2258017024a1bd450586dd078e2a2c5a98b49158e2d2c5a68ff5142e35344ce8afb1cae148c09e8b450a7a25d458a413da34e02e405e813c878f112c09286f52a7a282c3c78bf511a6005c37a8c4b0f2a1e5c45683c717022e0c4618ebb1602396c27d8b1b12eb234c5e443c78dea22b400b83c7103601e441f93bf2e5e2e4472b857b0a7a2dcc56a8e031386331400793af2d8d0f1e46980170dea1ab436e835f078e2c0c4ba8b71159b491c59a4975802e13ec58e8cf10afa25d21e3c01711a622dc1958b1c86bf011446184a10af6390450b8a1b1cfa390c1fb901902b2461c80495b306be2b341e34c4b8f1e005c5d18b89172e35d45b38b0b11a6395c29e8b2517930cac678857d116e25d60b593590ea9112e09286f52a7a282c36e833905b6195c5e487930f521e9c5a98b890896307448c899f189616044ba4c4b96a620fc8f6900b0992310e1c48b30983b20fc79f838912eb443c2a38b6688972b9c5338aab05b620fca9e957120aa15ec76e85c90a6e112c4ba8a1b1a9a06a47218db322662a044864bc994862caa598c53509b92b362e58c64824b508c60e81c5002604920e2d215176504966258a0b183a310c56694230dba1e3c19c81c517662eac52f8adf15462e1400b8bf50e861e543cb8bc91faa00c4461857b024a011429b8cb91c8221e440d88211cae0bbc176853d2fd2171470189c3138233144ab8b41166132e650b8a1b1cfa390c1fb91870c3e0ec461c8b74824b2e142bd88c30e863cdc5b18dd90a62285c50c8a1b012226747248e43070a469c78d8e050c4e172c0928ffc838b310c3c89215170e005c5e488c319722d940e28b771612395c7278b229973485400b8bc90f22310c5768b77191f14f472b4c4b94161c2a621cb4f0f222d4260ed423183a2c9261fc2570d231a4427b4a0b94162c9450586fd284630765e0878f181b0cac46988b294171c0ca9e86fd159a387ca1186dd14162eec5d08013002e20fc5c38bc91fea285c6a6868503462c24591827b1cae33c42a488f294171c0ca9e86fd159a508c36e83390f222ecc5cf8013002e2e145e48ff5142e3534046922f03462c8437e8a0b16ea2f4e2a18e56941709ec14d80b51b7a0bac505859516c52b365d88bbf0f222ee2521cacd178248545d986f50dfa290cac94acd978248545d986f50dfa1b748bb8acc95cb2eec32b8b5917822db463d95f11b0e33f448c82eb143255ba566cbbb05b6195c5e09215176647b45888a958fb22a1613d8a4d8afa27ea521c7472bdd281e0098b2a936f004c16d80210f0625acab888550dba053c27885750b3e54440d18975242a1d1ca118bb292eb54f45da8bc126b62efc0468bd3139925ae2a38b3710a91d1e3a396ce870f23440108bbf176a004c5e08ba316165b3c3a38bad0dc60e1a468c96b1c6223424b5cced04f62c2a468c1d116151cce1418ced0e651f8ea1a8bb08e6734cc7db8c0d02320a1c2b891591582558c399430391ba0c0a28ac6f50a2914463c7942307b23f1a26ac1f1002602a407286670dea09642918901004243ecab880790672135442289bb2092365c439856f142e2864ac88e7d1c922c941d88b1d0a222d64250804521611446591806f1629135607286f503e2145433382591202008487d8d570ad112f619c887705d60a6497c41f1802602a429180e50cce24040109571067212f40a9818d06f6285c50c8a111436267473e89e5190a390c3f181f10a21054e05480070a7a0ff46aa818d1436390c5088c85143227947248a171cfa26746a680310a8231d425e886d0a86148c4b581530dea199c12c8c750cce1bd41fe884521f64124a108d9711a215bc7f693011d62415c5724153ab6621b4ac98d37165a587c909815909aa44cc4ba900b02a525d61c48b510f26083a4b5cc7510da01e45b38b5316162ed44688e671b2e211469b8b2d17460e2479f48458dea3ef23f1c3fd00623554436837b09aa14465b38b0b09be02d446894751d151356ad98079052241045458a4716b22d14899879309ba137c4198829099a02f438e8e0121de0794bdc42919fd22a545a841f190da1cfc3a1953d1fd22d4437a80450de23304351418d8a7a150463a886d00f2150c43b887305d61cfc0c692f92a7a23447458e4f0cce4a1c351418d8a7a0ff42a08c750cde0a42003c0a90a7a01e40038b5d17121354720818d170e270c0f844d58a86001c5a48b8f171214f45ae84bd1432286c7248e4303e22e1c1bcc74300dd063629180071712150c5a486f1097a12840228e7d07f20dec2a0886d0a7a3b1c54b8ad3171e2d749be80a900f221cc720873f170e19a40f886a3138a26fc37a8e49190a2e147c488470f323b440c68fe1009e227c2ea8964800f148c29e85430a8202a425e800710da)) (q (ReplayFast.packedGroup 6 0x26747248e431c0a189c0a68175122e24444dc85e709922b741488d88838b0b6c076815303890b6e0768bc102a70294b6b412581a203dc05940ed824a029c0768bbe814f2244af78125164a029c4368891014a214442a88bb08e654f416d84d50a860eac0a944d5814e11cc05288550a46214413d900b11220494064942316f215f4b678ceb016a327418b8c1511d62e5a16dc125176a224416d8657014a2154291827b2016508c3c7801d185a30941e6948b0c7634dc53080b5185d11cea11878f014a199c997927d10aa148c13d8851014e402c09288912cde415423984d505320d1464e80dd007e34b42a644d59122032405a95a5193a0c5c1528c1516f111cea11878f1f8e14441e6854c814f21b444881250192508c052878f195241542398b7929be14b483384d5198a2c9413d857d1ef21d947e38667014e49640d883b10d42365c28684f901a201d41eb847a8ecb049483394230e8e2c9238cc07514c113560528125112232a423994df10da55c40648a251ea2224409280c910da0294a118ca92ae211cca6f8339144a228418b905516f214b48338a550c76270c7f88a17176a1e9c3d48ae714ce2aac64e857d09aa0b6c3aa967d26b2051c4b244d59cd2508a239c0a5194d04960528793024a59bc5ca418d8ce219cc03a4125912257bc09280a510aa148c30a879301da2ee438c83390a8615245bb807920165e7c42484c7031a270c4e0899d195a38cc74393990ca64b1a0c6c5cf1092480c31087e1213e285c9cc4125814a2154291879301da2ee45718a63154e1e7c3d0863b1fd21bc4022812512fe34a473e8cad13e60a444e290972536173c5c38b77194e0632148c6f104ce1d6c6e2418d8c7618543c980ed17721c6419c900b2f3e1534796818d09aa2c7a092c7931fd218ec052942311222154291878f05220fdc1d886d3185a3f1c41d867310be0b6c03a8389201503b663c80a581da11cc09280a511be22443c38793164647b43b2478781da22440528473024a47b446f8b250ecb02dcaf7465b863e1d92239c0a5004203b423984c9099e402c32d857f16ed196e076879301da029401084730992402c2678b790aff14f4648447397121e4c5c3412581da402c2398125014a2244af7883528461bd416d86fd0c761b7419c85350afd19666688c8713b21a222bfc30b13d111ce076889128461bd416d86fd014a008406488971092224c3c98b77170e2d4483b917517290496076900b00f22244a1186f505b61bf40528021067257bc0928bb5154e298c5718b8716a20e2429a878719a2321c4ad847309c6196432d80b911f2137405e857f121d1e1e07694230dfa2d44022853511221bd416d8389014a00845c38bb50dba1e3c19c894512fe0fe41fa87e50fc20ec4795960f0376077459181a30e970c2c6de412581da402c03c889128461bd416d86fd014a008436e83390f26195c5338ae717122d4c4ad8f2b0a6a01141c4897f0e9a1d2c3c39105235e160c87140ed81da02940928e61245d1f2e2bb92e6870f492459a40ed814a04943c780ed027a1bd41c38af6889b3a7c8638fde870f231c00b80cb06163dcc44488871fbe1f2a09ec125014a1e3c1958bf0824b029401086dd17822eec0e286f50dfa0b6c5ac87410cae2cac09288dd02562db4304815b162214d413d88531b06150452641259656029407ec8df162202de13d8813089a0ca47b840a5827a004c0528a43140d029609286f5027a004c16d889b2d7e20fca9e8a0b0dba1e4c5a980a516f202dc79f8b0b07122d9c29e89b7164902de44d8793014a2de409286f5027a004c16d96bf107e1e0c0a7953d13a624644c28a19016e55c44e6857524ca56aa05bc13d11361e4c0528b79024a282c5a980450dea004c16d87830dba2cdc2f4933120160ec488140a5824a226c3c98a0b16a601145738aab0f4e1ea409e80132d7e1bd416d953d0f061b7427d852f014a22fc6058c1d166e272c4e9900b2916268c483898507122b2456e8beb235d029644d8793024a04f437a80a5167a0ff41c38b24814b226c3c98a0b16a614bc27d8125008a04f400980c915ce299c55587a70f521bd416d96bf0cae54f43c186dd06722c2c5e48b3720aa537c610808d1b66069c0d48c4b142e28446428ce71e163d446c882631e96034426980b704ee03f40524c4b907e195c7bd967d1af2362445082731b5e3e5a610c9cb13a624646428e431432339c7f8967c979313ec3c98ae7155620fc32b900b29160e246c18f3f1caa274c48c8275120e261450c8add1b623bb4a8a87d49137049437a813d00260b6ca9e878314161b745da8bb917761e843cf889b172a2cdc80583fd00622d4438c801317762b8c5318aa70672164c8bb8b768b2714d41c4883f267a131c2c885931792285c6a68c2108e636225e4c4c7109220fc2e68a3d122e308413185e31369226e5da813d00262eec3cf87a1024a1bd416d8bb9107e1c645058b5115c6298c5538783029e54f435686dd067218547f4889b0aea5b949328b7709e2173c295884d115a3bb41758bc9138a26fc7248c851b8a339c130976c9793189484b8171041642e2456ca19143639247218dc504ce425a44dcbb500262eec3d0883f0e322b8c553833910e6286c6568e430a6e402489992031136225c67d413d824a1bd4a9e8a0b027a2ee45d08bb50e32) (q (ReplayFast.packedGroup 6 0x6bc4e289f30c2e4a2c80486270522145c2e585c702ea23dcade823717a91e4e3c38bc111ce44743c38bc12b6a2db43c38bc109222f1c4738a3316b2148c2a08c7b0f262ecc07286e916562e3c2c08b1110a21bfc7828ba902b61f1e0d18655179d1e4e3c38d4f17811e1e47591ed24a231ec5bf8a3316b22db429a804500f21f74004878717521e4c5e386f11656214437a8bb3297a03941dd937d171e1604588827b2b36185c945935901a256942858e8b134a26a41758cad1a5221ec43b87e707ed1e4e46e8d5d00191e1e3ee80090f0e43b45e3478796221e1c45d867b0fba28cc3fb87dd001219bc3c9478794661f745ac86f10ea61e1c00491ed16da45dc5bf933d0b022e3c072866f16221e4e7328b2a8f0f20fc436867b00122d644168d5526fa0ff42cb968b088e45dc1bd90d116fe1a0cb7089cb1582314c0fe86950f1e1f1c6e78bb28c3b22ec475804e88731cdc39d848908710cce30e87f4838b332c072418b85c20ccc1988ac081fb0ff49be4009801228647248a171a9a2eec5e080a503162ea437680fd178e38740468f49038a55c416dc1d92d7107168f6910f0a96056a07ecbbb03162ea45e08009142e353407e81c516b2361c0958b6c838b28cc07e418b801228647248a171bfa2eec052818b16b21e1c3c981c505b631e20e2c787014a2eec0048a171bfa2864724818b16b207143c9cbc10de22f1c3a187932cde224c37a8bb28f271e4c5e047879782062c5ac86f1001228647248bbb014a2db43c38bc70e8647b43c9cb9d2ae236ea3c3cb6d025603f20c5ca490e06002450d8e43142e01e45b6818b01ca215442885230a86152c45d8b7f297a2e7463c810f1f06368a0c5cb6d008e1c0c0048a1b1c86285c662899d0cce062c3048eab16fe14a49f0966f178e34fc5ce95711f061d966fc8b2b06f61ea20c5c66712021e1c01087030012285c4ce90f91bf20dec42290490f1211743f28b2a8013062c5b691ed03162db45ce80fd2ae200245248b1116b22f0437884a1008a14dc0528bbb178e1d0c6dd89f31cfa0fdc1d883f906f62db43b2920116551d965dd8bc1178e1d0c3b28bdb194e2dfa3b2c66721f6350c42290491f8a06bc6cb90fc83d7011c189400997762f040c580fd178e1d0cab88b9d16da2bcc53980a506722ea470e8ff513b62e3c2ba858f0b1a1bb43b28b590a9213c41bd8f3f139633444ef89f1186230d485996b90fda105c48980510932253c4c6841f001207ac15996728ecb1bb432b87431b7627cc4f88d4d1e7e2c441bd96cb1ff50d2e06a80d317ad057e46f830b06a60d6c0af834b02f9062e5dd818b0eca31e43c947d589ba0dec4224793973a2f045e3957103711d960c584d905b61d9401080e50dfa564a3b2cbbb03160b6c5d48bc10e822e7426c83391bb22f1c07ec0fd16551ace46f80b685b7136458886dd0dea1c0c07286b32bfe2cac7278c908317062c5e381c598f2237426c86dd038a49445958bbb1752195c887854b0fb22c4405a959c838b4c5c409418b89b201e45798ab717762f0405283390e86071445d876510f60b6c5c786090f26214436e86f50e062ecc5ac865d1126275c64389e11e9e18e420e8419042245dc5bf95f121ce13840c587d49127375c409d17716fd1e4e26c88bb05b618243b28bbb178201e45d4881323ee1e4a409c8bb0eca136416d860923e22f045dd870b1752136403c86fd0f272d640ad8d8713a6241c59842db81ca2c448f9966f0dea0b6c5954765917613642c08b8f01ca269c26c8581171e03948f984d901ca281c58882db97822ea43768bbb0cae45dc54a41c597762f043a184d900f20ce44398581171e039458888eb2cde45dc8f986dd0dea2ea4595827b15c902960a980a52cdd054e0e2814d01da054c5bf41c58eca0eac05281c505b65b5c82a41c590da071407680a50f1e1cfcad8953d1f8e216c46983fb109d0b6e05280ed05b607140a683ab0eca1e3c19c8793102630345dd4813918621b43c78a5500f231ec606810f244e2db4a618a17012226741bd8d4b016a1f94588827b0afa215453083ff1f8d1f96939922d079a570c062931f05520aac8a58ac08f53187c2499273245a0ec41e695c30a0e03147e047a792da0e3a3c9c0ed014a5cf23b2c78f0eca303407680a518f22f1a3c3c01300422f1a3b2c0a5165242a40768b2a8c77428c4d28c871b85179e2a4945e8a232d1c5be8b5b1cd62dca1d5c14d038a0b6c07680a50f1e0ce41d58fdb2dae41545b68b7f0a222d6425086f1262e199c7e39571178e28d41d8897f1b31144607680a507565b5c63c959289ab1a9c0c78fec875702940e2878f0756199c36a8fc70762053416d80ed067231e44d38e112dae43ecab88bc70a462eec55b8a7315e62d6482a8b7f2b621e5c3ca84a10de201141fb897f12fa34a473e8cad134627144f98f1b0896425c5c785c31656071c26a881b1042142c7c680d1193a09eca13834507ae01d414c44d5a86e21ca1d5c3ab01da1e3c5ac8c0d16290eae69b81c505b603b4052878f008a0eacb6b8bbb20aa2c44250853718f255c45e384730da60ec41fb897f0da211da239c83b0ce619c403a885e87575b5c5d4414d814a381c65580a5194e31e427d82db01da01e439296d717762adc5398af32ae22d6482a8bc7021e2db43cb87950942390450b8a191436) (ReplayFast.packedGroup 6 0x1c0c93e930f002a0024076833900f2199c0668e11040e55c453494a11f063ad4748889d07620fec5128a23137633146568505139a2df2188c70301fe49f479c930f002a00240728667019a38441038e9107620fec4dd8b2916322c7466d8b16840f1c0c21492910362102c42d87e508ba1e2207fd30f002a011c03c800901fe03941fe86d1019a00c4ab8848281ff4c3c00a8047001203fc18886d1161e03347c18a690d4a18741038fa48d4b01e45b38b651f4e3bca103d30f002a011c18886d1001203fc58780ed0b02081c6368afe8c3b03b419c8f83040e2272188d30f161e4c3c98488eb14d203fc00a80091e720c421ffcb890b922e5a103c079040d0c4619c80791f06081cb8b40ff8e06352200ac3110cd201e400480ff01ca0ff400a890100620ffc241cfa90c390ffe45d91f3181503fe18887031a9203fa188c6690e0649f418880e70d4a1a8c0d883a1072e0c049f7933f00bd0c46381927d085238441ff8e91079a0fec188885a87ff1c0c2149291036259bc708840b10b61f941ff97470f8a3f1a205c70324fa0e841cb93ef00be030474540ff8cd21c0c03c80090f26102c42880ff11d6120c0188fa9009d120e674848323ca1db4b29440b8cd21c0c03c8e091d6a187401894971fda102c748461d809e18748f947938e06039c24147659a324d52241c6690d4a120c35146d18e06199c755460987421052241ca3707420e5c21c43738e0632820adc70311ba47da087d62d052d0026588815b06e61b4400486690e06043c35183972c5d043e3c9815b06e61b440048a4916da2f045ce873f14ca1dac0158bc72ae2043c304937d008e37642418533142e286c5bf8f83133a331472187648da344c41b9c37316211b063f38ff486e70dcc5958d4f04d60022214c27b219e58b21b9cba9176619540ad8793173a1b042a18e7f1922214c5e08bc72ae21b441b988252a7209ec2148b8f1a7e3fd430d8a1706f635346e481a3052e54441a28c9d1e0a037c02384f10fb35d6c3e3c45b08191b4636887f686e70dcc3c9815b17521b042a18c911c3a39fcab8804717822f1c3a9800910aa2ecc32a86e30f8e1f646dc881313ae334460c8e0d204e3552409cdb90caa1aec6c983b10f1e147497a87548f8f2f1c3a986550dc62e745c7937d1a7e3fd430d915d142e0dec3048dfd09e22a7435d85bd0762116c64a43738f262e740ad8ba90d82150c6488e1d1cfe55c45e08bc70ea600245d986550dc620c413987f70f8e275c6568c1910e603941b947f782b61b042a18c91178e39fc5e0885317662ea43c98b9d03762cac2148e9b171e36f47fa81a30fcf42fc50b47c784e62ea432a86e30d760ec441e8ced0a3a19dc3aa46c196562dfc3c98b9d0a5a52f45d4815b04f605bc6c28c9d01a210a45c7800f134a33146568a250d821b1e6f18cea8d832e3c5ce85491eee32445e095711fea09c2214c15b01ca3ddc0e8800882df0ca40b79359085105be13d82ad2516378c0c785491b7a0d14429415b8f2605bc58887c71752351c3608bb30caa2cac0ad897d18a636dc0dd8c591b0a392c194842981c61d520adcb1116b21e4c0b787c71a8e1b045d98b2b04f62e740ad8f79175219545bf83bb008a14ac78c83f707ea2f04249837b092223a47058c67178e147c5f6837f2b860ca478a87b511f62624745805f09d610a4232415b97522ecc32a8b5916fe14ac03c8b6d18f6056c363865913491b066a787e70a9a3a0436047e79a9e00243378b9d16b22f042508ba916fe4f7c5e395711c3a1d4c98d883d2dd258b435884370fce36b4b6595fa8fcf15d42cf93970f1e29c23e3cb2b22624bfc00446c198f62db45bf8b59173a2f0400484a10f8e2f1c08780fd1c8e19a436086f5146a27047028f8307fa00acaec88448d831b045b640fd81fa35523e3d317023a2ea471c8b8e8d8f2ecc0728bca8d831b1c5d941e389aa0cfa0b7cb590f262e7429b816f16da078c248811d11be2f040048b8f06e6003437884a11752056c7668d9e83c7078c59543118eda454c9f7933e83c705bc3c9810f178e2db45ce8b590a6e0c441bd815b07120e148988bc1001255c43348b1104f61f64acd8b8f0c124df400381e310aa384469985c32dfe3c1430b928b0a323dc406e8af507aa4da456095c327de36141268350862305bc3c9810f178e2e745ac8537062222eca6691311752351c5b68b11197a1f645d98f050c121f1a188cb1102de1e4c0878bc716da01e45ce8b590a6e1f645c786090d82137489888e9197a267c5d48bb31e0a246418847d981ca18a46a780088d3f46a436591a688a302d4745416f965605bc88885c30a7a147406f84d90f262e745ac853710a6382c46f88bb194e2f040048bc709421144a0f8e110cde379c4f58ba91c3a34cc06e95d30ea61ac469f90d888a31e4c5ce8b591782128436e80090b8614dc27d870b14ca19a47ba8d330c3e270c73e8b11203211441bd860f1e761aa403f848726b905be595853d02de1f647058ca70e160e9434f951116211f66595816f06da1f620b7cb2b02de0f643ecc0c51fae305c004416f8a7a2cac6538bdd02de3f5c385416f8a7a214c45d827b16b22ecc3748ca724ca15d454e84f7076201143c98b9d0a6e2bcc5398ab70dfe30fc0b79737178200242288bc700be12845328b8f087a0fdc3548d291cfa)))) (q (q (ReplayFast.packedGroup 6 0x2516579804b009a0184031806500923b2c41f852310da45dc7eb80a915ae2b2c07288bf2b662b4c498c4c925811fce030806300960194024804d016e3ff48988ecb0caa23a44288705158e382c29186dd04f6361464e81bb0fe23f5c36347f1959e5d4c42583bb1a2e25f20eec27d1b7a36140c781cd00fe094c0c541b7872a13c205bc0b7157609ec55f40b795d6012c032804d00c6012403089eb1da624c476586570fe6068c044808b036e1b7437c86fd15ce029456387410fe22aec4f98d4d011a313c3428aef1596206c0108ad303ba214c2a380b7157d077604488bb118e23745798ad70b925bf20dbc04b009a01840318065009224c476587f3034627ac769885110aa22ec475852315ae06dc4a2894919a2390cb5481dd011a2bbc01088c715a6172457941dd8dda23a457341b780960134030806300ca01244988ecb036e1bb451b41b792621fcc0d18089010a07740dd89470ce619c40db875518b22afa4a3c8550a46214445d804b009a01840318065009224c476587f3034627ac769808501161b5c36a8cd507621e3c4a383f7158e295455d83fb157d251e044808b12fe39f466889f3011a1fd4577849115cd24c63f981a313d60224042808b0cce290c5638aeb0dea24c457380a50de2251c0ee81bb134e215436b88bb0a460ec482f90f0928f1bd43338089011625244a3898513e61fd43f888bb0e7e31c43518523145506cebd681b2948724c45218aeb0dee5b5c00a4a4394aa2baa498cd4f15d51fce55d829b15d624c43f98523221e21544ed86fd158d24c66a78ae70fce36a457747f395d627ac49887f3146f353c57347f38096019402680630092018476987dd014a1fca498c0b515d6012c032804d00c6012403089eb1da6021404389f313e224c465680f501a20a5c55f8c9d05d60c2c1a28aef134e280c76547f38112022c3f990f10e7e1d0436e8fb915b528ae1bd911894173c7c00d49eb8cde2aec7328abe93b714dc56b49d991ba42aa4dcca9718da2a4a4dbcb890db62de2367cbc72aae1b3a0b2c66902c92626337906292db05e432087b72a690b9e0fb82e69267017c9c28932929f321478547e58dd219743f24913877626b2486c763120319a49e748fb96c216045c1489b8caa2dca44bcaaf14d62f5a196c8b311620cb440548939702230c5c4487199fe301a42dc39d040d1f264598e510f922722412cb9311862eb2409c669040d1fde4488847019244c45cf47e7918622f4579801715ad1f961dd87a313590d960098a9686c70d8c1b247c791ca3e823d4cced00e91e4e08c82e68f13004c00481908da3004c39f802b298a21ca358c0130d4b00245e2461d89de13a417245c7ab723f8c2b844998932171c30f45d18a76430427b8a9d008e01d402f83cb0f8d12f6536860b0ad112be35190490f11120e0638cb2887305140a091eb086e02ca205c597022e5c6a10bc01d0cee10e2103c0c5107903b60768c4726562c8a021ca33002a01e400480430dba1bf4072816f2ae203fc15c861314d2081c1ff840b0e26085c2418aab14ce2b9c0648ba317122eb4165853309921954b7b8e331382275c511913315024d8c768890c8907039403c848315b62e0c5cf8a9f14b63a344238799075e22741758a251446289c14c899d1bfa32b44ab8e49016a434c00f855d0ab642cc2728c0106c23eea241c0e500f206043a98f37170a297c56f8aa3139a441c50b8a111a9a254c2ae845d104e5bdc02a86850706068c0d381a9111e3eec018445d8ea627345088c85142e267444e88a1048e1e7c0a88bd512c6117422083830841117630d84e50132417210bca6f174e2efc5c694cb17621f8c13884c90caa28945118a271a9a26746fe893b129a255c72482170d9e434c272855d0ab63ab40d4836708e2026c99b440b8012005402186fd01ca05bc1ff8a690c260ae407f95710dba01e4076953d08ba058c018840b174e2efc5dc8b8d29962ec4138803d129a2892205c079209a27344148847206a28645088bab170a297c56f8aa3173e27944a98d6f1d710ffe309921b08160ffa22ed53d0c2655c459291d12436102e2e48d6303022e12103c27b208905be18588df0ba2032e06580e88087005463c8e070086411413d816f1b0a1b1c64e40439c0e081c02143fbab863c82103c429182d03fe9be83fd0d61010e004801518f203fc2148851008e081c1fd85c319b215f47908dd119d6570c1a294fd18b20f4414b8d250086399c2b743fba942002407f953d01da0ce4ab883fb144a288c5138a29198a3924721840b14de2acc5d38bbf16d62ee45be962b17361bb45648d95095e40a2205ccad2a7a0ce403c8c4710e65e7cad586ed08ed0fee004889d11463ad4188c3171e41081e004801501fe5284a9e80ed067255c403c8c231f0629a410386a5139a285c508899d190a138444e80b51d6a15f4530420794d2308ca508079174e2efc5dc8b8d16fa2e6c3768df1109200f45128a2906f6331472187a9165103fe19c80e51f06498c03c953d0572184c4348a690a4a41345d38bbf171a21c45d8401580f20024381930f002a0ce407f8f3924fa0c44611820724c628acb228a6929423e0cb8b8a251446331465683fb04f6185c945935901a2569428484bd16f90fee7c18a69165201e4b8b8a23195a2c947208b22840f03fc79c83111846) (ReplayFast.packedGroup 6 0x2a3c12f8066800b001442383f2800b00141f9c8d3156d001600281c591d62a6a002c00115261ab40028a9701ca14f4033825f24664ec445485ec80cf00046538a92800b216445d8001152617240028a8f194e00e401d86dd0dfe2aac3cc8e2c800b17240008a9310b23ce45458fe1000723a45554001955e000455b84db2dad0006557803b0072071454b84cf109600dc2ec850f135230145008cc5144a26944ab8cad10c6019c0028003000228bc3578a9b0fe62aac2488ab3117e15ec2ad855d07e620fc76e88770ebe1d740918a7687e7212c0e28a97099e00dc01d85d90a1e331451289a9180a1abc54d87f315561244559803914022a9c4d28957195a0fcc3568a2f153e215c33480e700f234743748a8a8d5f00ec01c81c5152e133c42580370bb2143c4d48c0514022a9c6628a2509b613ec3fa86bf1372195435788bb0f0e2a7a3fac03b0072071454b84cf109600dc2ec850f135230145008aa707e6136c356878f0f322aac3fa86e3153d1fd6473866901ce4b6440784b3244a1cd2357c03b038a2a5c267884b006e17642878cc5144a0fcc27d86550d5e2a7c4dc88bd22622aaa1f9c1c5152e133c26d884b0d5a00e401a8037145e00ec55787f5156620bc28789a5135232b44ab8d29180a1fa435d86bd153e194c40f865d0f1e2a9c07386a306f6213c55b87991556215c54d88e7101e124c25d83f31515215e024885d117e15ec76e88770ab6157410e844302461d82427c85d002e2a6c39a857b286120be2ec85c50012005c54d47f5955e071454b84cf09b600e401b803b109e20bc553865d0fe9213e2488aab038a2a5c267884b09f600dc01d88bb11ba231c55b8f8317ee37ca417caaf038a2a5c26784db007200dc01d8d21153e19543fad1510a46213a3c3cd21156507165578013156e136c42586ad007200d401d80e50f0e151c223859706f61fd45558799105e1af44ee8985038a2acc0c08a9f20e62a2c29783f4838b03942a388dd038920be36f86e5153e41cc54547f590ae03923c3c013156e136c4258a9b0b9e1e1c4d48cc5180a28943f98c6715551fce01c803b0f32230496686be8f0f004c55b8a9b0b9e212c01b803b0a5a143226dc84b0d5a00e401b803b0dba2abc3c38a9f0caa1fa44eb89dd19a224fc26d8aab09221c145598a8b107e1fcc54787f5152e004c7068ab7088e2a6c29585cf0a191fd655784db15561c14545803b00721b744258787153e1fa44ee893f006e133c949850f1536176400b800889b700ec01c86dd10961e1c54f87e913ba24fc53f8aaf006e1fd454d8017156e060455984db004225123fac03b00721b744258787153e1fa46028a270caa1fd429691d28feb212c41784cf152e004c55b87990b9e230444e4787955e1b74425803900761bfc3818aab15161e1c54d852b0fea25f462989a30d7620cc8744787955e1c0c54586ff15561b744258039006e00ec00b87870f321af44ee893f0fe62a3c6ea8945952e133c2ec850e8feb2a2c29581588fe713ec29384c08fe3157415b88a08fcf2a444358b8c8fcb3e345814757971212445c545919fea2c7a05bd1c316f9022e66c889c8113263421040879e5a2c52042cff51699019633787c30daa1b4c009883d1ece47e49af873700ba412a031c83f0b223e42030c22709f20e941ce91470ead01363a1908880930124575404b84f64b22024c04b00922bca025c08715de237c05b84910fcd012655d87f30a460184031804b00ca012402680b71ffa211c3f880e515a62b2c0448ac7010e2bbc2488ae7010a022c4528cdf15ae43b48bb8ed30fca2b3a3f9c08719222bba3f8c7f123da2b5a3f8c08715de1fc408e8ad28fe30224563808715de1244573806100c6012c0328049009a02dc7fe8aed0afe2b3a044c0b7010e2bbc248808915e6231c3f3d0dd157502265198ad7010e2bbc2488ae7112223040448adb0c0f292400a408980c2018c02580650092013405b8ffd010e2bbc2488ae70f321b9c87889ef190a27cc6fe88471d6e06ec55f8abb114a3614561831710ca227a043c06100c6012c0328049009a02dc7fe87f115ce1b9c55d87f3159e181c043801715e60224021408795ce0184031804b00ca01240268ffd15ae021c5698e3501ca02260c08a4915b5021e3f38089010e022c42e857b0b8a28c4311873f0e861d4c4e08ae315b619a43818d1d146a2b2a303c7f3159e1fc457387e700c2018c02580650092013405b8ffd0dce021c56387f515ae25146ee86071c691fd6030806300960194024804d1ffa0eec04480850116005c579879921e20ccc4f98ad31cfa0394223837b07e51fce8bb87f31cfa1fc457387e700c2018c02580650092013405b8ffd0dce02140458ad70fea2bcc42388590f3206048788adb13de27e479c8c851c862b1c4a2889d25360fdc2e18ad30762444407247f595ae1fc457387e700c2018c02580650092013405b8ffd0dce022404588911c6a15ec5e989452b66271472487f5203602924a2c9db158d1fce3f88ae70fce0184031804b00ca012402680b71ffa1b9c044808b13e61fd4052879920362bca3f8cabb157e23a4436806100c6012c0328049009a02dc7fe827b10a244c470586dd0e0a3b2c2918ac70caa1fcc18f832b15e6211c4a28acf2ea61fc41dd897d0376268c62c86db01a22b4c28685c3030d)) (q (ReplayFast.packedGroup 6 0x45c316913d107609f407dc2250d5208cc07d462d8026102c08b807d02da3aa42b687310dea1c0c37f902d2eae1e1433596e92a5505a608b816d2c9218b455b8731032205b408b96490c5a2adc27b856d02d2102c5578ab2956f045c0b6964902d248cca53839d215e0b3c0d680b2956713a452e8552955f326c09783d9059d18b608b816d0ada592431681170ada13ac2d18f471b56426c055473180fa4124398866b0f0918b62cf862c955709ec64e82a9263e037c0e38af901ba42049c84aa791ae0cac45b4aa38ea21d3c3fa4a9f97322decb5985c500262e2a54dcf8f15112a5eac389f0952b1e649bc408992ae32b403c8a691c8221cc43b855d0ab61d6c3ac812306ce11c4028808895273bac5b147818b663a7c4d08781110d226e44d8b74952347bc0214a8f922e1fd244bc8f70fe91d86b368d928093012444b433d80921d82000c00100920cf21a5c00100920d2a545c049000230822c9c0490002164a456c001009222b2225c0010092112a544c0490002333a050c04901412596000804912c927de000804913ed07e600081f8950701240009030839f000402481ce94ff00040248c9694e700040248f0294e30004024915e94cb012460045cd809217320e0c0490381298e0008fb094a30004a384a4d80920004b3e42f180920bc215ac04900020ad2521c00100923eea51bc00100924382519c0491fcd083e0248001041d02ee0008049017528c602493b8945f00040248d70945700040248fac89af000426b49f9809200048b141278002049a013c0010092009a4f5c049000247ea4edc049157926e602490a4929301248a449478002012484b49458002414a4a1c049201924ae000902892370004024892a84c701240008262920b0004024890483af00040eb400b8002002a47ac00111e923e600088f8922f00045fe4911800201245ea490f8002012448d48f78092000448b40f18002012407848a580020124488405180920142427c049121d20be02488f68feb01246c447f380923fda3f3c001009235ba3c3c8a515ed1afe1dd852719491ae6374894284f3000413c4689811a2e9c5b5856518661a222bcc2ad0af20aa2357cb8d174e2d5c5b584c9186614d45e7460598b215e46c2416782ce4e52283cb1b163e2c746ba8b1489b7214442985430e15032e009830b119a032a260c7e7211500e646b8d41007111766e681b482b30c2c85c81591fd5092e125919488072e242c08b6686e7216470c4365809200042c084c910b21d4c8838873142232144a98c5d08ba15720acc35b045a42e20a6c5f10bea2b02000c001155d04f6201864e807706c430e86a880735bcc5604037ac5a43fa002c3d30cce04c437b87cd0dae506c6f740038be604a2000c0370076000c5498039134604f454d8001151e131c292814c80030014545800114aa2a8a09ec001154600145458a5500062a4c00b8ab7109200e44d18a8f0a52130201cc0011546001454586fd2c8a0004551800515161bf4b6b8a9b00022a8c0028a8b0dfa2adc4288a55151e000c54985cf109200ec29290a3198a28944df88bb11d2237c5558ab30b12336c4e787e1240500160018a930a5e0d9455b8003152600e42e78005153500e60018a9306ca2adc424803907ce00dc01d850d135234a40028a9b027a0562002d1ed00090d9601c83e700062a4c01b803b0026005c54b8a9b099e20bc2958507135234a437881588073000401c8aa2829b141c017882f06ca2ada01ac9c10c3d00161f3800300022a8c0028e1125a6269a002ca9f14fe2a3c1c480031526149c263807900022a8c01a803b1a9e2aac37583f512fe25f44d190e9104e1964541400380022a8c00190371516001454f803500761bbc0a685230a8214f454d8a8f07120fd453f897f1a9e33445558d87154e3ebc3148edb152d0536429800391be23ac54d88bb000a2a7c0008aa315660534291853d0a862a3c54585890006004c8b88a9725e62aac42e8e6a80072acc5478589117603fc7968002829b000c0028a9f00022a8c37688d3156e29445458ab310b2001454f87530fba20fc4758a9b11760004551853702b225fc73e8cad13e621cc9cc8dbb0aea2a3c3c7814d24ca19bc5444005950600045518d4f0dea329c0028a9707fa38442a086670bfa07c40108ab2800b3ce45458005027b00045518d4f0de22aaa002ca8300022a8c70885411536148c79c800502b200e66a78aaa800b000455186f5194e2a3c7088541153615dc264855700f2269c45d852312fe321c2708a7f016a353cb6b827b1a5e001c5594001807200ec0008a93000a2abc26d8827108e2adc5418017153618141b98a8b0a6e1ba442886ff155605644be8c53203604f435c4605953e1b8c55784db108e2adc00b8a9b00262a5c0008a93000a328c4298a8f0a8615dc5458d9f19121aba26dcaaf000a41b4302865509b62a7a357c00115262abc00280350076328c4298a8f0a464192302caaf14fe5d3c26d8a9f13ae3344002800115261ab454188530a1e328c2a181a3151e313c54544db89b629fa287cca31e09136e002800115262abc42888531c9e2a0a1f9c6052b9907163d992e924de22ca033c2f504fa0e9cb338b34800b2abc00188d3156e001454f818100cd001653f800500cf237c5594005800a07142ba800115261ab42bd8589152e) (q (ReplayFast.packedGroup 6 0xec482486a722460a4c4d384f92742054c00487c300ca00cc39e41539176179c6a78377082e208440d88911f06054c5928ac7144a289c6628e490a0a1fb43fd8b708f0b14f45fc45e78f0a01e226acabd2b9e199c321807915962b3c5658643157a573c33380790bce13541ce8ad3040e3b14a5b81ca95af1f1439e4ad380fe01ec6b64acb9596190a567ca49067d2b2e6538078958f206c40e80092ae22272561ccb516f127d625089f51b752afe03f883d1d8a335255ecc790c852aee42a86438c862c32346ca430ab9190eafc867300f219c403a883b1a5e5574333841700f220f4b168fc5073a1a9c14982e509f2190c3464a0380f21a8c1ce962e8c8701e49c285ad209213bc321480986164602346c3e1200d0dde1bb8b0d10121a3420b82d185a201e21bbc8090d1a105c03c8a0305a3089c1688376954b182c56096131169280e03c868d0dba2a942488809008e0c4c5014ab98ce20f82404c68d00f2202455c8caf17792abe679888b1d3e09bc713490b9732170c2e4890b1715202603c84911c46152469b468d8d1a2022494c96312212026aae86dd00f221542a4862f1a9e34da346c809161a2abc3468b550dd224a2346c809155e2c3436e8079008e1a34063825719f21de45de86e7125339a45d7468d901201e458686dd0c1a15145cc853b153e2dec29183a3155e09ec27c8575156606c40d793b117162adc84386a30b8e2ebc334866b0dce2edc5de81250c3e124c207868d076224a45e241259042206c40e89c3138233144ab8509024a157255bcb0d218e3a2a559c079074613e483a90c705392abe4048b26952f01e406382571879202640486dd082e01e471185230a92151c29e8c6714da30ec5018153151a5b5c004927d10a201e4410881b0b9e273c5128cc50a0a14241d880d11f8a3a4403a8c9d068a3a2a0a9c0790cce1e3c0a986d522025ba402c913e951b2d1c3788b7894db2d2c3788b9694072bec3788b0a901320245d88a030dd21b9c5df8b57199a2f0a501cbc310122ec403c85490dd22d5a404cbc300f220245d38e230a921bbc5ab480997862c3c36e80791a9e2efc3788b570f0b1524306473188e211a41fb46cf951a5442346c27b00f23de43bc804b1d16500432193ef09f2446c22d970b0399190e03c83a5073a4fbc02f962d1d250cee19d90b48c632d5c5be9611219a1ae2316c3b11d05183603c83a309ee095c9b245c78b8e01e41d18b0d09ee15149c7948927de20ec14c45c7917601e45869087074601742e3866b0cda095c2e884f90b52116c9c79505008e1c042078f5b1ab5171e03c83a329124e3c2a2938509e102ce7e280b285a301e411382d08ac7349c3de932f1581130e03c88cd18ee221c21cc5b31341102e33487348803208440f847508e2266a168ccb305a201e21d6c3a508c90e46118801d03690dde03c9765074a01e411384f109f2031c12b92590d5206c40d7829500be01d444584651f8a2024200864308fe130a191c6a109f10c1603c883b04ae183217bc4610d42544216ec44107210b3e32e88610f32211c750889d144a288c6fe89e10d6a11c47a6423b8cba21843cc88470476289c8cb90eb04862a5cb5c423b8f32392460287ef047636d2087c23104660b3c1ce810e859f165c27c844704ae064482442698232171a112c78f207601de052807683e72ec4b0886ce81f70bd407d81f303de51ec55a811883e703ec0f7827d2dd213e403a81950d1907be9d8859f0ac60bf485d81f300e903ee13e80fb1079062e93f81ec82270c7c17a8dbd1cee4a3a07dc2f506e2062c1bb866b0ce206441ba80fb0156044c0f784f90ae21f442788013044a398ca2686310c6a5d4493b8782844b01fc27c85710fa25b2c2f490c11ee60894136832106a10896261878308c9044e1b8818b0ce206441ba80fb02264a3c19080ab03df2b04b988af91c7608148c2411380ba044a0c5c0fb2762167c2b182fd260a044e111928081f7007413e80ab002603ec59382690aea165c9d882fd022634cc33881ef031601fc11295bd09d60a620f7d3b10b2e15d4055801305ba07bcb068ac109d656ec112426984fa54fc97282fd158209a40c5422597865574a8294c502d228446428bc517322edc5bd9315175d044e335883c81f709f405596490ae60bf40f69080811f2be404791108157044c00e80fb0816045c03d8323165e0b3c11e883b044a0a0c2b69649011e16842cf82f7237e0884182815d015614841a98b271176004c4748549109a34dc186861310d2372ca6c43058646045c112856d0b3e46fcb24822105ee0d42112c2cf06462cbc089801d022e0c142e384f9044a01646d5430582c20c8c08b93b10b3e0bdc1d691be859f0c8c0898117086e29b49bf93b103ee46fa0b4cb2d10e5044e08b81132c920b3c191913c8227044c167816d02d6437c1828a6c82270b3c08b807d0f0a05b41749555022501de03b8bb682832f0c5018ba481f705040b480fb0e610c1608b82e3227a10bc151843900bd03ee07d90af17f60c140fb93b081f70e74335801d028205a408b807b047a09f407d9649044b007403d93b1040629b48bd842b2795050608b807b292e08949d8964914da05b431684f90e6210ac21b805f040605048bd4731a92e426c089462d873a426ca3d4225822e08941ce82cf2136529c89e4225a92e) (ReplayFast.packedGroup 6 0x4ec4689885111763a2c4698009089a0bac2918377103620740ad8bab16ea2e140078fc3134a1c549b9444d8a4601e440e8b470d9a3f0c6f6415b90a222ec633815a86e30ba4129823c82b701e42a38821103620740048f83152a056a187c06500f2151c29181d100660ddc410881f16060c3c4288afb160e3e3462d88cf11b50c3e03c85470dfe2134a95832b274d0c1603c8855060a03141039705251630fcac48690860b01e4335839d1cca45f2168c53d024a19ac1ce8e6517b90496062812483a3019403c8549148a019403c80b305a22ca42a480332b9e09ec429830f107a4a2c530875503a20fc41b891df289a0c12187c06501660b4459480790a92573c429827b061e3a6c55a430f81660b4459495cf04f6066c41e42d180ca02cc019883f05a2573c58f830f07e309ec03c883d2d9e41841f8840180ea185c9ac43f181c6066c691430fab9e01e413d81d1107a5b3c830830f072a0e7ca928678861f573cb679177060b01e493280df018e09ec02385491ee20c143ec85bc860b01e42a490150b3e0c1ca92951123be50bc114c229064e0d42168ca4900f1024e1d18411082a11fc0499364840319a40738735107a2aa481684c5091a14720f7cb9f107e2ec20f5c5c32222537a095c929084102ce032807927be00cc032812b0166231c248905100f106b65a485c5169504ee12883508257019403c812b0afe04ea095c12b00f104ee032813b00f2057e2a48c90827701940108f8300121244052837700f2206c46f82010e7e03ec5858b0916062bec460813b18b903ee46f815e8167019407d80b282b72d4c29b94d68167237c05940fb80ca237c187820081ef207c40d95b716e103be077853d17ba329cb828be317be1312077c49102b607aa059c079110e366c4444065961a02ccaae8079061603bc07d85751d3e082c0328bc5119a113426140659732557403c8caf177a2e940328b8b00662ebc5358377082e208440d881d0f32242c460889d144a288c5138dfd12ae392450290d30aba3ab4593836701ee290ca1d8b3e81f702ccaae830b2bf22234593874b032a48fa077c0790b562022059cb27016603bc07d807901a7034c27c40ef835a01e405980ef09f106b634c8e6481f7552403c40b3882e0b44032807901f62c9c13d80b31e8606b42d486ce835b01e413d8f430b7a118c354825728d502ce59380fb006601e40d89385016603bc27b81af04f63df42a9412581ba4a2a077c0d300f102ce03c8b270166034e12b8e64816701e40d89385035e03ec2e88a9f16f60f9c5cc8b2704f615d420b82d1178601945c58033175e29ac1bb881b103a13dc2918401008e2adc2e380b3037a06fc069800f134a331465689c31502187c310843f02e623dc74589910fea0bac252875b10f1034e0198baf06ee10040328b8b14d6105c410881f01aa034c1a58949083a266c5db878f081502ce03c84f70a4601945c58033175e105c0d680d1016644d41d88fc5024a03bc31040b380f20ddc20b8821103e206c40e89a51352255c602855d0d7603dc1d880b2835b01945c58033175e0ddc20b8821103e206c0079151135233141d88c0513861adc30f878f0926103c34987010e6a240a0c8c05d1b1903ee30e807880cb00cc5d7841700f2004c0c88bc500ca2f0c586955d01f6165c2d193b10b3e2e640d8856b03de15cc2f381ad0ef2431c18284af07e242420d6c1b106ee01e440f90750d5649640d68b55073a13a4af0808329062dea2f3c02b120115ae0098bc50f321e8c5de890d176d07be2e180652aba2c3403c80fb276206c40098bc50b2e53b42cf803303222ebc1bb8417103e206c40e889d144a37f435a83b11f8a58b40f78399176e15ac30684eb156515ae20b80792aba206c1bb881f0b86004c5e2881d29da22745128dfd0d6a0ec47e28a271c922c340d88b9917862d5474c8bbd152e3cca07dc0652aba2c34019819100f2105c07d96732cea13e41ce962d107a1a6462444399042207c7e843998cd20896015915681f715a48a080fb0cd24402032c013178a01e40198417103e206c40e85a10ad2170c58697891176019413e8e7122822f9c6798bb728462c9cb868a2313c20c7c43f406580f2168420b967514122c32019c03300ca2c32019c06500661bd4ae78c91044a00cc37a806500f2573c46f911d1606047458086f91616148c29e8af715fe432415482ad062e0cac0688009118231a2112c0330dea1be403295cf00f24f7c46f82011d5e447441d8af70ad636ac22684f911120e644d0420180f2221c21c888480cb00cc03c806504021bd442685470e8e054c9f2815f82be34041168e9e840301e4100818d2bf10806504820080cb01941128b2689ab01d427a4225844a105c168827b00f211cc41e427f8cde2b5a112c06504030804aae406580661bd464880790e8e054a019c64310aa2af426a803300f20194276815322d237420a9d6c7165101960198abd09aa190c6a7935b10a222ec03c853d1e26151c2a48523082e208440d881d0e8e11cc55f883d2dd209fc18683b12dae00240329123097a0c1c275829f273a39dc112808b144a331458f8505107e5392032cf131042206c7c185051652331441f8aa113862e447018b4c8067135455e8643082e01e43338d4f14061cfc3c28abb0a46151c41e96e92a2639a4b16830d073a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc0c7c240fd805e2d7407e833927be4df20eec58d0b1e225a07ec009039e2e0c07e8757171a20fc5c488bf1a9e2e1442386e30caa0774018802f16ba18545298f7711d23f5c4298b4916de3e0c2918045077642dc4fc8a8b142225f43458db31ef636c413180a11369077607e8b891602353c17a8b1b063e0772211c8bf107e591a07ecb010012073c5c180fd171a06045c2802f16ba11cc52a96e91692128400481cf170603f45c68753107e23048ce802f16ba1854529803108462dbc7c188491dee1f0c3cf844f115a251c4dc89bf129e23da23cc8c113e227bc6568c8513723c2c47b444f91820a4475e9514884712840e78b830ea620fc460919d14a614f40228537084632b460c8d9d147a3dec41385750b1a20bc3e184f106f60fe44be8e7d190a27cc7858dbb0f3e2442211c537008a1284460897f138227c41fb8dbb05223e241d884791872251a07ec02f16ba00240e78b8311be4f7c5c3874110a614f46f6897116dd00be0178b1a81d3124446f830b02b2495409f80e8805f185426c802f08462e342998009117e03f453481cf1706210c2278e7f1a9e2d245c2838916023c140d1908313a624644838a1909be189e3658876889f2e3400481cf17062e240038ec7030221545a486fd1709108e5808615060900be0e78b83108618540048b6f1f0621240178b4907121bbc2118757118200f45c38b01039e2e0c5b787571e6a09ac5c24423839e2e0c29284d90c2a00245c68a69117e1ca476383819a9e2e12017c009039e2e0c0178b8507022e340c08d1b17110e060e784d90c2a12440b78b00805f1bf426c8851117600bc0688c79039e0a8645d800911d233a4145c04310e900be0048b6f1092149430a8f8309b2308c0e78b831086294c01789a5198a321c65689c3144a3e4c6ca8c79171a29a407e939903ae28c443b424f8f1e22ca0e8d26503a239720e0cdfd198a26746a686df0caa210c52984c710963a5c6a590251f2631ac1c180b5017202f458d80d52baa07040d18908839f2c6c35d88d311d21e8c00a824f1692073c5ae88eb17022e2446f8b8d1176001c7088b85257638945c341cf8d76237c5c688d3001223a445d8b010516073c4238b851636001c70841cf8d7623ac5c088d300120a842ea85d30f462d74580828b1e722d2429888e91712128401888df14d201e45c688bb14a61bc43e181cf11ee244450b8a191436258c4ce8e491c86189c1c0829102ea1fd21c0ce490a6212843ac8381070a113c03784228f873e2450f90ee85431e8c5ae86bb11d62e04580828b1e722d2429888df14d201e44748b89171a234c9be8009117638144e189c1133a32b415082eb16363a2c05a800709c238444148fe117090a2e35d87a311a623a4021824f8d76234c4758f8316de237c3d18a6916ba2e044748b89171a4df445d8b49049e381433386f505151e8e58086bb0f46213461f8e6516351e8e35d88df11d2234c4758a4916922e045c48b8d0012215429e8b6f049e199c5808de9170e440418480c726dd1e6e48b8aa28f0b406cbed801706561f22366cb8717022e2444980a50de21d0c6dd46bb97162c04428920116351ace00b8491065639144298bf1274e2cd4289825b1ed91a9e13e918a8c1701fc03d860a8c8723344448887285623348354617890e122c51c460d82861e6a2e3d50317a22dda2d1d04b0e721b248d9457f92ae26922bccf8f21322a022b5c9a1129513163a58b2689870eec7a044af919e3a22252c7430897230c4fa43f1a6b201d21bbc37b19ad0b761b084410b820b72182c4910d6509967218265089508068988b2483a32fbc5f1415b92f2243a0a5cb57107e2d32059c537203225f46948c85138a4a6c138406580a225ca019c07900660194059815b02a6052c7eb83f12b9d052e05981d102962d5c1008b9b0a6e056cae7815300ca00cc1bb84a5002612bc18281bb009512be059814b006601940e8815b040212bc252cb5726b62e6c29b81ef00f211fc1b7420182b60744019806500f2151c27e9662829702cc0ad815300ca00cc0e8837700f220fc5a68201029647b45c8414ba6b620fc5a681ef0c2a230c252801317062a842578f130296461a257cc8f00f112969ad883f169a07bc03c80091bba3c4c23fc70b194d080641f95cf03de01e4100800909fa2e4429b844d1fae3c4a226c821103e207445f85cf1a0e3bc46144201ab9e01e44678ca307e1056e032913100f2056c01981d100ca02cc5948b151642105c410881d164a0c3c00488bd04022c642978ddd1a8a3e0458e85c31e4e2c6a100c03302b62c84592806500f202cc59481d1162a0c3c00488bd06ee105c29e8201164610e48879498887327cc4f78dfd190a3382187c013002e2c6c58e8aed191e2c620add52302b50a161428578860b208440f8bb116ae2df43b78c2882b701e4019806503a20b4420b83050a8e056c3358fc5073a399441e8d3307c63fb403f848d09161bfc4268f67116254aa0adc06500f200cc18281d105a20314103928b0cd256940ad86992baa0c3a0adc079006601940e882d1018a4a2cad280d1040e19a418285470a4602cc1bb84f90aea0c3c689950f10a24ec445d88d300123e0c226843902b611fc5d84439a0b22dc421c8b9288ff00cc0e8807900ca0b4418282070cd2031494580d12b4a13e42ba830f2a1e) (ReplayFast.packedGroup 6 0x64460741ad977e2d5c00b8b9b002603ec58796d70e56395c5d88aed16fa393c594408b8eee5c4a039c1ad039e01cc0458f8318ea05f637a8855002a153207bcc750dea5a9a045c8d3002601cc0e78851134e1b7438180f680e7022c1c081cf07521d0c05281ad00f20ce40be886d0f0601cc004801311a603ec77f85b71f162b547208657142e28646a6899d13ca1c6c20b87e510a6214429186dd28ee469c9cb868506f602d424981a308ca579a0e7c1ad039e224434d8f82839f00242e188e9039d06b604581ad22620dfa0d6c7e5011621b42e181ad1f0600240398a4903b2088c13083232c5a0e74b65904915d2448a191c2610446076442a927d1ef24964191807509d613b48248ae91db215bc8f2951f00fa01ec23d83e303961f5a191c2990536431c19142619076095c14c946b060e1a64aa8422384fa0bd4b7482570531076637a80f9111e1a4cb744073811601ca0d6c08b07020ea43a180a50fca05f4009806711a6395cb6b80fb0a921b7407b86f515aa20fc25881ad13c6285c1ea41ad9a9a076404640f781f6022c1c083a90e86029419c817d072219740d680330e36278c4f08dfd13e203dc3f682510ff506b63a1817d074e37f411192d70359088e5b88ad1168d01ce03994b0830f52f475a94a9063e33a4141931f22b5022e2e184331f060024045802b0bce19a41118337107a58b43f2408ba962022c0c3866f107a1f9413d8cd8830f22447c185c329c203e40c08c6729bd022e4488f830b860ff4bb981f7011653840c094df11d23ddc0c3408b8cde597c21b8ad71362101a039c3a9030253844488f8300e600c41fe87e508e65ba2039c3a9030253844488f830dda0e0432b80a50ea6216441f817d10da170c2ac95d10a4a1304a34826113e2288c039910b0116465c48d831712c6361464e81c70eaa13cc02181c3098e30aa2acc3a9030253844488f830dda02941c0875302fa170c4248a4f16e21754a34820f13e23e9c0378a552ec514961d4818129c222447c186ed0702195c0528753107e05f443685c32ba21ca49ec84c128d233648cb826113e209ec18b815700e6442c6c28c9d01e2071c4c68a610eaa02d4279804303865d8c7ed8c2e89e70d740be83a900e622447c1855714aa4d64bb1815d1f7e0d4420f82eb0c91137e1c48c8d20711316b16862b193253441aa44c1875205f42e18381014a1fbca3489f0896320fc07d85c311e21fbc4f88cad13c20f56308855918610ea65618b96874f1d0c42e89e3142e3d342ac8872826f04dc00d4391972609445ba4381972a2ddc128c5cf0b8a002400980fa84471f4c490418781565dcc7cd87b70ed207dc9a287d30e721e4c9a0977482fb2a7c45d8851153e05f443695711f06170c37c81870dfe039466c837f2e960174bb941cf916a22c43df926e82fb22ec2e188b50656336209dcfa107020c2c09d887d0ed62f9c3b880c702fa13e41c883a882fb031c14f413b87020c2c9ef888d1d3e04ec11184c482770e04185888d09e61f1c657813b10761cdc39d902d09122b04aa1825124ad04ee1c0830b111a16d427981cf0f8e32bc1d38d2f00ea19d439b873b205a12240be813b15810e9e185888d039e13cc6578d2f00ea19d439b873b2a865e021c0d3df1619085e9af83df091a1cd20fac3d51d91073e2d98e9f0b4207d410b41c187a212c4209416782b60f0a07dc30302ce2e3426f81cf1602032e00b860301f603a4065416789be2e2418180171702073c5c1886d107e224c3a98167203610cc5b785c307022d74534852516025b5c03384c10c224cf450b8b490dfa07045c2438182ce0c0c26f81cf16020b6e21988d32dae395c03385490e1647a4197861721c9059e26f80a5170e0ce45c481cf17061d4c181801711260e045c081671bb2285c50c8d4d1c920b6c046416786062c0403380311cae234c0e78b83170e195c26f80a506722e243a98017112620fc1c08b8114a637b465184a10d9a01145b78ebf272e27cc4f882ef05da16346a68e7d13c21fd479f849b0e36261c47e406791a6005c64f83a700ce059c5fa44df86065b5c00b84df095a2c6a26fc303089f233c5994381839e2e0c8ce86e307022e22181c1cf01fa2e04181919d089e2e22181c4df17121aec07e8b810606073c5c1859316ba2c048bb910f0b762a4461194bd0a462e145a4865513d1164e07e91ed1701137e35d80fd17020c0c0e78b830fba164c26f87df13b22e1c32b8b0122ee443c8f685230a962d7461189e91691164e00488490d962dba26fc0fd1702164c8f684de8b271aec07e8b81039e2e0c3a98741171a27645c344df89be0024580875700621ca436585928eaf1f74021459396de308c2c946cb81fa45dc5c04593839e2e0c5ae8b490a6a1aec26f803101fa2e04181800914a618f42c98b8d13b2309c05a959d16351aee26f803101fa2e041818009039e2e0c52986bb171a2c04b3791ed22ee443c36e8b5d15222dbc6118523169221243658b890fbe1d4c31e85930e531e8476f46cb839e2e0c07e8b81160247b45ae86bb15222d241c4910f0a4645dc6118b6f2cde1b745c6883f0b762e1458d865523b619644bf46bb86162c022c7c5bb09fa3c1226fc4df160114ce674831f141650ea26fc1cf01fa2e0413e82f5111e47b483f444f839e2e0c37791ef16910c0e004833926fa)) (q (ReplayFast.packedGroup 6 0x288c4ab8a25133a160c27081210ab902de5878b29022609ac0d6814f06062f1c5ab808f16d614d45d88b2900f202dc5d386e11866132432a8659134a2bc45be8f050346067a089cb2916ae023c05b8ba70dde044c0d18b0f04f60a6c05a8f05016e15940478b6b035a053c18184c918662d5c5d38d4f2a7a14d46c14113816e2e9c5ab86ef035a053c5dc808f16d60c0c2648c3300f21a244e589d318a6241c089827310562c3c0f1917716fa07cc293967113f6138a0f1cb6b173629a46cf4113816e2e9c5ab86ef011e15940d6814f01fe2f1c089819f8d5e45dc534414f829e2c3a089cb7d2c562124089414f829e45dc04780e51652353c5df827b016e2dac6198b5700f22e9c5be962b0a4e15f453080b509c6267c48c8d87182e2ee20a7cb29011e03946a781ad016e2f1cab8826b2699044e03c8ba7177215948798688811f2ca4047811309fa2e6a089c1ad178e023c089819f029e148c29b8ccd16ad067e19c954726f60a0c39980ab19da4afc9d887b71f6e3c540fb81190e720a1c21a8ac0829f18540898bb1035a532c04780b7174e2f1c537814f1176382c6338f770a7a1b745ab96110a3e2df4a72804513f225f46d88495033e26a460287e903760a145878c591c961d520cfc1ad178e29bc5be81131762532c05b8ba70a0a143426980d101aa2b643f98317161e1d84c089556829f023c0a78fd716f9053e30a80b7174e044c5d88655035a532c0478bc714de13ec2e7814f0a922d5cb0886e1216e23a428f804513f225f46d880a1144a339c18b8ad901a214344d48c050fd206ec1b7414f9c16023a089cd4f011d03f623788f72ec1023e0d6808f11764474ab8408f816e023c5948747161d03de28c851d02d63b3a059c52d06064df463684cf066618f4514826704c9023e5df80b7174e06b45e38a6f17621f8c32a86df011e0c0c9be80b316fa37cc1928a25037e06f46fe9327261647b41a58b9b0a5a3f0a059d1ed035a2f1c05b80b325de1524023808f174e2efc5d887e329962e6c1388a251bfa369c75b83b1165206ec62f851910a6587406f94db0c1e09ec2408e9b188a3254745952501b902ce0d6808f26fa2ec4a658bbf016e2f1c1f3819f22ee2e6c84683ff0165023e0478b0e8083066c02081cc811f023cc088b28811f03f40d68bc7016e03dc9778ba7177e2ec436f8bb916521e0c2a488551cbe053ca8b811309e213dc07c93012762167ca928f73060e54442008229011d03f605b80fd0f0625aa07ec1ad178e02dc07b92ef088e0e542f28567161d03de05b8ba7177e2ec436f8655035a1f8c1f380f70c2645dc2238b7d06f614bc31840f787ce2ec405b81ad0c2a11fc10b40b781fa0ea40d681e31762096405b91ed16d502de0f181ad2cde1bfc3f183a916ae2ec437480fd2c2203dc9be8bc7016e2df4424958b135233146028a25114e1af418b81bb16520dbe6c28b0e83c7078c5944207938626fc6628c850db6279c63641e38dea214489888eb07522d5c5cd86f510aa423433381ad178e03f45be854d06ee081c42d86670dea211427c9153018e078a103c6670dea13a42758845218e3a2c0f140f781fa2df41d48b57035a2f1c07b819d1736081c1b78bb10cce0f548468b2906ee34cc2fe4377977e1bc42958bb9207a25c4512837713750f561b78ea517610dbe07b819d01fa0ea40d68259a262085e5be8b57173614ac1b78bbe840f03f45be83a916ae2e6c29581ad0dfe1bd45df836f176106766ea8ca881ef039437a966f075203dc07ed13107522d5c5df80fd22ee06745cd81ad01fe2dac5e394cb176203945348d631fc106765df83a916ae1bc407e8b6b22ee2e6c298908d035a55c4022819d1c9234a4a2d83f907620dec7e388450f1e4f6a0cecbbf01fa45dc33386f5035a55c41d48b57138a085c1fe8b290bfa081c87d85750339081e4e281ad07522d5c5df80fd22ee55c410b820707fa289c4cf86670dea2dac5cd853100f22f1c2fe8bb921f6465c0ce88291cce365c3ea421797362dac5348d631c09081e18b80fd07fa2ca45558b0e833b1bd442a86670bfa09642b441918a6a3a1427140fda2ee0642059c0fd0de202cc5f28a948323329c29e83a9032219ac33694832b4a1a420c8c6f5035a55c429e8bbf075206440738207073a0e940a782170339081e37a8bbf035a55c40c8853d153a37d4587419197622e6c1d48b570a7a1bc40d68bc717722ca421c806f040e548c732873f0bda06421d4c1ad0752150c1e343a9835a0ea48988a5500290ea60d68bc716fa21243818851226259141e388bb14921f8c5cd94e50a4601e40728b6b01fe22741d48a251452427c721895e878f333430343a9949229a20d6c8d310a22ca40d683a78dfa1c1438188d309b6073e0e782238f0a10ca0e7c32b11a6005c9d341ad802e2e6c00980fb16ae06b40e7876f16fa133c29582230dba1bfc37c8ba71762423c0dd8b2900962c3a111cd150359073e22781ad96ae005c5cd801301f606b429b8ba7039e234c111901b2a7a328c5348b6b0992283a111c8d3035a2e9c0e78655177e2d5c3758017002603ec3b78b7d099e49b4111824e839f2ec40e781ad161e5b5c1e38b290d92012a1c0c359221a0d52111c32b1651073e5df8b57035a2e9c3758017173614dc846801300f229a45b5892d18663b320c8c39d20e2) (q (ReplayFast.packedGroup 6 0x16240048841195a367443684d901fe172426489570ab6110c45f8877043a1574091873f0cf600a41bd83610fea014442b8e790d46139c4b98717032a19ac1c7893b012a14c415d8723021107f600f80090b92021c45f886d09b203fc0fe91311e7a00220fec01f0162021c10484c909b2162442081fd0e7e21141bd8225a2fe13720fec009117e16244208edd1436390c00485c903f9082600485c9099222fc43684d901fe16244208999190e26744a989c1142e367443b80a91eaa07f658a8e05032102a610e855d02461cfc2ad8443082e228444e824702a21e3c38a847508163b4a043c0b1003e002445f886d09b203fc2c48841010e03ec26485c9015254e451f8b15163e2c8410485310caa4a543708999133a3a9c85b875d0ebe32144a9882f1142091c2ae8151122102a600f8009010e03ec058886d09b203fc2c48841015207f450b899d04132c546cf8b1e83fb23a437c88bf1b3a05a439f87b1224a203c63193410396065c39c40a9815200242e488bf1082162450b8a1b133a390c84e87ca810b16244208a25144628a44ce8cad1c861f2c7028084838b02946e08168810f02c400f8009117e21b426c80ff0b12039458f8d4f010e2c920c8cd4f164903b65a68a5b1c0a0cf2058c0b11a3613644368015208902c616281910dfa007c00488bf10da136407f8589108201cc75a8d4f01da010c337887507fa07141e883cd016222746ef878f0daa115c0fe81ca8163136400f8009117e06446a7886d008621d41fe80b101f50716337830d0da61b5c14481970f1e1f1495b8d692419064626c8165a2620052076c01f117e162442084d901d9036e5f082f504fa4bda058ca23195a02a62c88b24803f2c0c00f80a909b2010c00f846d0152007c26c886d01621bf43098b03163a09ec67886c7009502c6054886d01625b5c30940b1960602a45cb8b910ea6136406d8eff003e21542a18b1d0a4631f4420827b0afa35244398a17133a27ec05840db803e0b14054886d002655c400484d9033e007a054cd1b003d00f601582252bda211200fc4d902ca2e5c0e28c9303220594581801f01f613640e28c9310da07cc5368b95105220cc009957100122e5c3928b4b18fa21045c8820901b6015401e89d30152170c4c2862d0a3107ce31480e4838b136400f80fb01ca2c0c0e2826b163907160b28b97038a2e443a98b4b0dd6136400f80fb10da004cab8800916061c944208b9501b6195c48c8c2f143202d458e85f71dd9071626c801f01f6059407281f3172d007e0b28b9709b213242c0801f173a395c2a6901b0322036c6458cb682cb2c0c26c8725169631f452b88410fba44c44748e0b1a9e2e44104862f0a9a03945c980fb1dfe195402284c9196e2f3c5078999133e068c0d3875d165a34a4447850f235e07148e48031132254e452840ad97ea234c056961d19d2123c976401f917a160426484d91606059450b899d003e32dc0f9ce110a9a06461458b1c82cb22f42c0884118fa21cc3a98b911c822e54334873f10ee0bac44884c90aae1f745a584d914da07ccacd86f51c2221140b2854d000e0dec1808e9105320ec405a819083e70b545ce846d03e62c0a16ac4d90fba224400a801f9696136407280fb0e4a007a145c4d90fba0a2c0f8c6f51a92199cb6b8e11000e07c41fe85fc85170a2c45d885310a2393c581428b89b203945c08b4b0e4a007c5ce8271160507ce26c80131dfe234c72b81f30a9909c60a4804a803f132442e85811cd62e445c985570fba22440998b71003e2c0c7b08b1d000e215200fcb93108e1f7480784c910ba16047358b9114ae136403c8a17144a4d548d48e41003e44a444f875b172a19a413380312dd22c0a133c2ef04c509965128a27133a37f47248259a1a642cc53f408990ba160412c87dd1876136439284c90aae21b42e48265169e128470280451386270473e808907ed09962e4858110ba132426c80790f32211c44e8a251446289c4ce8dfd195a255c72484dd09c2434c00f90b3017227da12cca5714be291c2e48847152907ce42888531c9e269c80d80670fba1364072870303e608a64578a1883e7136403c87dd05b218420f1d28500b24cca05bc08f11ba02dc3c382d505f614ca05bc08f016e078c0f98d61160907ce00b811d060643b400488dd092247b4887966f22ee148c36e8c230c022d345b98ba1163e130c3a58229173d078e00b811d060643b4248867b03c647b4887966f22ee01e429186dd184609640f982731b5234bc58b8b152b92068c05a84de84b345dcb37910f0cf62374248874b0e1608a60ac857d0c7e48fc4a842178cf62d1c8198cfd16b507ce00b8eb50dba148c03c8491014a0024018886516462c9432b874112b624dc10b8a2313ca2c5c01481f283c7237488e81e2842f19ec43295c91ca9078e0188afd15f6005c08e8303092243b4052800922ee19ec69b886515fe212429a84c900f219ec51d8b091a1e4ae421d8a15185e272c13b80bd03c507ce432871b0e3a106c20e841903ce07a40f281f31272266410b882f0b063be210bc865123624442ef932c83e7219413b82bf11ea229c2ef891083c7277c49c871b0e3a09d40d6c41d0832079454740b7880a023e05b8d1b011d067e1fe828a829f21244d28cc5190e28946e184e1070629ca047c1ad016e023c0218b0e8227) (ReplayFast.packedGroup 6 0x3cc3e687cf15820cbc96d40f391a62b3477a40b195ee014602880070162044c08580f311a622da089d3f31669042e3e687cf28822b04a0d91d912ba1482079c33b01db0f6c06cc2a70a4102c60288089800e136472b8f5d0a990146003808900a213642a688d32dae1c140e740899cae001a028c0071cae001c469800700a25edc6a0868e80a301440038543010f1c2cb6b40519e72001c80d8050810b1d0c5684051803e136401780072dae395c7278b0b118653aa017c4af000f007c2c4800900a2001c01788471052209c26c8e0b18ce44c429186dd0e0a1be45cf8b4f07122f3c30c8b06805f001c028801f001222fc43684d901fe16244208c670df2039407d85c9010a013c0174085803e002426c800700a2319c37c80e501f6172426487051c16148c4749131117e21b407f8589108209ec498862102e21984042980b1b0a0c5c4508a251446044c4ce8cad12ae38cc26e8d9d10ee156c38b84410cfa08740764085803e002426c800700a2319c37c80e501f6172438288e9117e21b46de95d50a1e0bac05a91a9022a285a017c4d900620ff407d84c9108223a429982eb23520ebc5088c8512a62284123855b0aba054423a8964800f014400f8009117e21b426c80ff0b1221040038073010a039407d8c23010e00bc5118089195a255c14188770aba0bac8c7402f803e001c039802f010a13640049263117e21b407f9069113902664368c50810f0214017886d18a2007c2c4800910da136407f88bf000e01cc0178085062e551458580151452390c0434089800e02140049263005e007c45f8841009e00c2042c00709b205f4042801f001222fc0288007005e21b418f8874810b0214028886d000e007c00488bf005e1bd443a961d0d8a34ca042c4d9003e162400488bf000e01cc017886d01fe2104042866f0cce07140c38874810b014443684d9003e002445f8007005e02140e381c910aa148c42880ff011200540cf82a101f60344058803f079a026436940b19a5a02663c78fc315fd022626c80072d4d021600495e3055221d441d8015067d00be017800700a2007c00488bf10da136407f85891082010c7ed8085144a288c4ce8cad1b3a21dc39f82eb1d1636f405a84e110de57741fe83371c61021600384d910da010c017805100e6007c00488bf01fe16240428fdb04f615f42a68e1119d6327418b8ce7114220a4288408584f6002406488a10afa153418b8e1119d63272017c051000e01cc00f8009117e21b426c80ff0b122104072926301f6010c7ed8085005e2d4c5d68b7901b203cc35f408589b203940398051003e002445f886d01fe16244208a25144604546568626805f498caa2889d062e1e6464e8b4f16ea03447708e04800f014400f8009117e1364044802f01ca09ec021800710aa2904385402f80a2022413d801f001222fc43684d901fe162442082c50e4a00bc04c80fb000e07c442980851262187c7908317068a22844518e8b01921f8405a8cee8133014426c886d058a1c9400f8009117e03fc2c488410c5202940f88169038a34dc5968a19143603242258e491c86587c5238b512266083a017c05109b221b416287250112007c00488bf01fe162442085c9005e18a40f88169142e02c44ce8829013102c659680a500a2007c00488bf0b12210426c83112255026647f84d90c5202941fe80310baa174c2e4827b117e162442084dd09c20dec05a8e8b05d63ca45088c8512b2026444f8317193a361498f80df1ad63a3c06e40999056226416382c902420264085893509ce22940f381e116a22b743fa408980a2007c00488bf0b12136443680891436390c0fe82c501620ff401881f1033102c6058800883fb02245088c85003e002445f886d09b203fc07280fb1616172458388471c5d02260448051003e002445f886d09b203fc2c4884103e205a43378d3303b600c2044c86d09b2022400a8c508113136407280fb003e002445f808916a6007c00484d901ca03ec2e4886d01fe16245858195960e211c7f040b181f62c2c2e480879c0a2bea028c01f001222fc43684d901fe162442080b1010e0144017803d032a2c540fe80c9014a0b64a7d41fd89b2007c0288efd005d065626c801f00a200bc0728d4f09b202c4043801f00a200bc01e80e50cce1bd400488bf0b1221044368195108a26ec3688a191c922c54592806f1645065626c801f00a200bc42083fd0062002445f804f003e00240ca85d300e6170c26c80b1010e0144017803d01ca1bd443690fb10820ff4018901f0a2a3a446ab83db0ade5a245608237164a28fc58a8b2305b211e4037419589b202c4043801f00a200bc01e80a51082039437a917f0cce002445f886d01fe16240ca8f51075e289451182eb133a32b497c8d9d0b3626ec14c837b255d00f6072866707fa00f20cac8bf0b1221047a88a2314f232b4aee8d9c80a3021c058801f001222fc43684d901fe162426481fd00a21bd4333917f14f1014600f8589001221040fe8a23195a367443684d901fe172426489570ab6110c45f8877043a15740918a291c8628946fe80870cf654e40ca820900520d840288973071e14c470283eb25362eb442b83ef153108260fe8a25133a007c26480b109b216244208224832b07f45148e43144a267451184c9010e02c400f85891082136411286ff0fba)))) (q (q (ReplayFast.packedGroup 6 0xbc5838afb160a22548bb8afe805f009445d8cbc805b34141c64025805a20ec044800709b200940178673012a23ac58f8ceb1e010256003802d005e025407d866f004a005c0048143030d029e8878006812b001c04a8523221d025601285570266001c00b8009005a00bc3378143014e155c028917703fd00be012814300a234dc00380170012050c012805110da4bbc29a84d901ca03ec01785810992025450b899d02fa04ca04ac4d901ca03ec0a889d7011216042648007002e00240a1805110da4bbc016883b0ca603fc42091a902d20bac33b8675053233f4ad28b9f18b2211c89d8d8a805f001c00b8143004a21b48224025805e1364016866701ca03ec0128a1723520bac061402589b2001c0288143005e00b433380e501f619ac3368017001226746fe80c305d646a450c8e49012a21042c084c9004a30ec09294bd0151030e016866b0cda199c044809520c256947454095839e001a017c4d9005a199c07280fb0992001c00b8009028619a405380510bb231b42948a25144633140a896a4805b050c0448051000e005c004884109b223ac8bb966f2b061b7401789a701ca52f407d8c230b02025450b8a19142226746628dfd1c92321401280a90bb2473401689d52d4902a65bc8b75168e1e6412c409589b2022400388eb005e269c07280fb002e0024436917702860144a5e966f0dba03fc8d4935505d608740f181b1018605ec02f843d012a2de45ba8b47149e1e641329129113e0c5c13380db0061025617584d90112001c8bb88eb005e269c0728c2301f6005ca5e80512b0600242ec80a9133a33148d384512d4900be00380892cde45dc0a1886d09b2005c07f8009108200bc52d8ba316e63e8c263813301ca0ff44fe819f0062029c5d08b1f07f615f47908bd9012a0c5c44f8a2327b232b43328663122e1732099c089000e45dc5b984c702862e8c0288b4d14b621b426c801701fe002442080fb18de23ec0998b9f029e26cc50b8a25222a156c8d4802d056e29920a7c0fb16e6131cac1899d186e2a1458f402f800e0224b3786dd00a245dcac1814310da136400b80ff001221040fe80fb184616040ff80a50e26053c50b899d004a51dc1c48b53168e2124017414f8b02560c42091a926aa0bac3a98b5301922de41c489e90bb2137432a814f1332477451741ff8b021364611884103fe4d543a98b5316f20e246fd8c6c83ff285c508899d190a51dc63689fe83fb050c0448007002e002426c819f030f029c0c3419f91d60ff4887819f03c6030c31a84c51079067e18393ef06124c6421795a8830f1364044800711d60394b3789fd0dba050c028886d165a1e0c0c38d4d046a068c0f193ef033e0fec21384ab2ea1078e14f829703c658b20cfcb251646361c58a418789b2022400380e52cde1b7402891772b06050c436801701fe00244208a17144a55bc17581871d6a2c8c58a92430cae27a20c3c27b1e420c5c44f88291092085a0bec84110da310c97741518112321c656869e8287001c4738e8909b2022400385bb01ca03ec2c084c911ce0144436801701fe0024420819f10a2382c8bb8523297a07840a8873f165a05f44d98a17144a46a41758187156202d40a18c37036a266414b888f04e600c449c87f10bb2226a0c3c05d04de0d240c383171cb254d20a1d4fd05d6239c00b800903fe5dac018817b02861fc41ad85c3101a45ba0f0c5bb0b1e09ecc058c590c0a33aa0cfc089000e16ec26c80e501f61604436801701fe0024420807b033e1e3c3db825b04ba05a46c28a11190a31b40e7d1771631067e03d807f09b2022400385bb01ca03ec4738051002e0024705917704da148c0c388150e7e05442c7847b01c648fa0c3c64509721ff20bec0fb0b0213240288841133a137474a8b1e82a31604264884126aa33bc50b8d4d133a137458f838307160e2405c80bd13d62d3a085c1430ca1022608580fb0b0213240a88af7000e239c3ee808900a2005c0048615108228ec5828afb07121bbc29a804509ba267c4ce8d29142e40649aa91a908921d7c17591af132620bc17785330061042e0a8800711ce1364085416d871235920a8c089000e005c00484d910da05441fe8031033221d20a8c05115f614d407d808910da1364003801701fe16042648b051cd62c2a085ccbd01c902a62c084c910da1364003801701fe002442089b3142e289405489cc8113022407d8051000e005c004810b0dea1bfc08a8afb15fe2c2c1408b06822b45dc003410bacde001a044c00709b20394033c6f52cdd0146003854b148a001c00b84d910da47bc02188eb002e47cc628402f8bb20d9200fc31f0a660aac15482f900360a8c14381cc800f01440178b2500ce001c80d8051164600bc085801f1186022402882290371042e0338bd3000d0096014802509c903ce2348475272d02c616c89f480cf001c72b85232dae007c00980fb00a202240178b25293613642a68703163221041798b1e805f001c01787052dad00be00384d9005e019c2a68a1280cf01440448007002603cc01780070162233c68587b3116605b45f9848700ce3c543b3810b0e7a39dc6dc92811ed1042e41d86770cea48fc060829a80cf342c24388cf0f6622cc39a87392a6619dc110806726e100be003901b000e02240288013005e03ce70f8b2d0a0d0226044800711a6) (ReplayFast.packedGroup 6 0x4f9c049902b212a116c93240b9895e02c60168b21002a0c3c59240af802a00b4590804710da124405b8b25163a02c458a80af00262c6c5768b1903a2089c07740b190da02dc24883130a920e8c11384f0815f1244592802d16422cac3cc95390dce21b405b8b1d002a2c540228537094202bc05880b903a220cc4898b18815f21b405b8b1d09222c9458a84a10a6e01140168b2116561e64a9c86e7105a0ce44d680af07762c6205cc86d016e2c7458a853709222c9459588c1002a00b459080b103a22c6466c8d44816321b405b8b1d09222c9459588c1005a54e400a8b210aea1684054cbff152900560168b17000e2ca424880b1017200540548b14817300b458b80071652237c24890dd15ed02c60168b17000e2ca424880b701ca05bc57b407199222ca2016c02d058a00b403888df1652001c58b80f715ed01c6016807109221be45948fff018501c6086802d00e202c458e8b25162a2bdc07b8b17000e334c5948b23023a03a2058ccab0a8223ac06686f91b4900b601680b7000e47b458b402d805a064407f8b19163a14b466c80b1162e001c59493e1163a336458c852d01fe064401680b111a62c544d380b9163d02c63ee88d300e20cbc12791e900262c6c18e8b150de2032c594857b0161032e0098af70e56032a016c191005a2ca40998969025504ce3ee8af71922010c2a6412b805a2ca4595819127c202ce3ee8b1d16322c5446f8fa1164657244b8402d9656064407f8cd9163a2c64038886d000e2c5c0168b1f02a61bb43a980b314aa2c52059c007162e051c51f8ef712ea1e7c3d080fb115a23dc05589b9162500b60038b17032203fc4368b2b163a2c64038807b147e1bd43338a49162a1bc42508de916462bdc880927d1ef23a440e5827d005a394c1cc878f016503fe0c888bb163a01c43ee811511822ca4595832f116a05840ac8af680e3353c59280711176045459480b701fe047458e88c116562a943e68ce309163f1c0658af6822b22f44618b2b002e2c7207fc0711a9e2c9459480b7249e2c744608b2a80e3353c5928071162e001c59480b711be047458e8b1b01fe40dc9278b1516562ffc83b810d934e2c7a07fc071162e001c05b8b2927c232fa038ca55162a2bdc6a78b2523da2c7407b8b1900e22ca463c88df1f42047437a8b232b92032c4b88b2a80e3353c59280f7163247b466c8b1d094214dc3788045147e0dcc03886f50cce49f4b6b830d16563ad41d883f712fa34a473e8c85254227144f982470522251a038c37310da353c59280f7163247b466c8b1d0de228fc58f815308e61d4c07f82db165625d477b80fb0f3e1e8445696e9107a59c4439962d0aea10dc8c9807081ff2c9458f875310da054c3788b23014a37a456880fe81ef14f485380f708e605da07fca0701f5030e0038b1681732c5c0038b2909222c9405b8b1d09422c6471c80fb0042407457b40a996562c5c0038b2909222c9405b8b1d16420394a9c8b1b240e2ffc4318fe0814f21644e18a17144a3a9c30f887310ee075c2248a3080e310dc337807109f23da41b6810d158102263b98d3080c714fc1e986fb1bca49ac06e851c80a31c041d1854509764c1a01ec4b90966570c1a4402faa9a3a72012c0170012148c2a08af116b5001e08a80a9000e005c0048025117a014430a84d9014e00bc263948b168e354c57f85bb011100be00380a70a46045401780a9165a005c0048025117a22ec0288841017203ec2c0803d018659bc36e8063162a31fc58f4063815200bc00380170012009445e8bb51a9e018a061c84115f62c1458486ef18fd00f607d8581022a00bc0548b2d000e005c0048025117a014426c966f007a2c2c37c939a807b001cb3781150152136413d8c11007a078403f832706d633ac23d40b989b2039405c966f197a1b745a98ba316162ed41c4865704f615f44fd8d828173136407285bb164902a60038025117649440549131007b136407288ab000e005c01280513002560c00380170012009445e802f176a014426c80e52dde30eca5d8f4101f500be00380170012009445e805110da136407f88410e2600bc33d803d01f613242c080c30fee0454ac1913116a6299cb778c3b30020114a5d85d915e227e4652863b134a26a44be80b9070a0df44ab8c050ab60624398842101b723e44c540c3805e02a601288bb134d00be3898007002e002401288bd00a221b426c80ff0c2a2104017910f22ee59bc29186dd00c616ec3378b5301922e8c0cf980129160e2407d84030bb251dc31d8999133e0ecc1db89531a52156c80c843f094e1082031c00722ee443c02880170012185442084d901ca52f407d858100c62d345cf8d5318de1afc58f80b504f6374404acde30509018e26c80e501f6160400391771156005ca5e966f00a21c2c36e910f0a4621b407f80090c2a02245238b4f1aa202a44e589d3012a241c03140a98bb219542c0884110da1a2cba28095133230dc26e80b5017202f4538817f1ba22984b5282731ea502562ec865518a6268c4a989f926c64c9c564855b077e04aa044c4d901ca03ec2c0800722ee22ac887852300a221041c494771332267c4d18919011203ec00b800916ea31cc8e696a501a2163c13d8f9881130e240039177004a005c0048841112a420c0d1858f163100be00380170012014401288bd1616)) (q (ReplayFast.packedGroup 6 0x74142818f0336065c6de8345055603440718fc300fa40b422b80a4829715246488a45003e00c452a8e57297a214c45d95d104f6215407c81550c161fe4142818f068a36f2079c0150c2a03cc1828afa81e703cc086c01502b22bea079c4fb0d2e023c00a8615003e00c4296810d01e6319c256837f001222fcc0895d0821b13ec00a861522620434469832b04464e9a086c08f002a44c45a988c3187613ec34b8b4f148e18540048799139e2bec5128a23144e09ec6fe89571c923de498590d3021e42cc367805d074a052c07b82612762604427c832316a2171c3058e5f03760434200414b84a2064c00f8031099e15ec34640f3811e2d4c46184fb0d2e2d3c52382510326007c0188b4d25de052c3a992fd0caa1a9400980f711a60cac267857b02a63fd4941824f22ba1a044d28a1901e60d9c13a800f2e1e0d2a0c9c01f006221ac43286b101ed06461dd84cf1afd06262968537168d061e00980f682fb214c3a2854c82ef604400a416f889a3314053416385261ea20b0c851134e30420aec01502b309ec097874682ab09ec53084012515049e8998126829f1e44252401f803e0052064c6e9185102b6a9e8a69000e2d9c49181c3272d02ae2e481531f95026623190928083133c7a985088043118c22a8738803f053c00f80210e66167cba54021803e0a0c0a7883d0042152452a901500ba0c7cb0e93cb00810086141801f029e20f4010853d194e328c77d926509ee2a749d8809901560dd436181250e1644247a340ab829e007c055964322220cc48a140998cda199c1684021829e007c141883d0132008433686670cd641842f695a5015a13a413440ad803e0a0c0a7883d0cda19ac08c84f90b3e594a04cc547088e3bec42a4021803e00840478013029e02641bf94cc8133007c141883d013219cc3388119063e0a0c98f823c8133007c141814f107a02ac8308099062e578c0cd93590cf1026600f8021011e004c3178453107e52f40398b2d06720a0c0a7883d0ca600243938ec11396284417586850d0605a40d1837b0aea36f427c82c30bad007e056801e80330064800401f803e196c047401f803e3894674961d063e0a0c00c883d0cd657841b84019832e3b8c174949105f2006200fc0c9029e0a0c04c837f11d2007a04cc163019202620a9ccad12ae15ec76e8151904200cc2ad40c982a603dc0648283029e01c4490800910c6353c67483ab214e3844a6680d10a463f0c5b88b7916ee2d1c54683ec8193054c07b814f02a205546a78a55100a0eac5818d37299a4efc00488630af617240e280c915a22bea0aac747029d054e8f6814e82a32014596414f87fa196c047800702c62bf20a1c491161504de13d82ad1bc64a2a030c4f900c20e94350976480af20bc02b4133919a49246718a74825723343c088cd28a904561228964821f127c85e403991ae00e459a87c1248900e646b924b007104360d781a1052e223c9f140ff84f632741a880df1ee103ee19588cd1eda05ac04440f781f62e2a07ac0df0a4103be0db84d481d304dc17440e191da3c5c2b540cd89761c0440740cb91da032c4d085af09721dec326834d1029032e47680cb019a33cc4038eee819b12e447693470ad62034a7340cb91da00bc445927519e5030e190920a81730ca41a440b38eba20ba058c8d923365a0419687cd158102be47290ed18aa20241188d58815309ecae183511ee2057423d40a1a1de23dc2e640118022306c19d4093869a0a7a041c3d30a4101c637b866726ca15241d18d43123a1bdc3338cf900e21de41d18fed085202a2038c6f70cce011c1d18a5d1a8633e4050808319663a7c27c80712559020e37b8667074633e4041842901264404054c0c709f2431c14c40a1a8e60e8c37b866719f2263c1f0847d2e8d024e37b83a31a8606bc52e866719f24e84a1084f915d20f8403a40838dee199c1d18d431fda01c60c9807114922c9a038c6f70cce07ec1d18a5d0dee350c7348c828077016c29c80e0805b58b41464015947e00b4590801500762c7c32a86e300e22cac009801716362c740418b2902a60dcc2bd80930a4614f42a48b192936336471e8b1507764a4c8478045016235fc4d289a9037a086466889571a521c4c6d9855b0aba36c424d84210146036a049c0711cae2caa041c071165600544638f0909222c940388b2b118e005c58e8013163600ec00a802d16422c543858aed1ffe2c62038c03b002a020c59480b709222c94038853d0a9202ca038c071010700ec00a802d164221b44de84fd007600540168b2110da26f40418f771629020e58e803b002a00b4590886d137a2c7c1b98f55147e020c7eb8b18810714dc02288bf107e1b8c32a83bb04a2020c4fc90b70f5a272c4df892f12fa1a2c6d88e8301420dec51289db19ce23dc89991bb02aa15d486180f480772bdc0498b2b015e2ca400a803b117e47b458e403b840200b400a80af0126292458a803b163214bc5958b2916423e046ee80fb163a151c2f28dd5249a095c36c810f24b900ee00a802d0186039c29e80b915ee30fc0578b290dfe2c9408a8093149207442ba8b152a722cac1b98b2123da00ec58e93b10151030e0498b2b005a2c8405c86ff164a02bc5948115002a292458a86e9164610e48bb94988173329c00a4093802a00b4023801701722c5438185490746) (q (ReplayFast.packedGroup 6 0x2d94042808f01e63982012c017001a00940478305162d009600b8fab1122010c1f381c316ce2d7c525872500f2007c018802501ee4a744ba89c313821d4c3ad87591cfa32b47bd884f12de1bc4a214025802e3eac02183e703862d9c5af8a4b0e4a01e400f8031004a28945118a27145239f46568e491c8626e4015807316b61534312885502e61b74022849b1f1223da015c01716be003402181f306f22d92012c0e5002e3eac02183e703862d9c5af8079001a064c01281f3014a2d943a186f1002a01bc9cb827b03e227c423b94ac804b224400b800d00860f9c0c980731f4e15344508e110622005200bc015001a23ac0b0802b001a09ec05b800722ee2d6c00b8009221e59bc02180e516c604dc07b8025198a289467586ff1c6e2d9a015c00d04f645dc04a400d8056003408780b6801b019c015800d008602b400480fb023a237c07b8b0b134e2c0c57e85c90aee038c4e1899d1b3e2c1207dc02b02bd02b600a88d300260034428832b134e1b748f4824f015a023c07980fa815b019c015807900860f9c0c9886d0159019e015849102bd00ae0068d4f23da0054585802b00ce003458188c31182023c07d86a4805700346a78b0b23da2c0c015804307ce34dc033800d0942040c08e93df11be062457b80fb1f0604cc3128171021a0c5c1c0807b03924c7cc0782ae821b010c9ef800900560294451810d144d04ce052802b00862714086ce49257236ea081c0670056010c1f3801f0062023c43a80730d4a004c07b857b031242b40ed40fb98f20cac0998bf10d9203ea033c53d00ce324404740f3870e04ca033c53d1cae00ac436800d0a7a386c8bb801f00620024a66819880570034853800d00ce2c0c57f800d008603cc45d88df011e234c00480151c22148c4748b0b1bd21284584802b01ee081c94d40f3934e0032043c133011d00360439131010e382c00680e5010e047400980f3297a023c00f80310a8e5474ae840f39fae0392043c00d003e03cc0868103010e03e40a183990ac2097a0a1c00d00260474628410d801a039402183e7033a1cb2081c00d0026047404780090086050c581402b803e179c0158337102503ce00680f301ca010c1f3819d0e1632a2079cb03001a004c02183e70c2a54ac00680e500860f9c29e80870bda1c2a043c00d194e0392006c00d15fa059435288d3010e4f7c081408782ca1a9407980870c2a023c086818102fa00520c0c08711862c2a086c0f7010e023c2bd80f30c2a01cc02181650d4a0054086817d895a5b5a0b2c16500860f9c04386151122124407993df2a55059607992631122021c30a801f0062023c45f8165226257420b2c0870086050e5838b0b1bba2bfa086cb0715fe3f7458540f3960e03dc043853d1922023c2bd88531176382c64780090b92010c0c98847152a2c2a043c00d160647b457e400d800e02dc581800d01e6001c047849100860f9c043400d800e023c07988df09b20034081c6b3002903ce07b85770086064c00485c9032a001c0a1808e81c72304702404380862bec07980e300862d14003808f023a03dc2488b53016e2d2c46f8c7910a6040c5a78fcf1db61532081c0e300862d14003808f11be214c2918c790dba0c2c05b8b4b09222d4c07980091182047407b921d0aee3b9403c8193003e211c3cc8881144a288c5138a29133a255c7248e4309ba2fa42ad8499129a0d8c220904f1f9a1702079c0e300862d14003808f002a324419588df016e05f42a692db0d65010e0218015074e5b5a021c0e302ca038c0218103030252f400f803101e631e4b22808f021a5742079c103030252f4021800900f2007c018870501e621b405b8f588087346c02141818302353c0214181a7c2057e047810f800e2bf2086c0071355040e2a18c91058a3334079c08f000e0ae2071c19301c603cc7bb85490b2a002408682c5021e47b46488a492ae2329c36e8015020606046c28c9d02be06ec06f975b03d623447f7418184f6011c2a488532b860d149a883cf09020a6462f8c95188a5494ad2415f8a9232440478181194e1b746c28c9d0376037cbad91110b86604499a4103821e005413d854919223ddc8f68a49058a184cab8800914be2eb45cf81ef02060b7c00f803106361524648808f0ea6329c36e81931832057c4f889191432108c51e8f7b149a1e7c49541039eee0b145d68549021e324404791ed14922e7c3a981ef002a09ec65386dd0c2655c40048193003e0b7c60c8a2302be246450c8ff501ee03e4c0885c30205057e65386dd008e152442986850d06068c1bd95111b7a430422d8345081a49e464e410f9eee0b142a4815f078e3142086ca550b2a15247bb8c91078e21a2079c0e3168e14f472b80e3168e14f45238193001247b45a58afb1fae32445a98ca7011e55c436e80f3021a2d3c9778799031e22745128a23144e37f44ab8e4921a6043c0cb80f70af605442bd8957195a064c00f8031147a3dec4278c8109ae157415d8ff91485065e29e82e5018e329c61f8df50bd9063e2e185c903b203da0aad0a702971d1c00a40f381c62d1c0048afb194e211c00a8b4f1f9e1d1a071c0e301e647b45a540f394aa3ddc2a48a451cae214c64888eb0c25038e00a80f309f618540a580f70a923244522801f0062295472b94bd10a622ecae8827b00123ddc0c981550a5a) (ReplayFast.packedGroup 6 0x1c9344197800e3dba0cac007246d064e0039266831f001cb344189800e240a096c00702590606003822a82fb001c8114177800e3cc20b8c007293905be003955c82cb001cabf4161800e55da0afc0072ad10576003957882ab001ca82414f800e58da0a5c0072b59050e00394aa8267001ca76411d800e4e3a087c0072a4d04360038cc68207001c53e40fb800e2e6207cc00714d503ce003854e81d3001c5db40e7800e2ef2072c00711dd038e0038b54816f001c2a940ad800e2dea052c0070aa9027e0038b68812b001c586408f800e1c3a043c007174901ce003871080df001c3844067800e1c32021c007179900c67c384cf013e027449e89410ab900ae00387b32f3500960038bae8043001c2a8401f800e2c9a009c007002603dc5bd84cf153e00545e18f7f0ab5006e25a840e80330a0c19a82ab066a0a0c009801901d20b8200cc019066a0a0c009801b04a6400200dc23d0406016400d40198506004c19a8018802b001c00a80f710ba2f0a00bc0f113d90056009800d10b21a92006c0071785002678a880e800f0034003815d002a002407b4015802e023c0158014802f008400f8b9f00622dd400b8bad000e47b45c98043104a15ec7e48ff4803f00840188b75099e001c8f68b93008614ac00b8bad0942009426c83e7032619ec05b8c3b011e0114412857b230e270c4e08e7d12ae054c80c849b0ab61d0c16e4009804200c45ba8017175a003400391ed1726010c009811d0012023c00f8de917564bfc00a401f8042005c009811d1aee023c003804307ce00240188b75175a00348f68b93003e2e7c69e87531b963bdc3c78db900de4ec403390d10d2a5a5c25e406f800e00349a2962d0e31019e003800d2d96007c9f591228063005c006800700860f9c653803100ce065c38540678042005c0188bad001a001c8f68b930a7a32440478e570012329c36e8ca31176009402180f70af60fb45d59009138232b47fa8b2125fe2e7a018c00d02aa001a012c007001a007c2e18031004a14f46538e57001217240c780f7029603e2012c5c30042001c8f680730722021c0124031800e00348f68021172600c40a54025800e47b403980251f0500c600391ed214e02dc039808e8043005c006800723da010c1f386ad00de1c2c05b808f004201cc29e8c3f1cca0052010c017000e47b40218095172e14dc0068007002e010c1f386ad00de1c2c00f80ad016e47b4448957100ce14f417280c7032e064c018878f014a038c4df8c85210a3cf418b86cf1b0a01741d2904b00424992071c01700860f9c356806f0e16001c01880a501ce02b43d587ad0f1e02dc047800d00ce065c07b91ed012a2e5c2bd8a67003e2244ab8853d05ca031c61f8ff115021884899817111ee1fd4105805f074a49943548021052a092c90b825506a100c600b804307ce1ab4037870b016e023c003800d00ce065c07b91ed012a2e5c2bd8a67015a2244ab888470cf601143748193003e00c444e80ab144a288c5148e7d1bfa32b44aa89571c8612548698ff1150244cc07181bf06321e9435b833d103e20d449340e38af6243c47b84d71546156c0198856812b001c00b804307ce1ab4037870b001a019c0cb80f7016e47b405688912ae2211c04781930f3222745128f610af62a52033c01700860f9c356806f0e1602dc00391ed015a2244ab88847012a023c02286e90326007c0188b79149e2dc43cc84a10a6e019a056c095002e010c1f386ad00de1c2c05b808f0dd2001c8f686a50f12234c72b8ca30a4600540398b7916e234e4111814f16ed025600b804307ce1ab4037870b016e023c374800d000e47b427d852f109601cc04a86a50f1203dc46984cf1b0200544d4804b0656088c60281bb049e171a04ac00d000e47b427d801700860f9c356806f0e1602dc047807310960eec29780450dd2064c4489571015a377453389f912fa0fd41bd80e304ae025451295452e1a3cf418b80e704f60aac35481af08010256021801707ce1ab4037870b016e023c006800723da13ec03986e90129038e021852f008a0eec374800d000e47b427d801707ce1ab4037870b016e023c03980ad1bba299c4fc897d07ea0dec44895711096543c27c8575276226dc0b78014816f001c00688df0616089c44440ad8d5a001c8f68017201e2e5c448884b09f6010c3748193298e01ccae3889c80df003400391ed18f2023c65380732dae1ab4a5e88511176002400b819300de2894b8698111e7901be021806f001a001c8f68c79011e329c03986e90d5a005c04acc0902ee0292037c00723da31e40478ca700e65b5c35694bd10aa148c42888bb0012010c02286e9002e064c00f803116f2293c5b887990942019e44e87c3144a289c5148e7d1c92390c24a90b3128d00ae006800723da0c12012c11d011d005e248808f001a353c8988007002a60441bf4007801a005c0128007011e0c1400a402580860f9c00b872500f2064c00f803114962d7c01284912262319c6a7808f15262d8436e80e516c63bfc07b802b001226ac7cf8847216e029c6a68dfd1b661a2c9b180671422286c6428e4311422a0413140678326007c0188f7b149a20bc45089111452390c899402b804a005c02183e71c1600e42a64025802e2d7c03c800d00860f9c5b380250d4a004c07b8e572dae153436e901b014a))))) (q (q (q (ReplayFast.packedGroup 6 0xe40a1817f8386038c056810f0321022646b883b0cd619b401c808907ba07340bf41ff81f6027c2bb84c900f2009405681c302fa050ca50821b09a2270c6bf930d07760f040ff421b82865284882421381da0a6a0bfc03f056101ae00582b90d49002e005809504f6007a005c2d9001604bc043404f861a260c6f7400b809e035c0748025112209a404f807901361cfc00588bb02aa0ba416d400b809e035c07480250cba001c448816104d2027c03c886101360b6404380fb003e0c7c141821b09f6063c14484c90996002c76b8a25144637f44f0824311062804374821300d605fc27f4243810e06ec158823783ae20f2109c0e9004a3b5c5148e43144627845128dfd0cba001c448816101f21cfc0e88a01042611ac30f85750b120b7c006421390c20f0c4bb897b12c603c46c791330426250a005c09f0996133406b80fb01f217542e987f300162594487928912f228946fe8db514021ba41b4400b813e133407c80fb0ba6132c2ea87f30b8601e410d8283063e08dc0bf800b07ce029428d81d72e5505fe0ef8243254e0b8400682eb0b1226ba005c0e30b86132426584cd0cba218407c82d11402275c4f087211b1e105c4c681d90016045c0bf8ac102320f3c3358f1c85a3170c1d88e212e550a2632e88611f9a24ec4ad85c30b9217542e989e3144a275c94489650f4a090c3748721082e310413385752209086e05681c32e21013e00f80e901f6026c1348079013e00944488161000e086c16c80870e7e0a24448816105b622ec169804e8437197443080f9099217242bb893b10724cb416889b306360c6410d8213222a156c083841d08361fcc492804885a7009413d865d10c20b545128ed705a6070a16ac27b02fa0b4e60f81bc85130094134809f05b2021c0748133012a39943369061037a040c06880ad0386330a134c2d9010e1cfc134800d05260a2404a8e65003d0a2604a810d803e20ec08680d284d309a439f82c5111909a616c8087044e025212ec25d05e5094e29d83a321821c1c54e82270ba20174144409b8136007a105c5c9014d026e4158837106a09cc41882d9010e03a439f8253001a0a4c04a809b0aea0434134809f031e566c0c38e690d4a05540128e33037a288c0e18ed6821b3de430e86cf08b6446c38381bd1cca02de023866b04ae344c74582e5069e02dc207848d07c9026e006827305f604344158835104620c407c8e69004a011c069809f2b3606f404d86cf27de047c17f8e8b17d22a8c06b80c1133209d41ae8a50837b39a416981248137027c07c80ad038603cc04d80e30e0202f625b8608813720ac41b883510461ba4614820b077606f405e809b05aa18ea17dc0fb0b12027c069cf790d9e0e94069410d8a46063c839810c85f3105c13342d586fa1e6a129c2d9010e1cfc04a8c570d4a0c2c4158273106203ec16a82c7111a01dc2ba82270c1a027c0c786cf17d2094c4cc85c91e49033e18f82e12c3a599c1a98ee3019d0bce129805e85d303ec2e484c91f9a22ec77342df91c65d0a0dbc27b036d0b76128822f15810b6e443888504a6268216cc67b0593014c39f82c9054d0b5645d8c5485a32184264857712764cb44d9831906362a6c2ad42cd8b163be20dbc5c3038620f4b38867101ba06da164c095058f238c62a42c586160252161c26729ba03da080c101112d0ae60e4801e8023004400f42a9812a1cfc62b42a3877e0e0c31d4291954e235c14841c986560722076c33b0f9a044c07641c9839209ac15082a3054f03a40738741010d0a8e4648cb0854339a404a41c9865609ac0e4866700a50a6e089913911724d5c3c68ac0839302541358d8503920a6c3dc88b904f60a7c369931d05550a7e3798052853739a4a9e429381d21d0c073426b84d60252008c8c900220a461ee8b34851b1efc55341fb8ce6071c0fd422b8a6e08aa055c8bf015507f641d81fc851717c416642898aae16f2143c5570b7d0a062ab85b884d3155c2db40f78ae203da133c56901ed09962b680f68233046407b4261886203da12fc59f01ed09762d380f68223044407b4117822e03da12cc5a101ed095621580f684a7169407b42518bfe03da127c5ef01ed092e2f580f6848b17a407b423d8b3a03da11dc59901ed08d62cb80f6846310d407b422f8bf603da108c42701ed077621b80f6810b10bc07b404d8dca1d0c461886d0f22005425087ed13e227847a68033010a061c352823b0d5a05844f78c85113a175476880f90c72013410881dd272d08ae378835e845309ec837420d90061df203dc07b04190896423822e84472124465422190ba4a0a10ec423149902ae42e80aa84330bb413340898656022210bc4cf0985082e42586be8413219454142078e9237da100c5451265054e42e815280c3089c03041ff888a3ba20b6c84302d902fe42480be8047008c1a54081908e0202014c02914e107f6333885e83eb00a453141f38cea07d20e0c6fb038107c63dd91bc83df235c3bf41eb8a8a3d8a0f1c5771b3d06e646181b882a320740a841e18b6644b20edc56f01ed07662b980f683af19ac33680dc83a3039c01286e70311073e43288a0800f001c83c41cb800e50aa0e2c0070789070e0038a9e837f001c3214141800e05020dbc0071c55012600380488343001c81f419f800e24520cec007239d066e00391a08333) (ReplayFast.packedGroup 6 0x16c410d41ff8e7e29ea0d9c1b1012904aeacd809481c34c7c070411baeb60252084c47b01290386b6482aa81970ec41dc85190a7e038a045c05d00b20a1a035c6ef1d05014ec0586a88063199c3798562805f00bc04f800b006216ac029801f0b5a16a410d4031805e027c141800b003e1cfc018806b064e570c1a183470966046ca9a805309120eb4101406b801600bc04f873f243e002c018817911da00bc04f828324a61cfc029814700d614e428c864720e212cc1ef406b80d6002c018817911da022c9918ac0811701ac39f800b00a600c40bc8147005e027c00f807f012a36f4745980b035e0fc4157406b81d21cfc0058053006205e40a38025005e027c14188ed24a6038c00f834d0116191c40c95350a4614e436e80ad00d60a3424486a5042e099a045c73f0016014c0188179028e23b4017809f0506494c259864500d641c41ef8518806300bc04f8283001623b400f873f0c9a192c07084b30a72014c03588ed0c9a12ccae184b906ae09b4101402f8506002c476801f005e00c415c864c8063022c39f800b11da00bc4458053003e05ec0bc8147058a0cac19395c3068e2b8425995350912025413d8297225e1b3a017c00b0512022c00588ed003e1cfc0298031005e1bcc54395c303fd00c6029801501160a0c005801f0e7e00c407180cb012a09ec14b81af0379032e0748025015a149c08480cb0dba04ac3ff8aad06561a9410b823b047a086a095c8ed154e444c3528217023f08ec11e805e821323b425c84b30c82570c1ab826f10021ba402f8aa7047a085c35240cb804a02b41dd8527098e050c074865d0aea136403c88ed1032203c136878f0dd21ae475189d713ba09cc643893f1b86142c1bd80d10d56602c065828d0d4a0b4410b823c8197570c1584031804a014c04584d90506002c476801f01d21cfc25d8701019a011c06580ad0286052c095863f0062570c1aa40318f1e1cfc25d865d001a1d3c3a880150aea136403c80f908ce0a3424686a5040a0b441bd811f047a370c551882f0bb226642738c851346254c4538b410062445448d81088257104c246929681971c0447684bb103209b402380cd03de14fc5a1408b8016007c39f80cb0eea014c045812b028b0c1c04a412b89b204ac0a2877503663c1404a41b38d260b1418f8e65062904ae0f788ed05aa0aa2045c00b0eea014c39f86670115032e00f80cb09b20a0c00588ed0e7e04ac14f82d300c6199c2b1832902f2037c3268c9d1d62283425c81b3224d0b4e14f800b11da007c39f81ef05a60b56193834115c10b4e39f800b003e0b1626c82a8853f04ac06584d90506002c00f873f0de60a7cae182a991da025401e8f051b0a05fcc05429f91da01fc259864d06862b640ebc1d71cca0252095c2c500a5032e26c8283001623b439f806b096604ac15481770c9a014c1a1834d134233dc065966509121192095c73f00160a0c035807d0256007c14686a5015a05140178025000e0b4414f877500a50b4625988ed1e5e203c137848d00be08ec22f85d9040a038c37492a8853f1b7438080e321b608ec121d3ef012900be00584b311da1cfc3dd802f053e203a095c0e9034219740a38024811705143799017011656fa035c0ad0256131c035412b815a0a0c00588ed003e03a404f81ef0d4a04ac04a830b007a4fbc0298051033216a488d83a501c6193401281790dd213e410b951f04c904ae00593cb0b5204aa035c01f001607bc26c80ad0506007c005873f0d4a0254185803d27de014c006806b0552052c12142a991da19340bb834d138d090e35288ed01d208ec22f85d90cfe090c67a880f04da1f6a141c00b0506014c144c8e101290a0e00582830dba1c0437980250512007c476873f05520ae40bf42a9803e0a0c36e87010de6009414483270537361404a428981d2038c005880b029a1a94056829b15820a24125429b8512093a141c01f0e7e002c47682a905060a6c560826d10320ae601e8094855312cc247880e853703a401288ed0bf2093c2fa8d3b0d4a02b406681ca8513066410b42838cce2a1c438816b04d3327404a42438dba1bcc38080251fa6038a101c2030486570a101c2031582090e259927504371b3c04a420391da07fe0bc83548397038c0cc81918dd2085a0bfc26d04b620520a3c6f3150d04ae005801f0e7e0b7c0298095063e23b417a888f06a606c40d7826d04061a9a090d4fd2ed6347a086c4b30496193204dc4bb138d01ae149800b11da2cb407480f90e7e1e3c00386f3150e2044407814704de12e451b805f023e2a8a005c00b0d4a01ac14982a90019019626488670ab6445420e838f02420192035c0e900d6009432e800b0d4a061c433809b05b2021c07d87dd021a01e404f84c90aee04ac43689d10072268405681c3028652840ff821b087a13440bf88c507ce1e9c516412b80161a9408680e905b2026c035812b010e061c012865d10ce1c0407d8187013e15dc2648079031e011c01c80ad0386050c10d80f314b235fa095c0e900161a940c3810d00f2026c03580250cba219c071812b0e2a1ba48738039015904ae07181cb0049043616c800b0d4a01ac01280870e7e04ac0c88033012a0434a4480e3039700e40c380fb015a004c2bf92928323002c35281cb05b2021c074806b004a19740c3886701361cfc00f80892912)) (q (ReplayFast.packedGroup 6 0x9540ed4321812a09ec02c83092c5242e2054c80701510c7604a827b1ef21b3c3bc83a50e0e06f2069c09504f63de4367825f01a50ac62e1817681df02542a280ee805f069c8e4802f23cd05fe04a817f04cf025429f8b3b2eb60ac20bfc2a904cd026647680950a72493459d80992b860c9c2f88d2b2b7a03ac2d481ab2a21026604a803d0a7249346c2834900ba0264075817f02990c6e12f912c841715ec1054213812a09ec7db8ced00ea37420fbd3cb042607dc03442af84761db415742179dba04ec2c08b5e822f045c10b8ac0862b178c18d81ce85f3160409d8a1112a607b2109c2132ca50b561e58f1c827f1ef4a0340218de6199c3de9407265e1cbc0108ac107ae122ca0286470c9e203c09f8778854f1d94106411582f223b425d85f50a7e193a040c6e90cba0a9c4eb8a2301020452153ccad13c204ec08c857505f105ce47682452e7e05cc11e877884cf091410b826715ea077429080df277603720b9c8ed048a5cfc04d826f023d04569448ed7022a36d2034c31f1ba5015e034817300ae188a00ac01505a9000600a80008533005414c408b802a0a9a008c01101150a3600a828c82cf00540b34313802a344201ac01100690a1e00882868027004400940fd802a03f205fc015017d050600881408623005470b4169802a05a2187c0151da1088e00a8222833f00440cf430d802a4cb20cdc0110335091e00a8246861700548eb4305802a186a181c0150c710c0600a91d485f7005475f42f3802a4412174c01514690b9600a939685c70054528417d802a05f216fc0152e2d0b760088e6682e300440b8416f802205ba0b2c01102c9057e008815e82ab00440aa4133802204ca08ec01102390b6e00a915c85a700549464055802a0152163c01514f10a2600a89da8503005488a4261802a395212ec0110f15096600a8cc8847f005449b4233802a24ea116c0151271089e00a895a841b005444e41ed802a15720dfc0150e3d06de00a855a835f00542af418d802a229a0b1c0151141039600880e4801b0044006414f802a30d209ec01510f104ee00a88728253005438e4119802a1c6a088c01510f502ce3af80b28187018417181ed01860b7411881d8818f14e415840af8a8a1bec25d80af018e4e14119822d102e1ef40bc813c81ff17cc73d4017802a268c64284cf0bb231b45628223048e005a063c8ed0df602bc25d907b270902be37d85452476011c3de81c11d8601b61368ac080c3044478a8118805309140944015802a00460148095037e058400f827b025e025401481bf003e567413d8161031a01840148011012a06fc00f874b02c20c44185814f00da098400881c50052021c04a81bf003e1d2c0d186a501ce209c00580e900ee04ec451406d805202540df801f036e0582030c095003e02bc3a54011812a39bc00f809500da00a40b08011028500a600f8029012a0184472959d205e1d2a030c2890053007c030809504f6031c4718029047e0b1c30684630501031e18588e31ef22aba036c74b04f60b1c10682d280c30184074800b012a06fc352814f018e1d2c0d780e71cd206f401281c30dce220c0ea96fc80c30254063874b036206bc13d830b0cd201b4030825d1a66089a063c0c7037e0252063c087038a03ec073814f0d4a0254185874b0346031c03b800b01d2068409d903d1ce602b418b80ff02c6361209dca25144635344f0868500661162063c6a5012a09ec3a58e7705b6035c43281a32b3a0c2c0a78087038a039c13080250f32031c056813b026e3edc67540c78caa02d418580fb09f6173c44e8a251a9a26746628dfd26c6434c985932704b2031c08180232399096627d80792942027c62690d51a9506fe18581be8083218c2ec8040849b05e41948358844f0c2c3b5866900da4ddc306845505010786ae180e080c3089c18580611119058e1269218818f0c2c0638259182504ee3a5959d02760784a92816284c309ec13095c301524c7c90c42618cde39dc97d8261247d0b6e18f92a6831b063441e42d983ba076216ac5d9239a471c45342d383f648fa032c5770992138430a80f9015a070c8c3806505a3161c7f242c58cae1d340d4868480534f74a3e825c80030e0c01488f91486160c0009114858309542324117822e093c13242af896a0e84157415790c61774238855a822b055c08a42b1848a1462157c08508c9084e088805e8227093c5604017802e1eba062c213022603b406288b907b2510429041198232045c3db42979a6e038c073808701d203ec0e1829684ff199c6994261a1ee09fa102c2610409018624180608557001c6e78024850b071c1424299906e0b042ae41ad90ce1c4c00580f90e3606b438e42418462099a112c00b01d2038c043809f025a44840b64167801603a43528161004a001c76b865d2a062a64112871b0c721754120836702cd042e02f82990042042a154c23b023e4fbc137876912da0d6a153c58122890466088829f1ed6046214fc1dd0cea1cd214bc8c11c990a0e33787c505050a3624b879f1c5202fa01ac00d01c6039c07d811d0386043c250857b02a600d206dc0db11f90a0e118873484e7199c6934217846208161258266840714ec86083d31cf6011c206845b090212fa0ffc235231900be47c8994801700bc0058293001a07fc0178293001a0a9c00f800b0b5e) (q (ReplayFast.packedGroup 6 0x11404f807f004a021c32a816f0d4a05843ee806301d2002c00386e3018e02b40a584c701b6178c2f0803d13ae288c9b18db5261608243f9896304ee05f413089e32d5630c2063c00d01f2021c371809f0c2a19540b78267048a038c0968195262605b406583b51396274c62989df130a434c618901905c6247a031c2b9017a23b41138f1502fe018c02f80ee808b042c03f86a5003e003406b80c7015a021c0b78025022a06640718d35008a084c074800b000e0aaca8c89d713ba30144f08985060630c40f3873111fa258c513820882cf077c181407f80fe042e090801e80ff007c00680f901ae055407d8025010e19540b786a502c2042c04f8589059601fc05694a10386131c51980a7046609647858247133a09dc13a82cd120901fe0068025010e1b8c07d810b013e16240aa816f09f6063c03f80e902d2285c50c8a111bfa279464293a502cd01fe08f807f0382570c084836b03b101fe3da807e8217003401280870dc6047c0aa86a502c2084c07480070356275c511849d1b25021602e81b303d50186042810b022e01841738084847b069c26b822c846306ac51140b381662442090c0f700d239dc0fe409582420252114c2530129089e1548094837b06f404a402d805a0252049c093012908464548094840b0bdc04a42019d160252025c04b012907f66de80948183030404a407580ea02520f5d28101290786114809483b7407c04a4197832e02520eccceb0129074e0fe8094835711dc04a419d8eaa02520c5d511012905de17f8094829b49f404a41499ef2025209ccdb9012904966788094823f09ec04a4119853a025208bc27d0129042e17e809481ef0bd404a40dda7f60252042c11f012a09f403080f7022e02140c540c3812a0bd413e80c2811308040a44053812a012c195827b1ef21b3c3bc911b074a02240294059812a1b3c9f78059047a3a2c3e8810b018101ce04a81130be209ec03c802900e605dc0e981fb02d203742ba8204815f0a2c089407d812a04fc057807d065211ec1a4803f07260f348ff4031812a09ec04c811300fa1eec1ed85f10062379c67581d28227025413d81e081df1edc78a8814807b3344601803c81b719544cd83c1077e00f44d289d7144614246c98d03031900f666889e1044e1a0c08c827704ea036a00ec095007a151400e93850b520c1c1a495111d16570c0d584ef11aa01d200ec09511da494c077801d1eb607ac9f795251d15017e04a80bd04f623b4136826f0226047c02f819d00c60d34560821125ee076a08ac095046a151407784f109ea0e7ca9241138496044a008c095008e026429f81152eb63d7c092801108be4fbc143845d0779049604a853f022a5d6c0238f5f11da5cfc695814d2b860dac1a483930249031e12288ed0a7208d4063973f1a563434278407f80fe08bc11881d904820b7409c8f152321070604a96c908f505de04a827b00e6070207ac3d304a203d20acc159012901ee04a88d900f5020e041832906a9036606c81768107025437986670d464fbc6b3839b069e1eec04187bc849f025413d8d27054a03820c9c193012901ee195804b00f63c4210bc58504ad074e04a827b055a32742908329208505de04a827b007a05dc127824b1301036604a824511da09ec01e864d02f21ef406c80e10692084493040d9a84a03620e0c0950cde07ec1528c9d01c203743e28c2482d7025413d9439107902e604a827b0506570c23d8d85263e03848f281c7158200fc0b582d8815f1bec3de8a871d860974136826f00be2b0423084a880c723b40bc824f0339008604a88ed015e018c333802112ce02e2079c7b92361013e04a813f009e03cc0b48b2d0aea085c02381c108f647944e48264827f025437d827b03f619bc0e981f1027e0f34041c03f08f5013e04a86fb04f607ec1e98989009e2cb410b8ceb010608bc23d404f812a199c139804e84bf09c404a4149812a236413d832b009633c41908229029223cc36782d7049a602c1d0935900fe096c1f29759116d080604a88d906421b3c05bc05d040102a612f80b70151097e04a88d70656012c678829101be0fcc95b425785de04420bdc09511ae09ec195804b0376147ca81878f154e0a443fc4135812a1d8c334829f2c5d043604a82af27de1b3c745823d026a0992066c09504f63de4367805d0cd21db410080cc8217042c0ee82c282170b7c2e18264819b02540479258813702541d2825f09f2095c2788cf90e0e1024160807480b7025402d805902f60c240854037812a00f438080470136016c184803706920e5cae183c9081d026e04a80470e0200f447687790d9e033404d83a104da103c2808b3880db0254476827b007a3de43bc86cf074a16a438384f908ca095c03a84250d52570c14a835506a605e403640b7812a09ec7bc86cf074a1de4a4484b7016d006e00d80bd812a23b402d817b047a0d2408695c28037025402382550e0200f447687790d9e026c066823b074209b400d8465090a1f6a054c70101e6011c05e8095008e1c049f786cf006e19ac1cb841525aa02a43514255a5fe02520f9c0950cd214fc59d8047024a5d6c1cb82d50a3210340f9842d2eb218dcae1975c846f025413d83210d9e01746c28c9d01be3dc48d64137812a09ec11b813683630254122803d026e3c14acd81250362047c93a86cf2602) (ReplayFast.packedGroup 6 0x5740e194a1098e0ba405382c7134a27044ce82470446428c90182d107d203f200bc007002a1bcc333824f003d005600f8007005a00340088079002e027c0118581005e038c0158a17022226cc09680150992021c0038891026600c4056815d0bb2149c31d81ed036e431437783b3024626644cf89a3123234a404e8687004e10fc80c402f802a047c00386fb01e607ec0aa804700f9005600680170022027c011858100f2001c09d8a170056038c00a802d81e61a92015c99d005603a46a68017010e00440b6809e802b00344488011013e160403c813b1422321450b8cc5000e047c0cb8cef016a00b4056815d0db600540e983b10f1e3d92016c0070226074c0f8402b801a004404f80230b0201e4003813f025a065c8624017801a001c008809f0046160426480790e7e0b240e487b1027e1a94071812d002e22ec0998031057202b40ae880f222617642938dc30c7626641d889a312a6379c90291cd036e034420b8ce90b45005e0068011000e0b2409f812d01c6072435280870e92027c011858100f21ab43ee802b015a05742938dc3002e2662015c00d01f2004400382c9027e04b407181c90d4a021c3ae875f0e92027c0118581099201e4018811301f6119c0f185c90a6226644cf899d0512254c6948987036e10841b3806a8047007c0088079000e008c47680bd00620ae4056828500be011c12680ef00fa08942ba80d8804700340c386a5010e004404f8079000e03ec0aa85890046038c09685310dde081c07480b90e7e4e6450b8d4d133a376a011c00d0022027c07d8589030e055403c8007009e285c50d818f1c86008c05681c302ba368a011c11f000e1bec0fd8011022603d49db822f03b2504200ec075010e05bc27c938706f6017479f81b51232046450c82eb0281004600f8159000d002600685811ae63d12003c007003a007c00480232942001c0c380ad099e070c0088025005603a432e80a90096038c0dd80c88047001c00480230022014c00f40238c165bca008c007002200760f7801e8037006400f4011803e009404386e30012070c0568143000e00ac0748187024a05ec068810313ba24fc7c340098072001e00d809f00221a94012802301d20074056802f001a004435280230016058400380ab01f600b4004402f81c6149c0c8402d806e007a00ec009003604dc00f401b801a00b400880090d4a0584012801b003a02b4074800b015603ec02881ca805b1a94003801d801219a43b1948900221a940b08025003600b40aa801c805b01b400f401d801a03e405685d9099e038c07d810f0af64e044d28cc512ae0544105401b80120c7400f4011803a006c3528161004a00b401780e90016004402281328023197407b8011008a03ea017c01b01ba0022016c01b00121a9406e800680371a94012802d01d2001c32e801d005e006c099402f803a009401680e90cba1a94003800b01ae058401780fb0037007c01e80ad013e131c0048025017a006c15c821b01c608ec37482b124d900b6352802d00820184099404180821e3c01680090cd200f43528161004a015c030c063003d015e07c800d015a027c263807901f652840e18589139e029c1638cc50e02562c0714041826a0022016c0090ec619a409c802d073a07741089376807b1a940208133008a002435280410266007401e4041801a007403c80090d4a05840128041056603dc06180e90016001c32e801101f609140b9808101c500460068117013e01e42c493992256286418b89e500220b82020c01d00121a940b0802501ae008c074800b000e00bc07d803d8362007a017c0f9001a197404f80790b124e648958a19142227946428129061e07a415f891b128a0b6a011c00904aa007a00ec00901a6007a008c1df0251002602b88ed0022002400f80f7063e01a4a1d835306aa39dca7e8092802300f406b80090022003435280ad0bb2009404386e3013e13242c0865502de05840a582a3005e266c1e08061003a08fc0208c0521a6008a030c31926c637fc0c6402f801a03e401280ad0d4a17640b0808702de160415184c90caa1eac3d6801d02fa08b402082f31366272c06a838b05021a2c080401d801a17642c0827704ea008c02491cd020a26944ab8280802300f400480d700ae058400f800d01f2009404386e3013e13242c086150caa05bc3ee801101c604b40ca801d231243145078277133e1d74694802e803b027c07181950615002602b803d0d4a018405684cf0bb2007c01280870dc6011c05688ed0caa047c15c8149003a038c033926d0f1e0024003406180ae026400f4057821600f43ee801f0d4a03ec0aa802502c2003407c80870dc6035c2e4857b0caa05bc03080ab041a0ebc3af875d144a288c51482eb05de35346fe89571c8607f4427936321a61ad40d184d702ae420c1f5805680c303e400680d70b9215ec043816f0f561eb4030875f0eba015c29b807f039e288c5148cad1c86049c640407f81f20034131821902ea0c42030c00d01f21eb43d580870dc617242bd865502de3b740a98a171422288c6a689531e16058c6268299047a243a02bc00d01f2021c0b7875f0eba01845118a29195a390c7bd80570165018600680f90eba1d7c785816301fa08741318a1b02ea432a01ec07f007a011600f806101ee045c47680ce807b007c07c800d01ae)))) (q (q (ReplayFast.packedGroup 6 0x27c2c08169142e3534043808d0342022c0c280550706361c0718a1b1c861e5c3ca801b001a00740048025013e160406b82770006012407d81970b961c8a014c017003a0024008800d004a0684043802b01fe0dec07d857b00a9003e004801d004600540068011001600943cb8795010e05bc0148a1714363534721802f1e7e003c1bd802d002e0074003800900460034012801101f220a4043816f003e006403d80d701f6070c0818579058a15ec0fc402f800e0712007c009003a008c00a800d0022002c0128029142e35343cb8795010e05bc79f837b001e00b601580e3016208ac07d400f998a007c00e800700120094056832b04d201ec06880fb0206003a015c01d0012001c07f8202805300440068025010e3fd407d800901620072013c07b003d00960c3801d803e0024012827f00390096090801d80120a8400b802301f20024003800b001a004406b801d004e0684043816f0d4a01dc0b28113004a119c04f84c90b024d5450b8a19142235344f28a2b1b0e04a416985df0b92079c0f28419151203c41778997038a128c17d4027800e005c0068023002206840b786a500ee0594056815d1be2133c9ec40258012001c005800d002205bc057816b01f6038c69b8ad0803b00741508008803b005c06b816f0342007404f8025000e005c008800d01f2008c00586a500ee0594056815d098e4f6405f8315232e028450b8a190466279415f8128804b001c004800d0022008c04f808702ca044c11783db0a32009407180a51b0e246450c8072804b005c004800701f20044011800d022608bc1ed85190a46021c352807702ca00a407d81c5041e06e42c48e152265007606b8017002203e4004800d000e008c00581a1010e05bc08f86a500ee059401280ad02ba009c0718d37052e0a340d5823513e2288c1428fbf232e246c10c89630c9200741ae841e804f001c0088023001a00940568087023e0594352811501f60714118903c804b005c00480070022008c0068087023e1a9403b8165015e044c07d822f1cf6038c69b84a1221606ac4f84023802e03a2005c0170015008600486d3280e0f441e6803f0211005e004826b003d00563568009803e003400380110012005c0748015004a0494195804b01a20084071804d01f62364047814d039a096c45b85c30be64d840564021800e005400480890022001c006802500120054373804b0376005c149818701f604740108143038606240a989d68043075c0924009803e0044003800d002a061c00480ad099e050c021816f004a005c07487910cba0a4c00c804b01ae06ec0c489d7195a27847ec821704ee09d40d64009801a0044003804302de009400b80e90f220a4c00a81870042038c56880fb11b217cc0048539007603ac0a2801f000e236419581e106a5008600f8015024a037c08d8f0f002200340038043010e05bc012801701d21e4432e8293002a061c07d811d0af60b94182849306f60602004c0070086021c0b7801701d200540c3809f025a06540044017803e09540088007001a03e400a818712c203ec2bd832b024a067c012816f010e010c36087531fea19545088a1b00aa254c721837b00de06a40d38017028602b400984cf062611041b082db1486028c13c4017800e003400881870af6067c06f80470f3a22e42e185170a26402420880e2802b007c00680070022005c0748293002a038c01286a50f32059401180ad25ae00844eb80d713c203dc0b380688047001c0af8015011e05340de4021800e003400880f905261b9407482cf0cba0eec96b828f21ea275c01982b4802f007c003825502bd005600f8011001a001c0108015004a1a943cc815f02ca058400b8293004601e404f858126aa44ac50b83171bfa0a6c0dd81d08047047c0a480b70435005e003800d0022008400a80250d4a1e640af816502c2033403c809f0dce160401180ad0bb231b415383af144a288c3ad87591bfa255c86980168047001c066812b03e5008600f80070046057c00a81ff004203dc0bb8085012a0802010c007001a03e4008815f002a07fc09586a5004e008c0748165004a1b9c167865d013e058401080ad098e01e430a83e70f32035c9ec87290602016418a80f1056a10f44cb89f1012d008e003815f002a007c00382af03fe043410d818b00460c84023869d040a18cc31b8414804f001c006815f002a07fc39f8293055e007c011c2430cd2080410d818b03ee04acb4281dd01810086133801e802b001c008800d01f20094352879902be05940b080fb002a17242bd80ab041a1cfc3a1875b0eb228945118a29198a37f44ab8e4302a21b9c1d790d3002e027c11480ad0206133c630930b06262a040db809d14ed005e00880f902a21e64264828102460bc415b8a430576197c1864015803e0044003800d01f2039407d815f004a1a943cc816502c20c8410d801500f2027c2c48017015a070ca50819b014e0bac4ce977d0401005e0038011001a03ec04f858900f208dc12a8317052647f200ac00d000e00440af80fb004a1a943cc816501360c6c373873f0eda02b40e18a2101d20754441401181ce001e00f8017004623b400380150de6004408f80210572076c02d8779028e05e40414023800e008c079801e804703e40068011013e03ec2c48007002a1bcc33380790fba1a940aa8017015a) (ReplayFast.packedGroup 4 0x160426486f70cce001409883d303261f3c36b809106f645946a14003803e002400086670dee1e3c9a981c70041000600f8007003a002c00480250002000c03d80348003001c0e28017003a006c00b80110046002c006802501f2003c043816f0056027c2c0816914322794169841b142e35340468e492d7208540a78239030628444a981a100aa0e0c1728445143a000c05684cf01ae0004515802f011500ae00f8007003a0024005800d004a000c05684cf02de0cac134807b050a067407d81c3072a2ae420b82208007002c0068011004a002400e8007001e05bc00180e31a6e00a65688019816203ea001c007038a005c00e801b002e0034012800b0046007400480f9010e05bc014809f0b0205a400781a11422132406b8a2b0032000c07d40198046003407c8011004a172c107400f800e07140088017003a008c005800d004a03e4007809f010e05bc2c08169142e353450e84c90f2e1e540d08d7d00aa02341c1802b105600b4056801f0032035c16281a714860be4017c5030bb602ec488402d803e0024062801c8057008c008800b001a005c00e8025010e003c04f81a10b0201540b78169142e35340468d7d1422254c3cb808b005602b400d800181f200940c280d704ee06a4000402b804a00340118017003a002c008816f001e)) (q (ReplayFast.packedGroup 3 0x7c00e825f0001003e00f8023004a004400680150012007400187970f2a038c08f80ed045603ec14580e0800b00340128009003a15ec00c4003801200040018117025d000e06b8017000e002400e80f900460044012800d0016000c00280ad000201c403c809f0b02390450d8e431422254c50b899d143a13241f3867b016203ec0b8818f0386004c986831305a201943f3841d0fd6041c0fa82ed034a087a001c01f001a005c00e800700120094011801100060014000807100f2027c2c08e411436390c50889531432392450b899d0cf642cc03d80fb02e2063c0324005804a00740118011001a00240008071013e) (q (ReplayFast.packedGroup 2 0xd2000c009003a0044005800301c60014000881f104200cc006897f138227c4058800f1b7603ea007c023001200740088015004a1e5c3ca8003000a13ec07180b101f6128480482490b96056a006c00d004a008c0058cad12ae278409e81af057a06fa000c02500120074005800d0022000c0718029001e) (ReplayFast.packedGroup 1 0xf8009000e000403d801c80030004003811c8003005c00e800300360002001c01100061bc40714001803a001c004800b004a000c06b8001004e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477974 : (runProg 6 (evenMask 217) (s2477974,get4 s2477974 0) p2477974).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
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
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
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
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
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
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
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
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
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
  intro h12 h20 h28 h96 h105 h122 h123 h125
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u76 := (R u12 Z527 12)
  have u84 := (R u20 Z951 20)
  have u92 := (R u28 Z1375 28)
  have u27 := (R u28 (R u20 (R u12 Z1383 12) 20) 28)
  have u26 := (R u28 (R u20 (R u12 Z1389 12) 20) 28)
  have u32 := (R u28 (R u20 (R u12 Z1392 12) 20) 28)
  have u60 := (R u28 (R u20 (R u12 Z1395 12) 20) 28)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2477974 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z2895,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1051 u69 69),Z3839,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1831,Z2422⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3200,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u121 Z1252 121),(R Z3948 u26 26),(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u71 Z1993 71),Z2561⟩,⟨⟨Z590,Z3331,Z590,Z590⟩,⟨Z1514,(R Z4054 u26 26),Z1514,Z1514⟩,Z2188,Z2685⟩,⟨⟨(R u1 Z795 1),Z3654,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1698,Z4132,Z1698,Z1698⟩,Z2335,Z2797⟩⟩,⟨⟨⟨Z35,(R u57 Z2917 57),Z35,Z35⟩,⟨(R u70 Z1086 70),Z3881,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1875 u5 5),Z2458⟩,⟨⟨(R u1 Z383 1),Z3234,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1359,Z3966,Z1359,Z1359⟩,Z2028,Z2586⟩,⟨⟨(R u6 Z638 6),Z3390,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R u96 Z1562 96),(R Z4071 u27 27),(R u96 Z1562 96),(R u96 Z1562 96)⟩,(R (R Z2222 u105 105) u123 123),Z2726⟩,⟨⟨Z840,Z3713,Z840,Z840⟩,⟨Z1731,Z4148,Z1731,Z1731⟩,Z2361,Z2815⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u57 Z2952 57),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1122 7),(R Z3910 u27 27),(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u6 Z1912 6),Z2476⟩,⟨⟨Z453,Z3272,Z453,Z453⟩,⟨Z1440,(R Z3986 u27 27),Z1440,Z1440⟩,Z2061,Z2621⟩,⟨⟨(R u70 Z676 70),Z3486,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R u96 Z1615 96),Z4088,(R u96 Z1615 96),(R u96 Z1615 96)⟩,Z2255,Z2754⟩,⟨⟨Z911,Z3759,Z911,Z911⟩,⟨Z1763,Z4164,Z1763,Z1763⟩,Z2381,Z2841⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u57 Z3116 57),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1163,Z3928,Z1163,Z1163⟩,(R u70 Z1950 70),(R u57 Z2503 57)⟩,⟨⟨(R Z521 u76 76),Z3304,(R Z521 u76 76),(R Z521 u76 76)⟩,⟨(R Z1476 u125 125),Z4004,(R Z1476 u125 125),(R Z1476 u125 125)⟩,Z2140,Z2650⟩,⟨⟨(R u71 Z721 71),Z3603,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R u1 Z1647 1),Z4116,(R u1 Z1647 1),(R u1 Z1647 1)⟩,Z2304,Z2776⟩,⟨⟨Z1006,Z3803,Z1006,Z1006⟩,Z1796,Z2399,Z2862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2902,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1056 u69 69),Z3854,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1842,Z2429⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R Z3207 u122 122) u125 125),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u121 Z1260 121),Z3952,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u71 Z2000 71),Z2565⟩,⟨⟨(R Z601 u5 5),Z3341,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u96 Z1519 96),(R Z4058 u26 26),(R u96 Z1519 96),(R u96 Z1519 96)⟩,Z2193,(R Z2695 u84 84)⟩,⟨⟨(R u1 Z806 1),Z3663,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1707,Z4136,Z1707,Z1707⟩,Z2341,Z2803⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u57 Z2921 57),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u70 Z1095 70),Z3885,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1881,Z2462⟩,⟨⟨(R u65 Z399 65),Z3245,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R (R Z1370 u92 92) u123 123),Z3970,(R (R Z1370 u92 92) u123 123),(R (R Z1370 u92 92) u123 123)⟩,Z2038,(R Z2592 u122 122)⟩,⟨⟨(R u6 Z648 6),Z3415,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R u96 Z1566 96),(R Z4075 u27 27),(R u96 Z1566 96),(R u96 Z1566 96)⟩,(R u12 Z2227 12),Z2733⟩,⟨⟨(R u20 Z858 20),Z3721,(R u20 Z858 20),(R u20 Z858 20)⟩,⟨Z1742,Z4152,Z1742,Z1742⟩,Z2366,Z2821⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u57 Z3011 57),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1132,Z3916,Z1132,Z1132⟩,(R u6 Z1921 6),Z2483⟩,⟨⟨(R Z468 u76 76),Z3292,(R Z468 u76 76),(R Z468 u76 76)⟩,⟨Z1451,Z3992,Z1451,Z1451⟩,(R u57 Z2070 57),Z2627⟩,⟨⟨(R u7 Z691 7),Z3514,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R u96 Z1622 96),Z4104,(R u96 Z1622 96),(R u96 Z1622 96)⟩,Z2263,Z2758⟩,⟨⟨Z942,Z3763,Z942,Z942⟩,Z1773,Z2385,Z2846⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u57 Z3123 57),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u96 Z1191 96),Z3932,(R u96 Z1191 96),(R u96 Z1191 96)⟩,(R u7 Z1962 7),(R u121 Z2519 121)⟩,⟨⟨(R u12 Z528 12),(R u96 Z3308 96),(R u12 Z528 12),(R u12 Z528 12)⟩,⟨(R Z1480 u125 125),Z4008,(R Z1480 u125 125),(R Z1480 u125 125)⟩,Z2154,(R u20 Z2657 20)⟩,⟨⟨(R u71 Z729 71),Z3620,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R u1 Z1655 1),(R Z4120 u60 60),(R u1 Z1655 1),(R u1 Z1655 1)⟩,(R (R Z2323 u105 105) u125 125),Z2783⟩,⟨⟨Z1022,Z3823,Z1022,Z1022⟩,Z1800,Z2409,Z2875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2907,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u6 Z1065 6),Z3873,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1849,Z2433⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3211,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1301,Z3958,Z1301,Z1301⟩,Z2005,Z2570⟩,⟨⟨Z616,Z3376,Z616,Z616⟩,⟨Z1525,(R Z4062 u26 26),Z1525,Z1525⟩,Z2201,(R Z2699 u84 84)⟩,⟨⟨(R u65 Z824 65),Z3689,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1718,Z4140,Z1718,Z1718⟩,Z2346,Z2807⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u57 Z2925 57),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u70 Z1102 70),Z3896,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1889,Z2466⟩,⟨⟨(R u65 Z411 65),(R (R Z3258 u123 123) u125 125),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R Z1374 u123 123),(R Z3974 u60 60),(R Z1374 u123 123),(R Z1374 u123 123)⟩,Z2043,Z2600⟩,⟨⟨Z656,Z3434,Z656,Z656⟩,⟨Z1571,Z4080,Z1571,Z1571⟩,Z2234,Z2742⟩,⟨⟨Z889,Z3735,Z889,Z889⟩,⟨Z1746,Z4156,Z1746,Z1746⟩,Z2371,Z2833⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R (R Z3100 u92 92) u122 122) u123 123),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u71 Z1146 71),Z3920,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u70 Z1935 70),Z2487⟩,⟨⟨Z474,Z3296,Z474,Z474⟩,⟨Z1457,Z3996,Z1457,Z1457⟩,(R u57 Z2078 57),Z2639⟩,⟨⟨(R u7 Z700 7),Z3531,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R u96 (R Z1634 u92 92) 96),Z4108,(R u96 (R Z1634 u92 92) 96),(R u96 (R Z1634 u92 92) 96)⟩,(R Z2273 u76 76),Z2762⟩,⟨⟨(R Z949 u84 84),Z3780,(R Z949 u84 84),(R Z949 u84 84)⟩,Z1778,Z2389,Z2853⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3178,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1212 u84 84),Z3936,(R Z1212 u84 84),(R Z1212 u84 84)⟩,(R u7 Z1971 7),(R u121 Z2528 121)⟩,⟨⟨(R u28 (R u12 Z537 12) 28),Z3317,(R u28 (R u12 Z537 12) 28),(R u28 (R u12 Z537 12) 28)⟩,⟨(R (R Z1502 u26 26) u32 32),Z4012,(R (R Z1502 u26 26) u32 32),(R (R Z1502 u26 26) u32 32)⟩,(R (R Z2164 u105 105) u122 122),(R u20 Z2666 20)⟩,⟨⟨Z739,Z3637,Z739,Z739⟩,⟨(R u65 Z1676 65),Z4124,(R u65 Z1676 65),(R u65 Z1676 65)⟩,(R (R Z2327 u105 105) u125 125),Z2787⟩,⟨⟨Z1034,Z3827,Z1034,Z1034⟩,Z1820,Z2413,Z2882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2911,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u6 Z1074 6),Z3877,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1860,Z2443⟩,⟨⟨(R u1 Z373 1),Z3230,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R (R Z1318 u92 92) u122 122),Z3962,(R (R Z1318 u92 92) u122 122),(R (R Z1318 u92 92) u122 122)⟩,Z2019,Z2577⟩,⟨⟨Z625,Z3384,Z625,Z625⟩,⟨Z1549,(R Z4067 u27 27),Z1549,Z1549⟩,(R (R Z2217 u105 105) u123 123),Z2712⟩,⟨⟨(R u65 Z832 65),Z3707,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1724,(R Z4144 u60 60),Z1724,Z1724⟩,Z2357,Z2811⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u57 Z2929 57),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1113 7),Z3902,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1900 u69 69),Z2470⟩,⟨⟨(R u12 Z425 12),(R (R Z3263 u123 123) u125 125),(R u12 Z425 12),(R u12 Z425 12)⟩,⟨Z1433,Z3978,Z1433,Z1433⟩,Z2051,Z2617⟩,⟨⟨(R u70 Z668 70),Z3458,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1576,Z4084,Z1576,Z1576⟩,Z2250,(R Z2750 u125 125)⟩,⟨⟨(R Z897 u84 84),Z3754,(R Z897 u84 84),(R Z897 u84 84)⟩,⟨Z1752,Z4160,Z1752,Z1752⟩,Z2377,Z2837⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u57 Z3106 57),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u71 Z1153 71),Z3924,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u70 Z1944 70),(R u57 Z2496 57)⟩,⟨⟨Z512,(R u96 Z3300 96),Z512,Z512⟩,⟨Z1465,Z4000,Z1465,Z1465⟩,Z2117,(R Z2645 u123 123)⟩,⟨⟨Z709,Z3589,Z709,Z709⟩,⟨(R u96 (R Z1638 u92 92) 96),Z4112,(R u96 (R Z1638 u92 92) 96),(R u96 (R Z1638 u92 92) 96)⟩,Z2278,Z2767⟩,⟨⟨(R u28 (R u20 Z962 20) 28),Z3787,(R u28 (R u20 Z962 20) 28),(R u28 (R u20 Z962 20) 28)⟩,Z1786,Z2394,Z2857⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3182,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R (R Z1237 u26 26) u27 27),Z3940,(R (R Z1237 u26 26) u27 27),(R (R Z1237 u26 26) u27 27)⟩,(R u7 Z1977 7),Z2537⟩,⟨⟨Z583,Z3321,Z583,Z583⟩,⟨(R u96 Z1510 96),(R Z4049 u26 26),(R u96 Z1510 96),(R u96 Z1510 96)⟩,(R (R Z2168 u105 105) u122 122),Z2678⟩,⟨⟨(R u96 Z775 96),Z3645,(R u96 Z775 96),(R u96 Z775 96)⟩,⟨(R Z1687 u105 105),Z4128,(R Z1687 u105 105),(R Z1687 u105 105)⟩,Z2331,Z2792⟩,⟨⟨Z1041,Z3831,Z1041,Z1041⟩,Z1825,Z2418,Z2886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2896,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z1053 u69 69),Z3840,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1833,Z2424⟩,⟨⟨Z315,Z3204,Z315,Z315⟩,⟨(R u121 Z1255 121),(R Z3949 u27 27),(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R u71 Z1994 71),Z2562⟩,⟨⟨Z592,Z3333,Z592,Z592⟩,⟨Z1516,(R Z4055 u26 26),Z1516,Z1516⟩,Z2189,Z2687⟩,⟨⟨(R u1 Z798 1),Z3656,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1701,Z4133,Z1701,Z1701⟩,Z2336,Z2800⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u57 Z2918 57),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u70 Z1089 70),Z3882,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1878 u5 5),Z2459⟩,⟨⟨(R u1 Z385 1),Z3235,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1360,Z3967,Z1360,Z1360⟩,Z2033,(R Z2588 u122 122)⟩,⟨⟨(R u6 Z641 6),Z3405,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R u96 Z1563 96),(R Z4072 u27 27),(R u96 Z1563 96),(R u96 Z1563 96)⟩,Z2223,Z2727⟩,⟨⟨Z845,Z3716,Z845,Z845⟩,⟨Z1733,Z4149,Z1733,Z1733⟩,Z2362,Z2817⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u57 Z2954 57),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1124 7),Z3911,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u6 Z1915 6),Z2478⟩,⟨⟨Z454,Z3278,Z454,Z454⟩,⟨Z1442,Z3987,Z1442,Z1442⟩,Z2062,Z2623⟩,⟨⟨(R u70 Z677 70),Z3508,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R u96 Z1616 96),Z4089,(R u96 Z1616 96),(R u96 Z1616 96)⟩,Z2257,Z2755⟩,⟨⟨Z935,Z3760,Z935,Z935⟩,⟨Z1768,(R Z4165 u60 60),Z1768,Z1768⟩,Z2382,Z2843⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u57 Z3117 57),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u20 Z1164 20),Z3929,(R u20 Z1164 20),(R u20 Z1164 20)⟩,(R u70 Z1951 70),(R u57 Z2505 57)⟩,⟨⟨(R Z522 u76 76),(R u96 Z3305 96),(R Z522 u76 76),(R Z522 u76 76)⟩,⟨(R Z1477 u125 125),Z4005,(R Z1477 u125 125),(R Z1477 u125 125)⟩,Z2141,(R u20 Z2651 20)⟩,⟨⟨(R u71 Z723 71),Z3606,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R u1 Z1649 1),Z4117,(R u1 Z1649 1),(R u1 Z1649 1)⟩,Z2306,Z2780⟩,⟨⟨Z1009,Z3805,Z1009,Z1009⟩,Z1797,Z2401,Z2865⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2903,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1057,Z3861,Z1057,Z1057⟩,Z1846,Z2430⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z3208 u125 125),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u121 Z1261 121),Z3955,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u71 Z2002 71),Z2566⟩,⟨⟨(R Z602 u5 5),Z3372,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u96 Z1520 96),(R Z4059 u26 26),(R u96 Z1520 96),(R u96 Z1520 96)⟩,Z2194,(R Z2696 u84 84)⟩,⟨⟨(R u1 Z809 1),Z3665,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨Z1710,(R Z4137 u60 60),Z1710,Z1710⟩,Z2342,Z2804⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u57 Z2922 57),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u70 Z1097 70),Z3886,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1883,Z2463⟩,⟨⟨(R u65 Z402 65),Z3246,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R (R Z1371 u92 92) u123 123),Z3971,(R (R Z1371 u92 92) u123 123),(R (R Z1371 u92 92) u123 123)⟩,Z2039,(R Z2593 u122 122)⟩,⟨⟨(R u6 Z650 6),Z3425,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R u96 Z1567 96),(R Z4076 u27 27),(R u96 Z1567 96),(R u96 Z1567 96)⟩,Z2228,Z2736⟩,⟨⟨Z876,Z3722,Z876,Z876⟩,⟨Z1743,Z4153,Z1743,Z1743⟩,Z2367,Z2823⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u57 Z3013 57),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u71 Z1139 71),Z3917,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u6 Z1923 6),Z2484⟩,⟨⟨(R Z469 u76 76),Z3293,(R Z469 u76 76),(R Z469 u76 76)⟩,⟨Z1452,Z3993,Z1452,Z1452⟩,(R u57 Z2072 57),Z2630⟩,⟨⟨(R u7 Z694 7),Z3519,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R u96 Z1623 96),Z4105,(R u96 Z1623 96),(R u96 Z1623 96)⟩,Z2266,Z2759⟩,⟨⟨(R Z945 u84 84),Z3775,(R Z945 u84 84),(R Z945 u84 84)⟩,Z1774,Z2386,Z2847⟩⟩,⟨⟨⟨(R u7 Z297 7),(R u57 Z3124 57),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1193,(R Z3933 u60 60),Z1193,Z1193⟩,(R u7 Z1965 7),(R u121 Z2522 121)⟩,⟨⟨(R u12 Z529 12),(R u96 Z3309 96),(R u12 Z529 12),(R u12 Z529 12)⟩,⟨Z1481,(R Z4009 u60 60),Z1481,Z1481⟩,Z2156,Z2659⟩,⟨⟨(R u71 Z730 71),Z3632,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R u1 Z1659 1),Z4121,(R u1 Z1659 1),(R u1 Z1659 1)⟩,(R Z2324 u105 105),Z2784⟩,⟨⟨(R Z1025 u5 5),Z3824,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1801,Z2410,Z2878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2908,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u6 Z1067 6),Z3874,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1850,Z2434⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3216,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1303,Z3959,Z1303,Z1303⟩,Z2011,Z2571⟩,⟨⟨Z618,Z3378,Z618,Z618⟩,⟨Z1526,(R Z4063 u27 27),Z1526,Z1526⟩,Z2203,Z2700⟩,⟨⟨(R u65 Z826 65),Z3690,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1720,Z4141,Z1720,Z1720⟩,Z2348,Z2808⟩⟩,⟨⟨⟨Z88,(R u57 Z2926 57),Z88,Z88⟩,⟨(R u70 Z1103 70),Z3897,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1890,Z2467⟩,⟨⟨(R Z417 u105 105),(R (R Z3259 u123 123) u125 125),(R Z417 u105 105),(R Z417 u105 105)⟩,⟨Z1428,Z3975,Z1428,Z1428⟩,Z2045,Z2606⟩,⟨⟨(R u70 Z661 70),Z3441,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1572,Z4081,Z1572,Z1572⟩,(R u12 Z2236 12),Z2745⟩,⟨⟨(R Z892 u84 84),Z3737,(R Z892 u84 84),(R Z892 u84 84)⟩,⟨Z1748,Z4157,Z1748,Z1748⟩,Z2372,Z2834⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R (R Z3101 u92 92) u122 122) u123 123),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u71 Z1148 71),Z3921,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u70 Z1938 70),Z2488⟩,⟨⟨(R u12 Z478 12),(R u96 Z3297 96),(R u12 Z478 12),(R u12 Z478 12)⟩,⟨Z1459,Z3997,Z1459,Z1459⟩,(R u57 Z2080 57),(R Z2641 u123 123)⟩,⟨⟨(R u7 Z701 7),Z3534,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R u96 (R Z1635 u92 92) 96),Z4109,(R u96 (R Z1635 u92 92) 96),(R u96 (R Z1635 u92 92) 96)⟩,(R Z2274 u76 76),Z2764⟩,⟨⟨(R u20 Z952 20),Z3782,(R u20 Z952 20),(R u20 Z952 20)⟩,Z1780,Z2390,Z2854⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3179,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1216,Z3937,Z1216,Z1216⟩,(R u7 Z1973 7),(R u121 Z2529 121)⟩,⟨⟨(R u28 (R u12 Z539 12) 28),Z3318,(R u28 (R u12 Z539 12) 28),(R u28 (R u12 Z539 12) 28)⟩,⟨(R (R Z1507 u26 26) u32 32),Z4013,(R (R Z1507 u26 26) u32 32),(R (R Z1507 u26 26) u32 32)⟩,(R Z2165 u105 105),Z2674⟩,⟨⟨(R u12 Z746 12),Z3641,(R u12 Z746 12),(R u12 Z746 12)⟩,⟨(R u65 Z1679 65),Z4125,(R u65 Z1679 65),(R u65 Z1679 65)⟩,(R (R Z2328 u105 105) u125 125),Z2788⟩,⟨⟨Z1035,Z3828,Z1035,Z1035⟩,Z1822,Z2414,Z2883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u57 Z2914 57),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u6 Z1076 6),Z3878,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1866,Z2444⟩,⟨⟨(R u1 Z376 1),Z3231,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R (R Z1319 u92 92) u122 122),Z3963,(R (R Z1319 u92 92) u122 122),(R (R Z1319 u92 92) u122 122)⟩,Z2022,Z2579⟩,⟨⟨(R Z627 u69 69),Z3385,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1550,(R Z4068 u27 27),Z1550,Z1550⟩,(R (R Z2219 u105 105) u123 123),Z2721⟩,⟨⟨(R u65 Z834 65),Z3708,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨Z1725,Z4145,Z1725,Z1725⟩,Z2358,Z2812⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u121 Z2943 121),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1116 7),(R Z3907 u26 26),(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1901 u69 69),Z2471⟩,⟨⟨Z428,Z3264,Z428,Z428⟩,⟨Z1434,(R Z3983 u26 26),Z1434,Z1434⟩,Z2054,Z2618⟩,⟨⟨(R u70 Z670 70),Z3460,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1578,Z4085,Z1578,Z1578⟩,Z2251,(R Z2751 u125 125)⟩,⟨⟨Z898,Z3756,Z898,Z898⟩,⟨Z1754,Z4161,Z1754,Z1754⟩,Z2378,Z2838⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u57 Z3110 57),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u71 Z1155 71),Z3925,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u70 Z1946 70),(R u57 Z2497 57)⟩,⟨⟨Z513,Z3301,Z513,Z513⟩,⟨Z1466,Z4001,Z1466,Z1466⟩,Z2130,(R Z2646 u123 123)⟩,⟨⟨(R u71 Z714 71),Z3591,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R u96 (R Z1639 u92 92) 96),Z4113,(R u96 (R Z1639 u92 92) 96),(R u96 (R Z1639 u92 92) 96)⟩,Z2297,Z2768⟩,⟨⟨(R u28 (R u20 Z965 20) 28),Z3789,(R u28 (R u20 Z965 20) 28),(R u28 (R u20 Z965 20) 28)⟩,Z1789,Z2395,Z2858⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3183,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u121 Z1246 121),Z3941,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R u7 Z1978 7),Z2541⟩,⟨⟨Z584,Z3323,Z584,Z584⟩,⟨(R u96 Z1511 96),(R Z4051 u26 26),(R u96 Z1511 96),(R u96 Z1511 96)⟩,Z2170,Z2679⟩,⟨⟨(R u96 Z781 96),Z3651,(R u96 Z781 96),(R u96 Z781 96)⟩,⟨Z1693,(R Z4129 u60 60),Z1693,Z1693⟩,Z2332,Z2793⟩,⟨⟨Z1043,Z3833,Z1043,Z1043⟩,Z1827,Z2419,Z2890⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z2898,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1054 u69 69),Z3841,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1837,Z2425⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R Z3205 u122 122) u125 125),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u121 Z1257 121),(R Z3950 u27 27),(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R u71 Z1997 71),Z2563⟩,⟨⟨Z596,Z3335,Z596,Z596⟩,⟨Z1517,(R Z4056 u26 26),Z1517,Z1517⟩,Z2191,Z2690⟩,⟨⟨(R u1 Z800 1),Z3658,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨Z1704,Z4134,Z1704,Z1704⟩,Z2339,Z2801⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u57 Z2919 57),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u70 Z1091 70),Z3883,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1879,Z2460⟩,⟨⟨Z391,Z3236,Z391,Z391⟩,⟨Z1362,Z3968,Z1362,Z1362⟩,Z2034,(R Z2589 u122 122)⟩,⟨⟨(R u6 Z644 6),Z3408,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R u96 Z1564 96),(R Z4073 u27 27),(R u96 Z1564 96),(R u96 Z1564 96)⟩,Z2224,Z2729⟩,⟨⟨(R u20 Z846 20),Z3718,(R u20 Z846 20),(R u20 Z846 20)⟩,⟨Z1736,(R Z4150 u60 60),Z1736,Z1736⟩,Z2363,Z2819⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),(R (R Z2972 u26 26) u60 60),(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨(R u7 Z1127 7),Z3912,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u6 Z1918 6),Z2479⟩,⟨⟨Z457,(R (R Z3286 u32 32) u60 60),Z457,Z457⟩,⟨Z1445,Z3988,Z1445,Z1445⟩,Z2063,Z2624⟩,⟨⟨(R u70 Z679 70),Z3509,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R u96 Z1617 96),Z4102,(R u96 Z1617 96),(R u96 Z1617 96)⟩,Z2260,Z2756⟩,⟨⟨Z937,Z3761,Z937,Z937⟩,⟨Z1769,(R Z4166 u60 60),Z1769,Z1769⟩,Z2383,Z2844⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u57 Z3118 57),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u20 Z1170 20),Z3930,(R u20 Z1170 20),(R u20 Z1170 20)⟩,Z1952,(R u57 Z2506 57)⟩,⟨⟨(R Z524 u76 76),(R u96 Z3306 96),(R Z524 u76 76),(R Z524 u76 76)⟩,⟨(R Z1478 u125 125),Z4006,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2142,Z2653⟩,⟨⟨(R u71 Z726 71),Z3610,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R u1 Z1650 1),Z4118,(R u1 Z1650 1),(R u1 Z1650 1)⟩,Z2311,Z2781⟩,⟨⟨Z1013,Z3806,Z1013,Z1013⟩,Z1798,Z2404,Z2869⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2904,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u6 Z1060 6),Z3866,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1847,Z2431⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R Z3209 u122 122) u125 125),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1263,Z3956,Z1263,Z1263⟩,(R u71 Z2003 71),Z2567⟩,⟨⟨Z610,Z3373,Z610,Z610⟩,⟨(R u96 Z1522 96),(R (R Z4060 u26 26) u60 60),(R u96 Z1522 96),(R u96 Z1522 96)⟩,Z2195,(R Z2697 u84 84)⟩,⟨⟨Z814,Z3670,Z814,Z814⟩,⟨Z1715,Z4138,Z1715,Z1715⟩,Z2343,Z2805⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u57 Z2923 57),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u70 Z1099 70),Z3888,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1884,Z2464⟩,⟨⟨(R u65 Z405 65),Z3247,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R (R Z1372 u92 92) u123 123),Z3972,(R (R Z1372 u92 92) u123 123),(R (R Z1372 u92 92) u123 123)⟩,Z2040,Z2594⟩,⟨⟨(R u6 Z651 6),Z3430,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R u96 Z1569 96),Z4078,(R u96 Z1569 96),(R u96 Z1569 96)⟩,(R u12 Z2230 12),Z2738⟩,⟨⟨Z878,Z3724,Z878,Z878⟩,⟨Z1744,Z4154,Z1744,Z1744⟩,Z2368,Z2824⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3095,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u71 Z1142 71),Z3918,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u6 Z1924 6),Z2485⟩,⟨⟨(R Z471 u76 76),(R u96 Z3294 96),(R Z471 u76 76),(R Z471 u76 76)⟩,⟨Z1454,Z3994,Z1454,Z1454⟩,(R u57 Z2074 57),Z2632⟩,⟨⟨(R u7 Z695 7),Z3521,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R u96 Z1627 96),Z4106,(R u96 Z1627 96),(R u96 Z1627 96)⟩,(R Z2271 u76 76),Z2760⟩,⟨⟨(R Z947 u84 84),Z3776,(R Z947 u84 84),(R Z947 u84 84)⟩,Z1775,Z2387,Z2849⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3158,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u96 Z1198 96),(R Z3934 u60 60),(R u96 Z1198 96),(R u96 Z1198 96)⟩,(R u7 Z1967 7),(R u121 Z2523 121)⟩,⟨⟨(R u12 Z532 12),(R u96 Z3310 96),(R u12 Z532 12),(R u12 Z532 12)⟩,⟨Z1490,(R Z4010 u60 60),Z1490,Z1490⟩,Z2158,(R u20 Z2660 20)⟩,⟨⟨(R u71 Z732 71),Z3633,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R u65 Z1670 65),Z4122,(R u65 Z1670 65),(R u65 Z1670 65)⟩,(R (R Z2325 u105 105) u125 125),Z2785⟩,⟨⟨(R Z1027 u5 5),Z3825,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1804,Z2411,Z2880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2909,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u6 Z1069 6),Z3875,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1851,Z2435⟩,⟨⟨Z368,Z3219,Z368,Z368⟩,⟨Z1312,Z3960,Z1312,Z1312⟩,Z2016,Z2573⟩,⟨⟨Z619,Z3380,Z619,Z619⟩,⟨Z1532,(R Z4065 u27 27),Z1532,Z1532⟩,Z2205,Z2703⟩,⟨⟨(R u65 Z828 65),Z3691,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1721,Z4142,Z1721,Z1721⟩,Z2353,Z2809⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u57 Z2927 57),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1105,Z3900,Z1105,Z1105⟩,Z1892,Z2468⟩,⟨⟨Z421,(R (R Z3260 u123 123) u125 125),Z421,Z421⟩,⟨Z1430,Z3976,Z1430,Z1430⟩,Z2048,Z2615⟩,⟨⟨(R u70 Z664 70),Z3446,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1573,Z4082,Z1573,Z1573⟩,(R u12 Z2238 12),(R Z2747 u125 125)⟩,⟨⟨(R Z894 u84 84),Z3739,(R Z894 u84 84),(R Z894 u84 84)⟩,⟨Z1749,Z4158,Z1749,Z1749⟩,Z2374,Z2835⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R (R Z3102 u92 92) u122 122) u123 123),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u71 Z1150 71),Z3922,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u70 Z1940 70),(R u57 Z2490 57)⟩,⟨⟨(R u12 Z481 12),Z3298,(R u12 Z481 12),(R u12 Z481 12)⟩,⟨Z1460,Z3998,Z1460,Z1460⟩,(R u57 Z2081 57),(R Z2642 u123 123)⟩,⟨⟨(R u7 Z703 7),Z3540,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R u96 (R Z1636 u92 92) 96),(R Z4110 u60 60),(R u96 (R Z1636 u92 92) 96),(R u96 (R Z1636 u92 92) 96)⟩,(R Z2275 u76 76),Z2765⟩,⟨⟨(R u28 (R u20 Z956 20) 28),Z3784,(R u28 (R u20 Z956 20) 28),(R u28 (R u20 Z956 20) 28)⟩,Z1783,Z2392,Z2855⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3180,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u57 Z1234 57),Z3938,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u7 Z1974 7),(R u121 Z2531 121)⟩,⟨⟨(R u12 Z549 12),Z3319,(R u12 Z549 12),(R u12 Z549 12)⟩,⟨(R u96 Z1508 96),Z4014,(R u96 Z1508 96),(R u96 Z1508 96)⟩,(R (R Z2166 u105 105) u122 122),Z2675⟩,⟨⟨(R u12 Z752 12),Z3642,(R u12 Z752 12),(R u12 Z752 12)⟩,⟨(R u65 Z1682 65),Z4126,(R u65 Z1682 65),(R u65 Z1682 65)⟩,Z2329,Z2790⟩,⟨⟨Z1037,Z3829,Z1037,Z1037⟩,Z1823,Z2415,Z2884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u57 Z2915 57),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u6 Z1077 6),Z3879,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1869,Z2449⟩,⟨⟨(R u1 Z379 1),Z3232,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1320 u122 122),Z3964,(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z2023,Z2580⟩,⟨⟨(R Z628 u69 69),Z3386,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R (R Z1555 u27 27) u32 32),(R Z4069 u27 27),(R (R Z1555 u27 27) u32 32),(R (R Z1555 u27 27) u32 32)⟩,(R (R Z2220 u105 105) u123 123),Z2722⟩,⟨⟨(R u65 Z835 65),Z3710,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1727,Z4146,Z1727,Z1727⟩,Z2359,Z2813⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1118 7),(R Z3908 u26 26),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1905,Z2473⟩,⟨⟨(R u12 Z434 12),Z3266,(R u12 Z434 12),(R u12 Z434 12)⟩,⟨Z1436,(R Z3984 u26 26),Z1436,Z1436⟩,Z2059,Z2619⟩,⟨⟨(R u70 Z673 70),Z3467,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1579,Z4086,Z1579,Z1579⟩,Z2252,(R Z2752 u125 125)⟩,⟨⟨(R u20 Z902 20),Z3757,(R u20 Z902 20),(R u20 Z902 20)⟩,⟨Z1758,(R Z4162 u60 60),Z1758,Z1758⟩,Z2379,Z2839⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u57 Z3111 57),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u71 Z1156 71),Z3926,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u70 Z1947 70),(R u57 Z2499 57)⟩,⟨⟨Z516,Z3302,Z516,Z516⟩,⟨Z1468,Z4002,Z1468,Z1468⟩,Z2138,Z2647⟩,⟨⟨(R u71 Z717 71),Z3596,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1640,Z4114,Z1640,Z1640⟩,Z2299,Z2770⟩,⟨⟨(R u20 Z974 20),Z3791,(R u20 Z974 20),(R u20 Z974 20)⟩,Z1794,Z2396,Z2859⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3198,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u121 Z1249 121),Z3942,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u71 Z1988 71),Z2547⟩,⟨⟨Z586,Z3327,Z586,Z586⟩,⟨Z1512,(R Z4052 u26 26),Z1512,Z1512⟩,Z2179,Z2681⟩,⟨⟨(R Z787 u76 76),Z3652,(R Z787 u76 76),(R Z787 u76 76)⟩,⟨Z1695,Z4130,Z1695,Z1695⟩,Z2333,Z2794⟩,⟨⟨Z1045,Z3835,Z1045,Z1045⟩,Z1828,Z2420,Z2891⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2901,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1055 u69 69),Z3847,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1839,Z2427⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R Z3206 u122 122) u125 125),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u121 Z1258 121),Z3951,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u71 Z1999 71),Z2564⟩,⟨⟨Z599,Z3337,Z599,Z599⟩,⟨(R u96 Z1518 96),(R Z4057 u26 26),(R u96 Z1518 96),(R u96 Z1518 96)⟩,Z2192,Z2694⟩,⟨⟨(R u1 Z804 1),Z3661,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1705,Z4135,Z1705,Z1705⟩,Z2340,Z2802⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u57 Z2920 57),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u70 Z1093 70),Z3884,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1880,Z2461⟩,⟨⟨(R u65 Z396 65),Z3237,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1365,Z3969,Z1365,Z1365⟩,Z2035,(R Z2591 u122 122)⟩,⟨⟨(R u6 Z647 6),Z3410,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R u96 Z1565 96),(R (R Z4074 u27 27) u60 60),(R u96 Z1565 96),(R u96 Z1565 96)⟩,Z2225,Z2730⟩,⟨⟨(R u20 Z849 20),Z3719,(R u20 Z849 20),(R u20 Z849 20)⟩,⟨Z1741,Z4151,Z1741,Z1741⟩,Z2365,Z2820⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R u57 Z3010 57),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1130 7),Z3915,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u6 Z1920 6),Z2482⟩,⟨⟨Z466,Z3291,Z466,Z466⟩,⟨Z1450,Z3991,Z1450,Z1450⟩,(R u57 Z2067 57),Z2626⟩,⟨⟨Z686,Z3510,Z686,Z686⟩,⟨(R u96 Z1621 96),Z4103,(R u96 Z1621 96),(R u96 Z1621 96)⟩,Z2261,Z2757⟩,⟨⟨Z939,Z3762,Z939,Z939⟩,⟨Z1772,Z4167,Z1772,Z1772⟩,Z2384,Z2845⟩⟩,⟨⟨⟨(R u7 Z294 7),(R u57 Z3122 57),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u20 Z1176 20),Z3931,(R u20 Z1176 20),(R u20 Z1176 20)⟩,Z1958,(R u121 Z2516 121)⟩,⟨⟨(R Z525 u76 76),Z3307,(R Z525 u76 76),(R Z525 u76 76)⟩,⟨(R Z1479 u125 125),Z4007,(R Z1479 u125 125),(R Z1479 u125 125)⟩,Z2143,(R u20 Z2654 20)⟩,⟨⟨(R u71 Z727 71),Z3613,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R u1 Z1653 1),Z4119,(R u1 Z1653 1),(R u1 Z1653 1)⟩,Z2317,Z2782⟩,⟨⟨Z1019,Z3817,Z1019,Z1019⟩,Z1799,Z2408,Z2873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2906,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u6 Z1063 6),Z3868,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1848,Z2432⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z3210 u122 122),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1300,Z3957,Z1300,Z1300⟩,(R u71 Z2004 71),Z2568⟩,⟨⟨Z613,Z3375,Z613,Z613⟩,⟨(R u96 Z1523 96),(R Z4061 u26 26),(R u96 Z1523 96),(R u96 Z1523 96)⟩,Z2196,(R Z2698 u84 84)⟩,⟨⟨(R u65 Z821 65),Z3675,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1716,Z4139,Z1716,Z1716⟩,Z2345,Z2806⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u57 Z2924 57),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u70 Z1100 70),Z3895,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1886,Z2465⟩,⟨⟨(R u65 Z408 65),Z3257,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R (R Z1373 u92 92) u123 123),(R Z3973 u60 60),(R (R Z1373 u92 92) u123 123),(R (R Z1373 u92 92) u123 123)⟩,Z2042,Z2595⟩,⟨⟨(R u6 Z653 6),Z3432,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R u96 Z1570 96),Z4079,(R u96 Z1570 96),(R u96 Z1570 96)⟩,(R u12 Z2232 12),Z2739⟩,⟨⟨Z880,Z3733,Z880,Z880⟩,⟨Z1745,(R Z4155 u60 60),Z1745,Z1745⟩,Z2369,Z2829⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R Z3099 u122 122) u123 123),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u71 Z1144 71),Z3919,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1926,Z2486⟩,⟨⟨(R Z473 u76 76),Z3295,(R Z473 u76 76),(R Z473 u76 76)⟩,⟨Z1455,Z3995,Z1455,Z1455⟩,(R u57 Z2076 57),Z2633⟩,⟨⟨(R u7 Z697 7),Z3524,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R u96 Z1628 96),Z4107,(R u96 Z1628 96),(R u96 Z1628 96)⟩,(R Z2272 u76 76),Z2761⟩,⟨⟨(R Z948 u84 84),Z3778,(R Z948 u84 84),(R Z948 u84 84)⟩,Z1777,Z2388,Z2850⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3172,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u96 Z1204 96),Z3935,(R u96 Z1204 96),(R u96 Z1204 96)⟩,(R u7 Z1968 7),(R u121 Z2525 121)⟩,⟨⟨(R u28 (R u12 Z533 12) 28),Z3311,(R u28 (R u12 Z533 12) 28),(R u28 (R u12 Z533 12) 28)⟩,⟨Z1491,Z4011,Z1491,Z1491⟩,Z2161,(R u20 Z2663 20)⟩,⟨⟨Z735,Z3635,Z735,Z735⟩,⟨(R u65 Z1673 65),Z4123,(R u65 Z1673 65),(R u65 Z1673 65)⟩,(R Z2326 u125 125),Z2786⟩,⟨⟨Z1032,Z3826,Z1032,Z1032⟩,Z1811,Z2412,Z2881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2910,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u6 Z1071 6),Z3876,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1852,Z2437⟩,⟨⟨(R u1 Z370 1),Z3228,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R (R Z1317 u92 92) u122 122),Z3961,(R (R Z1317 u92 92) u122 122),(R (R Z1317 u92 92) u122 122)⟩,Z2017,Z2574⟩,⟨⟨Z622,Z3382,Z622,Z622⟩,⟨Z1534,(R Z4066 u27 27),Z1534,Z1534⟩,Z2214,Z2706⟩,⟨⟨(R u65 Z830 65),Z3696,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1722,Z4143,Z1722,Z1722⟩,Z2356,Z2810⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u57 Z2928 57),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1110,Z3901,Z1110,Z1110⟩,Z1895,Z2469⟩,⟨⟨(R u12 Z422 12),(R Z3261 u125 125),(R u12 Z422 12),(R u12 Z422 12)⟩,⟨Z1431,Z3977,Z1431,Z1431⟩,Z2049,Z2616⟩,⟨⟨(R u70 Z667 70),Z3456,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1575,Z4083,Z1575,Z1575⟩,(R u12 Z2241 12),(R Z2748 u125 125)⟩,⟨⟨(R Z895 u84 84),Z3749,(R Z895 u84 84),(R Z895 u84 84)⟩,⟨Z1751,(R Z4159 u60 60),Z1751,Z1751⟩,Z2376,Z2836⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R Z3103 u92 92) u123 123),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u71 Z1152 71),Z3923,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u70 Z1941 70),(R u57 Z2493 57)⟩,⟨⟨(R Z500 u27 27),(R u96 Z3299 96),(R Z500 u27 27),(R Z500 u27 27)⟩,⟨Z1462,Z3999,Z1462,Z1462⟩,(R u57 Z2083 57),(R Z2644 u123 123)⟩,⟨⟨(R u7 Z706 7),Z3559,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R u96 Z1637 96),Z4111,(R u96 Z1637 96),(R u96 Z1637 96)⟩,Z2276,Z2766⟩,⟨⟨(R u28 (R u20 Z959 20) 28),Z3786,(R u28 (R u20 Z959 20) 28),(R u28 (R u20 Z959 20) 28)⟩,Z1784,Z2393,Z2856⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3181,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u57 Z1235 57),Z3939,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u7 Z1976 7),(R u121 Z2532 121)⟩,⟨⟨Z580,Z3320,Z580,Z580⟩,⟨(R u96 Z1509 96),(R (R Z4048 u26 26) u27 27),(R u96 Z1509 96),(R u96 Z1509 96)⟩,(R (R Z2167 u105 105) u122 122),Z2676⟩,⟨⟨(R u96 Z768 96),Z3644,(R u96 Z768 96),(R u96 Z768 96)⟩,⟨(R u65 Z1685 65),Z4127,(R u65 Z1685 65),(R u65 Z1685 65)⟩,Z2330,Z2791⟩,⟨⟨Z1039,Z3830,Z1039,Z1039⟩,Z1824,Z2416,Z2885⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u57 Z2916 57),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1079,Z3880,Z1079,Z1079⟩,(R Z1874 u5 5),Z2456⟩,⟨⟨(R u1 Z382 1),Z3233,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R (R Z1321 u92 92) u122 122),Z3965,(R (R Z1321 u92 92) u122 122),(R (R Z1321 u92 92) u122 122)⟩,Z2025,Z2583⟩,⟨⟨Z633,Z3388,Z633,Z633⟩,⟨(R u96 Z1561 96),(R Z4070 u27 27),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R Z2221 u123 123),Z2725⟩,⟨⟨(R u65 Z837 65),Z3712,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1730,Z4147,Z1730,Z1730⟩,Z2360,Z2814⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u57 Z2951 57),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1120 7),(R Z3909 u27 27),(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u6 Z1909 6),Z2474⟩,⟨⟨(R Z446 u26 26),Z3267,(R Z446 u26 26),(R Z446 u26 26)⟩,⟨Z1439,(R Z3985 u27 27),Z1439,Z1439⟩,Z2060,Z2620⟩,⟨⟨(R u70 Z674 70),Z3481,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1586,(R Z4087 u60 60),Z1586,Z1586⟩,Z2254,Z2753⟩,⟨⟨(R u20 Z905 20),Z3758,(R u20 Z905 20),(R u20 Z905 20)⟩,⟨Z1760,Z4163,Z1760,Z1760⟩,Z2380,Z2840⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u57 Z3112 57),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1158,Z3927,Z1158,Z1158⟩,(R u70 Z1949 70),(R u57 Z2502 57)⟩,⟨⟨Z519,(R u96 Z3303 96),Z519,Z519⟩,⟨Z1471,Z4003,Z1471,Z1471⟩,Z2139,Z2648⟩,⟨⟨(R u71 Z720 71),Z3602,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R u1 Z1644 1),Z4115,(R u1 Z1644 1),(R u1 Z1644 1)⟩,Z2301,Z2771⟩,⟨⟨Z1004,Z3801,Z1004,Z1004⟩,Z1795,Z2398,Z2860⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3199,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u121 Z1251 121),(R Z3947 u26 26),(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u71 Z1991 71),Z2560⟩,⟨⟨Z587,Z3328,Z587,Z587⟩,⟨Z1513,(R Z4053 u26 26),Z1513,Z1513⟩,Z2181,Z2684⟩,⟨⟨Z792,Z3653,Z792,Z792⟩,⟨Z1696,Z4131,Z1696,Z1696⟩,Z2334,Z2796⟩,⟨⟨Z1048,Z3837,Z1048,Z1048⟩,Z1830,Z2421,Z2892⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477974 ok2477974)
