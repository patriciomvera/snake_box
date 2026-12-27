import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s2473894 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 17249050817) (lf 155653) (lf 155653)) (node (lf 127005875364007) (lf 14362484822) (lf 127005875364007) (lf 127005875364007)) (lf 96718788228421268019740704) (lf 1004422578034032798)) (node (node (lf 1433759) (lf 3211559) (lf 1433759) (lf 1433759)) (node (lf 8707709976289488486564) (lf 126456722931776) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 8486466157489704943750) (lf 62129454243913)) (node (node (lf 84626873552489231146975240) (lf 3359067) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 34638441930791) (lf 14027448523) (lf 16175177933)) (node (node (lf 10671579287) (lf 12885991488) (lf 10671579287) (lf 10671579287)) (lf 138001260044443) (lf 1777865) (lf 2039929))) (node (node (node (lf 172037) (lf 3350935) (lf 172037) (lf 172037)) (node (lf 128105521160359) (lf 100065759117336) (lf 128105521160359) (lf 128105521160359)) (lf 9445602264933595545776) (lf 999920078052524192)) (node (node (lf 1234000593027235859) (lf 3260721) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 12819226795) (lf 128657222615126) (lf 12819226795) (lf 12819226795)) (lf 1663051) (lf 136904835915977)) (node (node (lf 32437673631771) (lf 3457387) (lf 32437673631771) (lf 32437673631771)) (lf 855784546461073558) (lf 14027448525) (lf 69826572574767)) (node (node (lf 106113677893785) (lf 16912523388) (lf 106113677893785) (lf 106113677893785)) (lf 12685107373) (lf 1558297154224209946) (lf 1153058409375531192))) (node (node (node (lf 79790579942186610048679940) (lf 3244303) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 129204361732267) (lf 117659019165736) (lf 129204361732267) (lf 129204361732267)) (lf 1459208065340948484) (lf 15638225061)) (node (node (lf 10537345173) (lf 3375425) (lf 10537345173) (lf 10537345173)) (node (lf 106114751783085) (lf 131957099724906) (lf 106114751783085) (lf 106114751783085)) (lf 981897982156300482) (lf 1630363545496281162)) (node (node (lf 837756402579759250) (lf 3424633) (lf 837756402579759250) (lf 837756402579759250)) (lf 106115288719529) (lf 52232775721031) (lf 1080995317645164718)) (node (node (lf 1315075282931302404) (lf 12886007872) (lf 1315075282931302404) (lf 1315075282931302404)) (lf 35738356244511) (lf 1810651) (lf 139105067180221))) (node (node (node (lf 1679505) (lf 3424537) (lf 1679505) (lf 1679505)) (node (lf 3288703013) (lf 136351656640566) (lf 3288703013) (lf 3288703013)) (lf 56630687899719) (lf 1612349146718330918)) (node (node (lf 100615985504407) (lf 3539273) (lf 100615985504407) (lf 100615985504407)) (lf 12282388627) (lf 15906513101) (lf 62129722712141)) (node (node (lf 12684861589) (lf 57349) (lf 12684861589) (lf 12684861589)) (lf 9150449853405433495704) (lf 1777753) (lf 141303419347177)) (node (node (lf 56628003282983) (lf 16912539772) (lf 56628003282983) (lf 56628003282983)) (lf 106115691372719) (lf 1826911) (lf 2105473)))) (node (node (node (node (lf 1204357) (lf 17248952513) (lf 1204357) (lf 1204357)) (node (lf 8486322024707362447494) (lf 15436226662) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 106115691389089) (lf 14967087265)) (node (node (lf 1187857) (lf 3375401) (lf 1187857) (lf 1187857)) (node (lf 7449485359) (lf 138551351017536) (lf 7449485359) (lf 7449485359)) (lf 99135164195684672269221896) (lf 57731273269289)) (node (node (lf 84628054252200188107194376) (lf 3318163) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 1396149973103861798) (lf 13893198023) (lf 16980484301)) (node (node (lf 14966579351) (lf 14362386518) (lf 14966579351) (lf 14966579351)) (lf 9224227824150619963546) (lf 14564270233) (lf 8121032793))) (node (node (node (lf 1220741) (lf 3514795) (lf 1220741) (lf 1220741)) (node (lf 8560081976655523119240) (lf 117657945423896) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 9445602263833815416992) (lf 1153042465383121056)) (node (node (lf 10403111059) (lf 3424567) (lf 10403111059) (lf 10403111059)) (node (lf 16040583343) (lf 14362329174) (lf 16040583343) (lf 16040583343)) (lf 58829979607107) (lf 16175145129)) (node (node (lf 10404224882845128286226) (lf 3375473) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 66524816023607) (lf 16174948553) (lf 69826438324303)) (node (node (lf 1335331) (lf 1187847) (lf 1335331) (lf 1335331)) (lf 139100906021021) (lf 138003676356811) (lf 16846250203))) (node (node (node (lf 7379454313395251101828) (lf 3358995) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 102816082649251) (lf 131952670539816) (lf 102816082649251) (lf 102816082649251)) (lf 13758931139) (lf 15906709669)) (node (node (lf 30238247673875) (lf 3506497) (lf 30238247673875) (lf 30238247673875)) (node (lf 132503030833321) (lf 136355548954736) (lf 132503030833321) (lf 132503030833321)) (lf 5436448843) (lf 138004616011979)) (node (node (lf 2214830107) (lf 3539321) (lf 2214830107) (lf 2214830107)) (lf 136901614297257) (lf 1540279456911376406) (lf 62129856716849)) (node (node (lf 11611185315) (lf 14362402902) (lf 11611185315) (lf 11611185315)) (lf 69823350956063) (lf 14832853197) (lf 141304224522429))) (node (node (node (lf 918828892453732484) (lf 3162395) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 7315365933) (lf 109963645616186) (lf 7315365933) (lf 7315365933)) (lf 118210990497987) (lf 128108608643271)) (node (node (lf 118208171532435) (lf 3342667) (lf 118208171532435) (lf 118208171532435)) (lf 12416606357) (lf 8707854109071898132676) (lf 68727060930637)) (node (node (lf 1302559) (lf 1187845) (lf 1302559) (lf 1302559)) (lf 1414164371881812010) (lf 66526426767385) (lf 9445818464107210014928)) (node (node (lf 56628540203047) (lf 10201735192) (lf 56628540203047) (lf 56628540203047)) (lf 864796144299327662) (lf 69825364451407) (lf 70927023808625)))) (node (node (node (node (lf 1335431) (lf 3195139) (lf 1335431) (lf 1335431)) (node (lf 89462576903014139050622984) (lf 16107315312) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 106115557171377) (lf 17248805073)) (node (node (lf 663569) (lf 3506473) (lf 663569) (lf 663569)) (node (lf 7449468967) (lf 126457259802696) (lf 7449468967) (lf 7449468967)) (lf 99135754527527676485861384) (lf 66527500509225)) (node (node (lf 6789122479188201341064) (lf 3408231) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1396149973036613654) (lf 16040714439) (lf 62129856929895)) (node (node (lf 35736342749209) (lf 15436128358) (lf 35736342749209) (lf 35736342749209)) (lf 35738222026797) (lf 16711884953) (lf 141303956185305))) (node (node (node (lf 188423) (lf 3178765) (lf 188423) (lf 188423)) (node (lf 1400875) (lf 131951596797976) (lf 1400875) (lf 1400875)) (lf 5033746499) (lf 1859747)) (node (node (lf 1220629) (lf 3359035) (lf 1220629) (lf 1220629)) (node (lf 62126769446959) (lf 136354072559706) (lf 62126769446959) (lf 62126769446959)) (lf 120410416455883) (lf 136905372803273)) (node (node (lf 120407194837147) (lf 3482023) (lf 120407194837147) (lf 120407194837147)) (lf 35737953443865) (lf 14564237461) (lf 132507192090855)) (node (node (lf 1306066984232058915) (lf 10201653272) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 139101174472877) (lf 1126021967399051466) (lf 2072701))) (node (node (node (lf 237573) (lf 3227925) (lf 237573) (lf 237573)) (node (lf 837765199746654370) (lf 102266795671606) (lf 837765199746654370) (lf 837765199746654370)) (lf 13758963909) (lf 129757943185572)) (node (node (lf 47832447000599) (lf 3195205) (lf 47832447000599) (lf 47832447000599)) (node (lf 8855234388183685070992) (lf 16644030584) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 5436448837) (lf 9224444023324234498250)) (node (node (lf 4093878293) (lf 3416479) (lf 4093878293) (lf 4093878293)) (lf 16711688377) (lf 122610110881943) (lf 111225898279995991999184976)) (node (node (lf 11611218085) (lf 15436144742) (lf 11611218085) (lf 11611218085)) (lf 69823216705583) (lf 139103053766813) (lf 1139548160517701820))) (node (node (node (lf 647215) (lf 3211553) (lf 647215) (lf 647215)) (node (lf 12684992683) (lf 128655343566906) (lf 12684992683) (lf 12684992683)) (lf 127008023060679) (lf 131407143297191)) (node (node (lf 7895918115861830975622) (lf 3342673) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12416491669) (lf 6376005711) (lf 132507057873101)) (node (node (lf 6375612447) (lf 10201636888) (lf 6375612447) (lf 6375612447)) (lf 1414164371814563866) (lf 16711885015) (lf 9445818464106941382832)) (node (node (lf 100616656707747) (lf 12215001142) (lf 100616656707747) (lf 100616656707747)) (lf 860289795624386718) (lf 12913148743045081579550) (lf 70926889590849)))) (node (node (node (node (lf 1597603) (lf 3260675) (lf 1597603) (lf 1597603)) (node (lf 89464347826477860678582280) (lf 16912621692) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 106115288670369) (lf 17248788641)) (node (node (lf 1712273) (lf 3260715) (lf 1712273) (lf 1712273)) (node (lf 11879702695) (lf 138551887888456) (lf 11879702695) (lf 11879702695)) (lf 8560226109437932765320) (lf 15638257833)) (node (node (lf 7969822190145161576584) (lf 3539303) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 855785096552530086) (lf 62127843434569) (lf 69826572574823)) (node (node (lf 10805829789) (lf 16107217008) (lf 10805829789) (lf 10805829789)) (lf 11658630518499585654812) (lf 51133398212635) (lf 140754200363224))) (node (node (node (lf 1237127) (lf 3293453) (lf 1237127) (lf 1237127)) (node (lf 10994520702001000833058) (lf 100066832859176) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 13624729795) (lf 15772442819)) (node (node (lf 10537312403) (lf 3277117) (lf 10537312403) (lf 10537312403)) (node (lf 62126769446953) (lf 131956831289446) (lf 62126769446953) (lf 62126769446953)) (lf 129207314784459) (lf 1925227)) (node (node (lf 102815008776339) (lf 3277173) (lf 102815008776339) (lf 102815008776339)) (lf 12953526455) (lf 14497120404) (lf 132507192058031)) (node (node (lf 12013854883) (lf 12214919222) (lf 12013854883) (lf 12013854883)) (lf 9298023808194401632412) (lf 1126021967331803290) (lf 14020102025498287898684))) (node (node (node (lf 630813) (lf 3227927) (lf 630813) (lf 630813)) (node (lf 3288703019) (lf 119858981978166) (lf 3288703019) (lf 3288703019)) (lf 47833655337027) (lf 1892455)) (node (node (lf 84022336846697872777953286) (lf 3408201) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1466531) (lf 14832738507) (lf 9224435015574619766954)) (node (node (lf 14832345243) (lf 3441023) (lf 14832345243) (lf 14832345243)) (lf 106115288604825) (lf 122060287959190) (lf 111225898279995991730552880)) (node (node (lf 25841275035683) (lf 16107233392) (lf 25841275035683) (lf 25841275035683)) (lf 96111964126363120197550110) (lf 16980353229) (lf 1720445434923434046))) (node (node (node (lf 1695889) (lf 3195173) (lf 1695889) (lf 1695889)) (node (lf 15906250925) (lf 12483280954) (lf 15906250925) (lf 15906250925)) (lf 127008023109831) (lf 1071984270166769830)) (node (node (lf 31338296188951) (lf 3473751) (lf 31338296188951) (lf 31338296188951)) (lf 101167016476820) (lf 7449731147) (lf 15906726061)) (node (node (lf 6375858207) (lf 12214902838) (lf 6375858207) (lf 6375858207)) (lf 105015911276715) (lf 14564384921) (lf 1859763)) (node (node (lf 127005875314855) (lf 12886089792) (lf 127005875314855) (lf 127005875314855)) (lf 35738221944865) (lf 14967038159) (lf 17249050873))))) (node (node (node (node (node (lf 286725) (lf 17249018097) (lf 286725) (lf 286725)) (node (lf 6715398561535624495238) (lf 14630469649) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 96718788228420168508112928) (lf 14967087321)) (node (node (lf 1695903) (lf 3227943) (lf 1695903) (lf 1695903)) (node (lf 3288719403) (lf 128655746220096) (lf 3288719403) (lf 3288719403)) (lf 1646665) (lf 62129454243881)) (node (node (lf 84628054144109948558278664) (lf 3391835) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 34638441930775) (lf 14027448519) (lf 16175177901)) (node (node (lf 12819095707) (lf 13422362629) (lf 12819095707) (lf 12819095707)) (lf 7010609527555859234970) (lf 2040025) (lf 8658034793))) (node (node (node (lf 303109) (lf 3416479) (lf 303109) (lf 303109)) (node (lf 128105521225897) (lf 102264782405656) (lf 128105521225897) (lf 128105521225897)) (lf 9445602264933595545760) (lf 1153043565163249824)) (node (node (lf 10134659219) (lf 3309873) (lf 10134659219) (lf 10134659219)) (node (lf 16040452267) (lf 131955757547606) (lf 16040452267) (lf 16040452267)) (lf 50032947060803) (lf 136904835915945)) (node (node (lf 50031738724379) (lf 3539307) (lf 50031738724379) (lf 50031738724379)) (lf 1515577) (lf 16174948559) (lf 69826438324327)) (node (node (lf 12953329821) (lf 1032197) (lf 12953329821) (lf 12953329821)) (lf 12685107357) (lf 138003676373211) (lf 16980599019))) (node (node (node (lf 110512261243017) (lf 3260687) (lf 110512261243017) (lf 110512261243017)) (node (lf 102815948431523) (lf 119858042454056) (lf 102815948431523) (lf 102815948431523)) (lf 112713432342723) (lf 15906660549)) (node (node (lf 1253525) (lf 3408193) (lf 1253525) (lf 1253525)) (node (lf 132503030849709) (lf 136355146301546) (lf 132503030849709) (lf 132503030849709)) (lf 1053955576194228418) (lf 1630363545496281130)) (node (node (lf 981871590655615122) (lf 3449251) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115288719513) (lf 52232775720983) (lf 1076488969238724782)) (node (node (lf 95119098552483) (lf 13422362631) (lf 95119098552483) (lf 95119098552483)) (lf 69823350956091) (lf 14832853197) (lf 139105067049149))) (node (node (node (lf 1417373) (lf 3473689) (lf 1417373) (lf 1417373)) (node (lf 4094042157) (lf 138550679928886) (lf 4094042157) (lf 4094042157)) (lf 56630687883331) (lf 1612345848116068390)) (node (node (lf 118208171548823) (lf 3162443) (lf 118208171548823) (lf 118208171548823)) (lf 12550824099) (lf 14832738501) (lf 62129722712109)) (node (node (lf 14832345237) (lf 1105925) (lf 14832345237) (lf 14832345237)) (lf 1531963) (lf 66526426882121) (lf 141303419314385)) (node (node (lf 56628540153895) (lf 1032199) (lf 56628540153895) (lf 56628540153895)) (lf 106115691372703) (lf 52232909938767) (lf 70927023841401)))) (node (node (node (node (lf 1335429) (lf 1157563659344281792) (lf 1335429) (lf 1335429)) (node (lf 8486322024707295297670) (lf 15704342545) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 141300197744825) (lf 14967054545)) (node (node (lf 139273) (lf 3408169) (lf 139273) (lf 139273)) (node (lf 3154468903) (lf 12885934144) (lf 3154468903) (lf 3154468903)) (lf 99135754491495030974873608) (lf 66528037642313)) (node (node (lf 88520954929301) (lf 3342687) (lf 88520954929301) (lf 88520954929301)) (lf 1396149973103861782) (lf 14966972619) (lf 16980484269)) (node (node (lf 14966841503) (lf 14630469637) (lf 14966841503) (lf 14966841503)) (lf 9224218816401005428890) (lf 16711884953) (lf 8121032761))) (node (node (node (lf 1613957) (lf 3547567) (lf 1613957) (lf 1613957)) (node (lf 8560118005452542083208) (lf 119856968712216) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1597507) (lf 1892579)) (node (node (lf 12013723795) (lf 3473719) (lf 12013723795) (lf 12013723795)) (node (lf 1450033) (lf 126458467762266) (lf 1450033) (lf 1450033)) (lf 12175256455500821782594) (lf 16712016073)) (node (node (lf 10404368998033204142098) (lf 3408241) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 31339772715033) (lf 8855378520966094717072) (lf 69826438324271)) (node (node (lf 2617548835) (lf 1105937) (lf 2617548835) (lf 2617548835)) (lf 12953559213) (lf 122610245001371) (lf 16846250171))) (node (node (node (lf 237585) (lf 3391763) (lf 237585) (lf 237585)) (node (lf 129204361715875) (lf 136350717116456) (lf 129204361715875) (lf 129204361715875)) (lf 13758931139) (lf 15637979301)) (node (node (lf 47830433718291) (lf 3522881) (lf 47830433718291) (lf 47830433718291)) (node (lf 132504104607917) (lf 138554572243056) (lf 132504104607917) (lf 132504104607917)) (lf 5167996997) (lf 138004616011947)) (node (node (lf 4093878299) (lf 3187075) (lf 4093878299) (lf 4093878299)) (lf 136901614297241) (lf 12617996333166656798742) (lf 70926084186161)) (node (node (lf 11611185315) (lf 14630469639) (lf 11611185315) (lf 11611185315)) (lf 34638576148527) (lf 16980353243) (lf 1153060609606910172))) (node (node (node (lf 253969) (lf 3195163) (lf 253969) (lf 253969)) (node (lf 97318390292645) (lf 117660227125306) (lf 97318390292645) (lf 97318390292645)) (lf 127007083520195) (lf 131407277777095)) (node (node (lf 118209782145171) (lf 3457359) (lf 118209782145171) (lf 118209782145171)) (lf 12013838485) (lf 1695823) (lf 68727060930605)) (node (node (lf 2214846491) (lf 1089553) (lf 2214846491) (lf 2214846491)) (lf 1414164371881811994) (lf 1549304248486510664) (lf 9445818464107210014896)) (node (node (lf 88859811084653856798556166) (lf 11274616849) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 864796144299327646) (lf 69825364451359) (lf 70927023808577)))) (node (node (node (node (lf 1597575) (lf 3219847) (lf 1597575) (lf 1597575)) (node (lf 89464347826477860678582308) (lf 16643981329) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 106115557171361) (lf 14832836817)) (node (node (lf 1187977) (lf 3522857) (lf 1187977) (lf 1187977)) (node (lf 7449600047) (lf 128656283091016) (lf 7449600047) (lf 7449600047)) (lf 114912455614661) (lf 16175145191)) (node (node (lf 7969714099905612644488) (lf 3424615) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 105015777091735) (lf 16040845519) (lf 69826572574827)) (node (node (lf 35736342732825) (lf 15704342533) (lf 35736342732825) (lf 35736342732825)) (lf 35738222026781) (lf 136903761928345) (lf 141303956185273))) (node (node (node (lf 319495) (lf 3195149) (lf 319495) (lf 319495)) (node (lf 58827831877675) (lf 136349643374616) (lf 58827831877675) (lf 58827831877675)) (lf 13356277955) (lf 15772475619)) (node (node (lf 1243008891726479364) (lf 3391803) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 35737416605737) (lf 138553095848026) (lf 35737416605737) (lf 35737416605737)) (lf 129206509478091) (lf 136905372803241)) (node (node (lf 102814874558611) (lf 3506545) (lf 102814874558611) (lf 102814874558611)) (lf 66524816023593) (lf 14832672917) (lf 132507192090831)) (node (node (lf 11208532131) (lf 11274616839) (lf 11208532131) (lf 11208532131)) (lf 139101174472861) (lf 999920078253801626) (lf 8658067565))) (node (node (node (lf 368645) (lf 3277077) (lf 368645) (lf 368645)) (node (lf 1053937981860438178) (lf 105565330604086) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1646789) (lf 127558517031076)) (node (node (lf 47830836371475) (lf 3227975) (lf 47830836371475) (lf 47830836371475)) (node (lf 8855301943827497320592) (lf 16912466044) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 7315529805) (lf 9224444023324234498218)) (node (node (lf 10805813403) (lf 3359103) (lf 10805813403) (lf 10805813403)) (lf 12416524441) (lf 119311441649815) (lf 111225898279995991999184944)) (node (node (lf 1384613) (lf 15704342535) (lf 1384613) (lf 1384613)) (lf 69823216705567) (lf 1810637) (lf 1153060608667254972))) (node (node (node (lf 9961593105864873607174) (lf 3277089) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 15906218155) (lf 131953878499386) (lf 15906218155) (lf 15906218155)) (lf 118211393151171) (lf 1071984270166999238)) (node (node (lf 7896026205551422750854) (lf 3359063) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12684927125) (lf 7449747535) (lf 132507057873069)) (node (node (lf 2080595991) (lf 11274616837) (lf 2080595991) (lf 2080595991)) (lf 105016045559979) (lf 14564384921) (lf 9445818463007429755056)) (node (node (lf 127004935774371) (lf 12482723857) (lf 127004935774371) (lf 127004935774371)) (lf 1581121) (lf 14967070935) (lf 70926889525313)))) (node (node (node (node (lf 873787397950718084) (lf 3285391) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 89464347826477860678565896) (lf 1032209) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 141300197695665) (lf 17248755921)) (node (node (lf 1204243) (lf 3309867) (lf 1204243) (lf 1204243)) (node (lf 12819243183) (lf 13422805064) (lf 12819243183) (lf 12819243183)) (lf 8560262138234951729288) (lf 136905372803303)) (node (node (lf 7969822190145161560200) (lf 3359083) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 855785096552530070) (lf 62127843418185) (lf 62129856897103)) (node (node (lf 106113677910169) (lf 16643981317) (lf 106113677910169) (lf 106113677910169)) (lf 12953559227) (lf 52232909840411) (lf 140754200363192))) (node (node (node (lf 1368199) (lf 3326221) (lf 1368199) (lf 1368199)) (node (lf 10994736874783114616866) (lf 102265856147496) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 15235342531) (lf 15772442787)) (node (node (lf 10537312403) (lf 3277119) (lf 10537312403) (lf 10537312403)) (node (lf 91880723694654925561987088) (lf 136354877866086) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 129206509461699) (lf 61030211084331)) (node (node (lf 120407194820755) (lf 3252619) (lf 120407194820755) (lf 120407194820755)) (lf 12416639145) (lf 14765555860) (lf 131407411994831)) (node (node (lf 12013887651) (lf 12482723847) (lf 12013887651) (lf 12013887651)) (lf 1564735) (lf 1810525) (lf 141304224768237))) (node (node (node (lf 9887797121271134814212) (lf 3277079) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 3020251173) (lf 126456051843126) (lf 3020251173) (lf 3020251173)) (lf 56629748359235) (lf 61029942616103)) (node (node (lf 84023517546408279781031942) (lf 3424585) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1466515) (lf 15906480331) (lf 9224444022773874507946)) (node (node (lf 10805813397) (lf 3473791) (lf 10805813397) (lf 10805813397)) (lf 136902151184553) (lf 118761685827734) (lf 111225898279994892218925104)) (node (node (lf 30239321546787) (lf 16643981319) (lf 30239321546787) (lf 30239321546787)) (lf 106115691405495) (lf 16980353181) (lf 1720445434923302974))) (node (node (node (lf 1302663) (lf 3227941) (lf 1302663) (lf 1302663)) (node (lf 12684992677) (lf 109964048269376) (lf 12684992677) (lf 12684992677)) (lf 7896134315035445444742) (lf 1071983720075411622)) (node (node (lf 48930482233367) (lf 3490135) (lf 48930482233367) (lf 48930482233367)) (lf 103366039732372) (lf 6375989319) (lf 139104127639757)) (node (node (lf 10805829787) (lf 12482723845) (lf 10805829787) (lf 10805829787)) (lf 105015911276699) (lf 136903762043081) (lf 16779067570)) (node (node (lf 100617059360931) (lf 13422362641) (lf 100617059360931) (lf 100617059360931)) (lf 70922862469153) (lf 14967038111) (lf 141304224751809))))) (node (node (node (node (node (lf 548869) (lf 141303956250817) (lf 548869) (lf 548869)) (node (lf 8486285992611741450374) (lf 14630920282) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 106115691421857) (lf 14967087313)) (node (node (lf 1695919) (lf 3260711) (lf 1695919) (lf 1695919)) (node (lf 3288719399) (lf 131954281152576) (lf 3288719399) (lf 3288719399)) (lf 48933703852103) (lf 66527500755017)) (node (node (lf 84628054252196339615170568) (lf 3178845) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 31339772698647) (lf 14966989007) (lf 139104396091597)) (node (node (lf 14966579355) (lf 13422862408) (lf 14966579355) (lf 14966579355)) (lf 9224227824150620029098) (lf 1777817) (lf 8658034777))) (node (node (node (lf 565253) (lf 3449251) (lf 565253) (lf 565253)) (node (lf 6789194545579406164104) (lf 105563317338136) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 9445602264933595480224) (lf 1153043565163184288)) (node (node (lf 10403094675) (lf 3359031) (lf 10403094675) (lf 10403094675)) (node (lf 12819226791) (lf 136353804124246) (lf 12819226791) (lf 12819226791)) (lf 58829979623499) (lf 16712081641)) (node (node (lf 50031738740763) (lf 3342701) (lf 50031738740763) (lf 50031738740763)) (lf 35737953558569) (lf 14027432137) (lf 61030076833871)) (node (node (lf 12953329817) (lf 1089662) (lf 12953329817) (lf 12953329817)) (lf 16980091067) (lf 122610379350171) (lf 16980599003))) (node (node (node (lf 6198790635083801870468) (lf 3293455) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 129204227498147) (lf 126455112319016) (lf 129204227498147) (lf 129204227498147)) (lf 13490495683) (lf 15235326117)) (node (node (lf 1286293) (lf 3440961) (lf 1286293) (lf 1286293)) (node (lf 132504104607919) (lf 138554169589866) (lf 132504104607919) (lf 132504104607919)) (lf 1053962173398221003) (lf 1630363545428901930)) (node (node (lf 981886983952629915) (lf 3473785) (lf 981886983952629915) (lf 981886983952629915)) (lf 136902151184567) (lf 1540282755513507910) (lf 1974385)) (node (node (lf 11342749859) (lf 13422878792) (lf 11342749859) (lf 11342749859)) (lf 69823350956087) (lf 16980353243) (lf 141304224653533))) (node (node (node (lf 1679517) (lf 3490073) (lf 1679517) (lf 1679517)) (node (lf 7315267629) (lf 12214845494) (lf 7315267629) (lf 7315267629)) (lf 56630687948871) (lf 13208364209916567142438)) (node (node (lf 118209782161559) (lf 3195211) (lf 118209782161559) (lf 118209782161559)) (lf 12550824083) (lf 15906480325) (lf 68726792478797)) (node (node (lf 14832607389) (lf 1089543) (lf 14832607389) (lf 14832607389)) (lf 34638710399003) (lf 48934106505241) (lf 141303419314353)) (node (node (lf 56628003266595) (lf 1106046) (lf 56628003266595) (lf 56628003266595)) (lf 105015911309487) (lf 69825364451415) (lf 70927023841393)))) (node (node (node (node (lf 1597573) (lf 3162371) (lf 1597573) (lf 1597573)) (node (lf 1384489) (lf 15704662122) (lf 1384489) (lf 1384489)) (lf 106115691323553) (lf 17248805081)) (node (node (lf 270353) (lf 3424553) (lf 270353) (lf 270353)) (node (lf 4228243499) (lf 117661166649416) (lf 4228243499) (lf 4228243499)) (lf 99135754527523827993837576) (lf 66528037642281)) (node (node (lf 88520954912905) (lf 3514795) (lf 88520954912905) (lf 88520954912905)) (lf 1396146674501730326) (lf 16040714443) (lf 9298240007368015970476)) (node (node (lf 8191210140627843104918) (lf 14630821978) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 9224227823600260169882) (lf 16711885001) (lf 8120901689))) (node (node (node (lf 1105927) (lf 3383707) (lf 1105927) (lf 1105927)) (node (lf 8560118009301034123400) (lf 126454038577176) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 4765294659) (lf 1925347)) (node (node (lf 12013756563) (lf 3506487) (lf 12013756563) (lf 12013756563)) (node (lf 35737416622121) (lf 128657491050586) (lf 35737416622121) (lf 35737416622121)) (lf 12175328513094859710530) (lf 16712016041)) (node (node (lf 87421711769747) (lf 3441009) (lf 87421711769747) (lf 87421711769747)) (lf 66524279136297) (lf 14832836805) (lf 69826438291535)) (node (node (lf 2885984291) (lf 1187975) (lf 2885984291) (lf 2885984291)) (lf 12953559197) (lf 138003676356763) (lf 16846119099))) (node (node (node (lf 368657) (lf 3178773) (lf 368657) (lf 368657)) (node (lf 129205167055019) (lf 138549740404776) (lf 129205167055019) (lf 129205167055019)) (lf 1614019) (lf 15906414757)) (node (node (lf 30238650343447) (lf 3547567) (lf 30238650343447) (lf 30238650343447)) (node (lf 132504104607913) (lf 16107159664) (lf 132504104607913) (lf 132504104607913)) (lf 6241755211) (lf 130307900137643)) (node (node (lf 2214830101) (lf 3219847) (lf 2214830101) (lf 2214830101)) (lf 12953526441) (lf 1540282755446259734) (lf 62129722499121)) (node (node (lf 1351843) (lf 14630838362) (lf 1351843) (lf 1351843)) (lf 34638576148511) (lf 14832853149) (lf 1153060609606910140))) (node (node (node (lf 385041) (lf 3277083) (lf 385041) (lf 385041)) (node (lf 11879686315) (lf 119859250413626) (lf 11879686315) (lf 11879686315)) (lf 118211393167559) (lf 131407277777063)) (node (node (lf 118209782210711) (lf 3178833) (lf 118209782210711) (lf 118209782210711)) (lf 12685090981) (lf 5436465227) (lf 13429734148749316948012)) (node (node (lf 2214846487) (lf 1187973) (lf 2214846487) (lf 2214846487)) (lf 11584834534455803985946) (lf 1777879) (lf 8892402629997261095088)) (node (node (lf 88859811120685952352403462) (lf 11275477032) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 864796144299262110) (lf 69825364418639) (lf 70927023743041)))) (node (node (node (node (lf 1335443) (lf 3227907) (lf 1335443) (lf 1335443)) (node (lf 89464347790445215167578120) (lf 16644186232) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 141300197728433) (lf 17248788697)) (node (node (lf 1319057) (lf 3162411) (lf 1319057) (lf 1319057)) (node (lf 91277957943850287122169894) (lf 131954818023496) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 128106595147973) (lf 16712016103)) (node (node (lf 7969822190145161576596) (lf 3457383) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 101717107859607) (lf 8781650092566125297862) (lf 62129856929871)) (node (node (lf 10625473221738958618640) (lf 15704563818) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 68723839311931) (lf 1794139) (lf 141303956054201))) (node (node (node (lf 581639) (lf 3244301) (lf 581639) (lf 581639)) (node (lf 58827831894059) (lf 138548666662936) (lf 58827831894059) (lf 58827831894059)) (lf 13624713411) (lf 15504007363)) (node (node (lf 10268876947) (lf 3440955) (lf 10268876947) (lf 10268876947)) (node (lf 62125695672361) (lf 14630764634) (lf 62125695672361) (lf 62125695672361)) (lf 120410282221763) (lf 136904835670185)) (node (node (lf 120407060603027) (lf 3539313) (lf 120407060603027) (lf 120407060603027)) (lf 66524816023577) (lf 14765719748) (lf 132507192090799)) (node (node (lf 11476967587) (lf 11275395112) (lf 11476967587) (lf 11476967587)) (lf 16980091053) (lf 1126021967399051418) (lf 8658067517))) (node (node (node (lf 630789) (lf 3162391) (lf 630789) (lf 630789)) (node (lf 1053944579064430763) (lf 109963377180726) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1679557) (lf 129757540286628)) (node (node (lf 47832446984211) (lf 3342663) (lf 47832446984211) (lf 47832446984211)) (lf 1499315) (lf 14027432139) (lf 8781713157805590528170)) (node (node (lf 10537361557) (lf 3383707) (lf 10537361557) (lf 10537361557)) (lf 16711622825) (lf 122609976533143) (lf 111225344864161882050265136)) (node (node (lf 1417381) (lf 15704580202) (lf 1417381) (lf 1417381)) (lf 69823216672815) (lf 2072797) (lf 69826438225983))) (node (node (node (lf 1302673) (lf 3391779) (lf 1302673) (lf 1302673)) (node (lf 11879686309) (lf 136351925076026) (lf 11879686309) (lf 11879686309)) (lf 127007486173379) (lf 1071984270166999206)) (node (node (lf 1253401) (lf 3408215) (lf 1253401) (lf 1253401)) (lf 103366442500260) (lf 5302214727) (lf 16980484331)) (node (node (lf 4228112407) (lf 11275378728) (lf 4228112407) (lf 4228112407)) (lf 105016045559963) (lf 14564384969) (lf 2056419)) (node (node (lf 100617059377319) (lf 12483436602) (lf 100617059377319) (lf 100617059377319)) (lf 35738356162593) (lf 14967070927) (lf 70926621089857)))) (node (node (node (node (lf 1089541) (lf 3293443) (lf 1089541) (lf 1089541)) (node (lf 97318121824421) (lf 1187966) (lf 97318121824421) (lf 97318121824421)) (lf 141300197695649) (lf 14564335777)) (node (node (lf 1543675923) (lf 3440943) (lf 1543675923) (lf 1543675923)) (node (lf 16040468655) (lf 119861129461846) (lf 16040468655) (lf 16040468655)) (lf 8560262142083443769480) (lf 132506789404873)) (node (node (lf 1269787) (lf 3391851) (lf 1269787) (lf 1269787)) (lf 828762948696850582) (lf 12396576851988690042896) (lf 62129856897071)) (node (node (lf 10805829785) (lf 16644087928) (lf 10805829785) (lf 10805829785)) (lf 106115557187757) (lf 1558297154291458122) (lf 140754200232120))) (node (node (node (lf 1630343) (lf 3162383) (lf 1630343) (lf 1630343)) (node (lf 96218878664867) (lf 105564391079976) (lf 96218878664867) (lf 96218878664867)) (lf 1017924579749298371) (lf 15906709731)) (node (node (lf 1220755) (lf 3309887) (lf 1220755) (lf 1220755)) (node (lf 91882494582086001678942224) (lf 138553901154406) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 129207314800843) (lf 59930564976683)) (node (node (lf 120409073901723) (lf 3375481) (lf 120409073901723) (lf 120409073901723)) (lf 12416639129) (lf 120960776175764) (lf 131407411994799)) (node (node (lf 8338730055520019054755) (lf 12483354682) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 35738356244535) (lf 68725718605853) (lf 141304224768189))) (node (node (node (lf 1286289) (lf 3375385) (lf 1286289) (lf 1286289)) (node (lf 4094009387) (lf 128655075131446) (lf 4094009387) (lf 4094009387)) (lf 47834058006599) (lf 61029808136231)) (node (node (lf 100615582834835) (lf 3457353) (lf 100615582834835) (lf 100615582834835)) (lf 12550856883) (lf 14027432133) (lf 1941613)) (node (node (lf 12684894365) (lf 3506559) (lf 12684894365) (lf 12684894365)) (lf 136902151184537) (lf 999917878962077846) (lf 132507192074449)) (node (node (lf 56627600613411) (lf 16644104312) (lf 56627600613411) (lf 56627600613411)) (lf 106115691405487) (lf 16980353229) (lf 14093889002892771967038))) (node (node (node (lf 1433735) (lf 3309861) (lf 1433735) (lf 1433735)) (node (lf 15906218149) (lf 117660629778496) (lf 15906218149) (lf 15906218149)) (lf 8486430125394151096454) (lf 1908841)) (node (node (lf 48929945346057) (lf 3539287) (lf 48929945346057) (lf 48929945346057)) (lf 103366442385556) (lf 7449862223) (lf 139104127639725)) (node (node (lf 10805829783) (lf 12483338298) (lf 10805829783) (lf 10805829783)) (lf 138001528610987) (lf 119311441666201) (lf 1024121)) (node (node (lf 127005338427555) (lf 13422960712) (lf 127005338427555) (lf 127005338427555)) (lf 96718788228421268288241712) (lf 122610245099727) (lf 17249050865))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 17249018049) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8486322021408760414342) (lf 15435874321) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 141300197744829) (lf 17248805085)) (node (node (lf 927837191354318982) (lf 3309863) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 4228259887) (lf 136352327729216) (lf 4228259887) (lf 4228259887)) (lf 99135754527527676485877828) (lf 66527500754985)) (node (node (lf 84628054252200188107210760) (lf 3277151) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 34638307581975) (lf 16040730831) (lf 139104396091565)) (node (node (lf 12819095703) (lf 14362001413) (lf 12819095703) (lf 12819095703)) (lf 9224227824150620029082) (lf 16711885001) (lf 8658034745))) (node (node (node (lf 1122437) (lf 3482023) (lf 1122437) (lf 1122437)) (node (lf 8560118009301034123428) (lf 109961363914776) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 9445602264933327044768) (lf 1153043564894748832)) (node (node (lf 12013707411) (lf 3408183) (lf 12013707411) (lf 12013707411)) (node (lf 16040452263) (lf 138552827412566) (lf 16040452263) (lf 16040452263)) (lf 58829979639883) (lf 16175145161)) (node (node (lf 50031738707987) (lf 3285391) (lf 50031738707987) (lf 50031738707987)) (lf 35737953558553) (lf 16174948557) (lf 61030076833839)) (node (node (lf 7084274890716363292816) (lf 139271) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 139100906021037) (lf 138003542139035) (lf 16980598971))) (node (node (node (lf 7379382255801213173892) (lf 3326223) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 129205167038635) (lf 128654135607336) (lf 129205167038635) (lf 129205167038635)) (lf 13490495683) (lf 15906709701)) (node (node (lf 1237015) (lf 3473729) (lf 1237015) (lf 1237015)) (node (lf 106114751766697) (lf 15704506474) (lf 106114751766697) (lf 106114751766697)) (lf 1679437) (lf 138004750246123)) (node (node (lf 1286173) (lf 3506553) (lf 1286173) (lf 1286173)) (lf 101717107875993) (lf 1540282755513507862) (lf 62129856913457)) (node (node (lf 11342749859) (lf 14362001415) (lf 11342749859) (lf 11342749859)) (lf 69823350956079) (lf 14832853149) (lf 141304224653501))) (node (node (node (lf 1679533) (lf 3522841) (lf 1679533) (lf 1679533)) (node (lf 4094009381) (lf 105565599039546) (lf 4094009381) (lf 4094009381)) (lf 98531217821735768159698950) (lf 1612349146650951718)) (node (node (lf 100615985488019) (lf 3244363) (lf 100615985488019) (lf 100615985488019)) (lf 12416606373) (lf 15906611405) (lf 68726792478765)) (node (node (lf 8117414157133615939732) (lf 139269) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 34638576050203) (lf 66526426882073) (lf 132506789224625)) (node (node (lf 56628540137507) (lf 10200743953) (lf 56628540137507) (lf 56628540137507)) (lf 105015911309471) (lf 52232909938719) (lf 70927023841345)))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 1204359) (lf 1204359)) (node (lf 57727649128487) (lf 16107044881) (lf 57727649128487) (lf 57727649128487)) (lf 141300197744817) (lf 14967054497)) (node (node (lf 401425) (lf 3457321) (lf 401425) (lf 401425)) (node (lf 4228243495) (lf 119860189937736) (lf 4228243495) (lf 4228243495)) (lf 99135754527527676485877768) (lf 62129453998121)) (node (node (lf 101715631349909) (lf 3359079) (lf 101715631349909) (lf 101715631349909)) (lf 11437260579666835849238) (lf 14966972615) (lf 1957999)) (node (node (lf 1318945) (lf 15435874309) (lf 1318945) (lf 1318945)) (lf 1548349) (lf 14564270233) (lf 13872528070709319761976))) (node (node (node (lf 73735) (lf 3178761) (lf 73735) (lf 73735)) (node (lf 8560118009301034107016) (lf 128653061865496) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 5033730115) (lf 1859779)) (node (node (lf 801725406134829203) (lf 3522871) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 62125695688745) (lf 131956025983066) (lf 62125695688745) (lf 62125695688745)) (lf 113813212455107) (lf 15638012073)) (node (node (lf 102815008792731) (lf 3457393) (lf 102815008792731) (lf 102815008792731)) (lf 66524279136281) (lf 14832836757) (lf 69826438291503)) (node (node (lf 2886000675) (lf 10200743943) (lf 2886000675) (lf 2886000675)) (lf 16980123837) (lf 138003407790235) (lf 1135045110511911098))) (node (node (node (lf 630801) (lf 3195157) (lf 630801) (lf 630801)) (node (lf 129205167022243) (lf 11275321384) (lf 129205167022243) (lf 129205167022243)) (lf 13758963909) (lf 129757943185604)) (node (node (lf 47830836387863) (lf 3178821) (lf 47830836387863) (lf 47830836387863)) (node (lf 7084346957107568115856) (lf 138555109113976) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 7315497035) (lf 129207851638955)) (node (node (lf 4093911069) (lf 3391869) (lf 4093911069) (lf 4093911069)) (lf 12953526425) (lf 122610110881991) (lf 62129454063665)) (node (node (lf 11611218085) (lf 15435874311) (lf 11611218085) (lf 11611218085)) (lf 69823216705591) (lf 139103053766861) (lf 1153060609606779068))) (node (node (node (lf 647185) (lf 3178785) (lf 647185) (lf 647185)) (node (lf 11611234469) (lf 126456320278586) (lf 11611234469) (lf 11611234469)) (lf 127007486189767) (lf 128108608413863)) (node (node (lf 6715326495144419672198) (lf 3211601) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12685090965) (lf 5436465223) (lf 16175177963)) (node (node (lf 4228128799) (lf 10200743941) (lf 4228128799) (lf 4228128799)) (lf 1414163272302936090) (lf 14564384969) (lf 9445818464107209818288)) (node (node (lf 96218610196643) (lf 12214255633) (lf 96218610196643) (lf 96218610196643)) (lf 864796144030826654) (lf 69825364418591) (lf 70926889590897)))) (node (node (node (node (lf 1597587) (lf 3252619) (lf 1597587) (lf 1597587)) (node (lf 89464347826474012186542088) (lf 16912449553) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 141300197728417) (lf 17248788689)) (node (node (lf 1450129) (lf 3195179) (lf 1450129) (lf 1450129)) (node (lf 11879702699) (lf 136352864600136) (lf 11879702699) (lf 11879702699)) (lf 7969930299079227113608) (lf 15638257865)) (node (node (lf 7969822186296669536392) (lf 3506535) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 105015642742935) (lf 1712209) (lf 62129856929839)) (node (node (lf 10625612834976808796176) (lf 16107044869) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 68723839311901) (lf 52233044189259) (lf 136904835801273))) (node (node (node (lf 1122439) (lf 3260685) (lf 1122439) (lf 1122439)) (node (lf 58827831861283) (lf 10201579544) (lf 58827831861283) (lf 58827831861283)) (lf 15235326147) (lf 15504007331)) (node (node (lf 10268876947) (lf 3522875) (lf 10268876947) (lf 10268876947)) (node (lf 62126769446957) (lf 128658296356966) (lf 62126769446957) (lf 62126769446957)) (lf 129206375243971) (lf 9150666052579047833768)) (node (node (lf 120409073885339) (lf 3195253) (lf 120409073885339) (lf 120409073885339)) (lf 66524279021593) (lf 14765719700) (lf 132507192058063)) (node (node (lf 11476983971) (lf 12214255623) (lf 11476983971) (lf 11476983971)) (lf 16980091037) (lf 1126020867820175514) (lf 8389369917))) (node (node (node (lf 368669) (lf 3211543) (lf 368669) (lf 368669)) (node (lf 1417261) (lf 117659958689846) (lf 1417261) (lf 1417261)) (lf 1630279) (lf 129757942939812)) (node (node (lf 47832447049751) (lf 3375433) (lf 47832447049751) (lf 47832447049751)) (lf 1532083) (lf 13758980293) (lf 9224444023324234301610)) (node (node (lf 12684861595) (lf 3408255) (lf 12684861595) (lf 12684861595)) (lf 16711622809) (lf 122060287959238) (lf 111225898279995991998988336)) (node (node (lf 1368103) (lf 16107044871) (lf 1368103) (lf 1368103)) (lf 69823216672799) (lf 1810589) (lf 1720445434923434078))) (node (node (node (lf 1433745) (lf 3178789) (lf 1433745) (lf 1433745)) (node (lf 12685025453) (lf 138550948364346) (lf 12685025453) (lf 12685025453)) (lf 127008023044291) (lf 1044962122311188646)) (node (node (lf 18143619768329) (lf 3424599) (lf 18143619768329) (lf 18143619768329)) (lf 103366442500244) (lf 6375989323) (lf 15906726093)) (node (node (lf 6375596055) (lf 12214255621) (lf 6375596055) (lf 6375596055)) (lf 103916399583387) (lf 16711885015) (lf 2056371)) (node (node (lf 127005338443943) (lf 12885426193) (lf 127005338443943) (lf 127005338443943)) (lf 70922862583841) (lf 14967070879) (lf 141304224751857)))) (node (node (node (node (lf 73733) (lf 3326211) (lf 73733) (lf 73733)) (node (lf 128104447402149) (lf 92369177608216) (lf 128104447402149) (lf 128104447402149)) (lf 7121298999747529801888) (lf 1153043565163249872)) (node (node (lf 1812127763) (lf 3178801) (lf 1812127763) (lf 1812127763)) (node (lf 11745452199) (lf 126458199326806) (lf 11745452199) (lf 11745452199)) (lf 8560262142083443753096) (lf 132506789404841)) (node (node (lf 17044376608787) (lf 3441003) (lf 17044376608787) (lf 17044376608787)) (lf 855785096552431766) (lf 12396716465226540220432) (lf 69826572574799)) (node (node (lf 12953329823) (lf 16912449541) (lf 12953329823) (lf 12953329823)) (lf 106115557187741) (lf 1558297154291458074) (lf 136904768684216))) (node (node (node (lf 40134926082057) (lf 3211535) (lf 40134926082057) (lf 40134926082057)) (node (lf 102816082665643) (lf 109962437656616) (lf 102816082665643) (lf 102816082665643)) (lf 1613893) (lf 15638225093)) (node (node (lf 10537345173) (lf 3350935) (lf 10537345173) (lf 10537345173)) (node (lf 91882494649641645491191824) (lf 15436071014) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 129207314768067) (lf 61030076604459)) (node (node (lf 120409073868947) (lf 3408249) (lf 120409073868947) (lf 120409073868947)) (lf 16711622839) (lf 1761367) (lf 1080995317913600174)) (node (node (lf 1351717) (lf 12885426183) (lf 1351717) (lf 1351717)) (lf 35738356244527) (lf 1567320846287601692) (lf 139105067180253))) (node (node (node (lf 1417361) (lf 3408153) (lf 1417361) (lf 1417361)) (node (lf 7315234859) (lf 131953610063926) (lf 7315234859) (lf 7315234859)) (lf 56630151028807) (lf 1612349146718330950)) (node (node (lf 118207768879251) (lf 3490121) (lf 118207768879251) (lf 118207768879251)) (lf 12282388643) (lf 14832771277) (lf 68727060930667)) (node (node (lf 14832378013) (lf 3539327) (lf 14832378013) (lf 14832378013)) (lf 136901614182553) (lf 122060220711062) (lf 132507191877809)) (node (node (lf 30239724216359) (lf 16912449543) (lf 30239724216359) (lf 30239724216359)) (lf 106115691405471) (lf 16980353181) (lf 1720444884026638398))) (node (node (node (lf 1695879) (lf 3162407) (lf 1695879) (lf 1695879)) (node (lf 15906349229) (lf 119859653066816) (lf 15906349229) (lf 15906349229)) (lf 8486466157489772093574) (lf 66528037642343)) (node (node (lf 48932092846103) (lf 3178841) (lf 48932092846103) (lf 48932092846103)) (lf 1499191) (lf 100949364644900102929465414) (lf 16980517101)) (node (node (lf 14966595743) (lf 12885426181) (lf 14966595743) (lf 14966595743)) (lf 138001528610971) (lf 136903762043033) (lf 24965513336)) (node (node (lf 127005875298467) (lf 14362001425) (lf 127005875298467) (lf 127005875298467)) (lf 96718788228421268288241696) (lf 122610245099679) (lf 141304224686273))))))
set_option maxRecDepth 524288 in
private def p2473894 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20b4458895306d20e3c1fc897f166e0d4448d87e108512216155818f1142235c41688b112a624141b4897b168625fc442839b12012416155818f071e0fe44bf888512030d4421448df8d2a1e62442c7e1100a268c4cb871f0fb11c56063817301f203ec0ef81e30e4a263c4c38b4f13061c544b38025003e00144b08073107a21044078817167a234c3c78467128e216e246881b9052237a38ac30701f603e40b980510002228446e8827128a1e3c3f083fb167a1df44bf880f133e0ebc434812b168e264c1b3c6f50f461f32029c1d7018e0a2c38a836703c625dc029868716a911962c3879880a725dc0b980fb01f2031c02889670046007c4b0821b1112223c416882711e624044878945168a266c3c7877d00a61194039883d101e21bc0cb85bf8fd6268a232c4650a8a13f432f405382e6031c02a805300a2259c001800112c2261c06d885510ae21644078813102e24144358897108204ac11d8073094e2d342df859c86cf1c540b9828b16620d9c0eb80fb01f2031c029805112ce000c0008961131e2d844bb81ed10fe22044418885101e204c40b881b120a21ac44b884110b604ac11d807301b6129c2f18b6316cf19f431586750cee1c3c22b89a30a8a1f7c5b2c8f7128625625b1c05500a2008c00f821b111220b4480859d168a266c3be85be96c3263c0eb80fb01f2063c063896912c6009400f80d1130e1c9433e889913362cee59c89830d1e265c31586750cee1c3c39c845713462d7439b808712a620b446b8b3b09112d7e1a888050f352d763ec87e116af15dc3cc4b3b8a2e15dc40185fb0c4d226633e8691130618ac23886768e4b261c4c78967004a008c00f800512c2086c448882911be2d3c4c188a1091a01cc23388411276234a38ac17305162cc41b381d701f603e4063805300a2259c001800112c2083c44c812b0e2a25dc392898716762d5c41688f316b201cc41f8813112e08ec4b3896100e620f44078b57105a254c59e89a316b71c8c3ec4b598bc611942a24b578556063c49e8b4513361e3c3f083fb0efa25fc4cf874b86721d2a59dc9770516075c4b3800312c207b443f8883101e205c42080730bc62d5459e878f127a20b44a9891a8e4b25dc14581d7018e014c4b380030002258429f80db10aa215c42c885b101e204c40b881b112e2104442823b00e607b43928b3b16ab2d144cd4b5388ae197a59dcb3d0f1e24f441689530fb2268a38ac05102e600041458b31113204ac107836701f603e40638967004a007c002896101a2078c4c3898f0e2a266c59d8073107a21044078817167a234c3c78467128a209c46e848d16a3260c5a7c471169315bc2ad4b3b81a2261c0f1898f041e0a2c07d80f9018e014c0018b47047622544078b3d16752d1e27580d1130e078c10781d701f603e40c780c712d2129c5a387e107f625fc5a489831142235c41689010efa267c1d78b4d0b3a16ec3e986ff0e1215b42958628969b17845a5c56d0ab12d264c3898f08e218ac34b8676968f261c4c78b3b8f1e24f44a2882d104e254c46e88a1130611c448d85e10aea157238ac987131e2cc4028896712c22ce44c1871500e620f4407886f1686065a59bc5e116511c56029805112ce000c38a8b430476225459ac80f10de065a450c025003e2cea38ac4a700a2259c5a187151142206c439819692371f6c4d1474b875e10a238ac05312ce009400f82bf0e2a146424888d7105a246c4a98b350e961b0244cc20f0516075c07d80f9018e014c4b3800312c221a4435886d101e204c40d883f10ae220444c807304762cdc4bb8b33121e20b449e8b4513362cf43c74b4585aa0cfc18e4b3790de083c0eb80fb01f2031c012801f01a2078c4c3898f166e260c5a2899b167a1e3c4a2882711ba2cea5a2cb3f16870ae44cb85770d362d064018798967f01444b38196966f227c2388b3913362cf43c7893d105a254c59a82b9166e265c387869d0cf12cd60298967057e1c5459a4b3d90de01444b383fb032d2cee24684ef09212ce6238857b0ab52cde1fd8b3595e2268a599c0030002258406d81ed08ca1c9432f4b3180a601440018001025208e4436892711312cbe4aa890e965b115429882fb075a2cae1d58068962b136458a4b298ae21562593c28304712c96471894b119d2c8e329865109ca1c0c0344b1d8a222c72590c2a90e6e021a58fc95512352c7615480869637136c13980689633243c58bc95511112c5626d87ca962718c43bd4b1181ae03545854b0f86121984586c8ab122b24c448a4b0b83ce07a4576caed000d2c2609f85b4960f03441854b0583c60c22581c6330ef52c062e7806895ff1b4c36d827f09b601a257ec83f1067016c409883295f71c44330480d901a001a57cc00700b620344a5883095ef25544524af5921e197a37ec6fd0df601a2579c2d707360e1a578c3cf0fb12bbe238855695db01cc408894d107d2bae41f807295d3255449e4ae7886e10d43684ae583f219da571c44d0a712b86061853895bf2b8c5428a5315be0cb41978323147a2b845124ae395c6297c55c83290f1e19f4342864f08a62a52571cadf06460ca4199833514722884570c1d301860be256fc78f0cfa19fc345864f08a62a4256ec1d30ca52b6e5298ad9866628e256bc0c5018601a44f489f1064e27e256ac029014a05540a0807500d1) (ReplayFast.packedGroup 6 0xc6a402c827111d00163e787cb076a0edc002426b831e0474063880507762e944cd8b8f12fe268c1358ba2974f112429a4ba5900a0eec08e80c70efa267c5c7897f13462e845d1c97b079e2e2c4bb4ba18f4e2bca5cfc70b00d109ae1a882d707362bcc20f838305ea1eac1358297172306d41294b8f934605cc028800112c20f0c1e2812901b621ac4a68856929f25444a74881878a268a402c987000603e40b980c700a200044b0888113362e3c4c78805061225dc06d8857102621ac0948b9112fe25a44b18b45171608041f1808708f215c42ad4b938c561a543394b9186c60fcc5c84805972625cc40289a2973b201c3cc4b938d462d1a5c7c8811336261c00180f902e6031c028800112c22e3c4bb80db10aa215c4d1880f102621bc4358129172625cc2bb8b9697270d8c4c3805112ce065c1f98b92971f008c00f8309114a20b44448b7112e62e3c10b4b9b851208425c8c57705aa2d1419f831b04022e425ccc5710f392e5e011801f067e1e7c3ce867d172a085c58bcb1712a52e563f088030fb21c644cb4b938aee0d2416a8b45063607d45c8c3ed0bf615625aec57116871a543cf48058046007c45288a9105a209444489590422085c5a1867d12fe2d741a887470f3620144cb4b8f8cfa1a0c3448997130615ec5a04b838f4a16d2440c987000603ec07c8173018e01444b3800112c222044bb80db10aa203c4378b8912e62e0c416895313462dec0cb4b8d8bc215625c5c2d506720c6a5c4c96912c600743be899f05aa0cec5b981d303e20bd417c83b5076e02f4034801b08aa1c243178654970f085c5c28888910322044b98b83170b20b4452830890ff21fc4474b838046007c444821716a31a1c3488b51131d2e062ff855e96f3074c17a488192d2007418488a5115220b4412893d12b2220433e8b79131e2df44bf877d133e18ac0e9834d075e194417e87090e1603140344b7f859a10a25bec9a316f71fac5a687da96f3220433e867f0d0a265c4c1877d133e2dd622981d30dfe195a450c70f0ce922060c78969003a1e3c3f0877d133e074c2df897f075e0d3417a842905fa1ddc16380c50f9a001638480688007001400180d112ee25cc0eb80c716e507ae1d2899e80e317042da4003800a25cc0eb80c716ea22844c3800512e603ec0b980c705fe0c1c0018071133506362bb8b4080e319f45a340038cfa25cc0eb80f516f62de44c7818f0c560fcc4c7867d03ae04744b4896300aa01444b38025003e000c00089610cee19d422b847108f21c3c4c1868b132e1ce404389a30bf61fac0c687d907d2254c1b1882d0252235c434886b0912203c40988ed1102147c03881ea96f71a145b0898296f324144bf4b77876201a2450c00512e6075c06388a116eb25dc5b9c2d506760c72450c987000a25cc07d80f902e6031c18388a113362dc63568b4696df1fec3ce4b6d8ff21e725b5c4570ab52d8e2bb879e968f15dc59ec3550f3d22864b9898701ea228459e81d7168e2d8c4b1877d133e15b42ea85590ab617e45b4c47d16cf113429a4b63930e2d862ba8b598efa267c5aac4530baa14d25a3cb4f130618ac012801f0cee115c24688dd104e251459fc5bf0f1d2cf634c898f0d52265c4d18b3b8fd21c643c787d9167324f459ac95512a522864bf897303ae2284482c96912c600743be8b33133e011c0e9834d12092cce0e9834d045522864b9805112ce25844508699131e07a459948a18d32263c357898308be228435488d7132e20b438d8af4966701cc59a883c9237197c597893c920b114c1d786530ef20bd2458c9450f1d221646e887f92622512002c1d701f603e40b980c7000a22c4068897716aa25dc107867d03ae063c4b489630d1a1a1c3488997131e260c31586770cea11ac237870f0e72221404389a312f621fc480828f120a0c841f1897f0fd61f642948953105a23041fe8395133e1ff42ea85810c5124164b1801d05c20b7c00d490192ce000c4b0807303da2104441c93b110521fe343898f12ee19f40eb862b13461a444c1867708de22144bd805112ce000c4b080710bda07b443f880f10de2d9c1e18196916300140eb80c7130e014c4cd88b1168a25da458c1d700a6266c33e80fb031e031c4b48963004a007c18381e31676263a44cc3510f35014e3438899131d00160eb80c7000a03444bb805316a9221616e88b10641014e00280d112ee075c07d80f9018e008c00f8885000a03444bb80fb01f2063c0b9811d018e25a44b1805112ce000c0008961050a014c4bd812905ba21a4435880f10262cf441f885711021e3c03981ed127a13ac41688f3121e2d64599898b13261eb4458838d049a021c2fb818c916325a44b183e707ca021a029c00501a2014c07d80f912020fd41fc83fb0f1e24f441688b106d124064bb81d7018e25fc16a872586720c72002c05303ae03ec07c8173018e01440008961000a25dc06d885510ae203c409886b02521c945aa48d38ff60d143ce472592ee075c011801f0e4a221610d888f104e25143c782d5063a16fc19c897e8e4b21bc59e878f127a20b44588b3f07ea0fe41b4471588a6127a002c98700a603ec07c8173018e0c1c0f181df131e1c9438a899b1672260c1558987131e063c0288967004a007c002800112c22214039883f1082204c40b886b11a604a4233848d11ae)) (q (ReplayFast.packedGroup 6 0x1fa4275421d843a268a275c96912c601544b38025003e2e2c1f083e3010e13ac2fc851f0abe115c23684891305014e4b38023003e25843ec87db00a62e242f481d712e62e6c039421d8e8e2f1a094cb33060601440b9800112c209ac17f80db10ae204c43581290006031c10e83458776031c5c58344974311c4339421d843a2e3e19b8bb4843b008400f810910ba2184432882d104a20a44a988c5128e087427f897e96b320044cf421d8fc20ffc2008395043a267a599cb590605124e1dd8ba2868b2e3c4bf4303933601440b9800112c209ac17f80db10ae204c4358129130e031c1814307854a021a181cb4517460a941818571177d0c0e403836306050c161a288070f390c0e1f6818b165109ae4c38003023a25dc135897f060a0c0c18384931666266c4d183bb079e25ec3be8ba1133d13ce27987d6966725fc0118021003e2ccc0848863104e223c44c867d042e25cc1ad8b9896672f944bf49058046007c33e86b51765124e1dd811d100e266c3be899f1742268c1e7897a860b000c07a8021003e2f7c249830517d204244328829128e2ccc4d1405392d2258c00e878f00a619f4482804496672fac4cd81d712d2258c00e8b61008e014c3f187e9133e265c37f85d5075e1f4a029c78f0cfa014c599897297db17cc2ac4beb8ae22e1a5f4cbe517cf2d644cd4be58ac22e1e1a8879c89272f7c001849316620c8c1978b991335124e5ef80c701fe268c2b08b8713361e142494be38e0e01a25c3c023003e1e743cc835b0cfa2e1c4b94be195ee22225efc801100e267c5eec77d13352f6e4a38b85921a219259bc7db1306216c4ae4b318042007c0848b8510b913fe4008bc689272cc42ac426b930e031c13584ff171e25dc4c38b370926268a5ebc7990d621a844a08997131e2f4638c87d88927158419383f31752124c4cd4ba992c62ca43cc85e10ab6143c4a087db16d31f9c3f6899f132e1ac434d85d516d12cde4bb8b37130d2e563f08b950fb6263c2f084710ab92cde4d183270fc22d6459b899a96931c8c3334b3796522cc62f087db1283256441288a9061123ae227853490d322944aa88c089ff261c135856112ee0c9c0018173018e0c1c59884ff10d2266c475899f13461f9c47fcb290f3a1e642f08ba9169123ae59b89a290d30fcc249c493178d20fe412894089ff261c3f089a317be266c5ed8bdf023a2f744cf87e112ee0c9c1f9805112ce00044b083ff08022f5c1c78395050a256c4bd8129104e0b5c434886b11d6203c40988ff107e13fc039456b85722f4227fc9871336268c2b08b290bc2062c2ad83ef08ae0a841c587ad0f56262c4c98803094e1ca42b589970a3213fa5efcbc717bb2f743fc899a97bb15842b48b5513052cc62b0832717ba268c59b899f0fce2cc42ac88c10bc22ea259bc561064e0fcc249899b0f321e745a4882d12a62f2c4cb87ed166d2f2e34d86b317be263a5a4c8891795124e2b080f512d215a44c185d50a6a14dc5a48559092617ec314815b034d2f7e0f1897297bb158419387e113462d644cd87f9133e2cc45edc8c1105a254c59bcb370fb52cc608e805112ce00044b083ff08020e3c1ca828512f604a459882d710d60e1c40987ad0f5620fc2ac898b132601cc2f08729094e1f6c4ab8823123a1b125acc5610ad22d644c14bd988a614d25e8c973179b1ad459e426b92ee0c9c0018021003e042442e882d114a2f341dd83090776218441288c510ba20b44a9817304d6267c5e88bd7877601444b3800112c20ffc2008395050a04a44358813107e01cc4d18bd58fb613f43ec4bcd90ba20b44528bcd13462f4e1e28308979b05cc183826b133e2f345e8c7e713452f364308825118a21744168953023a01444b3800112c20ffc200838f072a0a144bd812905ae21ac1c388130f5620fc4d1899300e61ca43ec426b90ca20a44a38861104a231442e882d12a609ac4d18747133615dc5e64bcf80e604ac41f894d10d52f364318827111e1e743cc8bcb97960d544b94bcb8cfa008c00f81e30436263c15c869b132d1d1e3f584010fb21e3c155870f0cfa1d1c4cb86ff0ed509ae3f08401043b268c3f087d90ff21ff44cd89970e8e1e3a001c0c704d60344001821c8b7f1134257843c843b25fc4bb818f0b7e08744cd8bc9868a201c5cb421d843a2f1a5d5cb390fb508760c7880112d2258c1f083e3010e0ebc16a833908520bd418e82750366087416882050dfe148c3498b210ed116fe4bb8bab0b7e2f1e3be899e978b1c7c3eb4ba9905a254c3ed45bf92fe25dc4008427875e0fde19c842281f30b34213400384d603444bb800301f603e406385bf07760fdc5d583bb17512f0e1d2838697830b7418d45bf84d603444bb800301f603e406385bf133621fc5de4bbf867e1e725dec33f172f160c3ce487f9346160c5a2833f0f3e2ebc34a8973172e263a2dfc969003a1df44cf85bf0baa21fc4cb87fd0dfe1f2c3e98775076a0edc0348bbb88aa2ee629d8bb785e6195243fc87f176b2e244b94bb3842e25ca5d8c88f07fa209c4634baf8cfa268c0fc86b5131e260c5ca846112b624543314bad891a25cc23081f9131d2eae5d1899a97530b543be899f0baa25a400e8b89063625cc43f89970ffa1bfc3e982ef076a0edc29d8ba588aa01a243fc023003e0ae4346821110fe1e3a5d1c2d5067e) (q (ReplayFast.packedGroup 6 0x44b7858b000225bc225800112de0d5c063896912c60074061811707f21ab4024444b86ae1e7a1fcc3570a8508764aa88f280a30ae410d400180a2266c2df80d112ee0874000421180e60f6442189271175014e28b8624800b074c3548650800316fc068897700a2266c063800112fe25a44b1801d0efa267c16a8b8b06720ebc1f083e3063a0bdc17a8087018a02f40d981d5003601a422587090bba12bc29084e8800316fc0688977019e01444cd80530002031c3be8b89133e25cc4d18969003a17543a380050fd6008c010801f0f4a1e8c3d3898b132625ec2f283c30fb6254c4ab882d10462174444893d1166240c084878f06e20dac2d08687046a0fe4253890104211d1e3fe87470d1a265a432c67f104f118432f465b8c5a1dea2dfc98700a2266c063896912c6007432d897705aa209c4bf8b8b06720f841f1831d010e1df45c4899f075e0bdc17a80c5017a07540e6801b00d2081431a84730b7d20a60e986a90c5a1bbc32848278cb625dc4c380511336014c06380230042007c19a8b8912e62d4459f893d128a251c41688271052254c4478865043604241fa8b7c8e8f0cd4011801f0fc21e3c4a28827111e086c15c87fd132d13ce27884f28cb701444cd8053018e25a400e87470cb625fc3be899f075e2584385870900d2177c06287cf0a6e14ec3bb864d165925864b4801d0fa61f342ee85df0eea1ddc03481d50caa242e29982fa908f0d345bf465b930e1df44cf89a3004a007c1e2865b031e2dec4a98b610ada175441689830ab618a446b88468cb71fac1978021003e042432d88670f1e20ac4a4484788ae145c24447478e8e25fc4238b5890ff0b5c1cd82f4908f01445ee4821869a0b3420f47478fc201444cd832f130e014c0638bdd133e1ff45b089a3132e260c1e2868b0f1e24f4416895316f5196e33e801f0042042442e882d12a60f1459887d903ae196c387898f0c5619d207ac90b01b701cc410884680a3031c06d80d112ee21fc1918053172e1d1c5d18b4500a20a9416a8791064603d41f9833112e625a44b1801d0b0e074c02382f905ea08bc29880c504ee195c034870105a51d1e191879f168a1d1c4b9833100a11d1e33e8025003e2f3435189830e8e263a43fc0db01a2031c43f858312cd21fe4bb8ba3168a0eec0eb887e81b7261c06380db12c215c4191879c92c315c4028896912c60c9c198897712e62e8c5a281f50ab61564287818b010d036e4c3857101b625845c3897e92c3031c029898701b625824b3cbbf12ed2586594855b0bc21e7428789a312c20f144b3496188ae1e644b18b6912c12c86219847c92c31e6433e8025003e258459b4967867e25da4b0c7990d421ad45df898f12e625dc0f18bd681b701444d180db0776031c1e28ba312ed241639687d691ff1ea43bd40db930e15c406d89a291270cfc3cf488d8bc21f6a06dc7e1130e014c0638b290ab6178422b80db1306200c4cb8025003e1f6c4a9882d11ae123433e868f168e25ca06dc60717b1014e07d80db00a52206380806890d70ebc3e7449389262522029c05317cd124e10b81299056224a029c56100a625fc07fc807170d014e094897700a603fa0f5c943111903fe2b08bbe80a704a44bb898701fe031c24989a3168a0cfc2b0879f0cfa075c3f08023003e014c4b98217111220b44a98b8d0fb504a64c381291102268c07f8561018e1e640f587ed132e2f2c5d441eb81fe158406388ff0ac22ea2094c98701fe03ec063888113461f842b08023003e014c4b98803132e0ae420088c1118a20b44128953111a2e5410d868f1305014e2b080038d5a2cf2000c00302e6031c02980d112ee036c094899b000207ac10ec337066a25cc4bf82d50646087242cc3af05e907ae1dd81eb171625fa0f5c01f004204244318827111e0eec16a81eb12e621640eb832090b3008c00f82170cfa1a1c348868d131e260c4cb877d0c56267c37f84ff88a6193a0f5c2d50676268c1e18b7912f61df40f54001800225fc42c84fe90ab1c043b944ff800225fc27f8021003e04244318827111e21544b9833905aa25a44b18023003e2e2c18e83e107c6075c0438217042219f4343868d0556263c4cb852316421dc242ac34110a9216e3828be290b30c8c19b897310ab0b5410ecb79075e2f1a000c021003e0cd4084885d10c2219441688251052254c462894700020872094c05301a225dc063849302511d1e3a38461102f216c48b4129818e05cc001805301a225dc06d81291779204e23087190cbd1d1e33e81d703f21ad44c7898308c2198a094c12900a115ae2c385438d561e7a094c129066225cc5a281d7175e13ae2c18b3c84d711842a24129803e00840848863104e223c46e885d105a254c4308825118a04a4135434587b62f02181c1f90ce909ae0128023003e2d1419f81d70f3619f44828217175a260a094c00100a3201c4bf40018fc210044d1805112ce00044b087db0fb217b42f28289179d036e0688977018e15842b385650a8603fc4cd8983177e124c3f08807100625fc4cb89a30fb6254c41688c10ad61002029c00302e6031c028800112c2261c13582ff01b6215442b8859101e204c40b88ed10d621040958303166604a41a28b8f01ea008400f810910ba21844318865105a2094413882912a6231444788dd128e08744bf89a300a6) (ReplayFast.packedGroup 6 0x114432b4cdf8dee1b4426b864e8de31bc4379806899bb091c1c2483d907a01ca149c29305220c2266dc1b5070920e602d8909107133662f2854499af0aac1174cd588ae155a669c1a308492046408800691a325344684cd198561d4a667cb6517cd33360f3866099971c8c3eb4cc9849e0e12614c6ad0f35243e614890e980b1ad46024cc783a621fa662c94f1255330e228864e95ff0e341c2815715fd330636e875a91031c0c4404cbf8f521b4a65ec1f9063132ee1e7836a99732bc43ec8cb78786294a65ac1ff0641310e2e587cf0b6a16c413f8157162a01a21f5c0d1188632321f4c3eb01020fa2659c5ef0fb530b66168af0919718dc4654c8d81a215942a44943991a1f62489c6651226250c4ac87d899630ae41e183fc995f11ec28185110ed917662ec85db00d132b60c583ec99570f8c070831a99530c94653c3bd061132960e386509933078c64c865e860f00ec1834ca3805200ac29c4ca18ae214da41ec94b1079327e21a84c2993b00a4015853a993731f42a24c99961a0c2264bc2b90eb530d604c809308ae118461a4c6d8b0e31b264ac7ad19270b743bd486192862182646cc8d12b532462e08c4a991f0ae420048db9286236a577c56f15dd22be46688ae991b245432f46cf8d9e0e32645c7190e2628243198a0c9913074c1124c87815a0502642c62b19070b543bd4c818a66044a63fc5450cbe31f648a88f898f3026404989ad00f2127424f8445090131ae49788c697532ea44f44c4b943a312c62f8a1918d6209460e8099012a189c3f0807700ea26b44018807165228444fc8557018e2fcc6368c790c561a543cf8b3d06460cfc4f880ef078a0c2c00a88af0406233433a895f18f71c3c3ec4c7993fa115c03b8075135a01e4504847d0e321a0400b80190cbe03bc489833f05aa250c3cf89590d5a1f6410283bb063131de16b8c758c5a31ce3d5877a98e31a5433a4c6f8ad21e3a635ca1d140a280441280991896025462f8627143217943f0877d142a200c4038bf3142227e44f48c6b13fa31b6355871498d7159462289f1067e1e7c34a8c49141131a633e868b0e2a27f262fcc5f18462852633cbe90f1d319604c80950c4d318e0e986508e2b026404987149873026404b8c3898bf312c4128099012a317a630c759125f24c44974c5f8ff2189a62ec7f90f31316e16b877a98b30b6c3bd4c578d4e13fa62ac7fd0c4d314e37f8099012e1fdc352877298a3114c4fe4c4f8c56074c34c8652989b0f0c3ec4c4b9846160c50a4c498e321184623c5a10fad3116068832717ce0f14621cbf506152c461858b11061121064208072988311842a44c3f8d26193a3a5c335065e27e43a589f095d30d3c4fc495392a62ba43c74c3d8d221e3a61dc70f0edd30e637f876e986f2ffc1854b7f866e2dfc4f64c2f80ea26b40618c2e986b125c4fe4c33818e0c2a618c64f0cd610f25f9c09501260d5c2c58c1e97d70ca419a8bf313e227a406e80c317d52096412807900ea17043004825943a175450c882518371f843f187e7142a27e42c18b86904b181c4128c2317322852412c6071836175450c8a1d0bc230744f885710f3219f4412855b08ae1a9434a86ad142228244f6871903c61f5c454cbfb0cc920962b88799064627c406386a50d2a1ab45088a0913da1c640f187d712b22094454830c985f028c0774c2d8ea230ae4a98c2992aa24a2613c7410da1309616b838698471754610c77d1431307e061811a9837175450c8c1b183b1df450a4c1b8ae20cfc303879c9833025404980e50696046260bc7110cbd305605e82fa98270254049832306520cd44f889e901ca30462b9811892cf03944b34c0f81860d82606c43f0a71302e2bf83f89813244c41289590fad301e23886a10af61272602c57b0f3d300e0f1866098031fb41e289410b7d2ffe4ac8bfd928622a25fdc95917f3250c4894bf781ca0d0c08c474b812e02543a54bf591f624344564bf3812a024c191833517e304644f44bef857208625f5c095012601d44d680f101e60cf408d4be9843a24f25f3c0d10a8d2f9615c875297c71c4c3eb4bdf86aa1e6a5bfc09701260c8c1978b7e97bb1dd45ebc1ff0cf5232e0ff8676905720ac4654bcf8e861dc25e5c461178f1c8c32f4bc1867e0b5417a4bb5812e024c0fc822497671c8c3304baf81a22eb61de830a975302540498075135a030c17c811105b60b5407948a5914a255442e4b9b81620be2408c94d10212bf657e807295eb255457a4b978e46223a5cac1d70cc120c6418805a971f17843ef4b89943a1c4c5084b7f845a07e44f8480f866e27b2406c80f1019238e4a588e296fb1f3c3e685df10b52156293885496f702ac0774b7787662dda5b4c4e109ba193a5b0c73903fa19d25acc34106312d1e5a38b518bb21c243e54b47973e1f2c3e685db16ed2cfe58a84c091ef11e447b4b37826216ca598c9a30e121c2c5984b338c56194a598c99700d22c061d987ce93471f2c3e683b1132f17445804983875e0bda4bdc46f0ce5259e2b9855a92c717e430f41158186161408a4961888e194a480c1f10639237649888dc91ef1cdc33948f383ae19ea45dc27b00d1223e1e287d8902f205c32f482d83ae0c72411c82d11e615123a3c58b0f3d007600e899a8b7f0f143ed45a196ca1512225c94311ed0fe61ab879c803b)))) (q (q (ReplayFast.packedGroup 6 0x15bc29a4d7f8c561ada6bec5730a6d35762e585369aa31e8c6a845939aba06522a1c5930a8535ee4a788a69af3114c29c4d77856a1bac3a949658b2625926bac3c30fb535ce2c38bd89ae314242614d5f9abe16c26b7c6ef0c9d35b64088d4c9ad71a4c3158d698dfe19426b3c51b0dc21d426b2c2df0c761dea6b1c03f091935860c280ae9abf06142db4d5d906e21ca6adc2010cf535660fd83189aaf0dac6aac8671185343e2478d0f0921354e0f18ab89aa31bd43e84d4f8dea19526a6c3d307a22baa6a5c58917b1269e31584fe82e712b4474805b134e001a095c173013e04aa6a4c17502de041a6a3c011117d3516008890c9a87219c1b540218e462aea00fc021003e00040824d4188a6195a69fc62b0ca134f631686509a7725043ec4b8d836e0942580c0c71719268e58086fd134534ae2c98d2a9a732a2c1de8a649a6b039469a4d379a6607fc2af85fd1a4d34d62be84710ab534ce0ff84791a4d34c6045808f0435268e3d289a2983327c44f48c1914011a862bd86a09a5f1c645404d2d95061c4c5424d2b8d561e62580c7a50ba22c02694c17f0849349e009800f0075349631686f90ca9348e01f84909a4318ac3498650993b1bf43e64c438f4a172c3e787cb04fe327462186f50e1201a40ab81610b6e14ec68fc50b193d346668c836a9a3b1cc43394d1b8e262bc268cc84b12bd345e38c8af09a2b23744314d138d2a2a02688c5e1018e2ca2687c42d0881343650389cf15f9342e2b980e50ab134260f081dd15d9341e15c83fc9a0b039418d41ed843608640d581ec967f1e8c37a8b3f0bb21f2a681c1e317652cfe385862d0f461f3413d82710caa1b4c36c844d0a1a2cfa680c43f037e2cca67fcb650fad33f6415895e99f7118463f4cf9879e2c1267bc3cf061533d6288847a99bf113421e4cb787a60f4457e4cb58ef20c6a657c58b06961e7257cc12715f10d762c5835c8d431a843cc4a05940a004c007801111652d1e15c895086bb0d743ce4b3b8f461f2c3e783b30df92c5616f820493cb2c5421e84e509c61f2a4f0c81511cd27761de839507f927661278afe93ab1df448649d1818a0eb417b49cd939a28e419b8a20939b0cbc1968a1e93930cdc01f821a938b220403489c188aa19524dec2a3054e06f24dcc1fd0cf526d612786f10da526c601e80390ab526b62878480933326944cc49ab87860f3c52949a58fb6265465b49a1932a297c5f18a5c933b1c44360499994ce16fc5284995879e1f6a4c8c63b131b0b643bd49898c721dea4c2c18901e1125e2278496930318d43394049812601224bec97914720c9c50f497986620c945104975803206ec26086da92e314e40b1853492db03ac18d496b807a00ec33d49658d421e7a4aac3bd064a0ff24a8c3bd064a078c184886907f925364008b46929719fc59d401b9332006a49dc989129924e64c0894a926f25e449d4927934224e2486c99d126d24264d289269207265448648fb930a2422472c971120523364c888fa917f25d447248b792fa2332459c98d117d119e3d38466810f25b445b403792d622ca013c027006d00b64b2802c8093009c0244045804e0112023c027008d0106045802f0081004e009808680230044043400f801e021a00dc9d9003525364e4801a9297270400d493b9372006a49cc9e1003524de4ee801a924f279400d490d93aa006a484c9c50035240e4d8801a91f7274400d48e5936a006a466c9bd003522fe4e6801a916f26b400d48b39356006a03ec07d003501ee03d801a807b00f400d403b8076006a01bc037003500b6016801a80ff01fc00d40398072006a02dc8bf00b5001e45f800680e72424039481d9212207241bc927106d207e493881e9033249c40c48159276205243dc93b10f5214649d885090872534421489d929a239244bc94d112d21e64a68878909f25344274895929622520d8c951036102864a880a090eb2544481486792a222ca41dc9551075212e46688b6909323344334845921a23ea3bfc9390efd210e49b877e852b227414a41b190ea06c2050c84b014120ee42480a080e721140394837908601ca02dc83b00b520d641a805a903f20dc02d4007903e001a40ec81d000d206640c8006902b20540034b2d80562cb257fc7ab15fd30c631a8c30961700cc5854cab807a32ba56bc02915ad304e3168cde97d7304c5f54b978fd62e5a432c71110c92f0e16f8cb496c30d0c655446785ae2f0a15fc63716c10af604782be8577023c15e4197811a065a0cac08d032902ce01080b28383023c15d40238046070206cc03101b107b601981ec888300d42334025804a110228ec0910a39010600f80408a3f024428f4cc7869a331a60cc57f18312c8601e8b2096f700e45bd4481807a120223dc03d08f511fe01e847e88fb00f423e4049806e0122295c0990a550b4604b82d0859f025c16741a7812a069a022c0370089011e01b8046964f09645934b1d807a2c72077c03901dd03c601c80f0841300ec10442038076080a079c03901e50b4e04b82d2840f00ec103420b8076082a102c03b0409327e26b8c9e99e71ab43cf4cf18ace2f9a677c62d0dee1942676c1a50c5133ae3b585070ee533a625e86330e761b42498c6330cf52486498892099cf010c08d4ce583ae115c33b46cd8d9a16da48ec9511239338e223843c99c3) (ReplayFast.packedGroup 6 0x1eac14b8b9105e93a3e19c82f69d1b0b5c16a8a531d170e545284e89859a1daa743c3a51d0b0b5c1c24e838fd21f5a740c2b912a22974532871107861f6473fc95f10560ff2712c31d1c4a0c6a6aac3bd12aa35541b44e7785f20bd40b08e769cfb0b5c17a8e7b87420e8c0344e7985b218c417c82f50ca2194c0b084e51cef09fc0344e7585c60b9449b4e73850e3672738c6a3167939be1aa8357008939b62b28cfa9cd718c432a4e698ae214d2733c4e702ca01a2732c5b10b661eb40bd81530281398e39b85f90a29176e73187a70bb6176442d83a70f99398e3d387cf0f960ea442d46fd8f461bf41db87ce9cc31f3c3e987770a76193417d4e5f8a52160430f4e5d8d3e07de0fb86749cb727c4008800f002624da72cc62f0c6224da72bc5c11bd939567298a890fd62b4a729c7e30fe22a2a492ca8914ee329c53146ed80b6249437648f3879e2bc4184870f11e5393e05e80c5028537c66f885b491cb27a40088013001e2392726ce4d06120c2c0f180d1145939365828a9e96570adc57e400980122caa6f2c0091bc936960048da49b8b00246e24b9f80122e7a6f5c0091bd5269e00489a69baf00246eb48bb801222ea5d2c0091749268e00489a29a6700246994d278012349a69bc0091a6d271600489c4967f002459f49b5801226d24ecc00913b101f6004807c80f7002403d4039801200e203fc00900fd00ee004803a936300244d8403d801200f24b5c00912d5220600488808bb300242ec4aff80122bfa598c00916611bc600486f096fb00245be485b8012216a4a6c00912992dde0048b76932f00244cb4b1b80122c6a591c009164501a600480688dfb002437e4e4b818a14ea724c5e50fad39160048571136137be2ea8b798ffa1f2a435c26f04a11c9640080091c960ebc03e872510d60d3416882791c9921ae00487251c960ebc03e808710d62de43bb87cd04f2139c168806902c6074c17e4b798012021c17a82750bb121ae00487251c960ebc03e87cf1bde1ddc5bc82d08e4b00241d7807b007600e403e8e4f10d61f3c3bb87251c9121ae004803b0072391443582d5063921ae00483af010e21ac727807b00fa39245cf87cc9c8b00241d78e4f00f601f419c8e491c8921ae0048e4f075e01ec03e8e5308520ce4724886b1c8b39143e64e53875e10240af815b0f9e39463bb82f69c9f0ebc21281a300120ebc0438b9f1c99392e1d787ff1c961c1c726c5d50fa5392e3ff83af1c961bfc3e94e4b8012021c2ec4e498f4e0fc2723c159028532261a68c889b9b13c46e64e458012021c2ef8b9e967700244008b3a9c871ac42324dff8f5618cc39e8dfe9c8306040784e3f8bca2f8a71ec69f060538ee23e855e9c73031c1904e37819e179c2a34e2d807e38b271ac5ed1209384610282a71c2120b6063882c9c6717942a34e318a461da2717c4f30a3d38b622d848c9c5717943ed4e298b62144c3684e2782de05c43ed40538212123c0c780529c4b0a941024e23921e1d62710c94f1185387e0cf86209c3b0a3c14283fc9a9f18b46a74e1b874a0bea70cc46103c61c644894113818e044a130c26107f9385e2b985389c2b09341c64e1389f6197a708c29f0da5383e2f6845d0a89044e0c781129c1b1c4c3ec4e0b8d461e7a704c7db17aa03d2464cb851191381e08288a506191ca6394883c87af0f5c18581770fb538161eb8be9819a0c2a2a4cbe90a91380e2e5853a994710bc25548b9915e0c3238fcaf706190e6640f88b9073100ae1d782fa80530e6c1c2400d8802053c1fe400b8bda1c7a004c00d00160024651890d005600a429d85d50efa249a700c3d505261f626ffc24d0da537f60c58185071137ee2bb80fe9bf318943c886209bef0ae44aa4ca38b06328a6fac461182d37ce34a879a9be3142c2db4def876a1f3c3e9877704fa0bd26f6c56d0a6d37ae37c86f700d137a606182f69bcf152463e86629bcb0ed41db806891771f343e5865102ca22ea6f1c1370b6d3786294849c9bbf10cc2404ddd870e09c41c64ddb872a2d1a6ecc2b90d1a1d621cbc3970326100a0bfc17f034d375e0e986f90dee0bd417c816100d134763198d1c9bab0cfc18c4dd38ae2155a6e8c90f0ea5373e0c080ee9b9b05e45754dcb86160a3c1864dc988b215225d2c5370a7205945d24b2b93a22caa6e3c6490c9613a26e2c011002600e24b1c52312c5370e2ad850f164137062b48565154936fe22a8c3e9b7b0244045849113f536ee2f487d6987301e403b8743187136e629386289b6f0b2c3b74c478baa1704559471f8e3e1174623435d900e0d726dac107109223f26d9c08301e136c60d286229b5f14042954dad8b8214da07ac0f50be136ae2ed87ce9b53188c31485050a55369e5fc8826993b1f5c5f18719156d2cee59d85db193936962fd85f91a4d368e048808f0eb1368604a8099192218926cfc3d11b3b1c843ec4b9f8e122e7a632c15b0c5120966328095013220943144d9b8baa14da5fbc1a50af22fda64ecb3b193a0ec42ec4c9d8f463272598c7a51661366628b8628934f175422989a70a7a1c2438580c100d1365e67e87da9b2b13ec2474d938aea2d526c8c5811b1f17045ec4d5985be3562148c8790d22008c4e4428985120a4410c4d8d8d2a19426c5c1dd0cc1362634b89a69b0f161c6bc4d8588b215126c1c4531b03)) (q (ReplayFast.packedGroup 6 0x1802044c7a5012a317c04c805d0bc218842b0880113f2287450881110b0a16d42b689e9023a16c4407893f127a219c59a8af701121bd46a884bf071e0dd438787d50da608c41bb836d13e90dd64f4833514022874088807700ea01e462689f506ea04fc1bb80f1010e1b4c3a08bc310af27c4233c3c5160d02263d285b10b6a01dc02f807900c2283464f84c30e2614ec00c87d91d222b5412983bb05ae1f1c1c2405d900227e450e8c5f142202241dd83c5078627c44fa805d17c6119c506405d98be0174233c3a51aa101764ad892f05ba1e9c50e8a1100ee01d402f805d141a1c4c1d28e8708ce094c00a81cd02860bd42e2833b0fa227b436e868d17c9022650e880113f228440888097012601dc02f807910ae27a43ed895917f220fc044832306520ccc4f889ed03a608bc5da82d505ea089433e8a090e821ef43e383a503ae2e345d986d3141902264328a01011215842c7878f0d1627f2432c5790186366a42bc80113f20cd442b8a010ada1f6c4ac883f18d2364c63789fc90af20044fc80890ace2eac407c33509031e3c345858113f910ee21d847c851f10ec240426584ca0ff20ecc32104420c6a088cae9143218bc3188087017a044431f8c5f0a7504464078111051e28543158a090c5a28345748a1903b22bd44b48a110e221e3c4a2893d122a2cd432f845716fe27f44328856901f18c45748a190ac23244625853482230a3c50a86310c5e021c05e862b0ef20c8c08882f913d2074c4074b7f8132024c229849890af3244500828f142a18ac50486310c5e021c3168a0d15d228640ec807910ae200450e89f917c62e5c2f08c5113e215d40758e3a90af215c6d049698132025c03b807912d1215e2f0885714392bd63158a090c5a2ba450c828f142a026404b807700f219fc50889698dfe25a2574c28f183926a609f838a8223025c04a809300ee0c8c08880dd13e2082c196832913da32244fc44378ac633ea147c28f18da27f2147c62b141218b45068ae914221c44340806100f218bc26184370ac232443ba807700ea15dc50089a908c231fc30685b1051e2872574c62d0c56026404b807700f21a944018bce935315846488099012a15dc3128a010bc233ea21bc9a91422324429a84370a6e026404a80790c5618b43188d73141211f4506808713fa1a0438880b7014627a42ad8a01186a39b24d4cc910a6a026404b807700f218ac316863f0c8625a63a1876c90af322c0ec87d6893b04fc2db41d98c5a1f8406c8a190eea076450a8c910f96026404a8a0d093a2844315863d14121e6438885770b1a16443128a0113fa27a42f087158d0239b224ec0d9143207646298a14851f179450241d981b228643f08a1d0fd22844315862d1871036660d8a1c8113127450480890ac61c544fe4089893a28245c88beb13fa2dfc0638af50cfa1a644f6828f0f1e251c42280891d263612069c2dd18e5022657a867d17222dfc063849d14121a644f6828f0f1e24f47498af50cfa2e445bf80c7093a282434c89ed051e1e3c4a2880515d21a4c5088beb13fa2cd4044888313e2031c4d4896910ae27a4065803f102a07640f682b913f231e45c5408997222fac4fe849d14122bd43498a1117522cd433e8b7f018e1a644f6828f0f1e25144028ae913e226a404480d301b2215c4f480cf007e21040ecc2af03b2086242bc09501260cf408c40d3818e26a404a80930112032c06989e91082046439083430fba0f1c4fc40d996fe031c24e8a0915ea1a644f6828f135225a4408885701b10a3e04a809317e103665c88beb13fa12745048af50d2628445d48b3515d21a644f6867d16fe26a4044878f128a2524402882b01b2033c01f88410e420abc3ee828f043103664f880c7012a024c4f480d9023205d40b68343191e27e2574c49d14122bd43498a110d3227b433e8b7f018e2fac4fe8b9113520254049808912d2034406b80d5065a27a43c78119127a2cd457b821d15d23a4c6c28ba918462bb2574c32d03b62f4c5744c2387aa1c843ee4ba9843a383a57acbeb13fa2e4424e8a0916fe031c57a8ba9127a2cd46114c4b889a312a611c49d14121df450c862b1846193c328844d039a312e04380bd0a6e35746254c238efa28645c886f50dfe28345088c2318a22f8a5d4c77d0f1e28643458691142227b431586ff18c52bd604a809315e92dfe6118ba918a2151c5f589fd1722026404b844b108a25644a38b7f0d1628443eb870f0eda1bfc6104b7f893a28245c8809501261e3c1918b7f183e27a25d4cba9184614d25d4c64b093a282434c89ed0cfa2e4429f8c2318a2151c42289470f1e0c8c19b8ba897e30c8c19b8bf098f30eec3ed4c518132025461ac5e10c412fae24e8a090e2b1a5c38a4af5864604645bf89e8893b14fc24e8e9317d624f46288c3515ea27f261ac21d04d52bd632c853f18f21a9c2298a11186a1c6457a4c518a7e026404a807500f231425f5c53f0132025403a807917d631462b189fd1b1e1804625862097d73a4c29f849d1722025c04a878f0efa0c8c50c8beb13f20ebc21487ff14221c6463f846118a230d224ec6590132024c03c867d0d0a12744fe4e93812a178404c8c230c413a463d2805f00c21f442da83a515a9377e0618536893b12746ef849e97231f84412429787b60ce40318e8f02aa056c5798383083e) (q (ReplayFast.packedGroup 6 0x22ea5d2c05d1749310e02e8c429a6701746994d3780ba34da4e2c05d13892cfe02e8b3e936b01744da49d980ba2762008c05d0021003e02e800e80270174009488180ba22022ecc05d0bb12bfe02e8afe9663017459846f180ba1bc25bec05d16f9216e02e885a929b01744a64b7780ba2dda4cbc05d132d2cb602e8b2c9637017458d4b2380ba2c8a022c05d0089011e02e8046963b017458e406980ba01a2723c38b070a060c7234e9f956638ac5694e9d80ba17342e480689d37030c0af85369d330cd42b3878e9883158c6204009867a030c0044e978f4a2ad2090c8350242210274ac62f0c622432749c27d05f5351602e80131a892f76287851317b93a463d486d09d0f01742ec870c9d0b01740e98c630ca6139473b4e7b959a0f145424e63878a0c2a4a1c7190d02250a26fc6230c4e137c2954e5d80ba39ea004c05d1bd20be40048e4184f638ee0b283b89bb309fc13e82fc9a8f01740098d4697e7017418e867717e619d26eac1591841373e3f787f1150937362ac8dc5814603ba6dfc7790cee26046d0c2a70405365e02e85d30bae01a23eec7ed078a1f726c7c6d90da20a8c1284d8d80ba00440078013116d2c461de832916211bf602e86fd0f95361672a8ace934701743fd89a29a4f01742298bd90c9e194c4b884e704fa01a2686c1e30d12198a684c4610aca2e3463e854a99d3142421c84c099cf006425d825299bf03ac1904c91838e26f2647c081010a11ec645c01701e130860c08c20991311e42918e6298f3056c0d34b8383162e0a636c6930ce931a634b86749707060c5c14c5f826e0e2a629c46d0aad314602e876b0ed20b2c29385d916ee1f4a625c0e900f530e60cf8622986b24bc3a94b5983ea2d62617c2010ce9308e26c84c2984302a40a04c1d80ba003c6e24c1b83ea0c6260cc05d0022004c007892697e7061c58e4bf1854e28425f5c0ed0ab1284602e8a1088cf0c9c233496d85c225b25e7c05d02aa01a25dac0331a1110de34284368e2b1c4438a498f931e34324fac7f313e92eae3808dbe97231fd46ec49c98d2227225c6c6811be92e2639c8e5c96ff02446e649b98c6e26e25afc7a71d0d2cae3d48ce8962b15b46cd4af58c5e337a574c29f17190186284806090d706d44354ae58152373a56bc05d0022003c00988cc95ab0174008800f002624e24bdc97b143128760548e40943301740078013002225aa50aca4b03f22aea183c05d060d28460088d26941b0f3c1844a018d2a22624fec2d501ca0cf418e49f98d4a2d7a4fac3951bed27c606189ed86a60be2450c1d7114127a619f879a917322e448c4975874a1f42412c0c30a751d3e12786d281ef07c418c40d986a616240618ce6814f03340834099861a02565f08216812703ac057408785aa375203ac7ad1d09018621c847c80bf161c5e6405d80ba27f44ba8c6d1429017656a805d143227e404389f5072a209406c8c91013202542c188030c42287450885e1078601d45008e69194210fc04989f1132a25644af8bfd11b620ac02f89dd15ca0c2c1ff80c701f603dc2ad8457091a1d3c244405f87e6017c0308ad6812701d404389f513f2209450e83c3012a324404c85830c4217844018a1100ba28641ca80d905fe0d2460c89ed01260ae46cb83fc80eb021c4fa89f9104a28741e18095192202642c186210bc2200c508805d14320e5406c87db12be20ac03a834913da0ae405383fc8693160c03cc34919e501d604389f513f228741e18095192202642c186210bc203643ed895917fa01e403a853f0c0236b44f883f300be01845f98ad708ce27a21bacda712b1021e0438a1c8223161460f408793f225d450a8087014f024c5724087812a324404c8975142a160c31085e1014e27e406c811100ea01e45728087140218043d687d712b22ff41ba877a810f0254648809912ea28542c186210bc2029c4fc848301b21f5c4ad892f141a32446508e69104a200c2c1805d0222017c03c806105ae02f4617877b0ab61eac59084330e1a021c0e68d8c941b20944018a110b06036402e8a190222324c3d58a0d0dbe0cfc3cf867d0ea60ae435689ec95cb2fcc4f440a7904a017450c80a70f56287450687131422200c60e40a7904a029c5068975142a200c5c440a7814e20944018ad5942a25d602e8c2090af1794135437585ba215a053c9f907e61c3c4128c9100ba044404c809500ea01e440585830c4225d43008dad0a6a1dec053844d06e925d604a8c910132188408885f312ea1dea4fcc82500ba28644fc8807183925d63d58c91022201e4030897505ca14d42268086904b017450c88250b06307206cc05d01b22862504c34b0f3d2816194830e92d30ac459543ef86362c5418f4097968a0fba049c09701260c8c19889ed03a61ab41174865819e17bc2a347d5827e1d2e3d685b489fb073417d44f18d1e014601f833100a10dd6171808680ef13c427e875080bb026404a8c5f06ea1f843fc87fd142a01742f0862100ee15b450040898e26313203bc3750ff228543f087fd00ba287403b807500f217940448a04890312fc2d84375904a1f5450a83750e9616144f443758faa285450e83750132025462f86250bc220942b086ff0dea284450687e917c6256441f8480901f1a6457247d58b0620921bacc5f01320254312882500ea01e43e587a50ada) (ReplayFast.packedGroup 6 0x2a2456787f515950fc619e8f6a874f061c0c1807b05c202ba1bdcebb05ed0de616f82e100fd0dce0418183193e16e2189cf3106261ea41f8863f1e820dcc2268f4b06f63cf403f8f830d4a1a543a08cbf06f231d21bdc7a90b6a0dec63a43739aa20e9c1d4837300d2135c36c4f859cba0bea1f8cf4b062618fc325845507e13e0e00789d487e31ea47a083ed1e6a0fc27c0c1830b690c4e18987ad0c7e3b0c1bd877a93ab27544934f7f926e249c4848903003622fc46687e51efb3bb47bdcbfb16b5374615c87f30e221b7c6e84f778f5a2c247b785b09e7b003c285849d8f5a1272189c455089a0c4c79e864b1e623ddc1f8807d1ef33aec60ac2db18293dde22a83130c963cd616a8f34902f2b0c54b8abb14962a94519872308c200fc40b4e579526291c55b8aa11cae28ba7b1c6bb06d13d365628a63157a340c5264f438e7e28625eec40b15a62b3c3f48aca8b5b30842d943e99d760bea189cbdd1e7a0fb40428f3105360a9415483e90c9618fc226845300fa02f429b8f4d05c21dec2d680af0626037433d80471ec608942c186b69e473c8c7a187f315153d7e23089429caf11846b14bdd9e7a0fb40428c9f1e620a9415483e90c7e0eec33e85b10b661ddc3d281410a6e113422985611ebe01f424c80a9063a0c8c72b8f670cf63dd43c7877d127a2b145ee8ad29eeb2b445618a97154a2aec5ad846117f62f1a00fc01f12dd3dce56386df15993cf60418c9f1e793dc65418b5b150102b63bd85b50b6202b47b7cc9f086a01fa7b6cef50ab53dae16a82f89ecb15b47b44f219eca16ca60ccf2118313da62ac8557183a03ac239803c9ecf12547b04f65828214da7b1c60b0c1a1dba7a5c0831e953d86219847a9ebf32842c58797063a3d7605480f09eb72b143918abc9eb3003c00d4eed83c62bea4c1c2d51305102e7768ad10fca2b22204c40b081105060528140881310243144f579cca18827aac06500ce0ee27a9cad315961fb45444f5183920a02798cf311e96004415083070c62192c16c81bc9e9f2a645628abd154e2b2c51a8d0914c53bb63f18eec9a1303446844f4d8a9e11ea7a5c18b030616d42d987a9193d3d260d180689e8f00547a38f3b8eea3cea7a3c53702823b0a7a2c24903793d0e3f28f2297bb2f7455e4f4185520a843694f3f90121dba79ec18b030616ca79dc77703793ce616f8f35018a0724034414182aa0502798c0831e6202141f882df07da192c22a8f3497bb2cd45ad4b2b85be02140418015165607fc3bd81bd17ba095403181410b6614242868bd69e6f2b4c5628c0915793cd675d8f3386720bd2798c7ad1e5f0b8c5894d85869e37a224cc4991b0900860108ac2886f2a64553843715893cb65688f2b8efa2b4a794c1e3181131fe3918c7e9e4f2b3455c8c0915813c9655c846115293c8e56687e715090b1e16382809e431df46a24f1f98f2188278ecb0b06113c6e3be8c1898bf397462f46d78a5618842618e648dab1b5c3ba86d49e33046c6798048936b1eac4da44818f52120278bc3cb079a2baa78ac1d3069a0bf26d5c91d122125364008dab129910ee315855b0ab2143c21d4f138bf617e4159c011056536e64048db89e23137427186289c370b5c70d4ec39be2327c2db4e539d860bea26ac7330e6a307224cce53150e1f9c56844438886126426a843c9d7b01a475d8ebc9e1f138c75d4f0d8b023be2785c77b05b20b6c01e4f098ef20be2783c62b0ce619ec34c82029e0b0b6c16c8ef49e0715cc6ef4f01839e0bf270bc0c31c2d3bfe315867a9dfb18ac34c867495f3048c57c4efb8fea0ccc6834ef98c561a5c6934ef785be01ea629c56f18a53bd623b803c901f18ac4074ee788f20f8c1f08ee69de718a42fc852a9de30f6c1c34eef96ee1f4a776c7ef15990ace00780131211098613082b304353bae075855e9dd30f8c18382d506720f8460e831c9dcf004476e4ee58e7a1cec60e4ee395161fd456647718ee21da413c82ce9dc321ec41a4edf85aa0cec65e4edd88ee11e4007803c9db705740d3493b8026003c008893a8ecb0b5419d8764986b1b7c61a4ed98d1a2912169c22d045609d41694ed785aa0cec60d4ed580d2115429a4ed380ca056c295862097b70cdc01f878f17b60412249c337007e124c3c74ed184ea0b42767c50308f53b361678caa9d971614764cd970a6d3b1e0e682f89d8b075473b86549d870b6c16c89089d830a6416847298e561ca275fc343068910de39184369d7b02fc17b476583f20c723b0c7650ec20a0275dc3ad075601a275cc0c100d133763d583a719b93ade19d82d51ced2df65be8a25065228825bec335065e294a0bfc62902fe187a382cb7d0e0a3ad63e687cb0bba3792759c27104a930263918c0917653ac61b482310da53abe0e282f48e0b1c146f24ead8b0603fa67ac67519ea19da125c24b00213aae19c89d09d5307fc0f886b6873f1d8c311439d873e0e740344ea787520e9c0344ea5894a2bf24e0cb9f1381176e17a8c0f05f509a63fe85da84cf11842f28a8e84cb09a4132426184ce0982751c32503b62f4a750c2430709399e19182f880bb01747334e6f80ba39ba73bc05d1ced39f602e8e7c8bb701742ed4e7980ba39e259dc05d1675379602e8de49b4b01746d24b9f80ba2e7a6f5c05d1bd5269e02e89a69baf01746eb48bb80ba))))) (q (q (q (ReplayFast.packedGroup 6 0x34245384939917e22dc00d8937127223346ed89269efb3de41f482d912193dbe22b8bc69ecf3e0c1f4410f8b82043a7afc719189932a60f18ca8916323744584f5d85b6243267eccfd18993d0e0f6803f032934de2f985b091ff1f4440bc4551bc9043e08784550f4a04ee6f287d0821f10fc33e88ff0276043c35386930d5234dc36b88169e571df464ccf4d17f63e8240bcf2d1e5629d45618a9714962aec5308aa51fa6118439183cf0fc2126464c8817065615846ef8a329e573cb43be8b2b157a2b143918fa29b5f29d45618a4b157629843918d0317f62bc269bc8ff02761b5c08788ff1a6d205e5618abb154a2a5c2308bc7122e206c40b84870b0a06946cc4d378cfa192c353869308aa3cd424c8f2d1cca2cac3be8a89157a2a9c54c8ac5146a3a6439183cc992f3eb46e0856715192e0653483c314f52cae2c28dde86f31f6c1bc8f969343284460e831e86f31c8c7e6410f827623fc08786d706f1246e287847c8daf17cc2b68f21193e14242ab45158dbe1d4a1bcc45317ba19f448d84530d6e11541bc8bdd0c9618fc33e86d714ea2b0c5678ad11592298438986df185a3de428a8517121a17d416c8011193e3d9c1f48b2d137a3ee47d746d797ba3cb43be8515154e2a642f0856313422ce47ea451588aa3de428a8b2d015b1ddc16c80ac8a2b3aec79085150dae14047b7862105b2107417a49a193423f4453849d581620bea1bcc45317ba19f41bc891b8d323cb47e987638efa2b2c55e8aa715323e947af45158c3e36bc790437986f22f7453a8ac314962b3c5688ac9150e29843898c4d19fa27d21bccbdd1e561df453b8acb15122a9c5268a99158a1c4c62683330ac6254a10fca751f4e3df2087c13b11fe18fc189810f08a60de435b851501d600e416f821f0ef516be63c86228a2b076416f82e113a90de6325863f06260de4075803905be2cac64f8f43137a26e42aa85531e410de63b18d371e860de4190410f8626192c47f813b021e087c76181411e81043e32584551e6a043a054c0a90071043e189863f0c9623fc09d845308aa1adc28a810f0bea2cac03f80a3015216cc7de85090cf60c547b5410f90161adc5ee867d193e3d9c7a1852b0402043c77f85610a6216143878f5d01e216cc17085e106320bec191838f1e5a1f5c4ac895f107e20ac3c78a7514962b246588a868a2b0c4c31f88ff0276114c35b8bdd087e19f45e187631e8617d41bc807f015a0c6c19080bd064619bc3368537015e15842c285af0a2a145c796891b0f1e2b0c54b8a4b159e2b245438a330dbe348c64b8933903624ca48dc945127a24bc46e8b351f26246c38987d90ea21b7c7cc491b952a29246918a308ec72f0c100807d05c20c82136c1fb142104ee47f864b0c7e0c4c0418081193e3f0c48d86a70d261aa423e8b8108aa1d8c104813b0bee202475d826c8277246c354869311fe020c64f8fc30d4e11f45c0863f0c961d8c6af8777027617dc2d9413b8102082409d807b037a3acc2ed4d399a7229e23b1c4550c963cd404086930d52020c64f8fc30626357c3bb8321040a005418d832303ae10fc3b14e6594ea3f647ba476389321a4c35486a70cfa17dc7328fdd0ec63f6c3114fdd8bee126433e8f571fb715842c28f2d102e1e3c4a288dd122a395c5d98fce9fb30f0c5434fcd94de0f0c5404fc383123f3248dc8ff1f86192c0418c9f1abe1ddc22984550a562cb448d4fc391fe114c0418c9f08aa14ac4058fc29faf0f145334fd58efa1e3c526832d14c53f4e53a8fa71ee93f360c085b29f8717dc7e685b2966f3f0c3eb426d9abe1ddc2d98b37027605ec034807b084a09b40de4fd197c629ca7e7c77d15793f360bd86249c531ea47144fcb81823b2a714c4bd1c513f2612082c1050134be6978a84821f14dc3148c79021e02dc085831f1d5200ea7e3c2d506760bd27c4c4551d75321e0ab8c8698333b2c1b048ff8f5218fc47f82d905b63e2403f807d1831246e2fb8e1e879b118448d43cb86d60dbc1de83cb079a08dc4bf89bf15d9286653a8a4b15762b245438ddb14c126e650c89b912d5028e05180389f8b1b4415186d89f873f0c38c8a5f132a29ca7e1ca6f132a296a7e0c1ef0379070e0e181bc9f7f02043a04ef785c23bda7d4c1cf05e9087e7d4877706760c6410f81f10076028c7a04fbd8a1a327a7ddc7770eea07240de827105f53ee63ba896b13723d5c2fb85f500213ede53383c514a13ed62ad80a313613ece5fd8c4c9f5f16c47d785b69f630c6c18c803903f630727d7c18502813eb65148563144d3eae61085b69f531ddc0ec4fa7879e29827d2ca77079e298a7d1ca7715322af45678a63154e28d41e78827065e2c345834fa194ee2af45628a630e462bc27cfc5b30c4205ec7904f9d8ada2fb27cdc5b3184207627ccca7707862a227cbca7107862a0a560cac10e321c4c55b4ac195721c8c5604f958f5a316a7c9ca471526348c5174f91848e1b621b9c18b06e53e3e3bd82e505c626c22aecae50ab93e1616b8f849f1b32fc36c84bd0e813df65688ac314962aec5648f7d14c13e2e52e86df14bd3e263bd899105b601ea7c3c7eb0fd22a127c1c2d905b626c27a9cf231ea53d2e0b1816505f50c4e2e083129e830cec7b54f3d958a2a645538abd171a2b2a798cebb1e291fd63fa8dcf9b9e2b243f98a868feb) (ReplayFast.packedGroup 6 0x12d432a8631124d0f3655e8acb0e3225141e689150be62332804c3111fc1401e2c48ae09f1b074c3168dd70ca92d4e06e80388b5b0b5432a82f90c5e18c42d648cd99062d4c4664e1186222f740298ffb0cfa1df455e8a771596298c38c8af112b22fe441f866103c6293435787631532385c51a832f18dd13ee32486f71ced01de03b84fb125a2fe45e34c999c2232640fd8f8c879b2af454c8acb154e1c641e643119ff60c44377862d0caa075402981cd1b1e12e40348eeb818a3baa7fec0db11e23ff20bbc177200d32660db8e108623014c64c849906223cb2803c171020d3ff6246848f09a2147a188c6a90cfa3ff456783111fef293455e8ff714c63e9448c832d03c622bc1844ffd8d5219f43f1811506230ce47fe411594ea292c5618abb14c2340c0f183cf123222bc184831106460cac0638a33034a045264ccc991e59400e2b180cf17b53ffe0c98afc9933014c35386a90cfa3ffc55e8acf158a2a6464c90031ff940162e08b2aa0070c8c19c833d1f3228d45ad9001967231ba7ffc0530d4e1aa433e8daf0efa2a5c53a8abb15861c8c5258a13133619f47fe8c8306460ce419e8e95150e28cc04d8c4d072a0f0c4ac895f17f220ac7f98bb307fe117c22d819117693ff616a8c830c5e18c432085ad1e1136be3be8dae9ff7191c0564ff58fb61f5c73d87191271014e16b80530c7a1dea7decac10fb13af62f08bdd15922b445618be312b22fe475e4ef185ba3bc2748cfbd15a1309e74e85b496132a642308aa680a7014c2e5897486eb0dd43eb49a985ca26a2029cc7700a5278625f843d1d22144461340539e5a014c5ee80ad0cfa16545608ff5161217847d1895912ae256c5fc891d125e3fec4cd89db15762b245678ac31d2a3fcc60486df01361b04361875109da132421884ab035e27827fdc6410c6218bc3be8927017a3e142e4853a96133fec5848e949ff718c4317877d1612249a7fac053015a19540e98fe19b221ada775ce9d0a753af655d8a9715922b0c5c685f3154939d65628c171595105e30f84170c41395e1a78ebc9a8b003c6a2405398ee014a579c0110026003c49d856311f510de16e8e7480a73cb402985e10d4e02b433e8e57086e2aec54b8ac3154a1c8c413891512b61f5c3ef87e109320eec2e085f50bee0e6c5798535027e183c7f08d44886f17847e7877d086d39662e085349caf17cc0294e2f8f1e1df4526833714692c2616b8015027e2c2405e8ffb0b922f3e0ea8f84919b3bac7fa42bd9bba3a72038c83d113e0af2029c0ad0b8201c458485b10a6a14ec09e84a10ac216142b680f1179e3cb405886a70d5219f446687e10fc62af45628a4d15322a9c51a872308c20cdc01f8827122e2e1440d8052979f3a5432a81d5039a2f3c684c4b51219233616b86a70d521d1433e88cd0efa2af45268a99146a342419b8c6e9a13251c5c2893d166a251448a88dd0162342450589d315262a845238e57145e38d4230803f1046123c2688e2f11da0cdc0828177107a1cbc32f4d09927a2cd44a28915127e247416b872317662d6c36281d7077608c418f82ef070923364e6877b0f1e18bc3188e59128a23344818d09117d3fd67fa855e9ff716e426c8e5d1ff330941c582a104a53fde3f18f4c9feb18bc31880389fe72aec5e38ac29fe326ac69c4fef94e229e45378a67172e29427e8cf8505ae09bc7e84fed957e293c5638a8b14ca29e47768b0d19513fae5248ab914be078c7934fe985ae37727f3c583190e18827f2c35105e93f8e289873e9fc30b142124fdf8fae1c8c7d34fdd8f523f127edc77706760bda1cfc39f0c410de61bc87d69fab3b8c5688f8795921fb45434ee39f0e3b8a7e8ce5d07093f363ed8fa717c639ea7deca61078a2a1a056c44d01592b6e56d8fb986520cb451e4fad8a0a144c3b74fa7950616fc52e46cf8d2a1d022d5c7790f5a16ac3674cc985c633227d1cac10fad3e8652e83c515053e4e5f1871319a13dfe17186371b6607f40084f57848606f27a7cacb0e262b4a73dce7b14bd24e654083c514b502b605687ad05ae24e27a3c2d7073636127a2c4551f093a8675080689bb700440fd8db39e8a0042684c9151a05309e74889419f8a1d0247fcfc301e11e5e6d98ad28daf080418c45ad81463892056c0ad0f4a172c47f40ad8b8202b22d4c3cf12822bc2189c7190cc9043e7d78ec3193e020c0a040ad88aa043c32580ad06a23aec17e853101fd02b608786ab0d2a1a94325863f062616a405686d70f2e1ddc7c986ab0d2a14dc6ef80c5184e16b42ff85fd1b8a11f42ad4c278d4a1aac22a8c27190f14ac04185051e41309e22a8537018a01a405e8ddf0f2e1ddc34a86a51ea61aac356864b0cfa3d5c0bf85e10bee1e4c7a78d0905ea36cc4d589a5071e09c45608f7f12b63d1c49781d71e4e309c60486df148a2f945404c279506297455b8b47148d1e5e3258ec31abe3ebc49c8c870a6e1e5c17e46d78f523f147148c26815b0c4c087863f0c961a9434a86ab0b521ab436b8c9f0106142c28080ad1bb63e4e298879705f1376e29b8ddf1e3d36ce53c8abf159a293c5458ddb14c924e631f877a8daf3d4c3d48c59132224e22d4cba305aa0cfc7b5877b0a62030c05e87a90b523f0c36b80f08b531ea42d48061193e155c6d945ad8b5a1562684ca6914de29cc5358a2314a2)) (q (ReplayFast.packedGroup 6 0x2632320cac10e222b1a2d6c6410c7a16b2806c5c10b0614d27acc0111eb1402e13a827705f54026264851e9fef005c0774f5594ee2a645268a891eaa298a7f9c5c10b6137562d88dd50b7133161ca8be5198a1ee27f7c0d106560c3258fcb1f12513f8638581cb0ca93f4e0ea86549f9f2a1452f8ca9149137d65378a7314d229c46fa8a6a9f63074c7a04f9b8a22143421e807e9f0f09cc12a4f8386720c627bac1d11a493d7e1a68f8c9eaf173474e8deb1a4a09bc65f437b869a0dea795cf2b15753d562308f5199522c34686400985aa00223b0c3a10ec13cae6548a609a13281c68489fa857b169415e4f0f83461892775c0631dd5037e06f80389d8b3ebc29d4ebd90222dfa4d4c24713513a5614f81b70415399613d827704491b3609b86cd185937666ec8e9c8afb15f470b8e65088a3e0a732ce171a963c3c6c24e59849e06f2708cacb15123d7c53b415d82b6057417b4761848607243b04daf85c63d5a694c18b1a510e1e15083868e0f1c1c1d887d29a8f128411886c49a6f0e741ee842481ef0b7c07b4d098122022c4ff8461091d32c61a98a329933158472c4c5f8742073c16b82f4908f20244234c3586b206942144c2d85ae317c0344b959bca1f3a4ecc63b05c627625c1c3dd07be35125bcc2451ea12cc6046808f080124360078d4688db0ce416a846d08d23ba44b68fb091ff00d4019866281bb1e9406e47638ffa1f4a0a9c17b02a6069a029c5290aea187a003c0530f4a001c7964115818e2e2a003c0530f4a1eb43d487770eea3fec33e800717ba12643548763022a2cc419c89091d3a27442e8888100d2271427481cd1a111d8e3548ffb0cfa1f8c7fb83391662242474e89d10ba2220403489c509d2073425a8926800f364400345c5989a0ae40eccc3512b5001e02987a50b8a2b3c3d48ac30ec62b2436f87ad0eee1dd47fd867d0b2a1adc75e81d30caa001c19d8fc71e82233475b8909075a017426d85b3184205041f181d8800f2a5c55d8ac30e4629d44ed899b0eea3f4c5308af1185a25644ab85190a362fe448e8ff30cc2333436186c108ae116c0eb8231094212ac2af8f3b087a23a401c809b000d1d8e02987ad0b8a1e943d487770eea3fec33e86a90d4e1d8c5bc83391212274474e85d10a7601a44e280c3039a38944868c21096a2bd42d9855511fd2de655d87a915861c8c3d68a75150e3994626895917f23fcc22b85f311cf15b42ab47639b5e2b3a2e2c0530f4a1eb43d487770eea3fec2e288e716f21abc1a681d31212195417c82f50e1a01740b084db0ec614d45c1895917f21df42b68f3c97071eb43d487771f7a3e8c1dd85e11f351d8e29a856d0ec52de67f088e78b8a014c3d287ad0f521ddc3ba8ffb0cfa1aa43be8f2b1eb60ce447389091d3a14d429d8561018638ba598c8090672149c3b385231d763ba421049219dd20c6a484c0671d89239e3d487ad0f4a3cac19c8945127a245459a87d907763f3c3bb8b950631171602987a50f5a1ea43ba8ffb0cfa17145608fe10d5e074c32a86dd119a24844ac895b17f220fc497877d157a2b145448acb1532298c60b8751065212143c748cd9d6e3d547e3485986660cd450f45c580a61dd47fd867d0d52171432a87031dd622022e2c7a50f5a1ea40ea877d1d3a2af45628f991512293429a8b5b066602e62b0895280a7014c05c8ffb16f2074c46685c50caa379431786310b9e24242e8c0bd0a750c460628b9e843f0bcc29d40538172014c3f08b3101ba3b8c7c340539ff602e410f86f50c5a195402986f50b8a09ec37a862d039a379425c8d8e843f087c02980b91ff60b545bc833b03a60be47e383b71bca2e7c2e786550c5e18c47d780a3096207645b98b83060d087e1888ac100a602e47fd867d10b22aec5648a75043e2b0c53083cf0d5e2bc454b8f7512b2255c4ad8bf910ce24744978ff30cc233346b3845b08be07a447386dd173e1b042e884a11a6d239e0e98ac91426276c4cd85950caa3a5404d881511ce12ac36086e302420dac1c785c490b30c4402980b91ff619f45bc88cd03a619543bc8c99069a216264ccac11242256441f85c51bca173c802853516fa15843c745c58b8a1f425bcc3111fc127865398af114bd248665c8fee919b2e7c3858eea879b24844ad43118172037637f85c516f102e67968ffb1c22233405c82d506763e3205cce1100a60f3453a8acf06222b245ee8a4b1932257c41580b906460ce45438395196102e664c895f105638441e6831117ba014c53a82d5149623343168ac91ff613ec4f085ad03aa07346c7890d097201a405c813505ee02bc1c783ad01ba2a1c51982b907860cc41fe4c999c22233431683cd06222f740298a7505aa2aec56487190fb231341dd8a87067213ec64c8318919b38441e68abb06222b2438c8acf00a62f7433e8ac30dbe40243578a971d7a074c16a833b1e820bd41c788cd1222253c48e87b90d8216ec2508fae919b2e344668aa49c230f341888ac900a62f747fd867d1c221abc0e9900b0c5a349432a8eeb1bd5402e53a8abb0e3229845788957123a2b3c5618fd30dbe1b0425085c11a6d38461e68a6115760c4456487190cfa014c53a8bdd15e225645fc8c0314950f36029831117ba3fec33e8e110efa402435781d31e822a6405e80c3146a0f34637833515123cd42e48faf09b6) (q (ReplayFast.packedGroup 6 0x59429e4e9b9b2e14ea08dc0c506ae162c74d811a9d6b1fe475a40e38ab2038c82450d185ae0bdc73e80c504fa01a2867c62d1bd619540ea81cd1b1e136403450cd8bca15b453550cb8f4a043a864c62b0ef505be0eb867882db05bc0b6830a8fe729dc53987f314cd431e1938a329eb30754328459380263d620b5c69918c505260b581490b25431637286e71069240e009800f0022240a861ca3d066e2892860c62b1e1538861ca89f51c421ee24cbc13d132d42fe381876ca17b18ac3498672a093003c82450bb836e080a85ccacb0cfe198285bc26f04a50ade15b86e30ea5427e16a909ea16b07e477e509f81c2427a859c6e3056a1d4a858c68b215f1a3451f50ad8c6e07cc8304c6d8c5631b2588cb2303a201a256cc32915b1118e194878f128a24f448a8af708c62c42855c6950c562fc284ed09d15221a2c55c4cb194ea32c45434e9380ba3a4a854c2ab050139ae0e68e6aa14f151c5534cf18efa2a9c51a8cf114c50af616b82bca14b11ac21e50a383aa3492850c62d20a1427e19e831a9b6316146d8509d8cfe1a1454a4dab8e221b7c6d58b8ca1371a14413509988c23232658ca611e562ebc6588a4aa12f113482850958c62072c3284b1b973e01a43e8827b0ca10dde1bb8b1b0fa1424e1a98e84a1233b7433950578c56418c64f864f2082415a662ca75198a2a1a847cacb149a2f945444c6b98d637da846c2d71f0a0e84137838a9beb2fe46fa4b1385be2c4a57ec58b15f9422e3168d26816f02dc29c4dd98b16377c06183571bb2162c1ab8ae1015a1e7a844cfaf0a6d421e5408a2514fa29ec51e873d14a53d567aa8abca10b1aac232473d88c2078c19580d1117234320fbc73d03ed420e23d8bf0a10329a4539868f14751b6e39e86da807700f401d807d20ce19e4319873ea0ff0d5c4b2507d810201ec172838c9f271f947c9507b95120f1453150378a1e144c339438da06e0e3283cc29f054619d283bc6030c0e1e6283ac1ff1b5d41ce23c8dd28de7091c37986d2a0e32a543898a92a0df090c1c5506d9516341c527506b97e20c1c58e8674a0d30aa439f43cd8d820f343ec5067807600f433b50498026004482450658cee19cc153873e9b7f11ac6df4bf18cee2fc433950638a1a142433950618cea144433b44d589aa1bc436a46cd9ea61b3282fc68317c9413e7a98abd15a62b2c5448a4d14c62b148278bfb1dd941760f187191a75416e13b87729a6f034451242c1858234da82cca950fda29ea82bd0510c9e136c0344dab9b561b0282ac6811201414e3178c5aa0a3194c13e864ea09f2b04447504d83aa0bea57ec35f19e5264e4c989d314162bf2825c4e70e19412601e80390abd26861f689a0a08f078c51e4ca994ee32a45444387870e0e2a14ec7730ed20a74167504581da30727efcfdf12721f6a812c1d71a753f5e1858cf71fad408e1af90249ef7011c794c6ad06aa08aa66ecb45060e2e8a169ca1105a5308e8118ab9148a1a3c5484c1b878a34ea4d4c3551851265e2dc8c230b69243e16e83e5183524067bd8bc68df72a0451e8f291505039607289008d9b243c55f409785ae0e9436689a919ba00ec03e807b0072025a366c99712ea1bec36650438e02330a820c06500c61c3272cc62d05ae073472c4f7380c60754591490f95162b4c5668ac714ca293c7b986410d063bb44878be4a07f0d5c81d503d8d5a0d54742503b85ae397473e82f703aa3ae281cc655015a194281bcddd04a5118e231865ea06b00d401880331bcd40ce3568c629ebb074c35786531cf23a142238f5c8457074c73c822f04560a641054d6f8c5a35ba818c12b197540be5f38bf5175d3d567aa8aa6a05b075c04346b586b61ad43d048fb801e004c00888faa0070d7c6144ff98f4a25327f3c3c315a11b363d486cc8b8b1c4c2e245ad8c7e16b25edc56917b5124e3488492934f1a5c4d34eed8d063bb2320c7450c811bf63d186fc99bf0b8466f429787460a5a59fcc43167d2d463fe8704929b20044a68b5116ed3c7618580d701aa3c727abc5c11fcd33163f98cc48d9b1b3403445c58fe617122d6c62b0b5901c604780709e331a4480146cf8a1a1b3a769c2d71ff12f6e3488bda892715a4249416382c63b4a2a1c5431e3138b63448e2c934f16244d345a38c5a3d5a15ec5a305793f460338fd0821f14cc0874f8183163e026edc2df1bb536ce1718db29b7f00646df4c51901231424d4c7ab1351190632c86409f231eac7c84c2d8f5a30b25ebc63717ad31a63158c689d0f139c7434c918c62324214bc2d5052d34ce1008d32936b18ec4da4ff186c63fc2383c7ff0e0d3f863188fe0a057172c29a4cc98f5633224c1c3391305325e3c08c969d8f0b647634ce7810a339a4bac7a712e9328e2658ca2975718ac5d5405d84fe0172814c08d011e100a69ec6f51a7907960f286608e371c6c575502783d219827f6cabf1fda1a0c5274ce18f8e33846f250258afe1e7a811d0230d121a045245023952a1a0c51f4ca994c632a45265021900e226280fc1d31f8d39e60e68e7894131644504501d84ea1dca80dc12912693f167e2886b0db140661ab8542975f0c9c5d747979ea61e5a80bc6270c3e057c80ac17d034d404e0f18de69f3f09ec0344c87990e3e7a499c933091d4046152820aa01f2b2c38c8ad29f7f020c7df498d8c62) (ReplayFast.packedGroup 6 0x139429a401380220b5c1d287a70f8a172c72385d904de0bd448587930cad004616b83a50f4e1f343e78367173e1c2c0ac8f4b039a3b4a007c2b305a6351400787eb0021003e1698d451e36003c008c6b115a9003e0138ad70022004c007803d086e18cc00d870f1371006e1698d45003624341998037127a2cd460e801300222844007802c886f003c5088011002630740138ad705a6351400d890d066600dc49e8b35007a240c016870f0e2619e43498592806f006c48682d31a8a26c461e8b5511f500b662687d9116e0eec1e28437126d009e0098011001e307450882b30d622b545e889370e4a004c007801105a6351400d890d0d622b54199868713620acc3f5878f127a2cd432c803d004e252c3ed859318f624ec71588b3000e00b42308036805b1964169800f0022004c6a2801b121a1ac456a83330d0e26c415987eb0f1e24f459a894b0fb631ec49d8e2b1166001c2c9803d004e00b401bc93111f500b615982d31a8a006c48686b115aa0ccc34389b10fd61e3c49e8b350fb21cbc5ea80130022003c01680370fb6252c63d893b0bde38ac459894511ba319c80288e498f71784009800f00222f447b2893698cf00fc7fe4bd185a6351400d890d0d622b54199868713620acc3f5878f127a2bdc0f18bd295e70cb467c49318b023782493c71120bd22fe0f18945122a1a1c330401b80360aca01dc68518ce310200dc2d31a8a3c6c3588ad5183a004c0088a11001e00ec49b801b0e4b0eec1e188b7086f10dc190401b8022003c00988bf00361c9449e8b3505a635143588ad50fd600f450889271c1a240c4988bd115ad249e392893d166a0b4c6a286b1124e2b5245fc6b115aa004c008800f117e0f0c88648bf8e4a24f459a82d31a8a1ac456a87eb117e2b5c5ad890313431e8c5a8403b8e4a24f459a82d31a8a1ac456a87eb078a00ec56b8b5b12061e8c4d08b510b25268656a83c505a6351419489b1129500ee3588ad5078a22fc34c803a924f1fac63d48bf8e4a24f459a82d31a8a1ac456a87eb0022004c007803d14221a7c63d86788e4b0b4c6a286b115aa1fac4d880130022003c3be8927117e0ca43c787250cfa074c69e87431ad61cfa45fc0110026003c3588c1d142224dc19d89a1086e0c72392c0110026003c1698d4513621df4493803d14221e3c33e867916aa2b5c34288fa8d63004c008800f117e0b4c8854547908a151a169c2b30022004c00782d30d62006c3f687e515aa249c0098011001e1c9208bc357022d0b4e1598ead15aa307466e8e5b078a004400780130d62006c01e82d3121a0c9457990ff21552bce60e8cdd1cb63ab456a82d3121a0acc1e28af31276004400780130d62006c33e86950d562b5c70c88fa85a73ab435880130022003c01383550d5a0b4a855d05d15ad40fe0f18d3a9937326c3324cff9c66179467f4af38022003c0098e44917f1c9449346b18026004400788bf11f61ac4013803d0b0e445245fc0130022003c88888e515e62bf445f4af3a22223942c5800f0022004c722893b007a42ac56b846115e6396c4fc8ad51ea222dc5708455207d44460088013001e00f48558ad71c8a24ec5798e5b22221cf448651118d662f7e4018bde95e730745088b449363003c00880130ac226c449d911111f62bcc2b288e50ac2004c008800f004e307408b4af3a22223ec2b080130022003c4d8893b0aca23941ab8af2a2232bcc2b080110026003c01e80272222444c3c9911588a6126a889d08515e544462b58af29a972ff446284009803179460044978a4a125a579c011001e004c2b0803d183a156c6a2893b15e6159c4728d4b0baa3c6a640c609190100ee009800f002200ea887c5610a692d562c08b54a21b09a445b510b8efa3512884c53909c63282883c58516cd0e261c487770705216e42d9105818a2c52881c2d51d0915562aa818917e1440681b8bf10312156a871c2d505b22dec77a90e2a1ff18ac5c98da19b4219da87ecb3515e1337e407847703f21a643159061216a337c83382df1786324482246278c3e189c0afc15f034d1ad6403858d0d6943ee226853b00ba195287ccc59131a316c4d8844d219e2d9a87bc5e5189143d67fd900c9f4f160c6d6496b8fb61f5c4cc8fa707761c3c16b86330f5627644c48c5912d53fc611a83689f6f200c8784e8b94a63a2c5314d399a723fc47db50f394b20f1453f469b90061a6c878c5830f3143be7f88308a15742f439b90aaa1db1bbc36a50eb872a1ee2874c3a30705439e2fd8b289ac303a46b08558a1cb03bc871c1890aad34464608b35118a2ff44cc8d111fad438686d8dc4a1bf06246e24cb999723edc3ec506f85c641ba86ecfa900d1370e2b88dc31651436e04181891642374a48dcb291236156a05bc58b016d4266225909898bb160c62e50d983aa01a286bc775003243560d98cf4a1a7193c3c887d2a0c71bfc62b4fff88b6117c5764cc3889e14f265ecbe5185632e22bed063098511ae1fe83ff055a3ffa1bdc069173e330a06cc58901b20d6402181178186045a06cc57d01b1066e5648abb15f62b0a06cc0d905aa1624061853906f6138c6a540d98b120364061819b0a72352c07984e308d5082e153820a88d70b6c1bd44438eea11ac2214bf38eee1dd465e81f917e53b2606280630b063b22824c0c5067e224c7b582f70c96)))) (q (q (ReplayFast.packedGroup 6 0x42404e80b28e671ccc39a800e961b2c3460142ef9cba0bbc29b84e30a7133763d583e51c29045e2c5811699ab11e481b8dd2999f020c04283ec980b30140234c998e3239223eac583163a14dc5b380bb817601ea240c4810faa01ea64bc2d5067e38940408187040a021a644c62b166619442728e7698ff20247874c7b997e33a436a4c658eee1dd40f981c3215a2f4433a82450e7d31562fd8e1e97a318dc0fe89bd0ce92bce31a847715af44042ab438380ce090c72e83829277156c2aa8556887b325c5528a330aca2a5a049c5610c56024c5d586931ee602b64d88068812702b4519862b0ac23be454b89b11b822c74486806703aa1ddc049893b0a72194c32a8c99017a10f249dc0ad1466158477c8a971b82024c4868777136218ac56b893b14212b5e22680ad1466158477c8a971b82024c48689b1163a0754033862b1ff62f42049c561121a1ddc4d88b1d03aa019c31587a90f5637ac692816b01261942056c62b0ac22b5c34b8699192e24344d88777163a019c0ea80ad0f521eac6928093889a2bcc05e8f791ac20be41b0814501252bce03d824515e52c766cb8ed4815b2c742b08ad70d2e325c486862b00ce075432a80ad089a2f465e88b151f0a1eba5e8c0670eee158405e853300f62bcc0db823d17a211e42958c1d801e30562fd855902fa18825e8c5571fc63bfa58ec56115ae1a5c64b890d0eee18ac323864915aa14d464c80bd1d0e139c21ec27315e601ec77a843d0aae2c0628584c495e706f40ff866f21ca156a56bc62b0ac23be464b890d0eee26c45088deb12772b5405e893a95ab14dc7498e869423194432781d51373115403449b1818a175c29b493b8ac224343bb8ef90c5624ec03d81cd1cf22ccc22a89b10ce619d423c81ff03e607f4007852b06c217ec7b3819f0a6618824d8c9bd1fc61cfc2888556927718ac00c844d1275243631590c918b224324d5ca370e2628ba485c69912152436871890c932b07cc0de496b87be003a49dcef50ce63e6c832493795a22a9467f8ab0926319d4830873e921b0b647b6490b8c563a1203fc07f12061394627407d8e262b2203dc07b00f9240e1a689d11d76437203fc69905b60b643bc9067089a313a03ec07f00fa003a47dcad114662ac45308a75154a1794667899490d32a2c53287a30f562b4c53c89dd10d243ba479c39d07be109239cc7390e6e003a472cda50abd22ee2f28ab28ff70cf468247c58a6a14dc22780c500d1153e2c08bd8812b1df4544809501d32d5453d4095951603a454280950f8a1fec2a78a670f4e22ca3fdc68b0efa31bc4728a888a9f26ac0748a85012a24f459a8e0d15061e8c45940e98eea1df454480e920c629ea074ca530efa2a243d38a6715161e8c541877501d22a0434284470a9d03a6529877d15121e9c5338a8b012a1f143ba80e90e1e2bc44ac883f11e6153e2a78a3c81d31df45448a8b0f4e299c3fd8a7d012a1f145298775117623cc51e8b890d3e23dc33a8673001e075c0f990ef1dea2ff40748959169a2662479c69118de23963588a249177294c3be8a890f4e299c5458d390f462a0c3fd8a7d0e8a02543e2877513ee26fc4a2893d11ba2cd457b8cb907ae26644798bd521de33dc39585e108ae075c06385590af219d42b08a250cfa1a7c6338a3c916f2d3c577869d191215523fdc7fb14fe1e94459c77d15111fee04a87c50eea1df454487a70a9e418c69c8a8b147a29ec71585630f9f2ce461e47bf960233da0afcc6502fd02563f087c514a61e043e78a25012a1fec51e836115163b8c72a80dd04d229fc69c815f14fa159c2bac0d1160e2fd4719415f8a5215d43df815f0bf631540be855882bf003c2fc815e8f7f1e8c541826914ce02040ae86290bb21efc161876f0ee61ce433e8447150105763bb815d034d057e62a815f0c3d1fee3ba8ee30a9e395204ac7cf0fc21dd453d8a8b1dc639543f480950a9f1bfc00240958f462a0c1348d3914ce2a2c5128a530eee1e0451e83610d22111c54080950a9e0bd43e08d208a9f09a4533870f0a9e23743fd8a530f462a0c348844715021cdc39c800f02d200fc06e8a7f0f8a06fc4e48217050a22cc67b8b07018e29f42fd8b4a91671a442b489f7137e2ff44ac87df0bc217a42f28c6714fa15b466a454f94a61f14455895b0a9d1fee52987c511122cd457b854f8fbe33dc58385e1018e2d2c53e42998366080a04aca53151628f43d18a8304d2299c34884471502289401f878106c21f1414c81bf18da075c04a90ee853303743bb877505f20bd41da81611bca1f0c3e0852702fe1dbc167808501020a6476d867b0c4a153c30047cf8d6239523e2ca531f722df43bb872583a627c2358c0c30ba316146cd45a19c562d9471945938bca168471544479a062c34579404386a6010c35781d3212639e41158b3305b6111c833449da16a337c0fc880f163a061c18e84771ded0d6674e8ec481f30d6407c44658d5e13fa21bc7f908c90b4e2f28c7e85671a3c40288dd17de3394246426f8bca38fc4b540978d5615ac22990851cde127c30b8d72807b1f2c32784e3117500de7f68acc805b0cfc17b40138026004416b83a5017a305417b81d50f2a176429b40278026005c00a80110ff6172c3ea849d0ba2025c68f4013802625d400883a5173e1c2406290d11c361e54326853c8037) (ReplayFast.packedGroup 6 0x2f8c4ac8bf91df2349c55d86af1dda292a0b1c56f0eea058a0e0c11f0ade29d43d68ab115a22b243ba85e10bd22bbc55d81c102c719f4693411f95922a5c08f81631575047e53a8ad114c21e9c56787ab15861b7c38987ad1562266c4ed8a130d0215b45c187530ea2359c28c81c117c630244ac895703d2079c5fc8875123a305c361845b164e096444d8895106201cc40e85bd023e167a0e0ca750f562b0c56887130f4e2b3c36f8b830ea21d4c53087ad1562276c50987770bc217ac2ac8557018e115c5e389011222246474883c507aa2dfc4a7891d115e01cc44b899d0d86228c2cb8b2704b207043dc81dd071e0c346c2832b14652e0e496892917f22cd4160cc1717c6115c124c5e10aad058e53a87ab0f5a1ddc2b68b0102c626c458e8067074207542ed8f850d32319403d41638f561eb4580856d0492155c23c8b8302c60b02124c7ab0f5a2c043ba85f90bf62e0c00782c104923d760fe8382960315b423b8b6715ea155c2e98b00858315b40e585f90bf6003c16085350a6e115405d80a5073a01a411f83888583174c6cb86070c120b020e5c56d0aae156423c80a90146312c29b800f0ba6365c11f839d0711058e2b6855708f215647ae85350a6e11540b180690a56072c7bfcc151efd3d762e98d97073a072c121838903023dfa235c33108d5344617f8d10997b1fb465e4c1b8fda306a549d059152528666e78a189c3f19fc7ae403b8ac600ea223c687088d039616f80e499bb04e483e438385b2419a171c2e30705268e16a8e1e8ff70b5c87442e185ba33720a1c2d50ff5009e4d18026817b0b7c0a1407b817a01ea099c13300f504b6096807a827304e403d40eb81d601ea05ac0b500f504fe09f807a815702ac03d40a5814a01ea0a1c2e100f5026e04d807a802f005c0a14015802a050a077c01501dd03c600a80f080a32b2c0288a4ca1cb29342498a9880a3014454c50e3946a29345ed8a9885cf175c6f6815b05cd3cc67988deb0ada26c20d0c1a1183d3cc637a86ef20462f7437a8aa7204643944b68ab30dde2b2c55e8deb0dee438c5538acf146a159c33f8e991c5e2a240628f30a1cb1bd455e9023159e37ac8728aa70ac2158c8778a98a1cb16146f586f50dde25b455990e521df03042eb84530a7943965ee8a99154e2b2c87b8ad2a1c724f459a8c9915a543765658ad3157a2acc54c8a35154e433e2b290f6a19703cc518505d9486417455545478bca151a856c1a31b5122a67248461115141ee83d8ad2a157175c3ea497d92fa289451e832b14a5419e0e681bc98b331644c4807aa0cb179452b83c514f9418631087950c49410e326902b8bae14ea811cec91bd51cd639a8a369fc72b4c53b8a63154e29345fa8a34853710a414d84228d9f2af46548bff0d9d25b637c8c771fc503de4b680f700f53f8e7f190198f5218b47fecc59131a01ea668cd9f055e33427aec6830d02292c7ae8a96826b04d403d4fed9cf202ec17b4fc1838e3f027f1c7a9097e11341ac4fb99bd603147d34c7398ea0b9617182e48697003c39d897a85370a6c76842db80fe05aa08dc2d718e503ce80c834b15fa02de06183570b16012408d8c1f022e05f405b8c0b01e60b6c22a8de91f3e0be2605c57f181502de08b83570b16307c0be80b71c2e03ca1a5c58b15c2162c1a5879f0c960fc606183f09f37255c3ed4ef597fe2c122bfc3570afe377c30c8c1e927711dc49d4ef3831641aa722d0f50f3d382e6658bc70bc2380e22b8dd29abb1ce433c49978f5a265a4c0c58b06be382a23dc47b20c91f1e16c8ef48f2311dc4c040278f4a172c0138e030f220c443e84791804e40ac7018c430f221f1c1798656804f009c62190cb1aba1e5422a8de50b961e9486587d10c9a0bf2152c2a50411306e38c8c1a8d9f384455e465b88fa140c041862685cf3bcc31141bb85ce1bd43d187f70ae2196c0dd8e6912e2004c86741bb8d2a18b42268dc30156391416f81bb01de1b6436980810d9d0b9e69e85710f3e0b9c32d4c058d5a408c794835518093bd616a82db1dea36827c7c7ab1f1d3a962538ea4930b290c2f28a4e87df0c6c18c8985002a08121f1c00f01c20f8c1f74f79879e2c1a7b6c08301021d0a5e5ca7f078629b20b7ca47147e2f2c52040af815e01ea073c45702dd00e607380389e372a7c2f28aaa8fef1a943fb90f09e1f17948174ee1834a20242144cad8d4e410a20ac76d082a1da25c0ca491476291c3898ec495272a545498b811c19146e65683ed0c42020c295401f803e36f45668a371536293c01f8d2300a2146c084802303263b823b1c5d50ec53bfe16a8f329b433684339443585b210d277bc3af1d6b20043e946fd83a6292a1b3c7a30dfa0d9c02e8eb497eb03441958be717ea33da32dc7a30cb53b8e23b90c09dab0f3c4804ed388c20b4a762c7ed189939be13a82ce987f18ac61f4e5b85b20b6c03d4e558dc608cc3614e1f817e387a723c7fd0bb20a743e985271bc9387e19e82f69c3706ac0114e1992a638aa385c70b1eb138561ab85911685378634a889293d31a944f44d61a1b20bd25d8c7e50d1e0cc415c839507862ec402844358eee0b5c16d8d8f086a01ea168c42308520a6c1684d4598563132682c82717f63922172c2e500f533e62878189001d339600c863719e91cd64018807159a13c4545409d820e)) (q (ReplayFast.packedGroup 6 0x1c643fc8a770fc2299c5f68a3b05721a0c5388515012e24b45c18df497e72ef40dd4b418d4a2d025cec0eb087506ee5f98a7317da28ec5ce8a67057229441928a6f0d06078c2c1809714d202dc511803f0e7a2fbc5358889166a2cbc4d88eed14e206ec31687f321f221a438c8cb8973b29bc5f68a3b17e629cc3418a5103c60d441ae856b144629a42c18b9d1bf629e487a8a6b0e3229b423085650bca326a5f9c8030d4a29bc5f68a3b14a22d5c8428a6b14d202dc39e8a2297db0d5461488030d5a2d8c5358c290fc215ac5348a6f06922944539880715fa29e45118719197242644ac4bcda2063ec473c8bc78c5e01ea5cdcdc30a712c9e0df8b9a8d433f1481c45af8d023412282c52b010614142d746119cb60bea2bdc9fd1a1607d46d244718af62f3402286a1180e11c43088dd295af1f4c50ac1d10bb126561e48cb292771c841e387d8914718d431b80a2912b37ac508481d8ada2fb42f985c11f863c823dcc77501822e7c3278455089a228c03446cb8eea194450881d5018a14dc2ef8e9d0f5d0c0e34c877503ee0d2c365411f823e2b420e3c7770eea071c4ca41c180fe318a0adc8151022210478b8ff0823f19f456487770eea056c54b86810d1e2aec52587b9023e0c0c50a81c117e6144467a83471ec210e461886c7126241a46478320823f2a9408f8ac90eee1dd453083cf103a115c44a8ac30e261f644ac8bfd1d0a424c1918f79146524de6cd85d501822d9c5cf8b1d1147425405a4895954a1ddc3ba87a915621794715895908961514849843c903b047c1e787770eea19dc33981d70e1e24dc69d47b99592056c54b868f14961a0455d867d0eea1ee444a8a61103a2b5c5648ac30e26047c578895917fa0f3c3bb877508f211dc4518efd03ae0c2449bc3231d09228e3bb87750e7e3244631807b15a922565648a970d1e292c3408abb0cfa1dd418181c119be1444834481d8eee1dd40e98c4f18c614c422a82fb0f8209fc38647b98ada19f43408abb0d1e292c1a5877503ee1ddc365855b0ab211dc76e81850dfb01ec05746cb8eea1b2c77290908d971dd4041893b18950d2e3bb8775038e07cc32886cb0379056e33e815b15860d2c552856f21151b260c48ee48697056c56187a90cfa047c1b18ac90eea14fc69384530ac2162432988fb06962aec34186fc86971dd427f86c71bd61b242298777214a31a461781ff069603142dec03908db04b405744438eea0a1e2b78d2682b72b2435c867d0eea349c22984ff0b1241443298e870a76074c0e680c505e2011403d80691c3e110c55d411f8eea0a1c33e811f152e1604693411f850e19f40ad8a6114ea1eac5618ac90f5a2ac4568811f154a38fc4ac844b0bca120c3478a4b08da28cc21e8be688db1ddc3ba90928733161429b8b6701690a1e0ad8a6114ea1eac5618ac90f5a2ac4568811f154a38fc4ac844b0bca0a1c2b08be70b0a28ca143c28714ea1eac5618ac90f5a2ac4568811f154a38fc4ad892f0e261e9c56786df0ea217940ad8a6112b2112c77c8a970732292c5f28a870b7a12145f3846c8b7b3234236cf4714650e6653a87ab15862b243d68ab115a2047c5528e3f12b624bc38982870f4e179477c8a97159e1b7c3a8815b14c2256422587770eea1a642368c8d073111b634c8ef9152e1ddc3ba848517ce0e668498a32850f056c5308a750f562b0c56487ad15622b4408f8aa51c7e25645fc87751576305c2308eed152e292c0b1c5810d5e349a0adca750f562b0c56487ad15622b4408f8aa51c7e256c4978957123a21d44a785e50f4e2b3c36f87131336284c3ba816302b62a5c77c8bd91a4e2aec2dd86af133a1b0c2cf87b91496129412e814b20be0e620adc7ab15861eb45588ad1154a38fc4ad892f12b22fe422585e50f4e2b3c36f871309062e3455d815b087a0a1c33e868f14960d1c5f942878ea212142a680c71d7e2a1c5f287651495056e55287ab15861eb45588ad11c7e25645fc8b8d1576256c497844b0bca1c4c2a2893708ae031c0ad81c195761dd433e868f0381058e53a87ab15861eb45588ad1154a38fc4ac8bf90896179438987750ac2151449b845702c619f42c08a97171a1a3c55d81c1942a19da0b1ca750f5a2ac456885e50f562b0c71f8959089615842a281630b022a5a0b1c7ab15861eb45588ad11c7e256c49780c708ae25645fc8b8d1576056e0ad880f1495056e3d38acf0f562b0c36f8ad10e262f9454383db1715047e53a811f02c615b40ad41639592058c54b86810d1e207455d415b823e0bfc5648a750f4e2b3c3d58ac30dbe2b4438987ad1562276c509846d152e16f455d8b830ea61d4428c815b150e0f6c0e085e10bd6155c22b8901050e08420adcac914ea1eac5618ad10e261e9c56786df0b7a2aec5c187510a2e11b408f83f3124e202c52588950a6e2d9c60a861f0c5217e40ad81a708fa259a44ac5d31b2e074444a85331f0922560e887751d6e19522deca75023e1eac3d68b010b79207632c87ab0eea292c50a869919be0f9449845bd8eea26c458e806703aa3e1483a807a8b2f14ac28185f90aad11b608f8ac914ea1e9c56787ab15861b7c56887130eea3be46938abb0d5e2e0c525875305722a1c1ed81c10bc215642ab80ed08d907063bb8c0903ae3e0a08fca750f562b0c5688ac90eea298408f856f0382) (q (ReplayFast.packedGroup 6 0x293c366905f0e3a224c19f82d5177e16b44968aa921ea07ac1fc857b0ef62c740df87af07422f02067c0cf01962bb2073c0e70e1e12045b281b91742160c3cf8357146e2cf45278aa905fe18ac339867508ae075c3c888ad108a323404b8a9a98e302147b04ba181ce29942408b938b06224a5a7c5871df1228e3158c628f232aa47f78a64837312045b1835716ca1204387879101ce15dc5ab88a30c5619d466a852b169e2ca45c98ded1b2e06e40558ad5185106e60dc8ad521292e4e18a80a31b8a06cc0be8b330a6641825a7c6071e2637b40fe807a91472e845a78aef1146181c6f64b6596ca039c6b64b6581ce2b324d2c57112fe14e432282fa81cf2d940738dbb1595039e24080e7204234b2073cb6501e62b04240870f0b061e7c0738aa30f2211c472d89b1172618ac6148b1d08f230c456a90510a561866299861900f5039e5b283f30902160c4498e7b14be2b043cf83230fce432c38780d1134a35942f28e2b12b22ff4225830f01ce15324d2cac10902160c3cf8fa705d226945f0c637105926963d883f3158212042c1900d16ca224c73d8a5f0f3e0c8c3f380ad072a33dc5fe88c512b20ffc4d29057012e11540c785e11ead2d965f08e15158126564ca8b6510c92f862408ac10e26160c3cf8323204234b44d5870f0c56025c19f835518e241c452e8a4703ae1a3c01f8bd317c22fba31bc6350c6e01ea6f8c62b038136ee2408c5c9b6b17942b28bf49b0f36d47194d65955e1c4c55646418aca38ca240c6951aca19042404d6d8c822afa6b2cac115992f1e4bf863f0a71262655e8acb0e222b122d5c1b70f5d12065608abe81a71ea416e898901a50b868078abc81a71ea40698d65090204fc17085b71be2003c7c085aa964b15dc6e9855b0bf63fda533cb250959288e2fc800e93731fcc41e87291b750de617e81d5174a14e451182f685fb0be41bc82fc91671df42f3c0951511178e2f185e7108120b63d6877a85df0cfc722402d85aa00b20b2c16500ba0bbc32a882d13710bbe54482ef0efa2a1a177c62b0c5a2a0c1bc82f91b0e0d541ab833f210e15c429c863f0f321f845458a81067e294c53d8355147a1a241ab87231a0624544ad8cb905de15c4843482d83aa0de417c83230742059402e8a1111662a1c35286ad1a260cfc5428f53151628f438c8a531a7240fa1bcc77921f6396a04ac09503bb17641da8e84812b0254074cb9f018a0edc29d864d089a184204ac1dd0162030c51283790a6a25fc32a81bf03a60bc417982eb147a434c3e887d3150e1f8404a80e917b620b4249497f8c622f1a1bcc1dd0186289406280b112ea299c4df897f13ee10fc22a8453089a14c409d8de500d229ec72d807b0eea1e943e981d50e160bd40d48a7f15161f8433e83230f262a1c04a856918de0cec4a2893d147a237459a803f1a462f6c24684f3018e115c2ad8a7d08b238ac0658d6c83bb25d44df897f0a6e14ec2b0843f08aa114c226813b1bca29ec72d87751ca21e8c3e982fb15160c8c3ca87e1037e074c0e6864b150e28f404d8095187a1a446c68945127a289440288dd166a00fc6918493139212340eb828508ae19dc54083791ee238b40ee8ebc9d0b177c2ec8b9f03aa3a1417d8f118ef2396c75fc44d0ca93a162ec81d50bbe2e7c29986551fc22f1a718cb9f0fa537e622986b68e3f2fbc38f8888983b0744114473587f215dc7348ded18f218a478885968c332f4460e457b95361cd452745438aee26c407f8b29202a37e21fcc57707f20d5c6ef80c30c32150a072c0e50af5387e13983889ba3078c60d49399ea63fd44ac8bfd061a0c2c1e2904712711c766e88b8c8e371c7438d4e1380d2365c30f84dd0a6937d60cf800e8a572da42954d078662341a6f4cbe51bc330ac72447a19006160c3d04da58fce2992629c5f918a52fae2fd8bea9b1b0cf46f44d0190062ef208ac3bb022a38ca66fc83f18790c5e5eb80eb062e18d433d4cb38bf217ec0074caf807e07b264dc76b19d61d0a647c8090e7238c46474c91901217e42fd8c8f8e72003c162876a92430b544904c69900632ba603c8091d76108c21081a3059601a20dbc39b05ae0a5c19c83db068a0c645e48389053e06dc85b887e97932f240c08014979302a40c0801694e315b423c8556920b1c0c62b472d920a1cb47094a3b8d32001a3f9c5eb07921f6a07cc1a5101203e208bd07f016d02b608b8c0706a21a6c51d87f3015928ee08b85830ff2237a056c1170d3629cc2c18c0706a2299c1aa8a3b17921a543158097210229e469c8c290dba02b437c8a710e263834632cc2b17c902b660381170c561a546148c310ca611542c180ac9863160c17881d50c9a365c29e4c298ca228440ea81cd2155301e08b858316852fce2c18de09793160c5e44bed830e03c25e4cde1022d2f1640e87ae9707160c07f8e69136205fc537c4dd0b2d29a63bd8a23889a396a2f6c331007e18ac40282b31a0213c22bfc59107f106ee2f68bc4822f06ec5e4811689ff1aac27f4117970618b45f98a790fc206ec2c18b4114e62fb4537833f05aa025c449904914d2012487a8a6d022e29ac2bf90f9163a019c0ea89090b2e2f047b5844d1b8609c4299807b01da3cec0ae81fb0c4217e46c6411788c2179464c90cf12b2288c2258117018e15325c1ca6f0b062d045398bf314f2) (ReplayFast.packedGroup 6 0x4ea05fc02b08de02fc0df837b141e1a5c315868d0fde023c04586770ce6075c38782152036368a237c0bf0d2e18ac12884531b124144743846f1ae6284a237cd890dba02fc507846f005606fc04780910d1a1c2c0f5892d0fde1d6a385c08f011634c410a8323065a0ccc0eb89ef13ee3ba418c40bf817e0dee5a78a12817f18ac8318f76805709440158a13110a02fc17c82fb06460d441c789f72052231c497870a817f00ac50988850186279c1bd856101fe094434d8a0f017e24d441589f7066240a4598838f17823472442c69b141e398450b8885075e3f921bdc02b142609441bd870b817e101e34d8a0e817f1d1407380be86f7030c4f380b10056284c045808d125a2184084810306460cac19880c705ea27bc4fb8b8b080e37ca05fc08f01221d5c6d186dd0cfa34fa015cf77005602fc3f088a113ee0ebc06281dd1c6102fe1bd802b0e1602fa1dbcce916610dee191833305ea0ebc4fb40bf8c5602c4045808d06f625144a388dd170a04244f380bf173e1954328843f0cfa1a5c6de437b8f1e30f434689fb20c6283a015c70b1132279c19b8cc30efa285c01582fb13ee0e3c1da83b72052231441f878f187a19f44fd862b06f52266385889913ee0ccc450877d142e0bec1c79029118a20fc3c78c3d0cfa27ec67081509a3b27bc674c3c5143522661a782f88e171e0444c8cc913f61df450b862b01261a5c05f870b06f533262b48f829987390c50b82fb075e2e964fb88a18fd6286a44cc5610efa285c17d83b517491fc62e98cc28b2310fc6de42518b2209443f8902114251fc64508f768b23228450b85910d931df4509459193ee094434d8a0f0b221b24347858d13f5164619183310f3e16444f346c98d36283c50d89f704a222843f88a170c661b248148b31071e0e541dd83c513e6332474687ab18b11fc650b889913ee3c8c3f88cc18d36284a44cc7e11132391265fc7e71435135e3778d6f0c661cc465f86d509ae33a468e48a18c66094437a88a103ba25d2450cd3d0e161bd432787a31f8a135c2ec813a910b27dc435c7ed14351fbe3f48a1a8d930944319808f0116231446381eb125e08644508da28cdb111429c44bb8c6611dc33d85570d92156a128c69514261a5c4fd86930cfa094425d80930ba3030c2e88f7684a31a54509833704a2279a25dca0f142618cc047808b01221fbc4a2892f100a23746988491037e10fc6a7865517ba3302128c8850d2a284c1918333065a27dc4f782d509f62d84435866d03fe080425d800f05f20bdc0ea839b1d76094425986d490d718cc33d8ee5063912ee319866d03fe080405a800f09761b4436a87ab15d221ac0338f34910b1a5c4fd8693141e1a54509867d0c6622147c0877a910b115c04580911cb60b5423b89ef13fe0cb42b1848f110a1fba7c1c0c313cd1fbe61e87e10fde2cfc50b4f8194261e8c7bbc77d142d3dc64e58e49138d3d663168f589d1f0b547474f6b9cb6240a770c34f1dc12cf63cb8f2c8717091c1c548eb80d2365c47547978f2e160c59e86ad0f2d3d5e3568bcc9e4322043818fca9e2f1b7437286510c5a2b0a01cc039001d3bce07580ae9d9318b481c4ebd8b7637b2576c9db13362bb2744c6a91d113a1681b8ef29cc31f9450d4e459426390e3f18a1a9c3b1a442464bb78a6614b41bc4b038f5a3ddc68f85b6904b1a4c003471785aa2c0a235c64f20a21c321e8c697000d0a560ee882482ef1f4c1888e6082a3114c0ee814f8a7625fc0628b9f176e1f4a038c949105620fc1588e1d077e1c5c11a829480b31a443c78949105624f459a8945100a00fc5c2814f00b2015c1e887d90fb605dc2358289128a201401f869100ae01c40a88aea87a31a443c78945100a00fc1e983c307a23534038815190f2272470d8218829f053c0a88108962f3b1458b84f09c6702d429c4741803218ec3a04e2d84f605840344de1878a38aa6dfc7d70fb241948794d2f947a294c5408d2f207d25064a086d0886f1aac21b446d989611b26ddc0bb0a6d2d9616a8dbf1cb521a606183788f2f00dc56685438b062d021b3c52716c900de2c18dbb003221a44038a8b0fc21d1401b83670c5a163454d8a4f0d1e2efc0e682d90ca2195434a87931d8e0bd4058838f02c21154061853318e62c7451b8797048a00fc198838303ae07ec5f78891100a2e14463906d07762e8c06381050aca2aa42cb8f130a8536ee4348745006e18b45df8ec918522c743c981d506f21954696c44d00f52efe3a29023006d2e8605a853690d3160c5df858d1536160c46f8abf10d2293c3478ba1016e28da5d0caa90aca2e82434c5830e8a00dc1b38bbd1bf6293c46f8abf14ca078c3ce83230e8a00dc3168a8b1ea61e5c15c886918b52e865548a6501a2118480943678ff20d9a479c19f11e52d962e9817e8f2301ec17d458d8b1a025a3a0c6d30db2143426046cd937a1d022bdcde10eb10f961c283e707ca003a240c8031c8506e604280810c0100de2c181b90ff2004c84288df0d622efc0238f2901fe00da0dccac7159a2b4c36f858301ce3b2404b8a9b01fe2a2c7918003149e06e43478be50d2a18ac5a18e15125a24d45088893064628dc0f5882b1862299401f89f516662fbc056844d08aa075c3868f851b5e01ea0dcc583012e2a6c5668abf0d022b4c07f8f2315163b2456386df01ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11c1a6822c8eb701ac036804d00de012c027898f0b22283c01586a913d5164638289fb0b22286a385c7050e1627ea3aac585126d1c2e0fa89ef007a00ac4f5877d142e1ac40e989e70c2203444bf80c500762e7c0b58a068c23077429d8455089a379430843b783ea27bc01e83b68e0b00ac4f5877d142e1abc0e9845303ba194c364c97f0a7519de35781d305ea1de44b08e5a8ba325fc3294591807a023c04886850f1e251438c8c608a8319741844415826601a20fac41513ce00ac4f581f50a8215ee19d86af179915064f3802b13d6150476f8765030e322c07880a31f6115064fd8541007a00ac4f5808b00de01b4035804f011a012c026898f0d0a34244708849021202c47d841f58a8200f4045806f00da01ac027808d00960244026856d17d607d42fc8c530aae156453889fb08ae031c4c78685091e345408341f58a8200f401589eb011602340078ed703ea0eec7748b73143627dc06387eb16622324083454185aa00ac4f5833b007a022c0468561082a279c2b4856713f627fc5f58c53001e243c76b81f507763ba45b98a1b13ee031c3f58b31118a218408080b10a6e366c17c8e4105ed036601589eb0cfa1a145038881114500f601589eb0a8227bc197832913ce27dc01e82cd1dc20ebc7bb403d9436283c06c8713007a282a06cc7e9005627ac06c89fb0d16023c048875912522cd45788f4713e5150601589eb082a279c19a89f705aa1df448185d3142e1c2477b446f8d5e440a20ac02b13d600b616a8724805700b4509802b066e101e2e889e6807b2cec7bb402b805a284c015803d1eed00ae50d806b00da0134037804b009e00ac4c7802d14261a1c50787e90e32368c496892917f220fc59a878f0ac23a0c32f85e10a82115c2ab89fe807b286c0168a1300d601b4026806f0096013c015898f16a209a43d189f313261c8c20389f70fd6313459c803c880f286c026806f009e01b4025806b16a21e8c4c9802d142600ac4c7826913e6111c4f7872301ba280c3bb8687011602344c1833907ca02c40df8d311112224459a8b2f170a2ecc0eb8319063a0eec06387df020217842f289e71a1627fa01ec06b00da0134037804b009e00ac4c7802d14261a1c3c7803d0d62279a1f2c2d5075e3cca01ec5690ace27ec6c989fe805b3ab40168a170ff200ac6218a0300d601b4026806f0096013c4c787f7141e286c38c85d5007a1a0c047809113ee21ac2bd89ff07f22e0a01ec02d086e285a016c58d007a27fc0168a0f1cc201ac036804d00de012c027802b131e1a0c4fd806b00da0134037804b009e263c230808f0116024450d87191b4615ec4968a0311b6403421f848a807b00b45078e6100d601b4026806f0096013c015898f0d06023c045803d03d637ec50d89f70e32368c4948b3507f21f644f383bb078a0cc44f7902d043100f60168a0f1cc201ac036804d00de012c027802b131e1a0c04780910079021e38c857a807b24b43ac8719143500b601689f913ed00b60168331064a279c63489ee805b32fc015820d007a40a4598838f072a0eec4f98d1d05ae2f040168087174606cc1028c970146021414f83e507121eb40aa8016807b01ac036804d00de012c027802b131e231401e8689090227ea01ec1eb10c201ac036804d00de012c027802b131e023c045808d1a6208640df81d703c627bc16a833f168a0be406380b102023e0a015c02b041a0b5401e8407022e284a203c03d0056396c3be8a1704a3113414a40bf8fde283a01ec02b05aa27bc16b89f3009a01bc027806d009601ac1288993007a1f8420a8a170ff2284c20380bf13ee1ffc50d8a0f0e260f3c7068c2b1b4502fe01582d713e60b544f7803d082a285c3fc8a13080e1f8405f808f011a0ef420088c5107e024c3c74415807a1f8401582d513de0b5c4f9804d00de013c036804b00d609444c9808f01221b2434d8a0f01ce1b7c3ab8929166a2bc450d403d807a284c7bb8415141e00f450989e70126101c01582d513de396c05f87770ef211bc4a387ef0f1d1116222853488df2e14045808d020e031c06889ff08ee156c4f2855f0c062e5220ac03d00561ddc3648705142d101e015820d0cfa1a44237403d880e00ac3bb8779009a01bc027806d009601ac1288993041a023c048874501ce28044fb803d082a1d5433e868f08df2d944fd441580560b5c4f982d513de279c72d892d17fa2ebc4ff837b88ee2c9201ec6dd0dbe285c34a803c817f00ac16a89ef017e0cac4f340bf80560b5405f8a13064608344b280b6817f0cb416a89ee805700ac0df8251011e022c048862b017e27ec1bd8a130d2a105450780e70d1e11bc69882150646075c6f9879f0cee1f842b084571266368a237c6950c56023c048889103d6206c49687590eaa1f8436e88df0c9e15842c8441599820dee1bd87ef141e2eac50d87ef141e1f843f587e313ee285c2ea86ff1ddd0dee50d80bf13f61a4401581bf009a01bc027806d009601ac1288993011e022c1bd8a0f0e26368c496892903d62cd469882151c1a0c8c19681d707760c644f7437b817e27ec348802b037e0944349837b082a34c4402877d128a285c3c786ff0f4e158436544158d2600ac3158323065a0ccc19b89ef13ee279c0ea81cd16c2395c39c8b690e0219cc20a864f05ee10cc05a437b8efa2eac50b86ff03ba) (ReplayFast.packedGroup 6 0xdc4e78033005e053c0a88565135e0d7405f8981137e26cc15c806d11122fbc10a8325037e0fc44db406d811a271c0a88565135e278c03685e51bb2272a036c21d011a01b44e34151829e00dc4e78151135e26044d9868f0b1600cc017803106ba26fc34a8b4314120c8c38f89b682a3278c04689c7005e00d411385e51396403421f80bf091a23840948150817f160c0a7868f017e26ca113c08d138e00c401a854b11f220140a8c14f006e273c019802f1d5a160c4df8e7113660cc43478bee829f275c01b869b139d02fe01b8e71139d0236046833f136e278c0468355136600dc4e7869b13ae0d444df8357064600cc0178031078a0c3c455880517de1a3c23889c2811b00dc5ae89ce806f02fc0468037138e00cc0188b57173219f419188ff123222bc186833f136d02fe0468037138e00bc01a89db0efa277c0ee81511e06270c4d786850ad223fc48b881b091a10fc0a7408d811a276c05f88010115043632986570ef218c4317888101760bea072c1d3069a0b343548e79045e089c06e8f151f8e19dc8088047021a208206ec34d0d52074c166822f1cf23aec1d687011646195c3178f0908a202d402340bf811a276c11689df017e19f433f86850d0e275c4e18b75136502fe4df808d13b602fc4db8329006600c401a88b90cc502fe06e89b3006e271c046822d13be03944df87fd13c602fc4eb40dd845a277c4df808d13b61f840e98fc7074a26ec3fe89e313ae1c647d980dc849f18bc64140e5937e276c1918335066626bc07289b2845b0234043412f940a0f144f1410385aa00bc01881d30af63ec44f889c3016226bc2b4810481bb00cc01a867f062502fe019802f006a1c64341866501232c645f7408d93c602344d987e1006e271c019802f006a200c40389d7137e1c64341866512322454094895b17de1f641988325077626bc0a189b6811b00dc4e386590692301201bc03713c501be50a8d40806f01bc01b89cb006600c401a85e50a9a23e448a8b4913a602344ed867f0d0a275c4e1862d0dde315a046c037139600c401a85e50a9a23e448a80331692274c037862d204613fc4e190330d1226ca037c037139600c401a806f11fd022e3be89de806f00dc4ed808b13be02346c889c30ac640d2047c8450a89023633f80dd13ad022e01b80878efa276a01bc9e3006e00cc01780350b0640342e0843f1f6e275c38c8b2b135e021c332891710362f644e185650919021e3408bd9138501b601880350a9900de03689db0d4a275c356867d006600c401a80370e32199448b884521ea272c2f2854c80df245c422854d0bca278a036c67d006600c401a8de700d7159c4d78563138615842298ae0809f18c43178e32809b167c1b287da8097093c1238139025e12dc034403d955e1fdc558402b91762a9a013c027140600ac6c889fa8057009c501803d142608b4806843f1f4e02c42c18087017e27fc035806d009a01bc025804f131e00ac4f5808b011a0244230856509122384424810301a2023a1adc2dd18e9009e01e8a1314360d6c01589eb004e2f7c5074027807a284c50d802b13d60d54013435b807a284c01589eb0cfa1acc1ad408f80f227ba043c9e71436021c01e8a13005627ac1af8027141e1acc3a3402780d601b4026806f0096013c116898f007a284c0138681011d0d6e0138a0e811f15ac4fd4087807a284c6ec8a02804f02fc4ff802700d601b4026806f0096013c116898f011e02440434027807a284c01589eb076e285c3fb8a0f10d627dc1ad802713fe15dc5b7402780d601b4026806f0096013c116898f007a284c1db8a170fee283c43589f714362cec4c9802b13d61ad44fd802714061f842f287152006279a1dbc03d142600ac4f58cbf13ee398450786b306b61e82116c03d142600ac4f581f58d4613aa05fc02b13d600f45b88a12807b00ac4f581f5017e282c3168465007902fe1168a0f00d601b4026806f0096013c2c8898f0cfe1fbc05f81d7011e02443888e2315f500f601589eb13f6074c1168a0f00d601b4026806f0096013c2c8898f0cfe07d43f780bf007a318c32a8221087e0edc4588dbc8b2307d401589eb080f18ac0b543b7805627ac0e98cc905f907d601589eb03ea27dc1a681d30efa0bf41888a1683eb08b450787ef017e075c0fa89ef007a023c04683b713e60ef46a58ca6876f0edc3848f76876f00ac4f581d31f0a03145cf8f76845b08b437f8f76845b286c1db8ba513ee00ac4f586a903ea27bc037806d00d6013c025804d045a230463188a3166a18b44c78b9713250ede01589eb0d52202416688551eee03e637f8b770ec5036609b874a817f286c06c87ef141e02fc3f0802b13d61fac3f189f7142e0b344a686ff10aa1dd45bb8ad70ca102fe01589eb0d5202fc06cc02b13d603e434c80f9005627ac6f8870b13fe1c144fd803d13ee101c4f3856d076e31bc34589b101b2283a1dbc94910560eda203c70b13fe07d44f78ce90af207d44f7803d011e023420088c511822ff459a8c330ab2223450d40f98e0a27ec07c8569080d15062e98db881f301ac036804d00de012c027898f0eb6286c2c88a0f0e0a27ec3428091011600f43c7894511ba123c4a4882b127a2bdc59a81f513de08b44fb80f9077615043ec422d83ea27bc01e808f011a0f1420040f98e0a00ac4f580f9059a)) (q (ReplayFast.packedGroup 6 0x1c6403b87d712b2255c5fc891d0cbe13d44ce410f84fa09cc13f80671b2225b48028501089a396c17d82f50a62043c03d841d1e7617842fb85f503ae003c0f78c2309863c9c5df8f2c89873644139827d0a02113413f8e5b05f601ec4b6810f1e76019c80282f50a6210742fb85f5001e07bc61181fb03ae17841918ac109863e8c4ac8bfd17f20c243308a5a8a03170429d900d12fe001c82844c3a00a09f4139827f00ce36444b68643089a396c17d82f500f614c41c181d7083a17842fb85f51f46003c4ac81fb03de2fe469c8c230efa0d440cd441d8b82169c26185010106187c310841d18f1169e2e08c868b4b04fc58145a38c5640e203ec0e700f91346317863101690f960628610871b1c0432b437386e60f943d6838d1d8611e6797813e87cb3e541b986c9071b1eb474e85c90b4a0e84846906f00f50e1e72e838686e70b5c3d6862f0ef501f603e8ac283171eb40c583e508f231dc00c818b07ca04f404087ad05ae0e320c5c13d01021eb479783731d3a309c6af818b08da14ec23c84b5097e01a412981611bf911e67978c7319b911b63d6844d18e63b0a1b9c13d0f5a11b422682e518e60dcc6ee446d8f5a04f47f4813d01061eb40c5874b08da1a543528fbf0b46414c4cb43e5827a0f9c1ef818b0e961eb41f28c2688db020c82890a10c5e265a1f2c5c90f5a42340ea8e7d181e14cc4bf8a3b0ca50dfe48a895b122e206c5648719154a19641bf8ab1000e3fe45ee87d91c6a2bc42a28a6111a20ce473c90050b8236445e68a33087a308c54b8a4b08c200fc6b1848f087e134429d8025085601ea1bfcac90e32179464c87df0fc22f741dd83cf129a0ebc530877706720f9418c842103a60754760437d8eee11b2150c453200d061e44183b2825b11e423b8775025a01ec0628307039a0a845998655010219bc6f5838306fa3e1a096c47908ee1ddc3ba81870f8a41ac34a8699025a03ac06f855306f214e41b084550c960fa2096c477030e1f143bb80af06fe04b429d81590b4e0512096c18708f211dc22a812d0cd51f163bb8c4b030602ba0c3c4790eea0a840c3818b16950c1e3ba807b0a620a840c3818b0ab10a86007830705420e0a335c06903aa1ddc3ba82fb1f0a1844138827f142240e43358c7b0f5d04b63bb8775015e055c09682fb0c9641aa3d0c48907651d6e2f28985151e1cf4515474788a20c72394c32516091c7e0f183251835099e3f6871903c60c9448982671dea1f72376ca410dda290c5228a49143e433c51f471b95222a7c5558a2d01a2159467f46ed94921f945264027804e2bb202cc0270dd900be017802700b1178e01780270bc5033e0178027019d1c5601780271c111c2e017802713711c1601780270e35056e017802702b51ad6013802f1d490846017802704211ace01780271ffd19de017802718cd052601780270291118e017802708c519b601390c48b23009c78e458b805e009c4b440f5804e00bc07a43cb804e0f2a2a6c02f004e2be22a5c02f004e1ca2090c027005e04822a4c02f16fd151601780271a9913ae013802f196d13660178818893b00bc4084489805e2052228c02f10190ede017802715d50ece017802710810ec6013802f1079036e017802701b50d7e0178027106d01ce017802700e50d76013881e8693009c41c405b804e016a1a3c02710690d060138832863b009c4184313804e2ed2187c02716150b462268135142108be352822d91022842113c689104d085636a84d918f5054618e8bed0631053e6cb85810f89052e6cb8dec825f432c5248db5155d04ae2f28bf482071a1c55c406d80da0eac01b406d8b12030c03687f11cad022e1b48371029604aa01bcd851cb6162401b4087885209e4168406d9cb600de061866c805f01b44ed802f011500d60ea8bb70ca900ce72d8fec806302ec0968166805f00bc4df806d13b600dc4e7803110023fe459d85d51396274c4f18f0d006a1f4c37f8709173e275c85687e90e2615842b68032806b00dc4e7802f137e278c59d89d31ff2272c2ea806d13b600c45bb83b107662eac22a8b1d13ae443c2b687e90e2600ce67f89c6805f01b44ed808b00da276c01a89b7006600c4097808700da276c01a89b7065200dc4e78033005e00c445588050c56040c4eb8d6b20c606fc4e186910131040e043806d13b600d44db8329006600bc3468bee810f021c4ef89b300d626bc03689db006a26dc1948037139e00cc0178031061a22b404981d3170a04140588610810f01b4043406b81860d4c2c28378806b278c03689db005e00c401a87eb020626cc199806b138e15b40a889af029e270c3488bdb0ad231bc058894511ba303470e414f8ada053a0a8c56d17d600dc4e789671a6627f2035c103136601ac03689db0fd605444d78215138616040a74215806e273c315806d13b60ccc019802f006a1a4461e8493128a06fc40288dd17de38744eb843f0d26194a0a8c06d13b60ccc018803502a2270c2a48c3c82a301b44ed8037139e269c045414f806e3be44e7406b80da01ac4ed4103806e273c34c8103135e0d1c5e6410380da276c19a814f00da276c42e8102829f01b44ed814f0a7e00dc4e790b50e1e18ac3f58b35189a3dc464a89ba829f00dc4e789c70676127205fc3410939023616585d880db00dc4e7806d169e270a036c08d138e) (q (ReplayFast.packedGroup 6 0x1e04246844082b71df451a8aa7133e298c67880d111ea23f44338875115e167c185830d024a049c1b281db02b51236062888117b90f6622983d9091a124e062897f1fa601a2246c4530883160429c43d980ce053a1e0c77912fe0bea1acc1d30d5e3502111c3c1024a355c77d401f8942007c229821180ee084200fc4a100ee084422a8de502ee1f8403b81dd1dee128403b821108aa37940ee827d0f461ddc3ba844d087e0c0404a8359158e2a6c3588763146e2b3419a868b0f1e25144a3880511ba24545c2801f03a605ac63183e505ea394c55f8d6d00d2088c03d8531104e305c1408aa908ae08f47898556803f2a6c566868b146e0cd46f28a4f007e13c45f781bf03560f9472980690162095c00f4359894201dc10884551bca0c0403a8763012a01dc10884551bca077413e87770eea1ac41ac8959107e110442c83d90f1e42bc54a444183a605ac7e38ade87b321643c78c3d0d1629221acc1dd00ee09f43c0821108aa379435880950f461ddc3ba844d087e25d454983590e1e2b040b58b8110b21a4461e8945127a237410e83d900d2075430885db00f62f5c22b8d63135628c21ecc6b1089a26c41f2856d037e192c67a867303ae115c2498cd914510d663eb85e11c92025462681dd12ea08445358cb9219a11546f6859717d63c7a180c5610f0207746ef8b670a6a14dc21e80931cb61154062897f00f637945cf8069142207343b186b705ea165c7e38223182a0a046e6823d14450be62348af485db166c1b5417783ba05da168c8f70e7230bc00742bd8d4e350215dc45715e9062e22a84e881d308d411b80ce80eb128403a80e90316172c3d2827d82761154108418b81d201d425081dd042211540c58de50fc21f4a108c1dd0a6a14ec062897f0caa075417980690fa6186c274418b80ea03a40ee897514da114c22a844d151e379409d8e5b1aa21f4c3ba8e97155a062c0348a1103aa19f430882f501860c8c5158c6f127a2cd43fe8aaf1a36383452c83391795062e03a81dd08aa37946a880e902763a5c3e98453151e25d45368147018a0f9429b8e5103a615841918a43187a1a444a2893d125e2cd43fe8aad13162abc6b28be3216638346b384f709d503a603a807783ba03a203ac77d0f021284559807700ea2f7424c88811dd626c4226864d1cb62cb203ac77d0f02401451a84a100ea01dc2e0854f153215a4023896d158a1b74796818b0fb225644ab895b12be112c41f891d125e20ac361821115961a2c7178c6f0ea6074c51d832319ad0846118877d0f02401451a85c10a9e2a642b4896d158a3cb43a288810e061c040628eeb136230b4226864d03de29dc72d82f91c1e219411a823305f60fa419183b1071e2a2461e889f05760ff20c5c96d158a12847a786bf11021c040628eeb089a193472d8f8505f629dc1c7815706d216cc43385e11f3503663bc897f1d2501de2e0807700ea1e04796877d0b6216cc3ba87a920722b140e981cd01b2193c29a853b0cfa20942b080c317ba3d3c3ec8b391c5d03667fd82d080ef01d43be87810bc2170403b80d903a629340c5827d018a25fc108427d8f023cb43be85370a7615842298455089a2a640348e5b13a2126454487db06661f3a0c5c1cd05e20bb429b853b08aa113403481350c1e059a06ccec90b4640e41b980070eea1de4317863112fe422432b85b705f62cb409a83b880ef01d42f085c10f023cb43be806303aa084476485a30eea1de44bf83731eb616dc17d8a770fbe04741c78d1880eb1e04796877d077601dc03a80d903163e647d2833913a209f42e48e9d03aa3cd213ec2110eea3eac65a4211a07228440ea8ffb00d214d430584e883170dcc0c582bd0c5a3f74714800e81b30eec06c87ad0b623a740ea8fd112fe40e206cc07707763e647d2833913a203643ba9039171607546108e9d0b6503662d88dd51d3a32d401a40758efa1e04796807701b201d203bc2d705aa3e9203ac77d12da2b143c08f2d042222047a78acb0dba0eec7418957123a1b0c118807700ea0dcc3d6805d0b6101de3c08f2d0efa25b4562821111023d3c5658e8312b2112c1dd8f991f4a098c13e80670b920d6429a80770ac22e2c0638551214d09f6386827d1e69098e272864d1e69084603280c51dd611343268e5b1f0a098a06cc7811e5a1df42f0821100ca17340628eeb01b21934131c3e91f3108462f087811e5a1df47f9807787761eb47cc8fa5171630842e085b280831df45f184f71c1a0eec0bc8041051a036c1db88e9095638fc0f784c3173e051c280834080831b743be8be309ee1c4c361891d125601046cf8e7312761d4c3ab88b30d16147447688e3095638fc866821103dd010638986dd0d862474495892310961df45f184f70ac238340bc83b101b60edc03b88cf11da23544748025095638fc2cd81ef098611045cf814706820104345851d0eae162c13188b306de4334108c7a71299010603988bd076223b441786c3123a24ac491884b123e20fc46d878f0ea61d4485982b704c614741b7848d07b20cbc02040778ac238341dd8be302f21b743be867f00ee1c6406d83b711d212ac71f859b03de2e7c0a384c306821404361891f124624745fc883f109624ac5d9878f0ea60adc180826306de0842280c23104662d7c86644c38ada261a0f7c56d154d0096265802480ef) (ReplayFast.packedGroup 6 0x267c0a58069154e051c71b805b07620efc13041138efa113422a8a4d153206fc0ea81cd21ca27240a5806901360a14553814701663c641d840cf8b0a033c0ea8eca819f1df452683f11f0a0bec1f48a631cce29dc1c78a89187a0ef449e894915ee20ac5d6811307fd01c600f877d089a396c22a8a4d06ca2a642b0878d0ad228d46ef886901863c8419e834f1b2e298c54481d51a423e1417d8abd14ee0e3c6548f51077a25444538bfd09ea0ab443388c506d605241ff40418efa007c52683651532128456580410e1e01c40d58455089a396c06785610ad228d46ef886901860fc41a78d971f0a0bec5318a8904fe29dc1c7827105721b546aa86bf1589033e00f877d0356113472d8455087e12841b28a99149a2b2c020807109f2267c03a82230162030c298807b21c628d471781a9018e00fc19b8945100a23741448d6308ae10c42ad80cf154d088e3be82fd1f0a0fa417d832314ee2a241c78c3d04460ae44a28949100a23744158df71df6298c1df83f1076628d4441803f1ac607b432e8bee8357128400f877d06ca2a645268acb008201c42d181ab187a38bc191836f81860bf20d5c7810efa007c1b284a115322934565804100e205cc4a2893d128e201446e8af7043a2e141b782fd035608662c285388357007c22883230efa0d9454c85a309f22b2c5268075146a00fc144842d139208640d58e37076e21e401182571d3511463be81ef0a7110b600f877d06ca2a6401f832309f21d2415c8491091e22cc21680250672233c53183b11a922fa21b7c0c51bd63d3c56240718efa06fc0ea81cd1b2e2cac51a8569007e0cdc6378945100a23744e4874906dd010600f877d159629341b28a990942010403881bf03aa07346cb8b2b146a15a401f833718de251440288dd13921d341b7c491091e10fc22b853b065b2bd403d40718dba0d943c0817308aa1e0400f877d06ca1b740b9844d1cb610fc5268a9900e23aec79a8b2d07d2361453189cd016228d4871856918de031c0688945154e23742ad82b588ae358a038c01f0efa2b2c5268a8905720ccc3c083650dba05cc2268a99056a194435b8071187a024c06183f11f0a0bec5318a77071e25544608b3519723cb2038c01f00ea1df43c0893d166a01c45628f2d1c9231340f78aa71f1e29da038c947170a25144028333099e007c3be83651532267c3c086e30d7a01c405880c300f628d404981a9007e13c4084802303260c4e43d834680e324fc43383330efa007c4cf80751f0a0bec53b838f044601c41b781230d690ad600f877d15960ae419983651532267c03a862d0c6218ac4bf8ac501362af47c282fb0952129c35e8a77071e35541118a6306260fc485c8a35050724544a28c6e82e719546bf865680831df400f836509420104562862d02e60a0c32a8d251bd6365c72542838efa18b454c878108aa113472d82830df23e4453b8f2d056a3cd45968a63065a2ce457842b59512351484742838efa113472d8455149a01a406282fd02960fa41918aa7211e158c66f892c82e7007c3be8041158a2b2c52683651532267c25081bf03aa07346cb8b2b146a15a48728e2f128a24bc46e908f0ea61d4415a8517099213b4141843f08aa11346b18ebb00d201ec04d8431028e3a3c0b981db14c50a0e29d80c51bd613a40344041803e1df45658a4d06ca2a644cf80750952129c2528041037e07540e68d97165628d42b490e51c5e24fc4a2891d125e1b0c3a990b3050606bc22885350a7607bc05880cf21c5114622a844d00d2026c0a3874680831ae400f877d159629341b28075008211442b0856d0b0a07bc717893f128a247449789150d86423c3a990b31e7a0a0c31585010caa298c16a8b2c88a3010400f877d06ca2a6422889710b1511463be8455089a396c228832d14c60fc451a85691c5d11464a28451125e01a484780c507d10cb63be8a4d065a113472d8455159630f46378563146a2a9c06182fb1ece3e141c78a89211e31ac53b4451959624fc4a2891d125e1b0c847875304623aec854404180ea12a435c83650efa007c4cf904100821154226864300d2396c12b827f04e60bec05880c30a6201ec8718a35098606a41c18a6303ae0324872845110ee008a020c6b9003e410403a84a509521df4565836515321e042d1858b0b0a38bc49e8b3500823cb22c5c77d003e0d9454c85a31596130c2c58a628b47158c2b48aa71c2e28d22c5c77d003e29341968075094e12a435c83651532267c2ca8c3d127e251448e892f122a1b0c3a990b31dda0a0c55e8ae1146a1404553853901622c04871807b019a03240d487a08a03293454c8a35007e0cb461e8947170a24f410e899f1c6e034435a90e3029a041a261c77d149a2a641f88a350ad20cdc61e8945125e423c79a83d980ce2c721b2c77d003e01d4250845307b21b741b28581091a19f432486a70d2e1abc5708acb157a3cc44c48a4d146a011456284a7094a130c2b38e2f128a22fc497891514c6423c60b8f3508ae125a261c77d0b0212343578a4d0c92114c5708a35066e1a9c34b8f3120822b144c48abd159618f433e86dd09062a9c29c8b1d05f2019c1398e5b00f639dc1c181d72172244448c8bf9123a22bc49686c3211e1d4c3a882830672147453188ed160a0c340ba83b0891b114c29c897f1a4d0d961ec801f08a6)))) (q (q (ReplayFast.packedGroup 6 0x118e00f8a61152e2aec1158323069a2a1c0e98ac9071a10b47c28a75077a0fac5528ebd08a10fae23083ea88a3007c115834d150e074c564838d085a3e1453a839514c20ef4191899b08a227741ff82ab032608a40eb8309114e253c43390eb06d23c5c13286bd00b1114653a834d150e0c8c53088c511862ff44a78cb1175a43ac55280c70dba15b421d8004885b03144bf8b22871b11541c6420f841e0dbe57e81f506aa017c7ab8f7a841f160c1074357951a1a3c55143158c56193c328844d039a33d46d08c710531083e33e848d0f2e2d0433e90210f3e0c8c3cc87e100ea007c18a8c2308aa1134315889306ae396c6148c3106de083c51e8a39078a10b403e870d1a7609fc13981d705f60e0c03d442d8c560f2a107c67d0f3e18ac6148c3111261e5c5a0902106461e643f0801f0d1e39ec5428a5f077e02b4107807d079726c444a420f94be278469d895f041e20ac4ee436f944e28fc54a8a5514f60ae41e2836f077f3e14062807b112a01a403e90251b5d0dbe53d80ad13ba23146888bfd175e2a3218ac67d0f3e0c541b2c53912e208b64bf822c862b19f46118b3305e214e203ac67d003e2b3c03a8abd062a000c5268689091a2a6218ac01f0b062b3a03ac01f00ea2b3a156c27918390a4e0f98ce4850b02f418a80ae84eb018c85f8275164501d633e869b159607d4526868f153200be2c3848c803f1df403a801f06ca2a64017867d0f061e2c3c486910d161a145268acb157a074c0a48bab1a421c0c3778c4f14c6220403f8ac5089a031454484a9094e129472d89ed1f0a0bec51a804714ee0e3c1de828507fa0aac114814b03ae07cc5538925013640bc453859b10ce0f2a142ca63151229dc1de899f118a230c5fe8867124a0da41b58233035e1532130c293204d082e27a84ed091d056e061833d0ae60de20a4c6a902270cec5e640a1a1b23cd2038c455089a3aec0348e5b209900be00f877d0f0201d40178785029229340388a63014211542268113018a01ec03484991d761e043be81cd1e5a2f74165888116f20a046908ac504862af42238a768227044c2268e5b08aa37b4553849907d23aec0ea81cd1b0a01a40d1816702663cb42f28fe28227113472d84550a66365c0ea83e9093102860a487870f0a007c3c084a10226028422880cf17b9028603a801f0efa365c0ea8d25158a129c2548a63149a0d9454c815b0162030c0508a3482b714fc3c0877d1b2e07546928ac50ba616ec52685391f0a161453b815b0bca3cb2089c77d003e052452687870f0a007c089877d14c60d9454c8b2b0a7628d405880a1807e03440828e0710be21740ed8af7043a0282038c02f003e1e045ee8781003e0b5401784a10416098419c89d100d2115403842618f02007c24c802e8447033c29d420b80ce075479a84988293007c3c0814906762f343548bdc82931e0400f877d03a61e141b28a9900ea128453180d91b2e082c72d8725146a088c086845500d23dac0628a8905f637b47c2838f154e29dc0a4902f077a229c2cd8d4284471df43c08acb0fea240c1a684551f1a313c0898ac5157a03445c68c7d1881082e3be81d3153218bc57a844d220e2d9c32a8457189e04340898a350ada3cc46468c7d1e79036606c844d021a2f7206cc06300ce074c3f08e5b1ed61c943fa80470d5222041648d21212a08a4105876a805f007c3be836515321e0403a802f03a6036422a844d1ed6396c5448725146a011c2b483350f1e24fc4a2893d10ce245459a8af7043a088c0f789b1163a09847d882fb1f0a402c531838f14ee24941de81d706d608a42cd86990d522cdc796426184ae007c3be8f6b1512396c0e9899f00ea25fc03d81a903e2298c1308285070636bc118824514ee2b141de84a9094a15341b8428583ae07cc1108abd1ee622544c4866084c339f47d4892503ae3992111c01f0efa3dac5448a35066a0d9402381d3029202c4062807b00d206a405081f19f8e0cec0d5c1f11cc9028629f801f0efa0d9454c8a350ad2267c03a8a6319e203442cd8dcb1b92028424485e28293074c7d88f8514c62ebc53b40d9803e1df401781d306ca2a646278abd01b219543bc897f1e121c947d88451064628d453180d10075036600f877d094200bc0868acb189e2af41b28a990b46074c03a85951e622b1425380d902262e3448a89450f1e0c8c1b7877d0a7e4372089c77d03de14d206cc77d021a313c7988989158a2b2c55e85a303a6139c6cb805d01b23adc1398a630226030c51a832f18de251448a8afb1cea075c22b83830659044e3be8c4f157a074c4cf8f1508a23e14544846314ed04360e986a9019e195c086804180ba14ea017c01f0efa0d9454c84a1008200bc06781130e063a6a089c4510efa168c526853b0a72365c30a86130b0a075471786551a4225143bc8abd122a402c61d822680e31c042e98070819f03144bf88810caa07546cb806900e3149c274402f80821df400f8a4d06ca2a6421f844d00e200bc05880c3018a14c403d90e3146a38bc44081cd018e251469088dd157a358c5b58b08805f01040388781003e1df42268e5b08aa10fc3a283650092293454c899f00ea033c51a8e2f007e0cdc4a2893d128e252440288dd043a20ac69184c909da147c47688ef11e2213c0898f8507d229dc544814904ae0d040178f2c8293) (ReplayFast.packedGroup 6 0x3dac72d8383048609c465882f4833725fc062801f0942088c32a8deb04322b2206fc0cd003e010425080df03a6098429a82250ada066c55242618c8a320a112c54f0a76088c4bf86b70c9d066e00f80cd01be2cac519854f152e128408f822b1562010455d864d04462b245688bdd219d037e066854f003e2a5c641801f07e228cc06684a1023e18b44bf8ac31bda0892066c4a1023e007c02080df019a0b5431e83f11e9628cc2e98d971a4a2b0c0cd8a97036225fc29c856d044b14bc55241b18caa194c4408eb70d6d066e0668581091a04365e38c82819f25fc64140cd81be007c115804114c2033c54b863d00bb007c55d805d1496078c55880750942110406180c512fe28cc32a832b0dba37ac4408ac303362b2425484a70e22244448c891d115e1b0c1868b05051a033406880c9004e2a940d482f900f50176357835903a6194c02e83c0819f007c53080df00822aec06784610362292c0358a33191a23e448a801f094204346cb8ac91eea08665c68ac283631cf451980c30431033e241801f01be128408f8041154a089413b84a10082037c24180ce813300fc0f1832b00ea026410b80cd0192222c4448b2f15ee343460182610d7e06c43594277803e298455d80750942074c663834d01ca29d417e80c512fe19546f584e715861c347b58af501b2115c76a8ad0844b007c55285d3003e037c1128ac32146365a112c0df090601042508225019f15b46cb853912fe033c35b9050844b074c00f8a6101be385c5198a87064e011c2dd84a1023e2b3c086856d1b2e036456485390dbe25fc828865500ba09cc13c827721a2089453a81d7077a43ac6bd830884ef25fc00f8041157601d425082e90442070c5688e9100f60aec48040df8b76007c250811f159e010455d807508a61154226852d0a662edc54b8e5b06460bac7a58f851efa0bec0348a75150e09dc7fe862d0c6218fc56185a714c20dcc552843b018e037c5d68a33008e0d84455822901b224540eb8afb08a1169e00f862d158618c454b84a1023e0cf4519852f173a2a92297c01f04562ac40208abb00ea11842b282d31e59130e3918d0488172a1c4cd83bd15a212645ad872312ae34ec43381e709850dce23083bd07d63d44519806b14950bae2268e5b0c8a1dea115c5c1003e2b440208007157601d425085b10bc208ac8448faf0ac214ec2298a9705d62b0c3918cfb0ada2a92175c62d12da1a82115c5b11bc60dcc107c62d11290106175869505d6128402085bf2192071657a8e5a82f307147a040418942047c00f8aa50c2a28cc0bc82eb159e1a5c34c8693152e292c6428a61041e102c020420f8656034401f856100ea007c25080b10a5e0414703886310ba076c46e821d04162f9c6e485e10b4e083a020cc850c2a05e400f8aa50ac2010416b8e5b11f611342e0853a80830bac3218c850d261a6434b861502f208ac596817300820bea321c1d50c963a6a115c01f14660d8411582fd0c7b07546cb46158b0a05e2309c2d51b19178e1a98f008b7f19a42df45cd80f614da2e4cde915a1169e00f832b01a20414703885d03be08745f38e370b3620ec0134179803e17241758697152e1a6452585cd146600fc04986930c5601d42508c85121a2984552832b01a2138c05880c5020a381c431885d03ae077c0ed88dd15ee08741058b0717ce372464681790bc2115c0138b1d15ea026c41d806703aa36bc2cd85a71561138e1bc85370a720d84271844d0c963df22e6c62b0b1621a22e4c69505d516fe782877a8b171dec72d82e915c5147e60585711219145e042808121051406250811e898715341b542eb8c561dec3158e5b089a414432982eb1d351246534864e850b030c76585d71d26284213ec0c31b0a3e2429d422b803e298456884a1150e3a442338bfd12b23f542df8e2b0bc2083e2d88ab0823f077403b827c80eb007c10780750942077403b821104fa11546f281770fc21d8c08f420f80ea19f425081dd00ee0844009827d08aa11343ba87770f46379450886cb02ee1e547f640758cfa01d4089820f00ea0b5433e801f149608ac54b868f0d122b2455d8bab0c563dcc03480c50296365c29d844d19ea07fc10085bd21061ce42919037217a31fc1678cab0c9a0bf417d81570509123e23b8af480eb19f403a806b091e1624246448f803e083c54b8075018619f4525868f0d122b2455d862b062b3dcc7654075803e083c33e8075149608ac54b868f0d122b2455d8bab0c563dcc03480c505da2ccc17e844d1efa0d82176cbab0c563dcc03480c505da193424785370ada0c52247cbab0c563dcc2eb806885db2eac3158f7300d20314815422b8cfa08aa03ac67d00ea08ae2c0848c80eb01d410781d3003e28cc530867d0942011c115862b189e024c0e08455089a2a1c72d848f154a12442168f7316463e1417d8e3b02ae29d41c783bd205e2ebc2f088a70b66219c1768ab08923083c03a867d003e3c8c08f8f23003e2a945308a33150e0c9c049862b09423cb47488c45077e17847f988fa891f313c2268e5b0cfa18ac0e090c9091e3c8c08f448f989e113472d90c908aa18ac0b581d3085a2e247b98b230dde23dc7c28255001e071c1be422b803e083c54b807503a6298433e84a1157608ac3408323069a2b24543838d085a3e1453a83bd07d62a9423180d90295)) (q (ReplayFast.packedGroup 6 0x39a06bc0cd003a1ddc3ba8075144e03542c18a35136203fc81e8543163a289450f897d2196035c3d487ad145e171405640d7878a010400e877500ea28ac1338c01145a075c34a909719e9035600e87f70f461e943d380e7015a0f3c0ba896f145e28ac2c187f918ba129c25485e50f3a1f7c191895917fa33dc184859101ae035451686a3143e076c0ef87a082eb00743d380ad0fee1e8c07387a5003e15940ba8c450422179401e4175803a1e9c05687f70f46039c3d280751d5a159453f81750bca39b4540421188ce2ffc762417594fe160c2f28e7117ea28f2066c041003a01d45108a55019a1fdc3d187a518ba039c52c85e51cda1a5452d40cd8b0628842b2801d0eee1dd4531903d0a8626c407f8a3914be2c747a98a5312fa095c0668a5b0d2a17b444a895b01ce36fc3d68cb8819b294c4bb801d00ea1c64130871d1b7e1ea452e40778fc2160c07f87990d4a3d4a020c0cd008215c400e84a102ea1e8c3d381dd00ee084465086cb0d2a07920bac5430ae205d43f08b871ea505d63cb8175019a150c0208571003a1ddc3ba80750942093c5108a6314aa28e452f89b101fe2c744be8a5304ae019c0ea859704f2296c247869519aa30a444a90510dba2b540738cbd0a6601ec7bf80ac84f3294c52f8977003a01d438c826119721f643d58fa11f1608ac4934261857225644ad895f03d62fe4497882b09e2362c5f283970046133c189424f8a8605d413c8a49147e03340208571003a26c407f8b1d12fa093c51e8067078a165c1458261148a1e4c4a1827716d509e60ba80cd0a8601042b88279219603fc4be8a25078a0a2c6e88a2c851715c400e89b1163a07540338775003e12842478695112a0efc5e242798a8615c400e87770eea12844d88b1d00ce07542cb8279091e1a5466a8c29112a414430c8ad484f3150c2b8801d13622c74033859703aa01040668ead049e0cac0ba877500ea09843c982770ab2370c2f090a30caa3fac37d8ff501ce1b746324277818e24e42f0901684c315c44d88b1d0eee1dd4614889520a2079456a424f8ae21ddc3ba8b5d06f2031458e890903cb43846e14175803a1dd43bb903c823f143c6e640cd96e202dc020c571003a150c1fc830517d601046508e6916ce31e422a85970c4217e4007833f00f60c1c6ac4041803a01043bb8d970b82174c06687af021b0cfc0ea8e5d05e903363ba86f9067e00d2020c5710fee234c2ea87f917d61cd200ec0cd0a860074086804103ca047c066850114c6295452d8a210942297c3cb87e502ea295c2b28c4921ee17847f98a5882eb0074020810d14b6297c06681e50a02298c08f80471e5228e43cb87190fca01d4250857102ea29747c5822b17ca03fc529422b925a24a45fc8b351c15054616f8150821b033419f80cd0b0604343cf40798ae20cfc03c8219849e059605e80eb1c49047e2c680cc8123114c24d849f0a060a3c693402fa1b6370a00ec0cd0b1a033408f801d05fe079402080471e52287c522897d147a28fc048802f1481024600e821900820bfc06681e5008e3ca408f8a3d12fa29142808f5300ea12842b8879702ea0f145238fbd1202256422b8bfd0ab6031c731402f87d60f143cb401d85fe079428080cd00820834048801d13f21a9401790870ae22d8c1b2858b0c8a1de44bf89a502ca328200ec01d0122083417f81e5019a0104250811f0c5a408c27f908718b615c487c8fc50b16031417e41758c5a408c368877b12823efc5bd85110ab5047e75680cc803b1404066801d1d5a3d4a00ec0cd012200747568a84803b01d406680e7023e300c48c88af03c607942808041003a28d4195830d018e03445538b290bc23cda00ec0cd023e02440f2801d1d5a289200ec07501ce300c5fc892d1aee246445781e306562c1418681751d5a2a0c36f85150ea20abc27683b110ee23b427684c903c601d46018919115e0cac186801f003a244448e86c3035a026428e41ad835a008a08fc0cd012201047568a8081231404066804100ea0fcc04882191ea6039c08f8abd156e2ae436f8be512522cd44478796823f01d40488219019a039c0f282ff12f2078c6018919115e047a10cc5430199024606680910c5a408c3528490823f2f4c3cb4091819a0fcc2808f5303ca0bfc4bc804100ea128431690230da213fc36c870f023e28d455e8acb1532078c601803f0121047e11883f3041a0bfc62d80ad023e0ae41ca8d5483cb03cc066405580ea25644ab8bf910ce198432f836906d613d4218828b035e049c09283b7113a127402a84ac83373efc1f6411f9572297c5248b0d1f9d037e25284a900ea04942a681230d6a1c9c0f2406f8d5e177c5cf806e81b31c646f440cd819a007c0208abb01be29845958a330a9e2a5c06c8a4b0e7a2a946f6856d16ce25fc7fe40d9803e010406680df14c2153c54b8abb03a6036429d82fd1bda1154191834d154a3e14543837314e903660e98041019a007c06f8a610a9e2cac0238a330942047c567822b15622aec062897f03362a942b68b670a6a2c7472d807b08aa03644818ad1150e0c9c10c81d718362b2435484628433007c5438257159e36bc1c18a75048a0e5456184a9094a102a0cdc97f018a074c00f8b2b146629842a78a97157601d423080d10aca32346f388f911fa075c48a88af03361154034844d00f6) (q (ReplayFast.packedGroup 6 0x1e9c53a87b1094a0264389899b0baa14d422a8647220a2c7412b80df150e0f0c762895710ce03ea06fcb771d69001e00f8041021602643a286590d6e001c55881750ada175429a84550c8e192c8828b1d01be1f847778fd481bf095c020801f003a2b443d38a750f6212944cd81f101be08c40d88a87078603ee3bf80fb07260d720d8cb77058d037e25380df036107c604c8075116a219c5fc89570581037e32c80990d72166c2cc80df193906c600f8371108615120bac01f008201ac51981d301322b3c36f865902162a5c3a2801d0eee15b44d88b1d00ce240c5438dcf02ea298419381b1018e07c46e280830bf605f440584de83e3010400f8f851d7a29d48758d7b175906c62b68041003e156c5688e9108ae250a0bac06700d6011c0e98041003a1dd47d881b103e234b2085c0990e8a1ae4020801d0eee1dd400f84a10ade042c22982f91df22f641e8853916aa01ec0e6805d0caa29848258273037a314c5f5826c8217110c00e40998082007400f8ac902ea042c04c40d790b61d8a04cc099003e010456480d7150e1ffc0dc40df803e01044cd895912ae2fe443a80df0b3d026600f8041152e05d406b8a8715921ae44cd801d0eea066c55d80e51496082c03280670e0211544e28a111c2e06fc0038a33013216ac530420b8082007c06b8a87003a1ddc119801f0082035c543801d0eee3aec6c28a331592066c0728a4b15762a5c35c899b0eea298404c81bf07d20314216888100d2001c32a82cb089a0a0403d82430f5d066e00e87770eea2eac34989031d763dcc03480c507d23a3c1764175803e010406b8a8715921ae400e87770eea2a940ba819b0416088c55d8bab0d26240c75d8f731b0a01a475581868447010400f8aa5003a1ddc32c80e504463aec6c2818704670ce44e880a08447010432c801d0eea01943808a11000e1eba105c01f0082035c543819b152e2a94564801d00ea1e9401e8ad104162aec7698561087a069407c85d51b71082e5d580f883730ebc0bb419b803e01040cd8ac882eb010400f8aa501ae2a1c56486b9003a1eb47a381b7198e05d40c3c01f0082292c5308a33003a1ddc54b873d15762eac34982ed085a0fa206bc01f00822b2400e807507e6035c53a87a70f5a12645688ab1030e2a940cd8a9703721a4c2618aba8373007c0208aa503362a5c00e87ad15622b442f287770eea12847b98d971656088c519843d08aa113462280691cba3fb453080c51fb60bec1918a4b039a00fc09980af02ce031c0c78d86833705d400e418787e6010400e87770eea15b44d88881163a2844002806703aa0e847c286550bb63634299844d17d601ec0d38ddb0ec2148c31440d7803e01047f380d682eb1dd4482814e82171a9c22140d7803e010406b8ad082031a9c24640d786c60fcc00f80411592266c00e87750942035c3d2881d0b822b3c24c8aa5072a2cac11188251b223dcc22a8a33087e2a5c21e8069132a051c0808c4d12b2255c225894f10ce383c1b482350d7a08cc1db90eb099a0d02080c01f00822b2403a870f09f21c8c35f854b15760da447690bd116a115c46d9009090d035e1b183f3003e010456486b9003a2ac43d787fd01ae03ec45a886710c207ac5fe88db0896255c0858d750fbe1ac400f804115921ae400e83630f5e05d4525872315761cac38785d50ffa2ac425383f302022a940c3843d19b2115c85e41879cbe1a7429481b90ee1040600f804114662aec2ea87fd07e600743ba8075094215b458a88b70a6a02c454b843f007e040406385590ab617ec22b8c791b32122a080c33119ee04041fd8191030e07b2085c5d50bc21794552856d162a1564311810b02fa31e20bac041003a1dd400f870f0e462aec34f8e3d0cea29840eb8a0d064e1ac451940fb803e01044cd836b06d2048c092823504661ad206bc38f01ab1bfc3b14041803a0104066c5870eea1aac693404180821e5a03bcc8b00f501060208695172601da012c42f0996299c0124041803a1ddc3ba80f3207a00742c189b100ee340418280cd067e01043bb877509420bbc1bc8b1d00ce04340ea89090f5e2f0473b844d176e09c403d86d5137a3efc366850703360fbc78f40cd80ee0cfc2c18b6c80ef01dc00e87770e4a02da03bc041003a1ddc3ba8075019a160c03b87a90f5a40340ba80ad1ff640f42a180ff185229045518a7d0dba32f203bc041019a007454e80d500ee1fdc3d187a71546039c0568ec51d5a29f203bc041019a2a7406a8583003a1dd42a18077136203fc5518dbf02ea1c6444a8695153d035602080cd0b062a3452b8a29003a1ddc3ba807512b2257c0f58bfd11b620ac06a903d0a8601dc4d880ff148225f45518b1d14fa00fc15c8e0504ae0f1427884011cc63a8c5e9802301f6077c43b820b076103562c18987003a1e8c3d387f9154202b43ce84a709520f3c191830906163814064830f11be2a7a066c01d019a035c12782610fee1e8c3d380d501ce02b454783cf0b061fe42f2879d0fbe0c8c4ac8bfd1ef1098612780d7019a010400e80770b0603fc13389591b7e05d43d5826084cf03445fe844b08ce29ec3208a7e84c303443d7858301fe26c43bb8775207a150c44a897d0d2a24e43ad8f1a849f035c066801d0f4a1ea43d68077015a160c07f8175197225645fe8f79064633cc4be41758a86) (ReplayFast.packedGroup 6 0x2acc3f3804d155600a401e8a2b064e0f1438c87d912b22ff458289a9148501362c188de807b34ac801802905fe02da012c65914fe290c1928781007a1fb40128013015901060df8b1680532ef452c4025879e417200fc2d70051007631590d50ca1002e38c85ae80131a4c26b4007803e01d400e87750082266c0038ac30f461eac3d48acf15a229d455880091466002c543849907860e5402688db00aa024c0128d7512ae253c433836b06d2048c2cc90eb0dba133c12f8d8902d60d1c02c8a97149621ec0d68bb0804b2b0c3d48ab115a2178427b85e5004a2a945a68aef0ada0c0c54b8557056a292a02ac01f008200740038ac30f5629d4568800b150e0f0c3d184990f522ac43bb877509422aec04c8a6100aa31346ba8e2b0e321784552856d15922fac5a689b1163a155c3778c5709aa07548518271048a2c84239879080ab007c020801d000e2b0c3d58a750f462b3c0058a87072a2b441e187a9156212844ab805510ce1c3c38c8369159208c487640998132007c020801d000e2b0c3d58a750f462b3c0058a87072a2b441e18499001228cc3d48ab113360c9c5d78ca71fae381455281e9018e03245a68d7512ae257c02a8867105613e41b5836907fa0c3c1db812304b2128c1a0404d803e010400e800715861eac53a87a3159e002c543839515a20f0c24c87a9156222d40264099803e010400e800715861eac53a87a3159e002c543839515a20f0c24c87a91562229c5fe8867009b25641b5859b1ae9002e00f8041001228cc00e800715861ea455887ab14ea2b443d18acf0eee1dd403a84a100ba292c04c8abb01f629841e781e30016229c4558bfd10ce21d448a89591806198c387871908ae2b243778c57030e1b5455282310ada155c1b485e10f6e1ed402640fb813200743bb801f0082001c561805d09420ce44e88deb014211542e98224813300743bb801f0082001c561805d0eea1284786819b01320ce44e888951bd6028403384550ba62c7432a853b1b8e0bcc065c61b0c3a0a6a04cc01d003e01040038ac30f463c340cd8bdd0012024c3bb805d0f521eac3ba88fb0ada26c458e88951bd6019c0ea90a30756138c2cb8fc90a663154038ca231b9901767af84551205002e1958b04801300743bb805d003e0104005801d000e2b0c3d180710d262aec377806b1496030c3d58a7515a21ddc2508a8709320f0c2c28b2b1d96190c2e9886900120bec1918a6104e2078c36a870f1a7501c600e87750016030c18a400b803e010400e80071586030c3ba800b112a018c765400b803a007c020877700162a1c02ecd8504fa174c75d400b803a007c020800715861e8c5ee8ac900d6292c15c801f008200740038ac30f5629d43d18acf072a2b441e180c30eee12842c28b2b1d96190c4348e9305f60fc4191827114c20ff436a88c10e1e43f2003c041003a1ddc3ba801f01321d1400385850d62377c0618725159e16ec14285d30c86292c36f8f8500120fa40858a74800f007c020801d00162b445198071000e2a943d38a750f4a2ac404c8713094a12a425387b11336017471f8cff12ae032c433891d1caa1dfc42184d906ba151411b812306e1017602080990e8a1f840dc8fd48017007c0208a3301f629d402e8a97000e2a9404c874515a22f740058abb171a11841bf8fd91285002e35c801d003e010451980fb0f5e17042ca80990e8a2f7402e8a9700e2001c5528ad100161c4c53a8acf0dbe1dd403a84a102fe2a1c16d8a4b19a206dc53081b11d76131c0f889591c1a2f8c1dd85e1171628742d941f191b6112c43283b7113a328c25584311ac506de1958f7917fe346a0d8c4a11dfe0ce474781cd00f62bd423a89211f86322a0bfc0990e26007c02080fb14ea2b3c0038aa500ea17141088a4b14c205d634c811281f7007c020805d152e026456786df00e2001c55287450d72007403a87ad15a22f7455887131da633fc55d80c701a229843b281b7149637a4543405d8132007c0208acf0dbe001c5528745003a1dd403a85811e1a36440a784531a4e153c4d88abb1562019c0ea86af0e2201745258a6101422a1c6e785c880e3010400f8007154a02643a2801d0eea01d4250856100e22aec38880fb14ea1e9c3d68bdd02ea2b4455889b11c9210f42f28b1d12b2114c60481d517f214e40eb8c171b5e115c19640fb81f605d6038856101321d14020801d0eee1dd46ef80c300d60a146fc853881f7007c0208007087a36445588041000e10f41b186b9003a16545aa87ae80e3010403880071e1a1ac421e407181f6158404c804100ea007c56786df1362024c58e806b01862cac03381d5149614e403885bb1f0a331207dc0990e8a1ae4020801f01f5042e5438dcf1c42298207dc07d15a1001e003810b01321d1435c8041003a1ddc3ba856d01f626c458e8a1100ce0754828827315aa09fc2cb82f50a66030c60a817504c610246e28f9d0f5e393c1c44175901605fa07dc56d000e007c020810b152e026400e87750f4e1d542ea8a7515a228cc29a871308aa44140348b9f0ca2037c0df81d1150e2c5c52540078ada010400f801d0942001c55887ad1039001e020801f0942001c55d848f021602643a286b9003a1dd42ca80fb0f5e26c458e806703aa3e14061807b1b5e19bc754855b21be155a07dc041003e2b4400f8041003a))))) (q (q (q (ReplayFast.packedGroup 6 0x1ac451581e90ad224f43c7867d04b235a2136c2fb05ee074c60c425984b2074c521426380462ac43be826284cf11142e64263988e153a130c77d1565091e29486a70ed1012e12682470096003c2598ce70829097e1ee896a84b3008c55886910d0e2a3c7868aaa849f0b341a6842084870704121416d82da065a121cab3037320040dc41e995ee2cd40118ab11c0207a2119c0c31d960eac2f1422b974e173201bc1a50b0a150460f8ebb108e00dc024402d80462ac41998329066a290c52c802d145507960248bf680871abc0e981e52206010a111c6af21150706011877d1561063683c825282d701942b682e6823718ac0e0806b16f9043e308853112fe195207fce5b18b100be0178ead044500be017854314bd00be079836f01fe05ac0488a55144200bc52b856514ca298c52d874521ee008c2c18fa721ea06544d8897f1852043c58e402f81fe29940b58a6314b60dbc51c80f30ae200bc3528a5f04661c645e3818d02363ab4529897d19723a2c69c82b91cfd063653280ff14b600bc3528a5f0e3205ac531823306de28e4079809114aa1a2452e8f8b0456417c6fd8a52805f03fc079836f012208940178dc316f600f4299845516c60c8c2b887990fc2296c51c835114a6365c0ea8e9305f63e147ac838f14a23a040c68a5e844b2d8c2b8853905e21742048c0450d5603342c384530122126c2348f0b12fe35e20b5c7b1005503fe34a869b044a03fc0b5808301e6090c2b8837b0bf6439c4d88e5b0c5630a4295817d112a2c7456a90610a664142121cb6301fd0896079847101ff00ac34d858314be08cc07f822482d71a6c52f816b005608ce3f28a6482d73ab434d836f01e6160c112837b02d61a543158b43001e1f1c4d88c29112a30c456a8bd100f508962c68a5514be1a540798a2114ae1594532836f1472294c1128a5904de17b44ad422581e60dbc01585830f3e28e4510803f0f62294c15c897d201a3e9c21f863705d220b41598e8b1a72231c1fe422394a63694015421196ce14dc29a80b501821ee422a86311635082e319811a809f16240274209800e1672103c4550529081637f8d6b0d26075472341f190b2430a0f4ca2b14da0cbc7bc83cf1c0a1c520f2c4d11e11077e00386c083a31a9c22985810a52053c24f81d1008907666cb8bd883670ce429385231dd2301a0d8c2cd186906760d285d50b0a15043838eb90a6d06562c185c1201a1eb42368b6708f104665728c4b1dba41ac83c838881c30674070811882d717e483940d3840e082415282a713b100ae01587f70ff2034c0b5819507e617542c185350a6e057e0af84dd0a09041618588a5020906560158ead012905ae3fc857e81a710dc015407980f20652055c72103be34ea03cc35f10e5016e28e805b11e100ae0158e150056160c34a88930056150c5658079154e163454c8a350aca3ab4544869501a629342f6895b1ea618ac569907b1d3e38340558c2881a707d401540ab92da2b12015cead005641ec2c68079157a2c2454c80ab15a500ae2c68079157a2c247568ad3153200ac7cc80ab8a862b2c7a98942805701e4553858d153200ac2b280f3146900ae03c80d315a600ac75680ab0fc227a47a940d3a01a17043d6844d01a62c4c2d240ab85ba2af456980ab12b2332c63a8ac481572af403c8aa70b1a2a64225826a80f301e4352818c80f337ec7a985710b1a2b4c1fc80ab0d2a1ab403c803d0d9e413c2eb8bc70f5643e203cc0ab0d5a1a540b580790eea1ddc0bfc57113620cfc58e8165089a24220b5ca8907f228d405586ad149a0cc456582b90d2a2af47a9857115a60b7c4d881cd163a2f04033810d071e3e6473f8e1081572d8c19f80ab15963d4c2c683f902d62d8c191857114c641ec0cd8b29018e03bc041817d02fe14ac8308d9720a242542998e710f8e3a4a0cdcb570c0e17e42fd803d001e41e47ae40ab96ae15c405586071942061e5b3807a81572d8c19f8b29018e2b2c7a983f902d62d8c191857114c641ec0bf8af3014602ac6f6814b1d2630a20bfcad305c230dc3ec416b96c6163454c8ad30c5a18ac19f8ac5157a00f483d868120ee380c480410b9f62389207dc29f217503260d9820481330b6427e40758786016600383cc809f114c0278c5680ab17742ec85cb0f4609143a0404d9e7e148c29388f3001d00f673481e5194100961ea8d9c80470094011880714fd008e01187968053075c3878c6c804703cc1b78a4300522acc01287e1131628ac1988803155e0ae401e8aab0d061c64011893b0fb21f5c026880503d6231c496839720be1d646bb86e906821522026ca2b06de290c01283f3008a00f402a8a8f007e200c5578aab0e321f8401187d907760cc40268683205a2fba02ac6ab0b0e114c048849f0c2e39a2011c0250fc20fcc014836f148628ac1988803155e00f40268aab0e321a0c15c8ab3131625644ad895f03d62fe4497882b1b16417c6bb83970dd20d2443e802510062abc011833f09e215ac547404d94b243cc82e403d8b061a54315836f148600944018aaf057200a455983f30fc22fcc8798097151e1a3c1e58aaf155a039c0ec8e0c80531fe4012cead0f2e00a40268aab007a26a4012403d809a2aac01e8a2b0052015455786a50f360d545218059153a1cf42408a8e80b3015455786a516ad01563cb8ead14fe) (ReplayFast.packedGroup 6 0xac3d880030a863d4a001c54306de004c00180ad0f2e025c1e1858d0b06005400590cb152a00f401f8565006a00bc449869521ea3c942c98022806b432c2b287970b06000c056812f01a236b40588104802b03cc3cb853f000602b42c18a1f002a1e7c4498323005e3de45fe8959170218b41e5401580561ec43cb869521ea1bb2005c0f30f2e000c056802b072a0f0c2c182b9002a224c34a90f5004638ac4af882b07fa0cc4513800b14590056079853f000602b401583950f2e0f0c017897d1bee23144608bfd166a39345d78d1b1c561a54315801500463ee461440138b1a160c009802321ea02444498a41016e2a8a009c595000602b40158097072a1e5c1e1858d0b0603cc01a8013112629045518a290d2a0ae41988a9f07fa1c6467e403581e6165400180ad0f2e025c1e1858d009200ac3d8802f12fa03345248aa3006a039c3d78d3b0a3e354a066c583000602b43cb802f13622c7412b80f312fa00ac04b83950786163405b8a4112e6287c688803507fe0ff40738a470322064c15886df0d6a0f3205bc583000602b43cb802f136203cc4be802b012e0e543c08df7168e23046888a9f166a1a543158ec5112a01f204bc58d0b06000c01587b10f2e29ec5428a3d012e008c0798a25016e29f40098d3912fa34bc01a87af121902de00180ad0bca002c2b28d1317ea224c0174097947a2a142c685830f2e000c0568dad21ea024453e80f31362224c4bf8a25112a00bc0db8a828123160c87a879f201a11542e08b671b5a000c1fc85f320321072009c3f90b0600ac3d8800313620b54449833f163a16b4033877b0b2e004c3d7403da1960cc452440358a8600ac3d887970aee0fe431689b1163a019c2cb8013112a428c01786951b8600f413b8793176d004e2bb89b1163a07543168beb067e0b544498c83168613ec0ae817f006a09140de862103f632ca001c36f01e6000c7568a250b06045c540801314fa04340178a3d0e7a025c53d405f836a42da001c00300561f9c3cb40038f0209bc08b80f30006017c0484003821a00bc1e280b712b231dc0798117008e3ca42a180e7184606542c18bf917fa043401783c50026045c63b80f30006025c38d872902dd02de08b8c770a863ef200ac0f3145d004e0798571002a2d9c2dd844d0a7225c4317811718ee04340098c5b045e1eb43cb8023016e37342f08ead1ea604647ef40b7802a11343178571044a2d9c873808318b603344b8822f05ae05f40c48d9709be1e4c4844015822e043400a8f2f019a301405b815501de020c0c4847d1ba505562b8891a802b15c400a80a30a6e175c00a80a302b202a65e78068802b005417286fc802b15c408b8015014a02a41028b9a802b055479787ad179200540c28b288337145c101411992ae21d4104411785ae160c08c811700462f846d641198dba18ac34a8c28822f0434017879703ea045c756897d00261a6c7a98c770b0604647e6895912ae2ff443a858d041216ec0cd82850c561a545b3827d19e9066e34d8583021a07d408b8c7716ce18ac34a85cd206e066c23d41198b2a1e5c2c185e10bca04644ad892f012e004c756869b1ea631dc07381f5050a29f45208aa306ae2f92142c583021a07d408b837b1652374c4d88ae5218218ac34a8b1d025a30a41d08e1e823304343cb80131d5a1a6c7a98c7701ce160c0fa81171b7e1f641bd8b2914e2374c1dd89b115ca2c74315869507420b8c08c40bb81760df213ec1d717a60c3469b8a7c8037139c00d41598ae244220aac15502b23282086c583067e04346cb87d51d8e031458e410d85ba019c0864279815a29d2139c97f04c509be3cb8ad084c714ec30884550c9a04ea025c9d905ae2bfc37781710da2012c61242618c761d3a12cc33d05aa37944d18d60848725fc3228f44840b15bc6bc41ed83ba1154364410b8c6218ac2688b53067a042a0e0c62f1d7d015619c82d5063100b637a8055039a04ec22a8d4e804700b40118ab482e32eec72e402d848600b453f4023848629fc0118ab10fd6098c10281c102e225120e0ca8f00462ac4345826e82e320140e08a5904c219641218a7f040a096415c8263151e008c558868b0e8a1fac49e8949166a20ac49d817117960b740f68c751ac907b61218023156229fc1318a8f0fd60704102868b04b20ae41308659100a24f459a8949105624ec0b883c9125e29645c885190766220c0f6803f03d228aa0b8c00d0fb62f54200817107620ecc43788831e850986102824314fe008c55887eb04c62aac38c8273128a24f459a87d7122a09843ec4273951e008c558868b0fd609be3be878f06022aca130c20515561c6412c80231562098c547824314fe0f241e3892f1722146411380f484b3098c54780231562081434581c114b2090c53f87eb1486044c0f48fb106761a6451580c5155615a4637894b128a2f2c48a881318be2a74106c56d1639081655781c114b208140a48a42840b2abc0e08a59048629fc0118ab10fd6098c547820d0d2207a45158c6f127a2cd4130824314fe008c55887eb04d208144d08bcb15562d6c55641e98b0a0cf443441c180462ac43be8263151e008c55881c10d16090c53f83c506521fac5598c470d6228ac637893d166a383455686f512ea07a20e0c0231562090c53f83290fd6098c5478aaf03822acc1348b510eea)) (q (ReplayFast.packedGroup 6 0x3b2c3368097036a3974048885101a209e401f80b3077a0412090c0ef007a1b74073804d01f204e405b86e50dce03cc17280ad021a065c13c8395077a06c4354800500d6074c103825112fe024402380350276026c09081d704520b240a583eb012d04861de8ca7114e22ac433891506d60da435d82350cce117c22d81208363039c1de803d022e0c940ca868903c6229c58788671ec5065e01e80f3015a039c0bf8117064a1a240f1803d01ce09bc0c88003161d05fe354838282770ef40d481e7046e01ec1b482fd116a0c8c5fe8ca6827303cc6f785d50ec609a413782f904f20ebc40b853481f3013407980e701de1b7414280cd016e17541378191037a38344ac8bfd01f22d9c29a8455027637944ba8ddf1362173472d877504f21b2c048803500d2073417a830b175e057411080c7012e070c2ac823d196503e62ea856d0b0a025c0488baf12ea09e2026c6dd009a0a1405b85d51ded013607c804d00ca0f62026c0f90dba0134249853881f31b740268c3f05ca02b4073856d0b0a025c048803d0e7a04e2026c2e501de1b7422a80f9016e1b9c372804d1d76039c2c280910ada025c056817f1a4200f439e81b1022d05fe2c280910ada025c29685310ac21154073810d0c9605fc16682cb022e01a4195803f028e068c0b3834110e209bc0a3864b01ce03441f98213191e05a409881971b0d05fe0688561101233ac3b58773193e182c30e84250852097c154832304de09e40078f79030622b42a38208809b0b9436e8f8904de115414c803d089a202405680e701de000c10981b1022e1a240f18d0312322454457895b056218fc1d983c100d20a04026853302fd013640483bf033e0694048832b141a09e411f804d001e1d747d6861e8783068c2eb83bf884a188c1dd8b8e8767202416587671b2e27140d186288563115422686510c620ac41658d971b7601a2158c8090ed6326c15482a3084a0a047a441b1901206c435482cd1d12011c64d82a70451084e22a88090c96191410982cd1d120ac464d82a919a5084e322864b037e00f422a844d1012039c07781170d12078c68189190252084c3b58c9b055210940d18a1084270aac165821300d20c8c0194299889a18ac3498d210532175c5084299991e067c04088090c4618a46948c910ebe0b3476782990cf10ebe2b0856d0b0a025c7878090873b0ba46f242e5809e0a145aa80b6852b0bdc17d81d3025d03b66d08bf101da0a2a12cc1f9126104e60728116803b3c345d58693040e00741ce8d2102720f7c1ee8739053235747678cab081e1da209cc693040e0b94315864f1a423c3409c8f6104b2435c66d42598c56368209cc0850e6e0a6433a401d873a3484349862b07b6145c00e805f071204e40998739210601a485e850304e908164bf820484a318c465242078c5e1134327419b9e1a18ac03580c3040e094414a81dd0c2235f412c81cd0c96066c67a43978292045a1c1c1d3000a090c32b4381827e02ba1bfc20704b10df637186e106390dee0e0807a869719f4349834a8433321410c421f8eea115410f89c48697340c01e430786960c1c007435185f21f343e5835116ed0486244812086ef07a40da42dfa16229243488a94857b0b7c51a428581de1b7c06641d18a160d82027c1d1050a220402741d183a2053c38182bc864b2b640738325022d0dce3a984d30eb10dc617c8b50809718b402540d98d060362074c69901d1042e317810a86df17e453843678b2a18021b2c5950f5d005e2ca801686c7165426243618b2a13020a2c5950289008e2db802286bb16c401143578b6a008a09fc13f004504d609a8022826304c40114137826e008a09ec13d00450d5625a802286a3173c011434b8bfe008a1a4c5f700450cfe2fa8022865b17cc01143278b8e008a18ac5c300450c4e2e08022861f12f401143078bfa008a182c4b100450c0e25f8022860312e401142f98f4a008a177c7ad00450bb63d4802285d718d400c84771b41012e3d5804a81570f54055415f8a66057a00ec019003903663f680d882373d4c84740e98226046a000c00101d10ba6032836685cf1a2438e42dfa1ca02da16dc34307c50b6687180b6858f180c64042c18dbe3e4a15dc38106ed0ad67a98e108567160447542b18d522c42131c1dd04c50abe2d180b6854b02f42de429f99663d9214dc3e116b1042e72d810a806f0d3c01b428f8c560b6a146c33b08dd0a2e19c8920850b1624877427d8d320d2a13bc6311f8109b63bc843484c3160424b41f78c6607da12dc6330db5095e3d586f2848b1eac130404386a6010a0d6c25b035908be37c8f58844b18c41c142098b66008a101c5b900450086317863101d5000e001802083eb000c1364173800605ca013c003004d06f60018fd4836b000c21e40938006024a0cac0031e5506460018e9082ff000c7be417d80062f720b7c0031431057600185da82b3000c24c415580063702097c00306c10466001880a822f000c525410d8006266a079c003150d03be0018ac281cf000c53040cd80062b2205bc003159d02b60018a96812f000c5524091800628ca03cc0030d6d00f60018aba806b000c5be8a61218e2a1a017cedd1e0d00ae00188b3150d0056001880b02bd004e0018aa51b822f9a001cead0005003658f86c0801723144ac800d08022f543f980788007) (q (ReplayFast.packedGroup 6 0x4405b80ef01e6000c3f38ccb12b22fe41138396800b00c407786dd009a01dc0828011016e1b9c01e80f3000a1f8413780030292045c02f827905ba09e404b804f015a11843448227120202f40988915077615840da895b0a6a14dc5b38e4908aa030405a82ef1d41017e04b803d189a25645fc822700bd001601880ef0dba013403b8105002202dc373808d011e09e41378097007a03cc00187e7189a25645fc901f022e089c05685290d4e091c0028625053a3db40858063034d023e0468097002203bc01e826f02b2000c02780ad08c204ec0c08e4912b22fe4047882683030bbc1ae85850a6a187c2918c9e8277025c056846105ba06d404781318cbe2404169891107760bbc48e83851a8e0d72046c097002200f4046826f02b2000c0988461015a14a412386250c3e3db42c78eda826309e404b80f301de02f4047c67d012e013c10380ad0d12045c12881310bca39244ae808f0ac22e840da413185de04fc1ab40bd84f2197c4808911122a0f1c1e4891d12b638d472483b705de0d741ab88970942055c3628239035204fc1aa8f9f0381023604b801101de00f40278149015a045c230868901e609bc0ac83c31201001600285290d4e3dcc14e40118ffa1f4c13787cb00060be405e826f01e61ff40088279078600f402781210ada02346858b670cb5048605680970bca1f7c4ac844b17f2215c41381b50cfa1d5205ec26f01e61ff4008827907861f2c17c803d0bc21f7c4ac844b17f2013c05680bd012e209c42b867d0ac208440da40bd8bf21ff43e9856d162a14d40b0808d16420acc294849520b502362b687fd12ce0e72040c0971c922fec113405f809e02b2018c62b0d263dcc0d886dd009a01dc090862b0d26070c040805f027604140468c3f175601a405e8199119600c205ec083193e19c421980bd0ef604c41f38181071104c61b28349041204c46108183064100c61038030811b18ac34981c30102020c71e82cf0ed61db4294861b17d602320e1c7391c7a30bc00785231cde1db20d8c6dd1a4106060c0832082771b74026807702750676349862b0e7238f485e8c2f12f63d8423a8ecc82771a4c315804f1756081c69080bd04f638b43bd80690296435c67a8517054a07e4167800f0e72148c3b64121820a1b743fe87d317563792082c5d504de04142918077009a1b740ac819d007a000c09d833f0bf2013c090419d810a1cdc3158693216a1db413a82ce827701dc0ac826f020a0214041804d0dba00f4001813b009e0c4c6cb8121053e4254589876106c9062e19e903a82770564137852301060c4c02781211a1615b43134121815a025c72485e512b2112c1bb826a820b01dc02686dd020a181c3018605062617542e98d9706c6013c05681210316025c2f0836702b204ea0c5c693203a348209dc26f01de00f40018f6d19961da44ac867d1b4d04862f080ef196617ec1378159058604843b78773007a000c15182a70cfa332c4ac8bf90cbe115c57a855b044a03aa090c62b0275041603b804d0dba0c4c2ea8d97009e04142b6855911ce2fac010812102771a4c168412188fa07540e04105809e04140f48097015a06d413781590bca1f5c4ac844b10ae00f40ea8d20820b1c3c046800304dd023661f8f61217901de03b804d0bae174c0504077811a013436e810500ee0f847748405081a148c79f850d031606c204dced3012d01de082819f1012023472f86dd027601dc2b685570c3e2d9c291847c80ef026c082819f1012013403b800f058a0ce4210407781361b74082819f027602344048db1009a021419c8eff049e3a3c06481cd00ee0c7a04dc08d1012048430f856d0135048636e8105033e04ec404808d1cbe148c30e809b16ce11f42ab4105811a202402686230ada026c40486250a463ba42938425058a06c2070c31501bb0c9c034409b812e0234404804d01de09bc08281b3006e3aec1d683ab029e06d42e980dd1756115410f80ad0c4a045c01e819f0d1214ec769814106ad023602686dd01c20234090819d013504864a68777101232cc1f082c50386037c3e985270242065c2a88319082636e20e1c6090f861092046c94d0eea202429486a7195a1dcc04680de813720241a88097013617840da81c304523ba41b3819f084d038605b81e70cfa1a4c01e826f0bc203bc07081d70f663022070c04d03ce19f43538693007a1aa402480e107c20152070c0ef015a202402686dd196609bc04b80e1001e148c19f85131b6e3b4c6cb856119da06d2070c3491da615840da834301c1079e02686dd101208a40f38213001e0b140d987728453148c2898768842703bc01e8809010602041a485fb1eda09bc04b8e89048e045c05686891da60b6c0da41e78c56323c74281891715070e33e86930d4e00f467d80ac836306c40e18ee8836306c400781c38a4631fc05041b19012067c1fb41218a4e202418d83210822104c0cb81210c490416082804c832f0b14153876e82771a4c64741218a4e21543b78fad0d261d0a082c3db05ba202419c839b052e21fc211842105ee07540e6819f058a094c00f838905de005c05240f9887235c2059c5e106ad026e137870f00061a4c628404d81ce03bc08686dd05ca02b402680f301f204e405b81210c562eac3498d21080e081c5088f73039a045c1928e5b00f6051c04d814b03ea) (ReplayFast.packedGroup 6 0x40be41df80023d320eec0011e79073e0008fa4837700047cc41b980022cf20acc00102b106c6000899e8233000408c41a980022b120d3c00114c502de00080b68343000451a419b80022b2a0ccc0011579064e0008ad2831f000454c418780022a9a0c2c001077105e60008a4c82ef000453b417395ca15620b0c56d01ad055e57b8b35079e1efc3ed40f785de03da09bc2c5001d022609b86f1011100060dc8000829f1a24769413d869e068209dc44d026900c6774803082730c1c09d8357027a003a092cae5040501861ae835700c21572089c3cf00b1043e3988c6c821306443ec4105867e1d0a014cb3515ee32e4014830881ef04f41a4835681d70cb464980210ab1035e196855680b70dcc02d40d5826a0d5a02dc05b0eb102ce453870f10ce3ac2058c11d0165025628483608113049409e873280e318ac649403b81de001402c402b82c2055c015853a800300042ea87e101ee05da016c0e704de024413c8f0f012d00060008de50bba03da015c0231a3e0d5a000cb5503ba354400080710f4e00ac30980d5162a15b40628beb0a6a069c0af87bb14de1884659901f16ce1b2c05e807b03fe01e2000c02b0c2606d403882f90f4e0b54000809501aa00ec3c78945127a251c4028b35170a00b451b8a9b15162b3480f8177149e1eec01f84f117de06fc0eb8611038205cc0878109017a02c422a818f17b6146c71c403b8cfa044c16f402d805a2a0c53e8e3f150900b60168aa115460224535402d8bca38ac6ba8f971c7e29ca015c001012a00ac01680710eee1e9c5958047036a035c5328a3715362aa453c80d1175e00ec4578abf129230f452781310529035e0168071165606d417c87770eea00ac000809502ee0a543fe87bb018a284433e878f127a2cd407580d680e301c43e840eb8bca3f3206bcaa114ae2a8c1e28e0c80e30c44131402d9e0615b429a8b15018a035c4bf8b67163a2e7c50884551cb607540ae82f50b2e088460a80bd00e100060008b3f005a1f2407b402d800217546a8400183ba1ac4079802d0122000407583a504f2001407780f304de01f403a40f79bca1c2422a81ed177103ae137807d019a0014077901f16aa045c056868f17ca24b449481eb166a13c40df861107ca25fc5cf8a110fa201e417c81051c7e025a000c091000a03bc07980950ffa2d44134837104de09e41e180d5071e37941da87c10a4e0ba40a785610ada02b404b8e2b0302164c4ab895f08ba116448e882b00020ff436182ab187500b60ee826f01d61e8c6a886f504c600b46f282f3021e08aa075c0eb01ce03cc1e280ef000a01f402c40eb81ce1bfc09c406580ca0b540bc853b089203ac07b80af074e05120c0c3c30b410256358818103e2074c04a806500ce1c240878b1c812b060404a82d50646379430982f705ea031403481cf03e1060604a818101e5060e03480c505ed06061bf80910662045c7d881d3203e25fc06289c11bc905461aa807a8297000c02c413f864a2b6c0794095806a02540358324823f07fc0a840838106047a09dc30f06b904c606284070d32313c22a844d00d201ec0f982ac8213275408441279cb63abc03d405d83a63c4402e40df85de0e6c06f8dff04be003c09e8c24824b04dc09189b5027d048e17683030c721b42090c223008103c606f83011b1e008c1ae818501e1042e34081250246049c1a083470e0a3334244845b0cbd038e2bc80e281bf18cc39d80de81c732cc07140f1801e092c12d400d800e003206fc30f0da1030631588f6816b0c3c19f835c811f2c74060814a811b0c041ae40858d0619fc08b40778626153a020c6af08a6010456e406f92ae013648e81de80830104037877504e50106357845306b22b743bc897f0a763a4c82540058dba01340028285016e17541378041129a1f440de8c8500ee02346c9856d162a2fac5898b67053e3ed4042847c811b00f44a680f300fa03bc2ea80cd012e2d540568681104e118448a905512b60f0c7d18e4904f2178416e8ea707520d741ab830506aa04f415d813f04ee003a03bc6dd009a001414280b701de010464285d50fa20e3c4a681bd01e609bc03e808d012e033408b82b9007a1a0c36e826f0baa04345aa80ad00f2209c23087551232245482a80911056256c1e383c900ee100c0dd83b103260df2046c5d50ada2c545898186808309bc03e85d5019a1e9c13c80b5020a023c0418085011a010429a8d9b16ce115406f8ccf033601ec0788bc28083045c5aa80410159023e0828b55015a09bc03e80cd011e045c08580418b0a024413785d51dee043c02080f2821704145aa85d50a6a366c5b38f6100f607fc5eb80bd0e7d04162ea836f0ada2c545f5800f16ce080405ec07b1362089411e8b1c816b2d5405687a704f20be4137807d01de1754066803d0d02026c29a8d9b08aa037c07981bd07862404090845712ce057c3de86cb203e01e204dc5610ada026a047c62b101e1a647b0864e811b18ac34c825880ef0cc477b80f280631b5c822831a802318ac33d831717ae356c4724005809a1b7403b81050062001400880639a16013c2b68ded17d62d9c2ab8c7908fa148c31040118022017e19685f9196617ec027856d1bda14d45b38b210ab63ed40108b1303f60d940e68db2800b1b740268077020a00c4002826f012e00f402780ad0bc2)))) (q (q (ReplayFast.packedGroup 6 0x43c0d381cf0236063c34980f90c562eac03480c5064e14ec092844d015e02640158029057e24f412a8c3d038e05e20f0c00f02da0626087869301f218ac5d58069018a0c9c29d844d015e07fc04c82bf1d6608920b6cf0d001d055e39587d8824f2cd4715818703de049c0ab81a682d30c74275854b0fb104d60ba8407189e01ac0fc84e5089a011c0348e5b026209fc14a41258ac2377c04940af9cb604d4057857d041240dc2aa81892105035e176832d21923b8c06b8e5b0abe0c0c09240d79dc615e406b41558ada24320a9c16d0139054622a8ebb089a396c062853100f601a40e68b7905ea106c20c8da8819739ac32786552146365c29d853500f6124c17882f3096e032a09ec34f0b0a21a2065c0cb1b8d03fe1768deb018a14ec22680fe81e30bb4078813d01ba26340e440dda146124c06e853a827b0bb4315864f045e09b486441238d2637c2090c561027a024a08dcbab1d761a4c07c8069018a026411f410f8d2603e40048ae9021d00562b68f031bda005429a410185da1c5a078c2ed0c66019c18a80f081f318ac7b940ed8c5603040764065a03e3bfc7478079039a081c03d405b817a061a007c06502b21df40cc8177032606ec0078221033607cc33f894b12b2256c4af856117f220fc497882b0cbe016c035812102a9016e0cd867f0bce06c40bc811b17223bec15c826509de12141c9805a801f1df40c980650bce05dc0cc8159001e013c0c780f9034e04040bc81fb04023d445fe853f03de115c4ac824913310406032877d0332003c0ac8193009e063c07c8685105201ac0f381a1200232e207cc745029205e4343819302b203e463781e9034103e634381bb0bce05dc4a2893d100a237448a8b350e5a09640f28d751c56056c2f081ef0aae068422b856903c1003e3be8199001e1a14027818e801f1df407c81a7032601940dd81770332056400781e7035232e4223805912b205e436e883f00d60d640aa400f81f21df40c98065037606640ac8f310c5a20a462b81fb04022ff44ac800e81f31df40c980650376179c0bb819902b205240bc8687047a079c0d48c4d1202256441f878f0ac2040407c822a81eb07a40e9828d1f621954298801481ab054c312400f85da0cb429f8cb913322f54387872f02461b4c36880f506020c3c0b4800f0496090407080d500d101963be819902a2066c33f822102fa064c0bb8065034e073c68b8d3b12b2078c41f817904d601ac0aac18f010731bc0d040658efa064c041815102fa06640cd867f036607a411b81a100ca061c64c856712a5019619c8065162608620a8c77d01ca05e40cc80bd009e00dc0828187031e068439e81a681071df40cc8151033619fc0be819300ee0c4c0c78b2b0342020c6378155128a252c48a81cf0366091a0b2c07902c905463be815102ed08f631682ed190505460cc80e502f2064c0a881a7088e06a41768991047d06ce16a833913a204ec050419f834a0d3c608413b88aa019c31686f7056604de508865503a601e2082c80905aa0ce40d989d11102028422a85d31cd614ec274897f00f612bc32a8ee905e6108c210819f026d00664048313016a04ec440823f003239ac0e686311cb611544e28b2d1d760b2c140823d020a148c0078349187104164048db7020a187a11fc313027608fc44081c90a7625fc13341c988aa113432581c884cf0c4c32a853b092601ec29383551b8d04ee18981a3075a03140b3853b013204ea11fc8811422081c3bc863112fe173429d8645165902d6189862d05da264405a80ff08fe09ca0a8c1b306720b544e883131102028422a8e6b09d2054429d410382062922102c205050d02f62b689b1163a019c05083ab03aa202444082cb03820a0472d8e9507d202f44bf849319662c8c29989631bea0e7a067c05d1f6208dc06740838ada0cb407c831316ce14dc2ab808308f9059616a833913a239e405081651c4a0c545b383550aa62bd202ec34d03a60bf40628deb00b9072672d807b07d1065e1a7857310d105062c08266824f20242b689b117d6049c77483e10bf2258c7b48e130ba6072479a412783660ce42b689b100aa301c033801b1c26065c65940f98ada0c4c29b80f90a69019619d856d17d60b5414d89031966003c2e980650aae14842398417024d03e61968beb01ae05041ab820905da327c18280f8811b0bb418a8307011907961e9823e814f389c05340bf817e34d40f2407185de01c213ac32d1a1509ce1818af481ef13cc6ca40eb81ee02d400740618ada0c4c177854f01d60182135c581024101862b6831305de0182134c5ef07a61f6a131c121031d096e2348ce284a31f8c1284259837638ac0c342518326073c3f18187034215d40d341e18cee00fc0f082890cc9093e2b6853508aa2d9c6f680630bf2000459083610dde1ccc36a824b1f69091e0cc818f030e079c84d4061865a0182010c2dd05de324c797862f004201ec1c040b585da02d211fc5eb0fb5017e2a583b107aa1f62000c00100bd08e600082bc846f00041b240158002005211ac001055d07be00081ee845700045844229800211aa111c0011e9d088600082e080a30004028421f80020b62109c00120f508460008f368237000408d420180023d520fdc001195107e6000904083e7000415a41f1800223320f6c0011c5d079e0008f5a82fb) (q (ReplayFast.packedGroup 6 0xbbc798801f011204e404680a90a66037201cc00b198e0e6c19c82970072029406a8b1d00ca183c306808680b71df40058cc702f206640c980a3020a069c0f180e30422179402d40e38332002c6638179034e078c1cd801b05ae18b479880d318ae396411c81bf06f60bea051c0b90015005e005839b0c56006c16b836f01ae15b412f806703aa0d8c17d848f00f636bc0fe82e3196605ca007c2d7001e0e6c19c83db052e3a3c77f80d5068a1b5c0e68ed10146094c20f838902f6005a06fc39b0d2603e45d58069018a026414b82d7001e18ac86480ed05d6063409681330ff5025600d800b05ae1a4c0648bab01f204bc72e818280130b5c00787ab0c56002434986ef0e6203ec6b780df0da219e46098ae701290296177839b052e3a3c77f80a11de2073405282ef062a0d541ae40e180160ce414b80d50419036e1ad800a81af15b44d8820c81ab019c0ea8e7c8193074c354817f071a2204060c0c51f0902fe2b689b106f20dec0ea820c817302fc121897f015214ea044c00b198e023c005801f0f560e6c00d8eff06720f6c77880c9143a0c7a02bc3c702ad008e01183a10f560b5c044838b0045010e08c80d4806b082c005401f8f560f74126801e8037002c16b80350efa066c00d80430d1a03040bc401b806a1df400d85e7037a07a40d380db0172061c02b893d166a035a06dc77d01b601ac0bc40578efa061c00d81e900ae00d40de878f0542158c0c740db8efa07a400582d705de036c864819881b71df400d8193034e00d40cd871f0bcd035e6f0819280db030c0368067179d01b616b81f51b2e05c2021c035213a010c036810281830d4c48540a9862a0c9c05440bf85ae0bbc3bd40358036002c01a80530efa064c00d815903320a840c780b9030e08ac2b1859303d2084a05cc08b001500d601a862b0d263dcc16b80c3175639740fa40358d2618ac16b833d0316322438080350385023e16b87ab0c5a034c72c8c58811715e40618e17011e11545e7402381c2008a029c3131655008e17782d70112008a01ac3e7213d008e01180eb06020e1a00dcf470017002c00d80530016006c03580350646074c7d8857b203e07c40e080c5008e01ec0d5818480db19fc76c401b8036002c036877d00a9020e08f82d513a2028422a853b00f60d5457a84751dd20a2c36b8a1d19f2082203fc5d30b023c346c1852504c205045b389ad039a105c77f403186de00c2036c01b00160c8c0368049006f0694088401b803603a4005401b8036002c119807e8037407c75d83ad1f6200dc13581b312fe115400d81370ada1b740dc8ac10efa091c0d4804d809a244203fc77d00e5006e7d8897f08aa006c09b4073834e0cbc0d0403185aa00c202ac179066e068201bc00b006e01543be80578bce0ca40d34055806e002c0a480538efa179c1998178806f002c3be803703420cdc19781790292069a01cc3130b02050429a8537089e3ce2015c32d101215b4189816100a6258c5908534801f0d34485400b80161df4007817d02b2064c015818702da063c2b18039023600dc1284039801605f408281588057002c0ac817d001e043c08d8237018100a6203807f026900460c385670c260682005c77d02ee003c0c98029033605b40c7868b0022069c0e7802b0016061c2b18e188017063c3458193001625645fe883f19ee31bc3c780c70342158411a806b1e06156402482c6801718ac0c7868b0fb638343ec85e103521c3c0058c6f0f1e06842b0836f046a030c0718ecb0aae115437c824118f5002e5ea8d9f03ca036c46a835f10e6214c3ec870f076e063c4a2893d128e252441f880511ba2bdc5c2882b141a33dc0eb8efd02f201240ed80390bce0ae40058efb07220a4201cc0c70a7e1a2c32c83f3033e0684049803f1a1e1d24148805702a500ae0d3868b032600e40c385630f1e24fc49e8867166a2bdc5d48d9f04d238345068cf706be01cc436889b005500e60d3868b032600e44ac8bfd107e33dc3c780c7065a15842ac40398326383406b81a880231df4014819b02da063c345819302ee003c32c82ff02ea05e401c80110bce06ec02a8c3d01060dda02ac2b90d1624f459a8d9f17aa0794039888700a9020e61e815b012501564a2883f100a32bc0054011832600440c383770bca1e3c49e8b35043a04543ed401182ea05e40c7819301163b9c0088959107e30f405f809280230eec3ec870f002100e63be800f0052066c0b6818f0d16064c01c81bb01060ddc3c7893d166a0152041c19b0d16064c11e81a91c1a256441f8275010500e63be8029033605b40c7868b0326003c05c818706ee1e3c4a2893d125e2cd45d48039077601567068101035100e60bb819304d20ce40ba817905aa066c0d88b8b00aa1b5c0ff81010352088c8598d6717c605a42f081470142308418a820906aa0c1401c40b982ea063c345823d0352022c1dd83e11dce383418380b90aad022e19c82d5171601540a180c703ae087c59382388057022c0d7823b04ba015c81840298efa064c0bb800f02da063c0878029046e00ac0d381cf024a1df42f38177001e03040c382590ac606040688959034220fc0358c3d02f103065d58693018243247718363038904960c7812302f20124348869301f22eac0938069127a04843c7402b990a003a014c77d02da064c0f0800f0efa) (ReplayFast.packedGroup 6 0xa140778019022e021400ec04d1a0500660008040802f0004316826b08a6160406590a31bd6365c062853c80270ce416a89d10142019c15940058012039c2d482788007000400480cc80030024000869301f2035c04b8005000603cc78680ad002e09bc0ac85e50032039c6f089590896004c765809080330014000869301f2365c06b8003175601a400b8f0d0c56320c29d844d19ea07fc152819d0dde19347c28236800b000434980f91b2e035c0018bab00d2005c786862b00a6001400c853b089a02bc73c8293025d00660008023021d0016000862b1e1a0b543bd82ef0311000e004800117561a4c07c8069002e3c34091811b1d76045c02480991d1e0484073826f027a035c6cb81a30122025c29d81670256113409982788003002400e800504de00f40648117003205640108003009e02b404080210032007406482d701ae019c1d0870303aa3e140ae84930a6600040314021801200640ac801d0192045c002826f007a18b43778c57015a1a2401080970bca1184012870f06e9009600480970c5a1bbc62b8257048a365c1cc804b036a0eec2c94021803a0324377801901160d6c069812f1cb202fa00ec00904f209bc01e801d003203cc0ac8c4d12b22ff45fc802b0042009404b402b801209bc1e1803a804b00240798829022e06542b6802517d61cca00cc009000a09bc01e80e5017a006408b809701de013c09e80ad036a053a00ec00904f20014137803d000618b4377882918ae045c056801901e605641e1801d012e1184715859312b206d45fe81e903290076004826f0006006441486ef0c5a1c3c002856d01ae019c0ea81c11cb600940ae82710daa31ec00e40258dde035c0ea81c11cb63494033856d0c5a315c0028beb049e14cc17d8271042a1b5400ec1d10aad0066004803d017a025c004862d0dde315c0568829022e04f408280910e7a039a002c0b9001209bc13c801901e60f0c0ac8005012e00f400e8c4d12b22fe401d8021801218b4377882918ae045c11380ac803b002c004826f04f2006407983c3072a001404b803d0e1e000c31686ef10520bb436986d118ae045c1188301015a03743448461087e014c1898091036a358c46c88d710ce208c058836c803300140278018800b0024137802b000a008c00180ef02b200f4064811700420424073895917f200746814005801200ac0ac80f304de09e41e1802501de00140a5402580160024137802b01e609e41e1839502b200f431686ef105208f4176811701ce04fc0ca81e3016634ea00ec34b0d120814056401b80120432005c0b7001300243be800b03361a3400d817880171df400e800900163c34064818f0d2205e200dc00b03a600742038c4f09ca3e1400d8f0d008e04c200ec00900161df40cc867f0d0e066c0648178802f031411640119cba0e8c09d40098efa064c00d8011012600e4039800902b20254109878f033624f459a8e0d006a06a2004c77d003600e403981a700223c340c78093032606840d8800b198e05e401f8009033605f43c78945127a251c49788dd166a2e1401280a7006a06a41118be32166359c07b83b106be0c74483801d01a2061c00b85f0803b063c0d08179007e041c0a6821e8013002c663839b05ae1a4c5d5800901f201a406f80c5003a410c17d40398efa0044786818f0036024c0c981a1001605d4038803502f201540d4803f0072179c0ac878f128a24f44978805166a015c3858877008a066c1118051056e386c5f74045807205643be8011006a06a400d817500aa024c3c7893d166a002c03881930bce015c385884d128e2e144a288051e1a063c0d08179007e0b5c3498bab01f239740348147018a027417d81bf01ae086c0c383f51c5500e60088035001601c419c83db001e2eac60340118efa064c00d81a1033200442f383350072066c02281a70426252c38f85610ad2098c0bc4045802200e408c877d0336006c0d085e702b206640c9800b01b6011402d8061030e3a6459c8c9880c3006c00582d701ae15b403383a103aa0bec4bf805f00f2057c114405f85ae035c1d081d505f625fc2b68beb00ce314c1b18ddb04b601ea02dc57b0676317c0c780d7219e061a022c0db0072006c3be81a10022179c19a8159001601dc030818f0506077201cc01102b21df42f381990326006c00580c90072069c097805b0332002c0648179034e078c00d862d1e62034c62b8e59047206fc1bd82fc807300e400d877d034200442f3833502b206640c980db0352079c027818f18de15a47698945127a061c48a8b350cbe1f5c22b85e111cd00e600580c90efa00442f38199032600e40d3804500b706a40ef8bfb172d0116011800a8073002c00881590efa179c0c9801b034231dc01081871d32251448a804f048d00463be8199003606840058cc702f200440be8105009e02f40d3818f0e7a061a008c77d0036002c663805502f206640c981a100b6088401c8011034e078c02281a903be08444888919122a17ac2f4891d025222bc4a2895b00be001c0f68877061a1b140d680fd042d01160058cc70c5a3cc404480d30196035c72c81c9045d00463be819300b6006c0058cc7007201141cd8199052e06cc07080a10352061c008807f1da6063a01cc05b0efa006c0058cc700aa064c0d0803900ca077c48a894518de01dc0c740658016))) (q (ReplayFast.packedGroup 5 0x47c27d81c90195004e78680048023001434c840703a633bc6f580c1001200140088407051e03cc6f58c4f02ea1a64035844d0126396c01690c903ee09f405d86c7005d004600282ed189e113472d90c8800b000c0058009000200f400880ef0e220a1400b8005037a09bc0c88058802300040058009002e0014008808f02dd0046001800100160024008806b012218b40b180ad03a6005c073800501e606f401e826f0232064438c87d912b2255c84c894f012e005406b856d0b76174c851815f21d63e1413c40118012002c000862d002e001436e801b02de004c036801100f204bc10782070065006e36e862d03a601ac232865500160004004801b0006115436e81c11cb602b404886e90dd6005c0738005037a00f413781910e321f644ac895717f242644338097002a0c4c29982951f0a0e3c13c810b1975005e000800b0006002401e826f0e32005c0568681000a03cc0de801d04f20d6c14280ef0042045c15c905f05ce0b0449680970bc22fe42b68f6f0aad00860018009000200f400b80ad04de007413c835b01de07a438c8681000a06f419d81d31f62407c62f8e7d018a25fc06b8d97163a025c0b8809b06ea138426d82ef0bc2010c101401d8002002c0018009007a09bc38c82d5000a03cc0de839507863b14015895f105607a4048801f022e0cec6eb801c803f0004004800301e606f4683401d800218b416a833b01ea2edc7c640178002000c0058009007a09bc38c800501e606f4135807708a6045c00980d920be025c4958d8101ae253c2dd90a321d6017c13c40138012000400584530b020a1485181d8800b00040048003001600f4137817d0e32004c0568681002e039c002828501de007c663801d022d007e004800301ce1c6400cc11304f1001600080030012005c0738005007a004c056868104de1c640be805d022e078c00c88a9012d0066000801300ba01e411780d6802f00040048003000a004c056803d04de1c640be80170b5e025a00bc0010672004c0028017003201e473c8219046e035406b4019998e033a00bc0010365001e19c82d513a2083a002c0090002002c001803d002602b4340826f0e32001414280ef002e045c003801d01cd001e0048005002602b401e8019000e025a00cc0010026059400bc0010012000c005803d002602b400280ef04de0a140be8719198e09e40038097002e044c07340078012002c00180ef000e36aa00bd01f0756035a002c013016a000c0048001007a017408b823d01ce078c009807904de1c640be800901ce0bb40cb820f01220c9c1958005003e04e2009c0010012000c005803d04de1c6400980e7002e) (q (ReplayFast.packedGroup 4 0x4e00080070022000c002800901223c340148117001a09bc00780e702fa09e411b81b702aa025a007c005001e0b5c17790c8801f000400380090016004400680e704de01f40be8018801b001c00280090002002c0088003001e03cc0ba811704de01f40be8f0d015a1a3c0068be4801f001c0008005002a003c0094015800a01c4009c007002608dc64280048027002413c8001000e0024008800b04de01f40be801300ea03ca009c00505aa0ce44e880a100ce0c5422a853b0186035c0414011800e0024077400b800e002c00080090509001e002820b0002000c005800904f2004408b817d04de001c07383cf002603cc09f8395057227d40558d55118a230c460823117fa219c59a8ea3175a2f4c65d8bd507ae031c0eb811d013e0894013842b1cb61bf2009c00904de09e400380e70026002400280010022045c786813d0122024c095809701ae055403381d521461be43bb83e90a660542009c0050c6603c437b8deb1d760314193809901fd001e00580030012000400282790026001c08c826f01e60f0c1ca823d0022045c056868f05aa05f431981e9012200fc198801f118a23040f58b3517de38ac0eb809701ae320c00a856d02d6428c29984bb17d605147dd8ef2800f00440098049000a000419c82d5002218cc01b80070062) (ReplayFast.packedGroup 2 0x38005000200240058003001a09bc03e817d1e1a02b401481170d1e003c0798c650211003e00080070012002c008826f00fa01bc0008007000600440048005001a09bc03e800f027a004c0be8e3f0fb22f8c04b83bb0bc2035c2b685570ab211dc57282e30395)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2473894 : (runProg 6 (evenMask 217) (s2473894,get4 s2473894 0) p2473894).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z536 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1469 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1470 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1597 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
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
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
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
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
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
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h58 h90 h105 h106 h112 h114 h123 h127
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u26 := (R u90 Z1269 90)
  have u42 := (R u106 Z2117 106)
  have u48 := (R u112 Z2435 112)
  have u50 := (R u114 Z2541 114)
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
  have good : Claims4 f s2473894 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u112 Z3306 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z942,Z3996,Z942,Z942⟩,Z1612,(R Z2434 u127 127)⟩,⟨⟨(R u71 Z311 71),Z3500,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1105,Z4096,Z1105,Z1105⟩,Z1798,Z2653⟩,⟨⟨Z548,Z3733,Z548,Z548⟩,Z1327,(R u71 Z1988 71),(R u114 Z2791 114)⟩,⟨⟨(R u71 Z723 71),Z3914,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1474,(R u112 (R u106 Z2260 106) 112),Z3052⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3328,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z986,Z4017,Z986,Z986⟩,Z1635,(R u112 Z2483 112)⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3548,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨(R u71 Z1150 71),Z4127,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1852,Z2681⟩,⟨⟨Z583,Z3806,Z583,Z583⟩,(R Z1374 u123 123),(R u112 Z2039 112),Z2815⟩,⟨⟨Z777,Z3936,Z777,Z777⟩,(R u90 Z1512 90),(R (R Z2302 u41 41) u61 61),(R Z3104 u122 122)⟩⟩,⟨⟨⟨Z162,Z3385,Z162,Z162⟩,⟨Z1034,Z4038,Z1034,Z1034⟩,(R (R Z1718 u42 42) u50 50),(R u114 Z2571 114)⟩,⟨⟨(R u106 Z460 106),Z3614,(R u106 Z460 106),(R u106 Z460 106)⟩,⟨Z1191,Z4158,Z1191,Z1191⟩,(R Z1900 u69 69),(R (R Z2721 u49 49) u61 61)⟩,⟨⟨(R Z627 u69 69),Z3860,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1406,Z2175,(R Z2857 u127 127)⟩,⟨⟨(R (R Z870 u26 26) u50 50),Z3954,(R (R Z870 u26 26) u50 50),(R (R Z870 u26 26) u50 50)⟩,Z1537,(R u112 (R u106 Z2356 106) 112),Z3193⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3434,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u6 Z1069 6),Z4074,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1754,(R (R Z2616 u49 49) u59 59)⟩,⟨⟨Z506,Z3660,Z506,Z506⟩,(R u121 Z1258 121),(R u70 Z1947 70),Z2756⟩,⟨⟨(R u70 Z676 70),Z3895,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1426,Z2223,Z2896⟩,⟨⟨Z905,Z3976,Z905,Z905⟩,Z1565,Z2382,Z3264⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u112 Z3310 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z949,Z4004,Z949,Z949⟩,Z1619,(R u112 Z2465 112)⟩,⟨⟨Z315,Z3508,Z315,Z315⟩,⟨(R u7 Z1120 7),Z4100,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1821,Z2657⟩,⟨⟨Z553,Z3756,Z553,Z553⟩,(R (R Z1344 u25 25) u59 59),(R u71 Z1997 71),(R u114 Z2796 114)⟩,⟨⟨(R u71 Z730 71),Z3920,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1478,(R u106 Z2264 106),(R u58 Z3066 58)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3337,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1000,Z4022,Z1000,Z1000⟩,Z1639,(R u112 Z2487 112)⟩,⟨⟨(R u65 Z405 65),Z3575,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1156 71),(R Z4131 u127 127),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1869,(R u114 Z2686 114)⟩,⟨⟨(R Z601 u5 5),Z3826,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1382,(R u112 Z2054 112),Z2820⟩,⟨⟨Z792,Z3940,Z792,Z792⟩,Z1517,Z2316,(R u121 Z3148 121)⟩⟩,⟨⟨⟨Z190,Z3401,Z190,Z190⟩,⟨Z1041,Z4044,Z1041,Z1041⟩,(R u106 Z1724 106),(R u114 Z2580 114)⟩,⟨⟨Z477,Z3618,Z477,Z477⟩,⟨Z1202,Z4162,Z1202,Z1202⟩,(R u6 Z1909 6),Z2734⟩,⟨⟨(R u6 Z635 6),Z3864,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1410,(R (R Z2194 u41 41) u59 59),Z2869⟩,⟨⟨(R u90 Z876 90),Z3960,(R u90 Z876 90),(R u90 Z876 90)⟩,Z1544,(R u106 Z2360 106),Z3200⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3441,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u6 Z1077 6),Z4078,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1774,Z2623⟩,⟨⟨Z513,Z3670,Z513,Z513⟩,(R u90 Z1298 90),Z1952,Z2767⟩,⟨⟨Z686,Z3900,Z686,Z686⟩,(R (R Z1450 u25 25) u61 61),Z2243,Z2906⟩,⟨⟨Z916,Z3980,Z916,Z916⟩,(R Z1582 u127 127),Z2396,Z3269⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3319,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z972,Z4008,Z972,Z972⟩,Z1624,(R u112 Z2469 112)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3514,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1129 7),Z4107,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1825,Z2667⟩,⟨⟨Z574,Z3786,Z574,Z574⟩,(R (R Z1348 u25 25) u59 59),(R u71 Z2003 71),Z2807⟩,⟨⟨Z745,Z3928,Z745,Z745⟩,Z1483,(R u112 Z2268 112),Z3095⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3372,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1004,Z4028,Z1004,Z1004⟩,(R u1 Z1653 1),(R u121 (R u114 Z2523 114) 121)⟩,⟨⟨Z421,Z3589,Z421,Z421⟩,⟨Z1172,Z4137,Z1172,Z1172⟩,Z1880,Z2690⟩,⟨⟨Z610,Z3830,Z610,Z610⟩,Z1392,(R u106 Z2158 106),Z2833⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3944,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1522,(R Z2323 u105 105),Z3158⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3415,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R Z1051 u69 69),Z4063,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u114 Z1731 114),(R (R u114 Z2589 114) u122 122)⟩,⟨⟨Z484,Z3633,Z484,Z484⟩,⟨Z1212,(R Z4166 u127 127),Z1212,Z1212⟩,(R u6 Z1918 6),Z2747⟩,⟨⟨(R u6 Z650 6),Z3875,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u90 Z1414 90),Z2203,Z2880⟩,⟨⟨(R u114 Z884 114),Z3968,(R u114 Z884 114),(R u114 Z884 114)⟩,Z1549,Z2365,(R Z3209 u122 122)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3470,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u70 Z1091 70),Z4085,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1780,Z2639⟩,⟨⟨Z522,Z3696,Z522,Z522⟩,(R u90 Z1309 90),(R u7 Z1967 7),Z2782⟩,⟨⟨(R u7 Z695 7),Z3904,(R u7 Z695 7),(R u7 Z695 7)⟩,(R (R Z1454 u25 25) u61 61),(R u106 Z2252 106),Z2910⟩,⟨⟨Z926,Z3986,Z926,Z926⟩,(R Z1586 u127 127),(R Z2404 u48 48),Z3277⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3323,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z976,Z4012,Z976,Z976⟩,Z1630,(R u112 Z2477 112)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3522,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1142 71),Z4111,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1848,(R u114 Z2677 114)⟩,⟨⟨Z578,Z3792,Z578,Z578⟩,(R Z1370 u123 123),Z2017,Z2811⟩,⟨⟨(R u112 Z769 112),Z3932,(R u112 Z769 112),(R u112 Z769 112)⟩,(R Z1502 u26 26),Z2285,(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3378,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1025 u5 5),Z4033,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u65 Z1679 65),(R u121 Z2531 121)⟩,⟨⟨(R u90 Z453 90),Z3602,(R u90 Z453 90),(R u90 Z453 90)⟩,⟨Z1181,Z4154,Z1181,Z1181⟩,Z1886,Z2700⟩,⟨⟨Z618,Z3847,Z618,Z618⟩,(R u90 Z1402 90),(R (R u106 (R Z2167 u105 105) 106) u122 122),Z2839⟩,⟨⟨(R u65 Z832 65),Z3950,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1531,(R Z2328 u105 105),(R Z3182 u61 61)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3425,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u6 Z1060 6),Z4068,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1748,Z2594⟩,⟨⟨Z495,Z3653,Z495,Z495⟩,(R u121 (R u90 Z1251 90) 121),(R u70 Z1940 70),Z2751⟩,⟨⟨(R u70 Z668 70),Z3883,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1418,(R (R Z2219 u105 105) u123 123),Z2884⟩,⟨⟨Z899,Z3972,Z899,Z899⟩,Z1555,(R u112 Z2369 112),(R (R Z3233 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3489,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1099 70),(R Z4089 u127 127),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1789,(R Z2645 u123 123)⟩,⟨⟨Z533,Z3721,Z533,Z533⟩,(R (R u90 Z1319 90) u122 122),(R u7 Z1974 7),(R u114 Z2786 114)⟩,⟨⟨(R u7 Z706 7),Z3910,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1465,(R u112 Z2256 112),(R u121 Z2943 121)⟩,⟨⟨Z933,Z3990,Z933,Z933⟩,Z1601,(R u112 Z2413 112),(R u112 Z3302 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u112 Z3307 112),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z945,Z3997,Z945,Z945⟩,Z1613,(R u112 Z2462 112)⟩,⟨⟨(R u71 Z312 71),Z3501,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1113 7),Z4097,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1799,Z2654⟩,⟨⟨Z549,Z3735,Z549,Z549⟩,Z1328,(R u71 Z1991 71),(R u114 Z2792 114)⟩,⟨⟨(R u71 Z726 71),Z3915,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1475,(R u112 (R u106 Z2261 106) 112),(R u58 Z3063 58)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3331,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z995,Z4018,Z995,Z995⟩,Z1636,(R u112 Z2484 112)⟩,⟨⟨(R u65 Z396 65),Z3550,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1152 71),Z4128,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1857,Z2682⟩,⟨⟨Z590,Z3809,Z590,Z590⟩,Z1375,(R u112 Z2045 112),Z2817⟩,⟨⟨(R u112 Z781 112),(R Z3937 u127 127),(R u112 Z781 112),(R u112 Z781 112)⟩,(R u90 Z1513 90),Z2305,(R u121 Z3136 121)⟩⟩,⟨⟨⟨Z187,Z3386,Z187,Z187⟩,⟨Z1035,Z4039,Z1035,Z1035⟩,Z1720,(R u114 Z2573 114)⟩,⟨⟨(R u106 (R u90 Z463 90) 106),Z3615,(R u106 (R u90 Z463 90) 106),(R u106 (R u90 Z463 90) 106)⟩,⟨Z1193,Z4159,Z1193,Z1193⟩,(R Z1901 u69 69),(R (R Z2722 u49 49) u61 61)⟩,⟨⟨(R Z628 u69 69),Z3861,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1407,Z2177,(R Z2858 u127 127)⟩,⟨⟨Z872,Z3955,Z872,Z872⟩,Z1538,(R u112 Z2357 112),Z3194⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3436,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1071 6),Z4075,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1760,(R (R Z2618 u49 49) u59 59)⟩,⟨⟨Z507,Z3661,Z507,Z507⟩,(R u121 Z1260 121),(R u70 Z1949 70),Z2757⟩,⟨⟨(R u70 Z677 70),Z3896,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1428,Z2231,Z2902⟩,⟨⟨Z907,(R Z3977 u127 127),Z907,Z907⟩,Z1566,Z2393,Z3265⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3312 u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z950,Z4005,Z950,Z950⟩,Z1620,(R u112 Z2466 112)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3509,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z1122 7),(R Z4101 u127 127),(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1822,Z2664⟩,⟨⟨Z554,Z3757,Z554,Z554⟩,(R (R Z1345 u25 25) u59 59),(R u71 Z1999 71),(R u114 Z2797 114)⟩,⟨⟨(R u71 Z732 71),Z3921,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1479,(R u106 Z2265 106),(R u58 Z3067 58)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3339,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1001,Z4023,Z1001,Z1001⟩,Z1640,(R u121 (R u114 Z2516 114) 121)⟩,⟨⟨(R u65 Z408 65),Z3577,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1163,Z4134,Z1163,Z1163⟩,(R Z1874 u5 5),(R u114 Z2687 114)⟩,⟨⟨(R Z602 u5 5),Z3827,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1383,Z2060,Z2821⟩,⟨⟨(R u1 Z795 1),Z3941,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u90 Z1518 90),Z2317,(R u121 Z3149 121)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3403,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1043,Z4045,Z1043,Z1043⟩,(R u114 Z1725 114),(R u114 Z2583 114)⟩,⟨⟨Z478,Z3619,Z478,Z478⟩,⟨Z1204,Z4163,Z1204,Z1204⟩,(R u6 Z1912 6),Z2735⟩,⟨⟨(R u6 Z641 6),Z3866,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1411,(R Z2195 u59 59),Z2874⟩,⟨⟨(R u114 Z878 114),Z3961,(R u114 Z878 114),(R u114 Z878 114)⟩,Z1545,(R u106 Z2361 106),(R Z3205 u122 122)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3443,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1084,Z4080,Z1084,Z1084⟩,Z1775,Z2626⟩,⟨⟨Z516,Z3684,Z516,Z516⟩,(R u90 Z1303 90),Z1958,Z2768⟩,⟨⟨(R u7 Z688 7),Z3901,(R u7 Z688 7),(R u7 Z688 7)⟩,(R (R Z1451 u25 25) u61 61),(R (R Z2244 u42 42) u48 48),Z2907⟩,⟨⟨Z921,Z3981,Z921,Z921⟩,(R Z1583 u127 127),Z2398,Z3271⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3320,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z973,Z4009,Z973,Z973⟩,Z1625,(R u112 Z2472 112)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3515,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u7 Z1130 7),Z4108,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1826,(R u114 Z2674 114)⟩,⟨⟨Z575,Z3787,Z575,Z575⟩,Z1354,(R u71 Z2004 71),Z2808⟩,⟨⟨Z751,Z3929,Z751,Z751⟩,Z1484,Z2269,Z3096⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3373,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1013,Z4029,Z1013,Z1013⟩,(R u65 Z1670 65),(R u121 Z2525 121)⟩,⟨⟨(R (R Z446 u26 26) u42 42),Z3591,(R (R Z446 u26 26) u42 42),(R (R Z446 u26 26) u42 42)⟩,⟨Z1174,Z4138,Z1174,Z1174⟩,Z1881,Z2691⟩,⟨⟨Z612,Z3831,Z612,Z612⟩,Z1393,(R u106 Z2161 106),Z2835⟩,⟨⟨(R u65 Z821 65),Z3945,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1523,(R Z2324 u105 105),(R u58 Z3169 58)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3417,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R Z1053 u69 69),Z4064,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u114 (R u106 Z1733 106) 114),(R (R u114 Z2591 114) u122 122)⟩,⟨⟨Z487,Z3645,Z487,Z487⟩,⟨Z1213,(R Z4167 u127 127),Z1213,Z1213⟩,(R u6 Z1921 6),Z2748⟩,⟨⟨(R u70 Z661 70),Z3880,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u90 Z1415 90),Z2205,Z2881⟩,⟨⟨(R u114 (R u90 Z886 90) 114),Z3969,(R u114 (R u90 Z886 90) 114),(R u114 (R u90 Z886 90) 114)⟩,Z1550,(R u112 (R u106 Z2366 106) 112),(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3472,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1093 70),Z4086,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1783,(R Z2641 u123 123)⟩,⟨⟨Z526,Z3716,Z526,Z526⟩,(R u90 Z1312 90),(R u7 Z1968 7),Z2783⟩,⟨⟨(R u7 Z697 7),Z3905,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1456,(R u106 Z2253 106),Z2911⟩,⟨⟨Z928,Z3987,Z928,Z928⟩,Z1587,(R u112 Z2409 112),Z3279⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3324,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z977,(R Z4013 u127 127),Z977,Z977⟩,Z1631,(R u112 Z2478 112)⟩,⟨⟨Z368,Z3524,Z368,Z368⟩,⟨(R u71 Z1144 71),(R Z4112 u127 127),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1849,Z2678⟩,⟨⟨Z579,Z3801,Z579,Z579⟩,(R Z1371 u123 123),Z2023,Z2812⟩,⟨⟨Z771,Z3933,Z771,Z771⟩,(R u90 Z1508 90),Z2291,(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3380,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1027 u5 5),Z4034,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u65 Z1682 65),(R u121 Z2532 121)⟩,⟨⟨(R u106 Z454 106),Z3610,(R u106 Z454 106),(R u106 Z454 106)⟩,⟨Z1184,Z4155,Z1184,Z1184⟩,Z1890,Z2704⟩,⟨⟨Z619,Z3854,Z619,Z619⟩,(R u90 Z1403 90),(R (R u106 (R Z2168 u105 105) 106) u122 122),Z2844⟩,⟨⟨(R u65 Z835 65),Z3951,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1534,Z2329,Z3186⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3427,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u6 Z1063 6),Z4071,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1749,Z2601⟩,⟨⟨Z500,Z3654,Z500,Z500⟩,(R u121 (R u90 Z1252 90) 121),(R u70 Z1941 70),Z2752⟩,⟨⟨(R u70 Z670 70),Z3884,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1419,(R (R Z2220 u105 105) u123 123),Z2885⟩,⟨⟨Z900,Z3973,Z900,Z900⟩,Z1561,(R u112 Z2371 112),(R (R Z3234 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3491,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1100 70),Z4090,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1794,(R Z2646 u123 123)⟩,⟨⟨Z534,Z3722,Z534,Z534⟩,(R (R u90 Z1320 90) u122 122),(R u7 Z1976 7),Z2787⟩,⟨⟨(R u71 Z714 71),Z3911,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1466,Z2257,(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123)⟩,⟨⟨Z935,Z3991,Z935,Z935⟩,Z1607,(R u112 Z2415 112),Z3303⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3308,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z947,Z3998,Z947,Z947⟩,Z1616,(R u112 Z2463 112)⟩,⟨⟨(R u71 Z313 71),Z3503,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1116 7),Z4098,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1804,Z2655⟩,⟨⟨Z551,Z3742,Z551,Z551⟩,Z1330,(R u71 Z1993 71),Z2793⟩,⟨⟨(R u71 Z727 71),Z3916,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1476,(R u112 (R u106 Z2262 106) 112),(R u58 Z3064 58)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3333,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z998,Z4019,Z998,Z998⟩,Z1637,(R u112 Z2485 112)⟩,⟨⟨(R u65 Z399 65),Z3572,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1153 71),Z4129,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1860,(R u114 Z2684 114)⟩,⟨⟨Z596,Z3817,Z596,Z596⟩,Z1380,(R u112 Z2048 112),Z2818⟩,⟨⟨(R u112 Z784 112),(R Z3938 u127 127),(R u112 Z784 112),(R u112 Z784 112)⟩,(R u90 Z1514 90),Z2306,(R u121 Z3137 121)⟩⟩,⟨⟨⟨Z188,Z3388,Z188,Z188⟩,⟨Z1037,Z4042,Z1037,Z1037⟩,(R u106 Z1721 106),(R u114 Z2577 114)⟩,⟨⟨(R u106 (R u90 Z466 90) 106),Z3616,(R u106 (R u90 Z466 90) 106),(R u106 (R u90 Z466 90) 106)⟩,⟨Z1198,Z4160,Z1198,Z1198⟩,(R Z1902 u69 69),(R (R Z2726 u49 49) u61 61)⟩,⟨⟨(R Z630 u69 69),Z3862,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1408,(R (R Z2191 u41 41) u59 59),Z2859⟩,⟨⟨(R u90 Z873 90),Z3956,(R u90 Z873 90),(R u90 Z873 90)⟩,Z1541,(R u112 Z2358 112),Z3198⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3437,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1073 6),(R Z4076 u127 127),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1763,(R Z2619 u59 59)⟩,⟨⟨Z510,Z3663,Z510,Z510⟩,(R u121 Z1261 121),(R u70 Z1950 70),Z2761⟩,⟨⟨(R u70 Z679 70),Z3897,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1431,Z2232,Z2903⟩,⟨⟨Z911,(R Z3978 u127 127),Z911,Z911⟩,Z1571,Z2394,Z3266⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3317,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z951,Z4006,Z951,Z951⟩,Z1621,(R u112 Z2467 112)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3510,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z1124 7),Z4103,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1823,Z2665⟩,⟨⟨Z564,Z3763,Z564,Z564⟩,(R (R Z1346 u25 25) u59 59),(R u71 Z2000 71),Z2803⟩,⟨⟨Z735,Z3922,Z735,Z735⟩,Z1480,(R u112 Z2266 112),(R u58 Z3068 58)⟩⟩,⟨⟨⟨Z88,Z3341,Z88,Z88⟩,⟨Z1002,Z4026,Z1002,Z1002⟩,(R u1 Z1644 1),(R u121 (R u114 Z2519 114) 121)⟩,⟨⟨(R u65 Z411 65),Z3578,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1168,Z4135,Z1168,Z1168⟩,(R Z1875 u5 5),(R u114 Z2688 114)⟩,⟨⟨Z607,Z3828,Z607,Z607⟩,Z1384,(R u106 Z2154 106),Z2823⟩,⟨⟨(R u1 Z798 1),Z3942,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u90 Z1519 90),Z2318,(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3412,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1045,Z4046,Z1045,Z1045⟩,(R u114 (R u106 Z1727 106) 114),(R u114 Z2586 114)⟩,⟨⟨Z480,Z3620,Z480,Z480⟩,⟨Z1207,(R Z4164 u127 127),Z1207,Z1207⟩,(R u6 Z1914 6),Z2736⟩,⟨⟨(R u6 Z644 6),Z3868,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u90 Z1412 90),(R (R Z2196 u41 41) u59 59),Z2875⟩,⟨⟨(R u114 (R u90 Z880 90) 114),Z3962,(R u114 (R u90 Z880 90) 114),(R u114 (R u90 Z880 90) 114)⟩,Z1546,(R u106 Z2362 106),(R Z3206 u122 122)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3446,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u70 Z1086 70),Z4081,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1777,Z2627⟩,⟨⟨Z519,Z3689,Z519,Z519⟩,(R u90 Z1306 90),(R u7 Z1962 7),(R Z2776 u50 50)⟩,⟨⟨(R u7 Z691 7),Z3902,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1452 u61 61),(R u112 (R u106 Z2250 106) 112),Z2908⟩,⟨⟨Z924,Z3982,Z924,Z924⟩,(R Z1584 u127 127),Z2399,Z3273⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3321,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z974,Z4010,Z974,Z974⟩,Z1628,(R u112 Z2473 112)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3517,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1132,Z4109,Z1132,Z1132⟩,Z1828,(R u114 Z2675 114)⟩,⟨⟨Z576,Z3789,Z576,Z576⟩,Z1356,Z2005,Z2809⟩,⟨⟨(R Z761 u48 48),Z3930,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1485,Z2276,Z3097⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3375,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1019,Z4030,Z1019,Z1019⟩,(R u65 Z1673 65),(R u121 Z2528 121)⟩,⟨⟨(R u90 Z450 90),Z3593,(R u90 Z450 90),(R u90 Z450 90)⟩,⟨Z1176,(R Z4139 u127 127),Z1176,Z1176⟩,Z1883,Z2693⟩,⟨⟨Z613,Z3832,Z613,Z613⟩,Z1394,(R (R u106 (R Z2164 u105 105) 106) u122 122),Z2836⟩,⟨⟨(R u65 Z824 65),Z3946,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u90 Z1525 90),(R Z2325 u105 105),(R u58 Z3171 58)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3422,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R Z1054 u69 69),Z4065,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u114 (R u106 Z1736 106) 114),(R (R u114 Z2592 114) u122 122)⟩,⟨⟨Z490,Z3651,Z490,Z490⟩,(R u121 (R u90 Z1246 90) 121),(R u70 Z1935 70),Z2749⟩,⟨⟨(R u70 Z664 70),Z3881,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u90 Z1416 90),Z2214,Z2882⟩,⟨⟨(R u114 (R u90 Z889 90) 114),Z3970,(R u114 (R u90 Z889 90) 114),(R u114 (R u90 Z889 90) 114)⟩,Z1552,(R u112 (R u106 Z2367 106) 112),Z3231⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3479,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1095 70),Z4087,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1784,(R Z2642 u123 123)⟩,⟨⟨Z527,Z3718,Z527,Z527⟩,(R (R u90 Z1317 90) u122 122),(R u7 Z1971 7),(R u114 Z2784 114)⟩,⟨⟨(R u7 Z703 7),Z3906,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1457,(R u112 Z2254 112),(R u121 Z2939 121)⟩,⟨⟨Z929,Z3988,Z929,Z929⟩,Z1595,(R u112 Z2410 112),Z3282⟩⟩⟩,⟨⟨⟨⟨Z35,Z3325,Z35,Z35⟩,⟨Z978,(R Z4014 u127 127),Z978,Z978⟩,Z1632,(R u112 Z2479 112)⟩,⟨⟨(R u1 Z370 1),Z3539,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1146 71),Z4123,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1850,Z2679⟩,⟨⟨Z580,Z3803,Z580,Z580⟩,(R Z1372 u123 123),(R Z2033 u48 48),Z2813⟩,⟨⟨(R u112 Z772 112),Z3934,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1509,(R (R Z2297 u41 41) u61 61),(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3382,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1031,Z4035,Z1031,Z1031⟩,(R Z1687 u105 105),(R u114 Z2568 114)⟩,⟨⟨(R u106 (R u90 Z457 90) 106),Z3611,(R u106 (R u90 Z457 90) 106),(R u106 (R u90 Z457 90) 106)⟩,⟨Z1186,Z4156,Z1186,Z1186⟩,Z1892,Z2710⟩,⟨⟨Z622,Z3858,Z622,Z622⟩,(R u90 Z1404 90),(R (R u106 Z2169 106) u122 122),Z2845⟩,⟨⟨Z840,Z3952,Z840,Z840⟩,Z1535,Z2339,Z3188⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3432,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u6 Z1065 6),Z4072,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1751,Z2613⟩,⟨⟨Z503,Z3656,Z503,Z503⟩,(R u121 Z1255 121),(R u70 Z1944 70),Z2753⟩,⟨⟨(R u70 Z673 70),Z3885,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1420,(R Z2221 u123 123),Z2891⟩,⟨⟨Z902,Z3974,Z902,Z902⟩,Z1562,(R u106 Z2372 106),(R Z3236 u59 59)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3495,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1102 70),Z4092,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1795,Z2647⟩,⟨⟨Z536,Z3724,Z536,Z536⟩,(R (R u90 Z1321 90) u122 122),(R u7 Z1978 7),Z2788⟩,⟨⟨(R u71 Z717 71),Z3912,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1469,Z2258,(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨Z937,Z3992,Z937,Z937⟩,Z1609,Z2419,(R u112 Z3304 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u112 Z3309 112),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z948,Z4003,Z948,Z948⟩,Z1617,(R u112 Z2464 112)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3505,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u7 Z1118 7),Z4099,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1820,Z2656⟩,⟨⟨Z552,Z3754,Z552,Z552⟩,Z1339,(R u71 Z1994 71),Z2794⟩,⟨⟨(R u71 Z729 71),Z3919,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1477,(R u106 Z2263 106),(R u58 Z3065 58)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3335,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z999,Z4020,Z999,Z999⟩,Z1638,(R u112 Z2486 112)⟩,⟨⟨(R u65 Z402 65),Z3574,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u71 Z1155 71),Z4130,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1866,(R u114 Z2685 114)⟩,⟨⟨Z599,Z3823,Z599,Z599⟩,Z1381,(R u112 Z2051 112),Z2819⟩,⟨⟨Z786,Z3939,Z786,Z786⟩,Z1516,Z2312,(R u121 Z3138 121)⟩⟩,⟨⟨⟨Z189,Z3390,Z189,Z189⟩,⟨Z1039,Z4043,Z1039,Z1039⟩,(R u114 Z1722 114),(R u114 Z2579 114)⟩,⟨⟨Z474,Z3617,Z474,Z474⟩,⟨Z1200,(R Z4161 u127 127),Z1200,Z1200⟩,Z1905,Z2728⟩,⟨⟨Z633,Z3863,Z633,Z633⟩,Z1409,(R (R Z2193 u41 41) u59 59),Z2866⟩,⟨⟨(R u114 Z875 114),Z3959,(R u114 Z875 114),(R u114 Z875 114)⟩,Z1543,(R u112 Z2359 112),Z3199⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3439,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1074 6),Z4077,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1772,(R (R Z2620 u49 49) u59 59)⟩,⟨⟨Z512,Z3665,Z512,Z512⟩,(R u90 Z1297 90),(R u70 Z1951 70),Z2762⟩,⟨⟨Z682,Z3899,Z682,Z682⟩,Z1442,Z2233,Z2904⟩,⟨⟨Z913,Z3979,Z913,Z913⟩,Z1572,Z2395,Z3268⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3318,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z958,Z4007,Z958,Z958⟩,Z1622,(R u112 Z2468 112)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3512,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u7 Z1127 7),Z4104,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1824,Z2666⟩,⟨⟨Z565,Z3784,Z565,Z565⟩,(R Z1347 u59 59),(R u71 Z2002 71),Z2806⟩,⟨⟨Z739,Z3927,Z739,Z739⟩,Z1481,(R u112 Z2267 112),(R Z3077 u59 59)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3351,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1003,Z4027,Z1003,Z1003⟩,(R u1 Z1647 1),(R u121 (R u114 Z2522 114) 121)⟩,⟨⟨(R Z417 u105 105),Z3579,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨Z1170,Z4136,Z1170,Z1170⟩,Z1879,(R u114 Z2689 114)⟩,⟨⟨Z609,Z3829,Z609,Z609⟩,Z1385,(R u106 Z2156 106),Z2824⟩,⟨⟨(R u1 Z804 1),Z3943,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u90 Z1520 90),Z2322,(R Z3155 u127 127)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3413,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1048,(R Z4047 u127 127),Z1048,Z1048⟩,(R u106 Z1730 106),(R (R u114 Z2588 114) u122 122)⟩,⟨⟨Z481,Z3632,Z481,Z481⟩,⟨Z1210,Z4165,Z1210,Z1210⟩,(R u6 Z1915 6),Z2745⟩,⟨⟨(R u6 Z647 6),Z3874,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u90 Z1413 90),Z2201,Z2878⟩,⟨⟨(R u90 Z882 90),Z3967,(R u90 Z882 90),(R u90 Z882 90)⟩,Z1547,Z2363,(R Z3207 u122 122)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3469,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u70 Z1089 70),Z4084,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1778,Z2630⟩,⟨⟨Z521,Z3690,Z521,Z521⟩,(R u90 Z1307 90),(R u7 Z1965 7),(R u114 Z2780 114)⟩,⟨⟨(R u7 Z694 7),Z3903,(R u7 Z694 7),(R u7 Z694 7)⟩,(R (R Z1453 u25 25) u61 61),(R u106 Z2251 106),Z2909⟩,⟨⟨Z925,Z3985,Z925,Z925⟩,(R Z1585 u127 127),Z2401,Z3275⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3322,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z975,Z4011,Z975,Z975⟩,Z1629,(R u112 Z2475 112)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3519,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1139 71),Z4110,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1847,(R u114 Z2676 114)⟩,⟨⟨Z577,Z3791,Z577,Z577⟩,Z1365,Z2011,Z2810⟩,⟨⟨(R Z763 u48 48),Z3931,(R Z763 u48 48),(R Z763 u48 48)⟩,Z1497,Z2278,Z3098⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3376,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1022,(R Z4031 u127 127),Z1022,Z1022⟩,(R u65 Z1676 65),(R u121 Z2529 121)⟩,⟨⟨(R u106 Z451 106),Z3596,(R u106 Z451 106),(R u106 Z451 106)⟩,⟨Z1178,Z4153,Z1178,Z1178⟩,Z1884,Z2698⟩,⟨⟨Z616,Z3843,Z616,Z616⟩,Z1395,(R (R u106 (R Z2166 u105 105) 106) u122 122),Z2838⟩,⟨⟨(R u65 Z830 65),Z3949,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u90 Z1526 90),(R Z2327 u105 105),(R u58 Z3177 58)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3424,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1057,Z4067,Z1057,Z1057⟩,Z1746,(R (R u114 Z2593 114) u122 122)⟩,⟨⟨Z493,Z3652,Z493,Z493⟩,(R u121 (R u90 Z1249 90) 121),(R u70 Z1938 70),Z2750⟩,⟨⟨(R u70 Z667 70),Z3882,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u90 Z1417 90),(R (R Z2217 u105 105) u123 123),Z2883⟩,⟨⟨Z898,Z3971,Z898,Z898⟩,Z1553,(R u112 (R u106 Z2368 106) 112),(R (R Z3232 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3488,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1097 70),Z4088,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1786,(R Z2644 u123 123)⟩,⟨⟨Z532,Z3719,Z532,Z532⟩,(R (R u90 Z1318 90) u122 122),(R u7 Z1973 7),(R u114 Z2785 114)⟩,⟨⟨(R u7 Z704 7),Z3909,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1462,(R u112 Z2255 112),(R u121 Z2941 121)⟩,⟨⟨Z931,Z3989,Z931,Z931⟩,Z1597,(R u112 Z2412 112),Z3301⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3327,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z981,Z4015,Z981,Z981⟩,Z1634,(R u112 Z2482 112)⟩,⟨⟨(R u1 Z379 1),Z3545,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1148 71),Z4126,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1851,Z2680⟩,⟨⟨Z581,Z3805,Z581,Z581⟩,(R Z1373 u123 123),(R Z2035 u48 48),Z2814⟩,⟨⟨(R u112 Z775 112),Z3935,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1510,(R (R Z2299 u41 41) u61 61),(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨Z161,Z3384,Z161,Z161⟩,⟨Z1032,Z4036,Z1032,Z1032⟩,Z1693,(R u114 Z2570 114)⟩,⟨⟨(R u90 Z459 90),Z3613,(R u90 Z459 90),(R u90 Z459 90)⟩,⟨Z1187,(R Z4157 u127 127),Z1187,Z1187⟩,Z1895,Z2716⟩,⟨⟨Z625,Z3859,Z625,Z625⟩,(R u90 Z1405 90),Z2170,(R Z2856 u127 127)⟩,⟨⟨Z845,Z3953,Z845,Z845⟩,Z1536,(R (R Z2355 u42 42) u48 48),Z3192⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3433,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u6 Z1067 6),Z4073,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1752,(R (R Z2615 u49 49) u59 59)⟩,⟨⟨Z504,Z3658,Z504,Z504⟩,(R u121 Z1257 121),(R u70 Z1946 70),Z2755⟩,⟨⟨(R u70 Z674 70),Z3886,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1421,(R (R Z2222 u105 105) u123 123),Z2895⟩,⟨⟨Z903,Z3975,Z903,Z903⟩,Z1563,(R u106 Z2374 106),(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3498,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1103 70),Z4093,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1797,Z2652⟩,⟨⟨Z537,Z3725,Z537,Z537⟩,Z1322,Z1979,(R u114 Z2790 114)⟩,⟨⟨(R u71 Z721 71),Z3913,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1470,Z2259,(R u58 (R (R (R Z2972 u26 26) u42 42) u50 50) 58)⟩,⟨⟨Z939,Z3995,Z939,Z939⟩,Z1610,Z2421,Z3305⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2473894 ok2473894)
