import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2474027 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3293443) (lf 155653) (lf 155653)) (node (lf 57727649128487) (lf 119861129461846) (lf 57727649128487) (lf 57727649128487)) (lf 112713432342723) (lf 4280131071041755430948)) (node (node (lf 139273) (lf 1187845) (lf 139273) (lf 139273)) (lf 1080961229026328720) (lf 120410282221763) (lf 1117020816129425608)) (node (node (lf 48930482233365) (lf 16643981319) (lf 48930482233365) (lf 48930482233365)) (lf 35737953443865) (lf 5704933395) (lf 132507192058031)) (node (node (lf 12819095707) (lf 16912449576) (lf 12819095707) (lf 12819095707)) (lf 9298023808193998979228) (lf 1810525) (lf 7986667575))) (node (node (node (lf 565253) (lf 3293455) (lf 565253) (lf 565253)) (node (lf 1053937981860438178) (lf 136354743648356) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 56630687948871) (lf 4353927054535982596166)) (node (node (lf 10403111059) (lf 13422862408) (lf 10403111059) (lf 10403111059)) (lf 29140480991253) (lf 3984911095072614334532) (lf 68726792478797)) (node (node (lf 7969822190145161560200) (lf 13422362641) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1116998273120780468) (lf 1761367) (lf 4169459615997977296944)) (node (node (lf 10805813401) (lf 109963377180726) (lf 10805813401) (lf 10805813401)) (lf 106115691405471) (lf 52232909938767) (lf 136904768684216))) (node (node (node (lf 684626317392527492) (lf 3309867) (lf 684626317392527492) (lf 684626317392527492)) (lf 12684992677) (lf 1646665) (lf 66527500755045)) (node (node (lf 810733704834072708) (lf 16644087928) (lf 810733704834072708) (lf 810733704834072708)) (lf 846777897163456660) (lf 6375989319) (lf 130307900350669)) (node (node (lf 1286173) (lf 16643981329) (lf 1286173) (lf 1286173)) (lf 68723570860085) (lf 1777753) (lf 1085498367650955440)) (node (node (lf 29140078370853) (lf 126456320278586) (lf 29140078370853) (lf 29140078370853)) (lf 4722659249834531618848) (lf 14967087321) (lf 576529479565541436))) (node (node (node (lf 1679533) (lf 3342687) (lf 1679533) (lf 1679533)) (lf 12819226795) (lf 119311039013061) (lf 66528037642281)) (node (node (lf 118208171548823) (lf 13422362631) (lf 118208171548823) (lf 118208171548823)) (lf 35737953558581) (lf 12396576851988690042896) (lf 7584211051)) (node (node (lf 8117414157133615939732) (lf 131951596797976) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 103916399665309) (lf 119311441666201) (lf 8121131061)) (node (node (lf 56627600613411) (lf 117661166649416) (lf 56627600613411) (lf 56627600613411)) (lf 869298094524989600) (lf 6913040483) (lf 8658067569)))) (node (node (node (node (lf 1597573) (lf 3211529) (lf 1597573) (lf 1597573)) (node (lf 3837174995301750325284) (lf 131955757547606) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 918844288368394372) (lf 4280131071041755185188)) (node (node (lf 1187977) (lf 10201636888) (lf 1187977) (lf 1187977)) (lf 3557187619) (lf 129206509461699) (lf 61030211084363)) (node (node (lf 101715094462613) (lf 10200743953) (lf 101715094462613) (lf 101715094462613)) (lf 94300641436780481776779288) (lf 6107586627) (lf 1080995317913796782)) (node (node (lf 14966841503) (lf 109963242962996) (lf 14966841503) (lf 14966841503)) (lf 35738356211743) (lf 68725718605901) (lf 4722911483303528562776))) (node (node (node (lf 1613957) (lf 3227927) (lf 1613957) (lf 1613957)) (node (lf 1417261) (lf 136354877866086) (lf 1417261) (lf 1417261)) (lf 127007083520195) (lf 4353927053985891008550)) (node (node (lf 46730922074131) (lf 14362386518) (lf 46730922074131) (lf 46730922074131)) (lf 4279914871868140961812) (lf 14027432133) (lf 62129722662957)) (node (node (lf 50031738707987) (lf 14362001425) (lf 50031738707987) (lf 50031738707987)) (lf 1531963) (lf 4353854988144777773078) (lf 132507192107241)) (node (node (lf 1335331) (lf 125356540198966) (lf 1335331) (lf 1335331)) (lf 105015911309471) (lf 6376087583) (lf 1925339))) (node (node (node (lf 630801) (lf 3211577) (lf 630801) (lf 630801)) (lf 1433647) (lf 3837319128084159971396) (lf 62129454243913)) (node (node (lf 47830433718291) (lf 10200743943) (lf 47830433718291) (lf 47830433718291)) (lf 4353683833214512447510) (lf 14966989007) (lf 132507057823917)) (node (node (lf 4093911069) (lf 10200875032) (lf 4093911069) (lf 4093911069)) (lf 35738221977629) (lf 66526426882121) (lf 958547)) (node (node (lf 88253503491431971867082756) (lf 138550948364346) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 106115691389105) (lf 14967054497) (lf 16980353213))) (node (node (node (lf 647185) (lf 3342701) (lf 647185) (lf 647185)) (lf 16040583343) (lf 128107668971721) (lf 132506789404901)) (node (node (lf 118209782210711) (lf 14362001415) (lf 118209782210711) (lf 118209782210711)) (lf 35737953558569) (lf 132505178595533) (lf 7449960551)) (node (node (lf 6375612447) (lf 12214255656) (lf 6375612447) (lf 6375612447)) (lf 106115557138605) (lf 16711884953) (lf 7852564565)) (node (node (lf 56628540137507) (lf 128656283091016) (lf 56628540137507) (lf 56628540137507)) (lf 13356277955) (lf 7181492323) (lf 8657969217)))) (node (node (node (node (lf 1335443) (lf 3244301) (lf 1335443) (lf 1335443)) (node (lf 3837174995301750308872) (lf 126458467762266) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 1630279) (lf 130307497435301)) (node (node (lf 1204243) (lf 12080685108) (lf 1204243) (lf 1204243)) (lf 3691405331) (lf 1053962173263995074) (lf 1941613)) (node (node (lf 119307280490633) (lf 12080021521) (lf 119307280490633) (lf 119307280490633)) (lf 106115288719513) (lf 48933972254741) (lf 62129856946281)) (node (node (lf 35736342732825) (lf 125356405981236) (lf 35736342732825) (lf 35736342732825)) (lf 4228341815) (lf 12839352759550854397980) (lf 4722911483302723125304))) (node (node (node (lf 581639) (lf 3178785) (lf 581639) (lf 581639)) (node (lf 7315234853) (lf 138554169589866) (lf 7315234853) (lf 7315234853)) (lf 118211393151171) (lf 130857454854342)) (node (node (lf 46732801155093) (lf 15301910628) (lf 46732801155093) (lf 46732801155093)) (lf 103916265447589) (lf 15906480325) (lf 68726792429613)) (node (node (lf 120407194837147) (lf 15301640209) (lf 120407194837147) (lf 120407194837147)) (lf 279255615845777434) (lf 122610110881943) (lf 132507192074417)) (node (node (lf 11208532131) (lf 136351656640566) (lf 11208532131) (lf 11208532131)) (lf 860289795624386718) (lf 14967070935) (lf 2072701))) (node (node (node (lf 9887797121271134814212) (lf 3227975) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 4228243495) (lf 114912455614661) (lf 57731273269289)) (node (node (lf 47832446984211) (lf 12080021511) (lf 47832446984211) (lf 47832446984211)) (lf 101717107859607) (lf 16040714443) (lf 139104127590573)) (node (node (lf 12684861595) (lf 105563317338136) (lf 12684861595) (lf 12684861595)) (lf 68723570810925) (lf 48933972287513) (lf 974899)) (node (node (lf 125906229436579) (lf 119859653066816) (lf 125906229436579) (lf 125906229436579)) (lf 106115557171361) (lf 14832771233) (lf 8657821759))) (node (node (node (lf 1695889) (lf 3252619) (lf 1695889) (lf 1695889)) (lf 62126769446957) (lf 8560262138234951729288) (lf 132506789404873)) (node (node (lf 7896026205551489900678) (lf 15301640199) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 66524279136297) (lf 14027432137) (lf 7449960495)) (node (node (lf 4228112407) (lf 688168) (lf 4228112407) (lf 4228112407)) (lf 139101174472861) (lf 52233044189211) (lf 8121147495)) (node (node (lf 127005338427555) (lf 14362001492) (lf 127005338427555) (lf 127005338427555)) (lf 1613893) (lf 7181459491) (lf 70926621089857)))) (node (node (node (node (lf 1089541) (lf 3162383) (lf 1089541) (lf 1089541)) (node (lf 102815948431523) (lf 138553095848026) (lf 102815948431523) (lf 102815948431523)) (lf 47834058006599) (lf 129757741613220)) (node (node (lf 1812127763) (lf 12483338298) (lf 1812127763) (lf 1812127763)) (lf 31339638579237) (lf 6241787981) (lf 62129722712109)) (node (node (lf 7969714099905612644488) (lf 12482723857) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 136902151184565) (lf 4280059004650550607892) (lf 70926084186217)) (node (node (lf 10805829789) (lf 136351522422836) (lf 10805829789) (lf 10805829789)) (lf 4228309023) (lf 16980353229) (lf 16712007864))) (node (node (node (lf 1630343) (lf 3227941) (lf 1630343) (lf 1630343)) (lf 12684992683) (lf 7896134315035445444742) (lf 1071984270166769830)) (node (node (lf 99516339626131) (lf 15704563818) (lf 99516339626131) (lf 99516339626131)) (lf 103366442524836) (lf 5436465223) (lf 139104396091627)) (node (node (lf 120407194820755) (lf 15704342545) (lf 120407194820755) (lf 120407194820755)) (lf 35738222026805) (lf 122060287959190) (lf 1085498367919587536)) (node (node (lf 1351717) (lf 12482936890) (lf 1351717) (lf 1351717)) (lf 2398355985748246003744) (lf 14967038111) (lf 70926889361469))) (node (node (node (lf 1417349) (lf 3277145) (lf 1417349) (lf 1417349)) (lf 11879702695) (lf 119311039013063) (lf 66527500738633)) (node (node (lf 84023517546408279781031942) (lf 12482723847) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 101167352037526) (lf 8781650092566125297862) (lf 9298240007368015970476)) (node (node (lf 14832378013) (lf 119856968712216) (lf 14832378013) (lf 14832378013)) (lf 106115557187757) (lf 14564384969) (lf 531488534281470002)) (node (node (lf 1026919682161262724) (lf 131954281152576) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 869299194305118384) (lf 122060556402848) (lf 70376126922814))) (node (node (node (lf 1433759) (lf 57349) (lf 1433759) (lf 1433759)) (lf 132503030849709) (lf 58829979639883) (lf 136904835899593)) (node (node (lf 18143619768329) (lf 15704342535) (lf 18143619768329) (lf 18143619768329)) (lf 66524816023605) (lf 8855378520966094717072) (lf 132507192090855)) (node (node (lf 10805829783) (lf 15435874344) (lf 10805829783) (lf 10805829783)) (lf 9298023808194401697964) (lf 14967087323) (lf 974935)) (node (node (lf 1035923583015338118) (lf 15704342612) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 46734412161093) (lf 59930430971973) (lf 3195139))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3326211) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 57728185999399) (lf 125358687682646) (lf 57728185999399) (lf 57728185999399)) (lf 125907571876035) (lf 3984965149814424109092)) (node (node (lf 270353) (lf 1089553) (lf 270353) (lf 270353)) (lf 1080969475564863632) (lf 129206375243971) (lf 1117024664621465800)) (node (node (lf 3246879172297385738248) (lf 16644104312) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 66524816023593) (lf 6107619411) (lf 131407411994831)) (node (node (lf 14966579355) (lf 100067638165556) (lf 14966579355) (lf 14966579355)) (lf 1564735) (lf 51133398294605) (lf 2039929))) (node (node (node (lf 1122437) (lf 3326223) (lf 1122437) (lf 1122437)) (node (lf 1053944579064430763) (lf 138553766936676) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 98531217785703672605851654) (lf 4353927054535982596134)) (node (node (lf 84672462880915) (lf 688133) (lf 84672462880915) (lf 84672462880915)) (lf 31339638464533) (lf 13758980293) (lf 68726792478765)) (node (node (lf 1269787) (lf 13422960712) (lf 1269787) (lf 1269787)) (lf 1116994424628740248) (lf 52232775721031) (lf 4722875450107926020144)) (node (node (lf 12953329821) (lf 12214501430) (lf 12953329821) (lf 12953329821)) (lf 106115691372719) (lf 6376087639) (lf 2072811))) (node (node (node (lf 900799099506311300) (lf 3178801) (lf 900799099506311300) (lf 900799099506311300)) (lf 15906218149) (lf 44535120453701) (lf 57731273498697)) (node (node (lf 810733705035423876) (lf 16912449541) (lf 810733705035423876) (lf 810733705035423876)) (lf 1499191) (lf 7449862223) (lf 130307900350637)) (node (node (lf 4093878299) (lf 16644186232) (lf 4093878299) (lf 4093878299)) (lf 68723570860077) (lf 48934106603593) (lf 1085497268139327664)) (node (node (lf 55528357437477) (lf 128655343566906) (lf 55528357437477) (lf 55528357437477)) (lf 106115691421881) (lf 14967087313) (lf 563013732344234044))) (node (node (node (lf 918828892453732484) (lf 3309923) (lf 918828892453732484) (lf 918828892453732484)) (lf 16040452267) (lf 128107132035269) (lf 62129453998121)) (node (node (lf 118209782161559) (lf 13422878792) (lf 118209782161559) (lf 118209782161559)) (lf 31339772813353) (lf 12396716465226540220432) (lf 7584211047)) (node (node (lf 1302559) (lf 136349643374616) (lf 1302559) (lf 1302559)) (lf 139100906021045) (lf 136903762043033) (lf 8389566565)) (node (node (lf 30239724216359) (lf 119860189937736) (lf 30239724216359) (lf 30239724216359)) (lf 1597507) (lf 7181475939) (lf 8658067521)))) (node (node (node (node (lf 1204359) (lf 3227913) (lf 1204359) (lf 1204359)) (node (lf 3837138962656239321096) (lf 136353804124246) (lf 3837138962656239321096) (lf 3837138962656239321096)) (lf 1026930679425286276) (lf 130307766132933)) (node (node (lf 1319057) (lf 327685) (lf 1319057) (lf 1319057)) (lf 3557187603) (lf 129207314800843) (lf 59930565173291)) (node (node (lf 119307280507029) (lf 10201735192) (lf 119307280507029) (lf 119307280507029)) (lf 106115288719541) (lf 6107586579) (lf 1080995317913600174)) (node (node (lf 8191210140627843104918) (lf 12080283700) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4362592311) (lf 68725718605853) (lf 4722911483303528562744))) (node (node (node (lf 73735) (lf 3277079) (lf 73735) (lf 73735)) (node (lf 3288703013) (lf 138553901154406) (lf 3288703013) (lf 3288703013)) (lf 118211393167559) (lf 131407277777063)) (node (node (lf 46732801122323) (lf 14630469637) (lf 46732801122323) (lf 46732801122323)) (lf 4279896855820162596884) (lf 14832771277) (lf 68727060930637)) (node (node (lf 10404368998033204142098) (lf 14362484822) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 279256166205636650) (lf 4353827965996922093590) (lf 132507192107217)) (node (node (lf 2617548835) (lf 126456051843126) (lf 2617548835) (lf 2617548835)) (lf 864796144299327662) (lf 6376054863) (lf 1925307))) (node (node (node (lf 237573) (lf 3277117) (lf 237573) (lf 237573)) (lf 3288719399) (lf 3837319124235667931144) (lf 62129454243881)) (node (node (lf 30238650343447) (lf 10201653272) (lf 30238650343447) (lf 30238650343447)) (lf 4353710855362368028694) (lf 16040730831) (lf 139104396091597)) (node (node (lf 6241361941) (lf 98966247473176) (lf 6241361941) (lf 6241361941)) (lf 68723839311925) (lf 48934106505241) (lf 958515)) (node (node (lf 88255274378863047984037892) (lf 109964048269376) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 106115691389089) (lf 14966988961) (lf 139104127525053))) (node (node (node (lf 9961593105864873607174) (lf 3285391) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 8781505959783715651750) (lf 8560262142083443769540) (lf 136904835916005)) (node (node (lf 6715326495144419672198) (lf 14362402902) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 35737953558553) (lf 14027448521) (lf 61030076833871)) (node (node (lf 2080595991) (lf 12482723880) (lf 2080595991) (lf 2080595991)) (lf 106115557138589) (lf 136903761928345) (lf 7852564533)) (node (node (lf 88859811084653856798556166) (lf 131954818023496) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 13624713411) (lf 6913024067) (lf 70926889590897)))) (node (node (node (node (lf 1597587) (lf 3260685) (lf 1597587) (lf 1597587)) (node (lf 58827831861283) (lf 128657491050586) (lf 58827831861283) (lf 58827831861283)) (lf 43435608825923) (lf 129757943210180)) (node (node (lf 1543675923) (lf 12214255621) (lf 1543675923) (lf 1543675923)) (lf 3959840803) (lf 1053962173398212802) (lf 62129722712165)) (node (node (lf 119309428007061) (lf 12080783412) (lf 119309428007061) (lf 119309428007061)) (lf 136902151184567) (lf 51132995510293) (lf 62129856946257)) (node (node (lf 10625473221738958618640) (lf 126455917625396) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 4228341807) (lf 14832853197) (lf 4722911482203211497528))) (node (node (node (lf 1122439) (lf 3211553) (lf 1122439) (lf 1122439)) (node (lf 7315365933) (lf 136355548954736) (lf 7315365933) (lf 7315365933)) (lf 127007486173379) (lf 130857454854310)) (node (node (lf 46732801187861) (lf 15435874309) (lf 46732801187861) (lf 46732801187861)) (lf 103916265447573) (lf 15906611405) (lf 110016382146554406048989228)) (node (node (lf 102814874558611) (lf 15302008932) (lf 102814874558611) (lf 102814874558611)) (lf 12819341499) (lf 119311441649815) (lf 132507057856689)) (node (node (lf 11476967587) (lf 138550679928886) (lf 11476967587) (lf 11476967587)) (lf 1581121) (lf 14967070927) (lf 70926889558125))) (node (node (node (lf 1286289) (lf 3342663) (lf 1286289) (lf 1286289)) (lf 7449468967) (lf 119310502125765) (lf 66528037642341)) (node (node (lf 47832447049751) (lf 12080701492) (lf 47832447049751) (lf 47832447049751)) (lf 105015642742935) (lf 14966972615) (lf 9298240007368016167116)) (node (node (lf 14832345243) (lf 109961363914776) (lf 14832345243) (lf 14832345243)) (lf 68723570810909) (lf 66526426865689) (lf 811091)) (node (node (lf 125906229502117) (lf 125357211287616) (lf 125906229502117) (lf 125906229502117)) (lf 106115557105825) (lf 14564335777) (lf 70376663924830))) (node (node (node (lf 1302663) (lf 3187075) (lf 1302663) (lf 1302663)) (lf 62126769446953) (lf 8560262142083443769480) (lf 136904835915977)) (node (node (lf 7896026205551422750854) (lf 15301927012) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 66524279136281) (lf 132505178579145) (lf 7449927759)) (node (node (lf 6375596055) (lf 14362001448) (lf 6375596055) (lf 6375596055)) (lf 139100905971885) (lf 423388948615282762) (lf 8121147479)) (node (node (lf 127005875298467) (lf 14630469716) (lf 127005875298467) (lf 127005875298467)) (lf 46734143692867) (lf 106993846205060452603936802) (lf 14167680481138641338432)))) (node (node (node (node (lf 73733) (lf 3211535) (lf 73733) (lf 73733)) (node (lf 102816082649251) (lf 126459138850916) (lf 102816082649251) (lf 102816082649251)) (lf 56630151028807) (lf 1062977070777794724)) (node (node (lf 3025491222364862709779) (lf 12885426181) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 31339638579221) (lf 7315529805) (lf 68726792478821)) (node (node (lf 7969822190145161576596) (lf 12483436602) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 136901614280857) (lf 4280040988602572242964) (lf 70926084186161)) (node (node (lf 10805829785) (lf 138550545711156) (lf 10805829785) (lf 10805829785)) (lf 96111964126363120197550110) (lf 16980353181) (lf 16711876792))) (node (node (node (lf 40134926082057) (lf 3162407) (lf 40134926082057) (lf 40134926082057)) (lf 11879686309) (lf 8486430125394151096454) (lf 130857387475110)) (node (node (lf 99516339658901) (lf 16107044869) (lf 99516339658901) (lf 99516339658901)) (lf 103366442524820) (lf 6376005711) (lf 132507057873101)) (node (node (lf 837756402579759250) (lf 15704662122) (lf 837756402579759250) (lf 837756402579759250)) (lf 68723839311931) (lf 118761685827734) (lf 1085498367919587504)) (node (node (lf 29139809902627) (lf 117660227125306) (lf 29139809902627) (lf 29139809902627)) (lf 4722659250934311747632) (lf 122610245099727) (lf 68726792364093))) (node (node (node (lf 1679493) (lf 3277149) (lf 1679493) (lf 1679493)) (lf 12819243183) (lf 114912455614601) (lf 66527500738601)) (node (node (lf 100615582834835) (lf 12483354682) (lf 100615582834835) (lf 100615582834835)) (lf 855785096552431766) (lf 1712209) (lf 9298226494919463764140)) (node (node (lf 12684861589) (lf 125354526933016) (lf 12684861589) (lf 12684861589)) (lf 106115557187741) (lf 16711885015) (lf 8389599349)) (node (node (lf 1026919682631049348) (lf 136352327729216) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 869299194305118368) (lf 122060556337312) (lf 576525630872207422))) (node (node (node (lf 1695903) (lf 1105925) (lf 1695903) (lf 1695903)) (lf 132504104607919) (lf 113813212455107) (lf 136905372803273)) (node (node (lf 31338296188951) (lf 15704580202) (lf 31338296188951) (lf 31338296188951)) (lf 31339638497305) (lf 5839167571) (lf 132507192090831)) (node (node (lf 12819112095) (lf 15704342568) (lf 12819112095) (lf 12819112095)) (lf 9298023808194401697948) (lf 14832853195) (lf 974903)) (node (node (lf 1035927981061849222) (lf 16107044948) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 55530505183301) (lf 57731139018789) (lf 3219847))))) (node (node (node (node (node (lf 1204357) (lf 3350935) (lf 1204357) (lf 1204357)) (node (lf 26940786647049) (lf 126458199326806) (lf 26940786647049) (lf 26940786647049)) (lf 125907840311491) (lf 4280113054993776934948)) (node (node (lf 401425) (lf 1187973) (lf 401425) (lf 401425)) (lf 3691421747) (lf 129207314784459) (lf 1117024664621449416)) (node (node (lf 3246879176145877778440) (lf 16912449543) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 66524816023577) (lf 5839151171) (lf 131407411994799)) (node (node (lf 12819095703) (lf 102266661453876) (lf 12819095703) (lf 12819095703)) (lf 35738356244535) (lf 68725718605909) (lf 70926621024313))) (node (node (node (lf 1220741) (lf 3162391) (lf 1220741) (lf 1220741)) (node (lf 1053944578930204834) (lf 128658296356966) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 113812943986883) (lf 4353900032388126785574)) (node (node (lf 1220629) (lf 1089620) (lf 1220629) (lf 1220629)) (lf 2213861519564692815892) (lf 14832738507) (lf 68727060930661)) (node (node (lf 50031738724379) (lf 688145) (lf 50031738724379) (lf 50031738724379)) (lf 1116998273120780440) (lf 47834326425623) (lf 4722875450107657584688)) (node (node (lf 12953329817) (lf 117659958689846) (lf 12953329817) (lf 12953329817)) (lf 106115691372703) (lf 52232909938719) (lf 2072795))) (node (node (node (lf 237585) (lf 3211569) (lf 237585) (lf 237585)) (lf 15906349229) (lf 57729259987013) (lf 57731273498665)) (node (node (lf 1237015) (lf 16912523388) (lf 1237015) (lf 1237015)) (lf 4353710855362368127014) (lf 14027448523) (lf 139104396091621)) (node (node (lf 6241361947) (lf 16912449553) (lf 6241361947) (lf 6241361947)) (lf 68723570860061) (lf 66526426882133) (lf 974965)) (node (node (lf 55528894308389) (lf 131953878499386) (lf 55528894308389) (lf 55528894308389)) (lf 106115691421873) (lf 14967087265) (lf 16980484317))) (node (node (node (lf 253969) (lf 3228009) (lf 253969) (lf 253969)) (lf 12819226791) (lf 128107668906181) (lf 66527500509225)) (node (node (lf 100615985488019) (lf 688135) (lf 100615985488019) (lf 100615985488019)) (lf 31339772813337) (lf 114912858317001) (lf 7584211023)) (node (node (lf 2214846487) (lf 138548666662936) (lf 2214846487) (lf 2214846487)) (lf 139100906021037) (lf 16711885001) (lf 8389566549)) (node (node (lf 56628003282983) (lf 125357748158536) (lf 56628003282983) (lf 56628003282983)) (lf 6644342851) (lf 6778806339) (lf 8658034801)))) (node (node (node (node (lf 1335431) (lf 3178765) (lf 1335431) (lf 1335431)) (node (lf 3837174991453258285064) (lf 138552827412566) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 1026932878448541828) (lf 130307766132901)) (node (node (lf 1450129) (lf 1089576) (lf 1450129) (lf 1450129)) (lf 3959873587) (lf 981897982156300482) (lf 16040960235)) (node (node (lf 101715631349911) (lf 327697) (lf 101715631349911) (lf 101715631349911)) (lf 101717107974297) (lf 51133264076869) (lf 1076488969238724782)) (node (node (lf 1318945) (lf 117659824472116) (lf 1318945) (lf 1318945)) (lf 4362592303) (lf 68725718556749) (lf 4722911483303528431672))) (node (node (node (lf 188423) (lf 3195163) (lf 188423) (lf 188423)) (node (lf 7315267629) (lf 131957099724906) (lf 7315267629) (lf 7315267629)) (lf 127007486189767) (lf 128108608413863)) (node (node (lf 29139004497941) (lf 14630821978) (lf 29139004497941) (lf 29139004497941)) (lf 4279914870218672078868) (lf 15906513101) (lf 68727060930605)) (node (node (lf 87421711769747) (lf 14630469649) (lf 87421711769747) (lf 87421711769747)) (lf 279256166205636634) (lf 4353854987594686316566) (lf 132507192107185)) (node (node (lf 3422871587) (lf 128655075131446) (lf 3422871587) (lf 3422871587)) (lf 864796144299327646) (lf 6376054815) (lf 1794235))) (node (node (node (lf 368645) (lf 3277119) (lf 368645) (lf 368645)) (lf 4228259887) (lf 3837319128084159971336) (lf 66527500755017)) (node (node (lf 47830836387863) (lf 327687) (lf 47830836387863) (lf 47830836387863)) (lf 4353710854812276670486) (lf 13893198023) (lf 139104396091565)) (node (node (lf 10805813403) (lf 100065759117336) (lf 10805813403) (lf 10805813403)) (lf 68723839311917) (lf 66526426882073) (lf 974947)) (node (node (lf 99517413499043) (lf 12885590080) (lf 99517413499043) (lf 99517413499043)) (lf 106115691323553) (lf 14832836817) (lf 139104060407996))) (node (node (node (lf 1302673) (lf 3309935) (lf 1302673) (lf 1302673)) (lf 1450033) (lf 7969930299079227113608) (lf 128108608659657)) (node (node (lf 7895918115861830975622) (lf 14630469639) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 66524816023607) (lf 132505178595529) (lf 61030076833839)) (node (node (lf 4228112411) (lf 12885426216) (lf 4228112411) (lf 4228112411)) (lf 139101174472885) (lf 1117012018962432152) (lf 7852433461)) (node (node (lf 88859811120685952352403462) (lf 136352864600136) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 13624729795) (lf 6913024035) (lf 70926889590849)))) (node (node (node (node (lf 1597603) (lf 3293453) (lf 1597603) (lf 1597603)) (node (lf 10994736874783114616866) (lf 131956025983066) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 47833655337027) (lf 129757943210148)) (node (node (lf 1812111379) (lf 12214902838) (lf 1812111379) (lf 1812111379)) (lf 3959840787) (lf 1679437) (lf 68727060930667)) (node (node (lf 119309428072601) (lf 12214255633) (lf 119309428072601) (lf 119309428072601)) (lf 136901614297241) (lf 4280059004650550607940) (lf 70926084202545)) (node (node (lf 10625612834976808796176) (lf 128654940913716) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 4228341791) (lf 16980353243) (lf 136904835801273))) (node (node (node (lf 1237127) (lf 3277089) (lf 1237127) (lf 1237127)) (node (lf 11879686315) (lf 138554572243056) (lf 11879686315) (lf 11879686315)) (lf 127008023044291) (lf 1071984270166769830)) (node (node (lf 86321931657363) (lf 15436128358) (lf 86321931657363) (lf 86321931657363)) (lf 101716973625493) (lf 8707854109071898132676) (lf 110016824881924623227781164)) (node (node (lf 120407060603027) (lf 15435874321) (lf 120407060603027) (lf 120407060603027)) (lf 855787295844155546) (lf 122609976533143) (lf 132507057660081)) (node (node (lf 11476983971) (lf 105565599039546) (lf 11476983971) (lf 11476983971)) (lf 35738356260921) (lf 14967070879) (lf 70926889492573))) (node (node (node (lf 1417361) (lf 3178833) (lf 1417361) (lf 1417361)) (lf 7449600047) (lf 128106595147973) (lf 62129454227529)) (node (node (lf 84022336846697872777953286) (lf 12214255623) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 104465954168998) (lf 16040714439) (lf 9298240007368016167084)) (node (node (lf 10805813397) (lf 10201235480) (lf 10805813397) (lf 10805813397)) (lf 95507501207548606221221916) (lf 66526426767385) (lf 811059)) (node (node (lf 810742502000967812) (lf 126456722931776) (lf 810742502000967812) (lf 810742502000967812)) (lf 106115288670369) (lf 122060556402896) (lf 70376663924798))) (node (node (node (lf 1433735) (lf 3219847) (lf 1433735) (lf 1433735)) (lf 91882494649641645491191824) (lf 8560262142083443753096) (lf 136905372803301)) (node (node (lf 1253401) (lf 15435874311) (lf 1253401) (lf 1253401)) (lf 35737953542185) (lf 16174948557) (lf 7449927727)) (node (node (lf 6375858207) (lf 14630469672) (lf 6375858207) (lf 6375858207)) (lf 139100905971869) (lf 423388948615282714) (lf 8121147447)) (node (node (lf 127005875364007) (lf 15301640276) (lf 127005875364007) (lf 127005875364007)) (lf 55530236715075) (lf 1876069) (lf 3162371)))) (node (node (node (node (lf 172037) (lf 3244303) (lf 172037) (lf 172037)) (node (lf 129204361715875) (lf 128658162139236) (lf 129204361715875) (lf 129204361715875)) (lf 56630687899719) (lf 1892455)) (node (node (lf 10134659219) (lf 12885991488) (lf 10134659219) (lf 10134659219)) (lf 33538661834789) (lf 7315497029) (lf 59930565189709)) (node (node (lf 7969822186296669536392) (lf 12885426193) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136902151184537) (lf 4280059003001081724948) (lf 4722875450107926216784)) (node (node (lf 12953329823) (lf 102266795671606) (lf 12953329823) (lf 12953329823)) (lf 106115691405495) (lf 1135028616763637916) (lf 136904768684216))) (node (node (node (lf 79791760533807327459983364) (lf 3309863) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 12685025453) (lf 8486466154191170060422) (lf 1908841)) (node (node (lf 702645114753925252) (lf 16107217008) (lf 702645114753925252) (lf 702645114753925252)) (lf 101167217803412) (lf 7449747535) (lf 132507057873069)) (node (node (lf 981871590655615122) (lf 16107044881) (lf 981871590655615122) (lf 981871590655615122)) (lf 33539064504365) (lf 999917878962077846) (lf 8892402629997261095088)) (node (node (lf 55528088969251) (lf 119859250413626) (lf 55528088969251) (lf 55528088969251)) (lf 4722659250934311747616) (lf 122610245099679) (lf 576529479565672540))) (node (node (node (lf 1417373) (lf 3277151) (lf 1417373) (lf 1417373)) (lf 16040468655) (lf 128107668906183) (lf 57731139051561)) (node (node (lf 118207768879251) (lf 12885426183) (lf 118207768879251) (lf 118207768879251)) (lf 104465886920854) (lf 62127843434569) (lf 1957999)) (node (node (lf 14832345237) (lf 126454038577176) (lf 14832345237) (lf 14832345237)) (lf 139101174472891) (lf 14564384921) (lf 8121131109)) (node (node (lf 1368103) (lf 138551351017536) (lf 1368103) (lf 1368103)) (lf 869299194305052832) (lf 122060287901856) (lf 64878568783934))) (node (node (node (lf 1695919) (lf 1089543) (lf 1695919) (lf 1695919)) (lf 132504104607917) (lf 120410416455883) (lf 1117024664621465828)) (node (node (lf 48930482233367) (lf 16107044871) (lf 48930482233367) (lf 48930482233367)) (lf 66524279119913) (lf 6107603027) (lf 132507192090799)) (node (node (lf 14966595743) (lf 16107044904) (lf 14966595743) (lf 14966595743)) (lf 9298023808194401632412) (lf 14967070875) (lf 7986798679)) (node (node (lf 26940786663461) (lf 16643981396) (lf 26940786663461) (lf 26940786663461)) (lf 55531042054213) (lf 59930162274341) (lf 3227907))))) (node (node (node (node (node (lf 1335429) (lf 3178761) (lf 1335429) (lf 1335429)) (node (lf 2066251531580122365960) (lf 128657222615126) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 125907840344261) (lf 4280131069392286416932)) (node (node (lf 663569) (lf 10200743941) (lf 663569) (lf 663569)) (lf 3959857203) (lf 120410416439491) (lf 1925227)) (node (node (lf 3246879176145877762056) (lf 16912539772) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 66524279021593) (lf 5839151123) (lf 1080995317913796814)) (node (node (lf 14966579351) (lf 105565196386356) (lf 14966579351) (lf 14966579351)) (lf 4362592315) (lf 51133398294557) (lf 70926620893241))) (node (node (node (lf 1351813) (lf 3211543) (lf 1351813) (lf 1351813)) (node (lf 1053944579064422562) (lf 131956831289446) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 118210990497987) (lf 4353927054535982366758)) (node (node (lf 29138736029715) (lf 14362001413) (lf 29138736029715) (lf 29138736029715)) (lf 4279914871868140961828) (lf 15906480331) (lf 62129722662989)) (node (node (lf 50031738740763) (lf 1187924) (lf 50031738740763) (lf 50031738740763)) (lf 1116998273120764056) (lf 4353854988144777773126) (lf 4722875449008145956912)) (node (node (lf 7084274890716363292816) (lf 119858981978166) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 105015911309487) (lf 6376087631) (lf 2072763))) (node (node (node (lf 368657) (lf 3260721) (lf 368657) (lf 368657)) (lf 8707709976289488486564) (lf 48933703852103) (lf 66528037642343)) (node (node (lf 30238247673875) (lf 1187975) (lf 30238247673875) (lf 30238247673875)) (lf 4353710855362368126998) (lf 14027448519) (lf 132507057823949)) (node (node (lf 2214830101) (lf 16912621692) (lf 2214830101) (lf 2214830101)) (lf 35738221977645) (lf 48934106603545) (lf 958563)) (node (node (lf 55528894341157) (lf 136351925076026) (lf 55528894341157) (lf 55528894341157)) (lf 106115691421857) (lf 14967054545) (lf 16980484285))) (node (node (node (lf 385041) (lf 3309933) (lf 385041) (lf 385041)) (lf 16040452263) (lf 128106595131529) (lf 108807751488355205487820872)) (node (node (lf 118209782145171) (lf 1106004) (lf 118209782145171) (lf 118209782145171)) (lf 66524279136309) (lf 14027448525) (lf 7584210991)) (node (node (lf 4228128799) (lf 12080021544) (lf 4228128799) (lf 4228128799)) (lf 139100906021021) (lf 14564270233) (lf 8389566517)) (node (node (lf 56628540153895) (lf 126457259802696) (lf 56628540153895) (lf 56628540153895)) (lf 6644359235) (lf 6778806307) (lf 8658034753)))) (node (node (node (node (lf 1597575) (lf 3195149) (lf 1597575) (lf 1597575)) (node (lf 3837174995301750325256) (lf 125358956118106) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 1026932878649892996) (lf 128108474179749)) (node (node (lf 1712273) (lf 12080021509) (lf 1712273) (lf 1712273)) (lf 3691405347) (lf 1053955576194228418) (lf 1071986469458493610)) (node (node (lf 119307817394327) (lf 1187880) (lf 119307817394327) (lf 119307817394327)) (lf 136901614297269) (lf 51133264076821) (lf 1974385)) (node (node (lf 35736342749209) (lf 119858847760436) (lf 35736342749209) (lf 35736342749209)) (lf 4362592287) (lf 68725718556701) (lf 4464643554372395663416))) (node (node (node (lf 319495) (lf 3277083) (lf 319495) (lf 319495)) (node (lf 4094009381) (lf 136355146301546) (lf 4094009381) (lf 4094009381)) (lf 127008023060679) (lf 131407143297191)) (node (node (lf 46731190542357) (lf 15301640197) (lf 46731190542357) (lf 46731190542357)) (lf 4279914871868140847124) (lf 14832738501) (lf 68726792429645)) (node (node (lf 102815008792731) (lf 14630920282) (lf 102815008792731) (lf 102815008792731)) (lf 270248416591036442) (lf 122610110881991) (lf 132507192074449)) (node (node (lf 3615787041520735256611) (lf 131953610063926) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 864796144299262110) (lf 12913148743045081579550) (lf 138554170359994))) (node (node (node (lf 368669) (lf 3350935) (lf 368669) (lf 368669)) (lf 7449485359) (lf 3837319128084159954952) (lf 66527500754985)) (node (node (lf 47832447000599) (lf 1105960) (lf 47832447000599) (lf 47832447000599)) (lf 105015777091735) (lf 14966972619) (lf 139104127590605)) (node (node (lf 10537361557) (lf 102264782405656) (lf 10537361557) (lf 10537361557)) (lf 68723839311901) (lf 66526426865737) (lf 974931)) (node (node (lf 125905692565667) (lf 117660629778496) (lf 125905692565667) (lf 125905692565667)) (lf 106115557171377) (lf 14832836769) (lf 8657952863))) (node (node (node (lf 1433745) (lf 3342703) (lf 1433745) (lf 1433745)) (lf 35737416622121) (lf 8560226109437932765320) (lf 136905372803303)) (node (node (lf 7896026202252887867526) (lf 14630838362) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 31339772715033) (lf 16174948559) (lf 7449960527)) (node (node (lf 6375596059) (lf 13422362664) (lf 6375596059) (lf 6375596059)) (lf 139101174472877) (lf 1794139) (lf 991351)) (node (node (lf 100617059360931) (lf 138551887888456) (lf 100617059360931) (lf 100617059360931)) (lf 111063963566275) (lf 7181459523) (lf 70926889525313)))) (node (node (node (node (lf 873787397950718084) (lf 3326221) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 102816082665643) (lf 136354072559706) (lf 102816082665643) (lf 102816082665643)) (lf 56629748359235) (lf 127558718357668)) (node (node (lf 3422724115) (lf 12482723845) (lf 3422724115) (lf 3422724115)) (lf 1482805) (lf 5436448837) (lf 62129722712141)) (node (node (lf 6789122479188201341064) (lf 12215001142) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 106115288703129) (lf 3394597273064513765396) (lf 62129856716849)) (node (node (lf 88521357631641) (lf 131953475846196) (lf 88521357631641) (lf 88521357631641)) (lf 4228309039) (lf 14832853149) (lf 16712007896))) (node (node (node (lf 1368199) (lf 3178789) (lf 1368199) (lf 1368199)) (node (lf 11611234469) (lf 138555109113976) (lf 11611234469) (lf 11611234469)) (lf 127008023109831) (lf 127558852591782)) (node (node (lf 99516071190675) (lf 15704342533) (lf 99516071190675) (lf 99516071190675)) (lf 103915996881045) (lf 1695823) (lf 132507057873125)) (node (node (lf 102815008776339) (lf 15436226662) (lf 102815008776339) (lf 102815008776339)) (lf 1548349) (lf 122060287959238) (lf 132506789224625)) (node (node (lf 93469629776035) (lf 109963645616186) (lf 93469629776035) (lf 93469629776035)) (lf 35738356260913) (lf 14967038159) (lf 70926889492541))) (node (node (node (lf 1679505) (lf 3342673) (lf 1679505) (lf 1679505)) (lf 11879702699) (lf 110514274869385) (lf 62129454227497)) (node (node (lf 84023517438318590189256710) (lf 12214919222) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 104465954168982) (lf 16040845519) (lf 8855504637150434525356)) (node (node (lf 12684894365) (lf 117657945423896) (lf 12684894365) (lf 12684894365)) (lf 106115557187765) (lf 12691760790363645214744) (lf 679987)) (node (node (lf 1026915284114751620) (lf 128655746220096) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 7121298999747529801888) (lf 999920078052524192) (lf 70376663793726))) (node (node (node (lf 1695879) (lf 3178881) (lf 1695879) (lf 1695879)) (lf 106114751783085) (lf 58829979623499) (lf 132506789388489)) (node (node (lf 18143619768341) (lf 15436144742) (lf 18143619768341) (lf 18143619768341)) (lf 35737953542169) (lf 16174948553) (lf 110620845065368920025317422)) (node (node (lf 10805829787) (lf 15301640232) (lf 10805829787) (lf 10805829787)) (lf 7084401006900703232156) (lf 423388948615217178) (lf 974951)) (node (node (lf 819750800901554310) (lf 15435874388) (lf 819750800901554310) (lf 819750800901554310)) (lf 55531042021443) (lf 59930162520133) (lf 3187075)))) (node (node (node (node (lf 303109) (lf 3260687) (lf 303109) (lf 303109)) (node (lf 837765199746654370) (lf 131956697071716) (lf 837765199746654370) (lf 837765199746654370)) (lf 56630687883331) (lf 61029942616103)) (node (node (lf 10403094675) (lf 13422362629) (lf 10403094675) (lf 10403094675)) (lf 33538661834773) (lf 7315628109) (lf 59930565189677)) (node (node (lf 7969822190145161576584) (lf 12886089792) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 864792845495992472) (lf 4280059004650550493204) (lf 4722875450107926216752)) (node (node (lf 106113677893785) (lf 105565330604086) (lf 106113677893785) (lf 106113677893785)) (lf 106115691405487) (lf 1826911) (lf 136904768684216))) (node (node (node (lf 79791760605864921497911300) (lf 3195179) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 15906250925) (lf 8486466157489704943750) (lf 62129454243941)) (node (node (lf 810731505810817156) (lf 16643981317) (lf 810731505810817156) (lf 810731505810817156)) (lf 103366241058964) (lf 5302214727) (lf 139104127639781)) (node (node (lf 981886983952621714) (lf 16107315312) (lf 981886983952621714) (lf 981886983952621714)) (lf 33539064504349) (lf 122060220711062) (lf 1085498367919390896)) (node (node (lf 55528894275619) (lf 125356808634426) (lf 55528894275619) (lf 55528894275619)) (lf 4722659250934043246624) (lf 1004422578034032798) (lf 576529479565672508))) (node (node (node (lf 1679517) (lf 3318163) (lf 1679517) (lf 1679517)) (lf 11745452199) (lf 128106595147913) (lf 66528037642313)) (node (node (lf 100615985504407) (lf 12886007872) (lf 100615985504407) (lf 100615985504407)) (lf 1515577) (lf 62127843418185) (lf 62129856929895)) (node (node (lf 14832607389) (lf 128653061865496) (lf 14832607389) (lf 14832607389)) (lf 103916399665325) (lf 136903762043081) (lf 8121131093)) (node (node (lf 30239321546787) (lf 13422461000) (lf 30239321546787) (lf 30239321546787)) (lf 869299194036617376) (lf 120960776274080) (lf 8658067577))) (node (node (node (lf 927837191354318982) (lf 139269) (lf 927837191354318982) (lf 927837191354318982)) (lf 864788446912544912) (lf 129206509478091) (lf 1080992019110461640)) (node (node (lf 48932092846103) (lf 16107233392) (lf 48932092846103) (lf 48932092846103)) (lf 66524279119897) (lf 5704933443) (lf 132507192058063)) (node (node (lf 10671579287) (lf 16643981352) (lf 10671579287) (lf 10671579287)) (lf 9298010295745849426076) (lf 999920078253801626) (lf 7986798647)) (node (node (lf 31338833174565) (lf 16912449620) (lf 31338833174565) (lf 31338833174565)) (lf 55531042086981) (lf 4280131071041755430980) (lf 3285391))))))
set_option maxRecDepth 524288 in
private def p2474027 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2bce37f863095cb1d843c54ae18c7a1e2a56cc6dd0fa52b5645b869b115d2b2e32d878a957f0e2c3ea4a898cc21e2a440c31b0f3521fe18d879890f3158c3ce484d87160b12423c77b07161f5a412c63d0cde19d455f439b80d60e6c40f886b10991ffe27384b4876f06340834001876e22fc565800081ff168c026c3870fad000600080ff15e5012e20e8620800303fc1db88bf009a1ffc42382ff009621fc00e801b000221e40838165104921ee17f8b04908f0bfc3b088468fff0edc45f82ff0ec22b82026c3b7117e2b2c1db88bf009a0c1c445404d876e22fc026889310f6226c062888f15ba03fc00e801b0ffe1f7c4618107031a2a223ffc3b70ffe22fa412c0d9032a2094439883090f70edc45f8acb076e22fc18280ff108f1dbc56a47ff81fe12f63b7878c81f712ec25e404d876e22fc56580ff076e22fc0658b0b05e6229c07a888110f60134025887f003a006c00c8107168e1f9445d8195106a1ffc423888b00822b944598b4b15b2078c13a80fa969718f4332889f0ab213dc5a4c42f08e52d1e1db88bf05e603fc57d4b0b95960bcc3ba8ad4960f0d5c15c4ae583ce2b9257dc7750f1921861798b0a90472184402c06b100a208a57ac287159d0ede1db80cf1126031407f80f511462bec447876d15e92bee57d88c30eca2bca54ec76715392bde1c187d6876f229c57b83b6957f22cc55f88ae95ef156c571c2df0f350ede453855b076e226c590888f1542224c1428b0715ed0ede06280ff114e2b8c1c1838b11262c8c1db4ae391461e6c3cb8ae30e8a1d2c3b68769111e22bc187866b1126222c53a88b296630fa421d43b785ba0edc4474b198eee2c6258ec30f0f3903fe59880ff16392d1636380629687193c3c54b3d8ede1f5a58cc6f30fa503fe45385411632226c55080ff11252a86189879a81ff150407f8aa115ed2cbe37187d2963303fc58c88930a822cbc59e43b783ba222c00f801d0036081c1db82a496330e2c58c4b418fc61f5a58cc5410f2e2c643f488bb0cf62cf258cc77b0a822c6459ecb3d113d2cfe1a583bc967b15444514abf8042007c55f4b3b8d961d0a59cc6c70e852c6e3658b1a966f1b8c59ac5e10c41182620e85e10c49180e30187470c112cce1ce82d695f72bbc57d8af29663033c44985410a9a152c07f88bf113e2cbe00f801b0f361e5c189863d0cf6222c44d88bb165b09cc1084b2b89aa1d02594c42f0c612c9e132807e964b169c37787dc96470c3c3cd44bd897a1f4a590c3190f352c7e2cf87d295c72b8c4558b0f8b6214e2550cb0f154222fa58ecb0f117d2c1e00f801d0f361e5c18c888f1116079c459866b160d2c6e366806295ef007c00d87970c7a2bda58cc7970cf619cc45d88b3162f1b8c3ea4b158cf61e5a589c42f0a7918a6374862896230a341624aa19146154444f81dd154222cc0f3888a961f154c4514b0d8eea1fb45844b0b8eea2c2228fc7d709861f5228bc5170e92147a584c75b0f1920b643a882c960f22bc3b582aa960b1d843c64b038cde07e2544c88110f60e8c1d2807f00320db418583e105720b6411d81b103ae0a040fc86c509de19a4544873896031b943e94aff86da0c2c1ed4afd8ee61e3257dc87b00322a9c18782650f32228c3b488af0cd607e400881b105720af41ba80bc95f3168c3eb4af7841a222a57ac021003a2bc2579c021003a228c578c4fb0a352bbe18782d695db0cec3e04aeb8da2018a574c1b304412b9e21a853e95cb193c56c4ae3804200745554ae1803e007414282aa95bf167c29c4add86160b5a56dc4f70bb92b6600f801b04192b5e2de853e95ab1f9c3c64ad38b3e1f72568c36f00c52b3e00f801d05552b363f3879095971d7c4514ac98822112a563c7e50f212b163ae878e95871d743024ac18836188255fc5e10c092af61898798855f1db415542a5854a1d2c1574abb8cd61e5a55ac4210a4e130c3104ab38822149a07dc8b303ba03ec06788a7156618f455a8ab7117d2ae618c8798956f156c3cb4ab58c7a199444f842f0c6d2ace00f801b04212146438885095631d7c3c74aaf8efa140c2d084210a4d2ab61858aa8955713f428d4aa986da0f82553c30f05b12a962ad8aa38cde1e5a550c42f0ce618da54fc7610f1d2a761438341054d2a6e3ef878a95330a1417182aa952f1da41fe8604952b17843004a938ad21e6a548c4fd0eb12a3e30b861509621b240314a8d8c2e18542588408950713545414a8b8ebe1e22544c2690dfe01fa543c7df150b1dbc3ea4a8384d201fa540c76706961f8c3df4a7f83ce188a53ec6930bfd295e52b800294f70bb43c54a79819e0b1a53bc2df14eb079c1624a73819e14a2538c5430a2929be0ea861894d3000c0e38a689037206c407c0510ff71fec4074a6d8dbe188a3fac7f5000529ae0018a6980a21fd4439880c94cf194c3004a658c8e1e22531c77b14c30e443ea4a5f8d4a29761a587be94b710bc29b4a598efa188252bc06b0ff221d440d4a55903601aa3c9c28d0eb11e463c987450f21294e071853a94a3191c527c7710f1529363ae86530f15292e3af878c94931d7c4e64a4785f2267a522ca41133e290e181896894830bc4176896c947f28f44cf82f9130528f617382ed130d28ee51d8a21145218fc5194a3b9476286c3238a1e947719043298a2694731e243ae875f13e9) (q (ReplayFast.packedGroup 6 0x3026604891f0fd230440e289131646211c48b4c1187fa180a604c3fd0632244c601c1c50c052efe4938c0117c216c449784fd1812244c2e08c03123e304448b82e7050a1dbc3af8bbf0a9e248c609878b0fca24fc60a86710cee24dc4998c178bc21d6260ac08f011a0224038806f08e61d0c3a0842f0d721c32609c08f011218f4239842f126e193c4874bbf8ede023c046878f0f1a18f43f2893f0e861b145df893298231d7c2c08c111216154c5c84c1181160224607c0e3181b0c4408f4c0b8ebe301a601c76f17c216c4497892709fa17042c087e705f2300a604c76f1802167c3e487a71236302448f87e700993026046808b00de01b455683b107b9301e2a9878e98071d7c601875f011e022c044878b0f1a18f42a7892308e611d429a83f102323016052851c8fef1d7c2a987f698071e342a9890a955b02340458aac98032f8402b80530b6216725c7c77d171d2ffe31e8b8c97fb0fc428a4be58efa2f8e27d8b8e97c31704493892b17ca250c5f1858117c2242c49585450ee61d7c038806d0b7e16544a387df0f1a2fee183890e97c315143af808b01122f825f2cbe50f352fce539891697cb2f8c49589270b3e1604045808905be2f944898bf31216046418a80a5122e243c1428797124e1db44958bf712662fe60e282aa97ef19e44918bf58a862f1a5f9cbe517be244a5f8c1c5054929ce3c08a7297cb13ec5918be50636245c48580cf0a8e14a25f7c63d0cd619d449b893f17db079c5f4c273041d2f8e0628927125613ec2cf8be3124e16042cf8be912261db44958bed1216151c5c94bed9226022c0448053110a2fb406d8315018204825f6c0c51256022c044806d118e245c0798781050a027409082df063a247c5f5c38b058d2fa6045808900da231c5f58be912862c8c078831b02412fa60628be912552fae062892b00da231c04e80f31646250c5f4c54509f61dcc2944be197c204625f3c0a501620aec4894be58ee61e044a1830f122d2f7e2a38bde97c7250c3b985450a512f860528bc697bf1db45c94bdd84e61c7a5edc3fd0a292f6636e873c97af1a6c3004b8d81f224ec2f186010d262e3449f4bd589f614525e7c6e10fa52f362f186930c012e3607c893b0bc6180449d808f011a01c40378691171a19bc5e74bcb8626245a5e4c3f10a352f1e27d8518978713ec3ac4bc183e618ea5dac1f30c6d2ea62df85da974f13f428c4a678eba299a5afc41d16071ba431040f9976a250c5e58b5f121e07144898541174e02942ad892b01f2242c2b5892712461da41dcc4fb040b0ff428d40f9923e243c5d380a50ab624ac0dc854100de231c029888501ea0c045e380c5019e0ae448b8337154e0b5c0ee83830f3218f410280f9041e09cc05e893f00222c0a102c301020e08141dc4ba783720af25afcbcb123e2f0c5da894305be2f24489830f0636245c4858b5f12360e1414682c7019e2f025afcbb512862f24489831b12160c3c48b890f0f2a0b7c0dc8bcd1256033c5e380a5057e2d7c1f88ba9174d2f1e2a0810300762f1a5afc93b171a178c2fa808d06c6251c5af8763127e195c2ff4bcd976a156c4a14bcb976a250c5e6831917952f365da89430f3224ec5da89431786243c0e289130bea0234045805700aa0f841ef836d128e1b6c5e6866f127e1b841c187e10fa92f4e0678bd1851a0b1a5e6cbb51286023c046807100de2f3449f8bcf8e1a1cfa5e6c5f50e1e159433f4bcb92262f260e2890e978f15944914bc5861e0ae25e1cbb512861de45e0c55b12552ee63ae87710c821e225dac541176a247c3b7875d177e2ee43c74bbf8cb6243a5dcc303121d2ed65da8bb9121d2ef61c1839107ba0d7448d4bbb8dd2188a5dcc75d011a022c0e2865b12260db45dc878f05be0f825dcc36d011a022c3ba8917176f0c2c1f04bb5928e243c3b7875d0cb61f7c3c44bb387ea10542254bb18f4a16fa5d7c69b0f7d2eb62f1869d07fe17fa5d5c66f0f312e36047808d0d221a4c5c64ba9924e13ec2a0808f01121e54187846f122e10443c0852a974f248c1fe8926974b1d742f186930ca617fa3fcc8750ff1206e40d806a974710442954ba1819e14aa5cfc0a902052e7605682a895e302c45784b9b8ee21e3a406c80d00a12e662cf85da972f0cdc3e04b9586821f025c9c4fb172302c428c47f7860a1e323fac7f70fe92e3e20e8526971b1d0c49f4b8b86961fb43e04b8985fa2a7a5c3c0b105512e1634d8b8097071a543de4b8187fa17fa436c06b0dee208442f886c96ff1fa41c387d896fb1d443a28b7b8162071417d82aa96f3178c5bbc69b0bfd0dee1f584a308190de61bd805d06f12ce627a8b3895a30dc45684b75895a12a43094b738e0207c43194af3886e2bca5b8c4b300c6166c36d4b6f895e10225b6c43516d618c429f87010dfe03a403f4b6b802a10d431886370e0207da5b4c55b14052d9e2b2855b13c12d96257840c96af2d5c5b2896f0cae27925b2c6630caa25da5b1c7010e812d86045808f1256156c2ee4b5f80aa015c04786db0e852d5e5ab8a1e96bb18f40138029114219745adc61711612d6617d803b020d2d5e4f5865d12f92d565aa89e70cba25e25aac6430c8a25ba22cc53908b214fa5a9c5670bb92d461b682ba969f10b43184b4d8b6e17525a5c74304ba1ce25a3c64d0f112c2e2db842b0a79) (ReplayFast.packedGroup 6 0x206640c806a9a2f1074619425384aa094c1624d15815a0d4c1544d1382960aa240ac05110be2052688c5a30a06149a687c6950f7d343639d84ad0e8133fe1428781019e33fa685c55b0f35342620885369a0f158c3cd4d0583460f723fcc7f900051fee02887fb1089340e2a6878e9a0306941ef4cff85ca0b2267ec0cf12a933ee37189f699f315ac3ce4cf78efe07a42f6862299eb12b42364cf38806184a678c59f0a6d2d1e2a48b4699df15243c44ced8d4a1efa675c5b70a6d33a624483ee99cf140c4f94ce589ee1d02671c4070c252d160ee80c505b51b563648b448da71b4c03086d499c317843bb86e30c45337e32b8bdc99bb0a341c8832c99b7298c3ea8cd9870e267a66bc77b0ef2269266ac99d0f0226ea669c779140933460f982dc875b017c02e86d687570eb403c83aa999f16b43eb4ccd8fca1e2a665c0cf0a9614aa664c439098e135439e4cc787522a0a662c3350f56098c1104cc38b32166c0314cc180be01841bb4cbf83120eba65ec2bd0572056c05e4cbb874a037c16b4cb98efe32de2f48758996b270c19d89d6951b2a34659c0290c2d32c62f08b80995f17a43114cad851a0e141624cab8ed21452654c28d194f1dfc53a4ca587fa328e01d844a99431dfc3104c9f8cea2ada64ec4fd17212c9e01b8b2699371dfc3ac4b158abe2c5264cc6750c35325e0588106992b0a1c142899c99271db43b589f49923061429f4c8f8bc2178c5124c8d8f021e4a645c1c50c012066439881899130a1c3ac4c8787d6123a642c5451515320e3ae878881ab01ac06a881f10d620aa63bc287054d30fe062852a80ab1df4293405380a6165402a4bff8cea2ae25b0c28514f101564a38b6100aa24dc3be80530b82023c0458581124e17742a08565124610745ff893f0c9231dc31085e9187d32063f78aec98ef1b7c61fc7a912752ffe49b877d09f610745ff8933011e023433a87430e821adc36e893b0bd21884328890e97ff1d945ed405580aa1ea40294b938eca310a02ac93b00aa18f4335866f0ce624cc49f89230bc61a4c4938b8d8ed22e0202ac0550f2d015e3b287bc80ab2f2c4a380550cd624cc3b18bfe80ab2f2c5c9805700aa2f2c36c893f128e01bc038870b0c622d8429088c700e21594493892308721d941f48613126619545c64b938f32251c2a08b610b0215a4493890b0eca2e4c61f89130fc60c6448f4a99838a2a625b0cc77128617045b04c798bc219146044c7792561dbc5e589470eb61f7c63b8c790f121704047808b0bba15644918c7f8cca243a63ec7df18f71d6c25e4c798b82150429c80e31216154c4934c77928e1f7c3ad876f0b82023c0458c770f1a15042ee4c77922e1704047808b05e6242c2ae85dc98eb0a1c639c339183131c60ee8626979716540294bbd811a022c1c18bbd17960f7a5dec08d01162ef259bc63f0eee2cda637c5550f1131b636e87d498d70e0c16a4c598cd618ca5f0c0a10a71014e02985c11553023c04585dc8f97197c2a78a8a80a724bc2e0805300ae1f2c4958b61128616742c08541124e1564491855d1216316427e8aa912662ab43b78be1127e1f943c64be18ede2ab4047808d0d8a2f843a14c698ede1e3a5fbc3870fa92aa62a08bda8f97150449785810a061f2c4a18565124e248c554893317cf1da45ed4aa98f96250c02b80530b3a15a448589270a8224bc5f387450eda244c554891f0a06168c5398917061e1e6433a866b127e24dc3f48b2e97cf1f2c4a1805700a616742b4890b124e24bc28185410b02168c5c9891317e6242c2c0830f0f322fdc3e48be69553023404583191551319e14382a88f9724bc2d187ca98cb19dc3a14c638bc6180240ec81d00d5318620e852a98b7197c3c447cb98b2150462d8afd18b21dcc2a087e50fce1f7c49f891f128e1f2c5f0c63d0f1d1f2e047808d01161d0c5f087cb0dba0f7462fc3830fb93176334861298b731642a0892f011a022c2c082df18b6249c556890b0ace248c62e87e7123e0f841b6891305fa243a62ec5030ee61454293844515152ab618282f305fe247c48b8aad1225316e02980570b3931663af892698af2e3c49b4c558a0614a2629c6e90fa531461c887d6989f06e43004b0d85da2c32626c3410f85312e3ad8c498a9a2bf2623c1c50419311601d820c987f023c0468c3e98871a943de4c4195ee0f7a61fc743187b1a443de4c3b873a246a61cc34b186f1d9c3e04c358dbe30ce2f4862098630ce41534c2f850a0a9a616c1e7041130ae2088c298206309e062853a98471dac0e28a94984307143b582a6981307143024c018ac622025f0c08f011a1d025dfc0b105551f662f08a7e8b8330045f089270b3e16042e085b1125e13f45df89430f361e5c60489370fb2244c610890f126e24cc2f0863d038a308c49f867b152e248a611c937126617843b687771846245c612c2850eb1308e37187770626247c3f487d298431db427e86790cea248c49f8c23122e0c546104c238eda13f45f7891f063a30864858c1f8162154428c4bef8fd2211a3ecc2df1646220459089171216247c48787d9126619e4491803b17dd1f661c584fd0ed21f6449f867b124630761fe8c1b8aa214523ecc6e30fd21f62604c7970c7a1e6c339866f0cd6248c49f890f1266302434987a3127530663b48c15838a0a9a609c2730775))) (q (q (ReplayFast.packedGroup 6 0xcf619e81c118ed38262b58d909c0f13fc2f787589c0b13ec2944e03850e0cfc700c0b3055137fe007800b006d20b601d820e903f20b440f8215065e02540954dfd8d6e37ee33486149bf3071463b4dc18fa6370433a866b1bef28d43718a2a9beb01344e64df38df218c26f8c6e114c537be3718a629bdb0a1c17d8bbe9bd719ac30b4de989fe14043fa4de78cba2a5a6b4c79b1b36379c18e8d689bcf31444cf4de593a619ac4ea4de381c6046a6f0c0b11291142e28587fc9bbf0bf45654ddd9afa1e2a6edc93511ea206a6ecc66513c9375e07185389bab07940f08a569ba719943c54dd18c2e184c12181d49b9f25fc6d68a329b9b0c446e5c0e305ad07b6108820f035607b26e4c1e71775371e4a6831d133d37164e583131341370e6af8a369b831f5c628838713662af44ee4dbf93f22f3c4fd4dbd8a360aac6ddc3f10372185a6dcc1f71b6f00540d88a8c9b6b13ec2934db38cea18526d8c39114e936be6cd89a49b5b09cc17a83ba9b5719ac33c89e69b530c743d04da785c629d26d2c391058d368e26a84389b4319ac3184d9f872a0e4c40d4d9d98a226ca6cdc79b06260c544a84d99862a1e6a6cbc0c505ad36560948a6a9b270bec63b4d918ce61e5a6c7c5e30eb124be497800f0016003441d4d8d9abe27f26c5c31d0f3536263bc89f09b0f1de45014d85862a1e62410c8211039360e0ee820e9b030ffc28a4d7f9afe0c0c17c89669aff25b417e89869afb35f417882fd130535f64b382e712d1357e17e878c92070ce44814cd999b2357a6bdc4c909a611ca6bcc38506760eea6bbcd7712d20c1c4a64d7785e60bc44a44d75935a1a6c4d44d738ede1e226b8c26304ce06da6b7c1f10c7535b633886309ad700e401a853a9ad331444a64d6789a610fa5ddc5e90eee2eea6b2cd5f19b231443bb89aa9ac70e1c1c8899e99b31f5c6288cd89ac331444d78bcf13592dde6478b769abf26d4423899c9abb178c2ff4d519aa228b434d8a1e9967009c6594c518ef631426adc027004a0af26acc18701d9355e32b86611441022604480429aab354c4b482eb1291354e18082e91299354634a86a51439353e4ac80cf134d353607382d69a97017c09d4d47807200dc31d45258a4a0b22479c1b311e532c60e28a9c968f26a418a895a958f0af415d824103ad241e339879c92070a1c17a8c1491ff0e1417483ba91f719e43ce48f78efe23ba479c23703a923be146838505d229d2475c1c31529239e3b48d4691c71dc45a348df8ed232c246dc647158d235e2a18be491a71fbc52f46298eee18a2467c75b1535005e45e8016919722a446d48c7914a235a462c89d11a522b644a88ce910b231446548759182231a439c8b910e921c6450887290d722444384865911221aa431c8b510c9217e4588862909f223442f483f9132213a41dc8ad107d01fe442883a8067008c01940438046010a020c0230081006e040801a807f020401f401b8056006a01fc02b007d003e007807e801b003403f400b801601fa00bc8ff002d236e475801691af239c00b48d391be005a467c8d7002d232e4838016918f240c00b487591f6005a439c8e3002d21c6469801690d7232c00b486591ee005a431c8f3002d217e4678016909f236c00b483f91de005a41dc8c7002d01d603a801680e701cc00b40398072005a01bc037002d00ce019801680ef01dc00b4035806a005a028c84f00a1000e427800280d7217c035480190be2002409c86b1025200e43588028ffb21c43fe483990e22192414c871107120864388828901721c4405481f90ea20fa40bc873107517ce43185f280d720840354813903e01aa028c81700a1204640880509007204c02840039006000a400c80100051ff63fe80029a931dfc3134d478bc62a42658c64319612db60078b6c96d7003c5b54ab58efa2ad2664c039199135163f58a4c98170bfc6054a5f8ec6297a68ac7671a2933363b78ccc99971e046654b8b8ece2e2a5d7c763175d18a62f4862895371dbc54d4ce18c7e3382663c039198d308e1888cba972b1d9c5ca4bad8c8a308a270c7691759035e01680d684eb021413a4195810606520c9c0830325072600f81c88397007c0e540d9805a03620f5c02f03d507b601781ec884700c4211403d810e138200dc01b0079138e04384e2807f006c01f4d4386322c1a598c03916612dbe0148b6e96cb00a45b2443f807210fa21cc039087110f601c843c887700e421d440b8052102a021c033008513e604784f8817f009405f40bd804a02f2060c02501810a06046828084ff023413f4283811a0a0a0d3c08b034d01060198040950700e454140eb806a03aa076c03501d903c601a80f081df00d407741f7806e07da079c03501e5102601484088187009406141db804e076a0fdc03703f507e601b81f8881b00a4206440f8052103a0ebc02703ad076601381d883ab009c0ea4c878946321a1bdc02906f52e8e16582c703ba1d5c5d186389a8301841c04d3f8ca61e2269ec4370c7534ee2ed85d5034a15b269cc9f11a6f10742d1850300a934d60d183e09a671cec26587429a630e0c3ea448b89161362697c3e90c6d34b6217855908d534ae0ee84110c6d34a62d187d29a4f1a443df4d258b4627ca691c14d07b5348620183ee9a3f140c4f84d1d89ea176a68dc6bb0d7a018a68cc43709b1) (ReplayFast.packedGroup 6 0x1e8c7658aa11daa3b8c2d385a90b463b9c3708a6311aa268444989150f36268c42e8e109dcf26b45038a63156e1b8c3358a249dc73b343708a631d6b1e944d34e199c32156c50485a30f4a285270ccaa1135e0b8c70c8a1f038a1e6c18e8961050e0aac05889fa9c332a844d7859f0f4628b43d28a150b461e5c504863d0cd614dc51384111b3b17a43748ca098df296c6378d9c9b8328d46d689dc9b3b3ad46d6889b123a23746ce85410ad2156c2b28951139a273c4e583e5807613ec05882fb050e1d6428d810305562e7419e83f907ca03240954d9d9d6a36b41948d9d1b3633626ceceb51b5a36744e9828705f607145df89cc9b7f17642ef84c909f136762fa87d70fa60e1c70c879698df296c6378dbf1b82288c6ce85410ad2156c2b2896513fe28341dc89ee9b3b2a846ce4dbf9dc63b9c3d18dbe9dd728744af8b7b13f1387e5508a1d135a387c0e282e3055602c44fc4ee9838a2f326dfcbcf1ac228744f48aa10a8215a42ad895f1b7e281c1dcc0b107713b9e3d18d611dc23b963358abc9dc715946c887a31dc31f4c5e786e314493b2e2b28e0e98df28d43d18a2d18de27ac7658a1f16ae07142f18a9713f53b2e3d18a2d18a6289c3358abd1ac131be2b28c51154226ba52dca5b130225f4637896d070e1f5437087a312f531be52d8ecb18dd3b7e2a7878898df25fc4be896f0cbe02246ee8edf12e6303c63789489dbf25fc4be896f0cbe33ba765ca5b13020a1c750859f1d9625cc3d289750ab21e8c4b8897b09fa14dc2178cb712f13b2e4c08ebb8b461e944ba4eb38b7216dc6ff4ea192fa1e8c6e74dd3814a146a6e7cbcf12f5296e52d8dcf14b6374c75080891d6639c44f68ecb1d7627f276eced91db729547338e9e9db30cf47018ec1101d3aee3d187a5145e285c2d485a70dc2282c75d8941120222fc76a8a631362303c4b1885d8aa20cf4701885c988f00ac0178c4711e13b5e04380850e493b561c98e9e95d71b3c5754ed39c4207144984ed192aa3b3e0d2831107b53b363d187a514253aee17d82e312c6303c4d84ea982ca0652554c6bf004e00a430c45c19552022c04785c10bbd374e51989eb05fa374a607c1a50aba303a52dca5b1d523a8252dc2871d76167c52d8e71146e3b2c50585590f461e944fe8a2f142e14dc27e842f196e28a2765c5a30f4a285a764c7a51401296e2cf8a3305fa3b1450485590f16193c52d8a269d8f0844106824b04e93b164fd85451abd3aee75d8ea11d6739c47594ec380a2215a760c3ff0d4e300a759ceb30fa53afe2f18a7c9d671b847594ebd97f2288275dca33146a1f5c45e893f07060e444d78ebb12c206942b3831107b60dbc5688cc309e2177a75dc2fd0f16357c3e9864f0cb6153436e8a27143e344c5044eb99bae267a42ec81314aa21742d784fd101e0fe475bc5830a29373e75b8eb11512276c1c38dce9d6f3ac45198dd313d53aae7588eb51d563abe1c38eae9d6b01344ec4ea99d523ac617e82f513b53aa67548eb10faa1b845448eb38f4628ba758c3871ce2276a757c33918253ab64e6890313e93aae54489da9d5328cc17e878b146627641c3863d0c9e289c6af8ea7141231b45944ea78a8a27ea752c0b10a353a8e2ac8a5a9b9f276c19c8dce9d4328dc7388a349d3f1b9c3ea4e9d86863a6e35687be9d3301344c34e978cd6185274ac1e716213a4e2f681e10c453a466bf878a9d1f10742244e8d89fa1452740c4151d013a2e5ca8571850e15c41964e8986823a1e1438e8281b3154406c48418ad623ea0b6c81510820d04143816c9d0b185430c867908113a0e17d8b86842b2c046cf416d953a05b410a4e818a0a149a197c01d003e0ab210ac32f0376085273fc6731651241e07282d6884715ac48343e787ce108a6d6c387067236b273ec6b70c2539ee33486c50c2939e651785e3144139de06282c681b300ec5ac8105014e036273acb4313a939ce0fa863a9ce30bf45444e6f83de0b5219fc287067d39b62a98d5e9a2719b4594433f867e344a5cec287067e2e72735c661199939a66eb89629ccf0e541c98a5491d71ac44754da5851a3692732c64f119d244e489800b001e00344354e63851a38c2730c5851729397e4ad89a9140627947148a1a9cbb1784322860482db05b404a4145850e0d045ca87bf093e0cf472d8145065934561438341172a1efc24f833d1a2a396e2c8880310b53966006884e9caf003443a4e558d4a2a52729c6751579394613e87429c9f1ba45144e4d8b022e52417c0e30239141e63b833d025706ec53540998a0e02642944095850e0cf41548803012a20bc095416f82de0cb2725c51f10322e542c6858f067a2032724c5631bad391e28080ab0a3139162d58b189c87366c4a64daf9c1636ba720c9970dc6264a71fc9950dc2265a71ec0af020d38ee1fe844a9c7319c45944e378bce17943fc4e359b4210d45464e33836a087a718c2c70fae2b7e0628ade9c5f202c0f0801b041938b62b58e0e9c57158c6cc4e2981c63892713ce2303e614fc2dd8dfe9c4b1584217853a9c4707cc21b8dfe9c430204042821090430b1c129882101ad387e5038e0b12bd38762af8d909c371b8c4ea4e1993a6379433a86e313b1385e50f86e1143938564eb86e113b1384e2f18a069c230c74189894c9c1f19e43cb4e0d83ba2eea705c31d1a0d)) (q (ReplayFast.packedGroup 6 0x1f34661827d07ba17445708742865f26cc4ee8ecf12c905be13e873e82db0bf41c3839107060cdc6af878b0c7a1994327892702da277c4fb80f50a9a13dc0208b4913e105b64aa89a31d9e27320a2c821012a25f40a287d70faa1b844bd8e4b0f5225d20a2c97d119a222c4868391070e25a44b681451542156c4b889731d1638620a2c38712da0e444b4897d12fe05b40a2859f072225a44be88cd111624340b782ff1292375c4b985ab1bc625c2196c65312ed05be0b7859f072225a4466888b121a378c2d589731bae252410ac55310f505be466888b121a0cfa0a2c5410f1a0bfc4a48567028905b64be8971119a24344458e18828b02244b78c0f0cbe33bc4b9409590420a1c2c8816d0a0e35a404a85690ab6051444382fb159d05161438341042a051417d88c912aa255c72685ad1b8105161438341042a34541a082871d0623244ab85ad10b502561a08287012a0bd4171832f1d56025417a82e31ce20bec0a2859f172a3a742c6858f101e05bc2d685ab1db505be7218daf1d72273a0a2c3410faa33b43718e66812b3abc0a28b950b1e2bd42c683410b0a0a1c0b780950659051657a81451d5f32c44988ead157624d2756c64b1cb71b8c76b4d698a0e05b41a082871ad215a42ad82151cb60bec4aa88c9110e39346f14e5b850e0d0410a8acf1a2a393472d4ea18162040a72dc341050e3a0c4648de29c9b16ac74189569a2b0a1c1a0821512aa27c42d18d149ad3141c6b48b7a9b5f36bc7214d69870e0e441a08b950f7e161434a8d69070e275c3d489d09ad3205455087a913592dee1c8838710cd20564e88aa1134d0cfe1a08b950f7e3a74355833f1029219e4e68aa11345205672d85a71b3d141e0b688fd117624f440a856912c227ec17d8506902b24f445d88fd0b3e27ec28382f505f627644b08571834a39342ec450786822e543df858d0b1e0cf440a88670a0e32c43594507850e381c15480ab0a0d05161a08b950ae205120b6cd690ad22dec3eb8287068208540b682fb1192221c70c895482db0a1c1a08215159e05b2733c9f5139a268c77289f6842b2424741892482db0d043df86ab1d3a2e5419f8215172a16140b6421591ca228c10a4b7b86820a1c5bd4d698fae399c7508dad05f635a2750c3911b5a3a84755c91d15422452750c3410f7e1aac5ca8e9d1b5a0e447508e71067e0852750c8931542226a738c8dd154223520b6c341172a1efc74e8695067e1aac1c9816c9ccf1f5c1c88387135e2a844ec4a6187b6096440fc23d05011646410881f14c239c445f8901128216447338ea105f6258c2ae8a0b13fa16b42d58dc1972a3a742c7858d1b81399e7388e671c953a867388e671282240445f8341050e0514741885b12c616b42ae8a0a9d1716ac6f14e679282240445f8341050e27f46f185ab1ccd39a674189628b2316445308e7105c626c417d89630b3e375c50585ad0b56250448088bf06822e543df8e9d0d5627f42c78dc1901e3b6a2c8c5911b82392e1a08e8a9b8329847388941120222fc1a08287028a05bc42dced51c9516465308e710b220bec4b18b951d3a0e444d88941120222fc2cf89fd1b8216ac6eb8a0a8b232984738833d072226c44a08901117e167c1a08287172a1efc19f86ab1006367c42d85a70b5616445058e831cd1387e2a08d5e94c328cc4fd8b9505fa0a1c1a082a90a1e357a40fc8211d5629842a0881f1c3d399e7418a0b0aba258a70fcd5f146529864108a61103f1f5c40f82fd1282240445f89fd1c331f4c3728de3972a3a746e0c58f0b1a367a40fc7d7103e2a2473089fc903f378c6e0881e9bc72a24480481f8fa61b945e78393072a2a740dd833d050e0d041548e67151227f4701881e9b832a244a04a6194663b1450489fb05fa0d0414382a91d0602944b081a514c231444d74a618622378a52dc2fd10471994467482194b6208c4c0897d1d4220842ad8ebb12e52086530896d0f4a2b8c4ba85a70b52168c4b8897306720e1c466890d050e0aa405880ab129238ac4b488210fa929863d18aa112f625a43708a6098df0bdc5c3485d89f625c2411ca5b18de208c6e0885d1c3e156c3d28e191b5a273a70fc85d0f4a2b8c70f85a70b523ad47568eaf050e2b3c48e88dd13a6195c76e4eb59d6a13f47578abb13aa0a1c3d18cb713ad3ad675789cc9c3f3abc4e84e198b4636b44e8485d850e276419c885d0ad22dee4b08e8313f521764ec87a5142a168c5048339050e240c50f8abb144e27ec74189611c5623dc4d74823904628d45bd885d1446071470c8a0d050e382c3cd896505be0aac05889fe9c3316ac2d68b7b10ba288c55089b307220b8c32b88c3128a24144ff8ed91d3e29525bdc8c3128a24142a085690ab615944b289ff07cb28341f289ee90bb2a8455d89b314560e4458b4823850e386441185690ab6159442e8b571c3e2da44ab8b7b13e1387e42e88230aca15a42a085a31c3e0bec3d289589c3f3b341438acf1dd223c4498895b13ea0f944f2485d9046156c3d1885d05863b8c6f88a0690bb1e8c411855b050e21744f889a51d92281c27e8abd0cd632dc502485d904615942d18ecd1d6a1b8455e863d0cd61e944f18d171421208e1438aa110ba3b9c7718a630dc21e8c70f45af904616ba773c9a90f46195c77489ac9dc7168c75a85a314c61b84766485d95c6) (ReplayFast.packedGroup 6 0x3862726c67b08e9392e20e8cca9c87107c2108a569c3f0dcc1ba80629c3310746fcc6510c49378e27d85471d49377e27b8472887f0fa421f4dc389ee177a6e0c34b054d36be32b8d5c9b371dac7744d8d869e06441e04d278c0234563aa82a699df05f40d34a69837e29a2221c5e10c7e1ddc37184430c41125e18782d488871f8437187770fa6130422180310faa33bc0ba863f0bc21a943b18ed70e3a206442a85ff0982125c01e44438dc618fc2f087e10d4a1d8c38e84430bfd33be1288ce0969b1db41a082a894db0c5c5834a5b82fe03aa282c2c704a20b2220ac505082a14aa197c34b05ee1d8c15282a7015a029c3aa82890c02181435786b107ea29aa0b6c5e914d90366306860f0969010e06c814502da010c19487b106f20e441c18e1f1182250c4d8832f12c6159c2ae81a5062202244fe83df047a09ec1bf815f02b6045c06f80db172a161450b886709de16cc69d4867801a003c01a432f86820a1c74189fc8087051419480d90f6205b41bc834107220e0c2e0832f10ce33bc02189b090cf0cbc0a2832901b21ec40b683790b820d041c883831352010e43380431a29219e433832f828a0ca406c87b102da0de42e0839107060cbc52d89b10086258a52dc32f065203643d8816d06f20e441c18b4d0112296c4d08d2712a535a60d281209a4f0c440d283df024208f40ad837e977b18f44674b4d86521ec46b483789613057c1bf432f81b20d041438e83065e27f2567c5a716310cbe19480d90f6205b41bc832f1abe141e2aa89de865f170407a8041068205145ca87bf0b021a44197416d81b20d04143816d0a0e3a0c1c383910706387c584450782da03641a0838707220e0c2838e89159e33bc584450782da0e1c1c883831a4e141c584cbbd13b5141e06c838707220e0c2838a5b169a272a283c0d9070e36346b1895105fa233c584864f0a8a141a6c6c0d91ad305142e084f706822e543df85810d22177c0d28041065d349e0b68e8901b133b6204861a82db33b40b64d1592c6256c677c2fd1bf133b62a08d8c96f71be4319416d870e273406c8341070e0e441c1816d10ce2b3c5bd8df890cf05142e080d901ea010443382fb1962288441189e490cf13dc17d8cb11442233c584863d0c9e15342398a1b085e280a0b6c391070605b44334bbd93623b3c4b14b7b85be0bf41ed81a512c52d364d08ecf12a5219e76889a2904313bc5a6481589a62cc23cfc5550a96282a197c5c109ee19dc23985df0e861ce430a84d5033a09ec13e800d03a905b60a282fb01b20d0454e81b902da0bec4fe89df0aaa2c220b6c6771a4e185206cc3870722051414380d902da26cc4ee89ff065e0cdc55085691d0625921f2c1c507fa3972197c16d072226cc1c389dd13fe0c4c4618945120a0e0c19783db031a1e7c2a0855b0aca0f923cfc0b106261e7c33d89ef040b15445ac416d870e0a1c102833702da20542b488211d062542410c569066e2ef44108e83111120862b28569066e2b443d188211d063bac4ad882b92a6178c0e28de6904319d43cc83cf167105b61c3839102da2dea102c38707220a1c43388150a8215a42ad85651042227448f8951139e272c05884fb105608144e9482b8d8a19d43e685cd19861d0c11d8614904315942ad85690a820e0c5de8821105622c444483b991520ee4450482b99da20ac3e64ced8f461e944108b1b03460f6c18989a9134e239c4d648218cea208240ac387050e20546b18d9b0f2e0bec058867517f2274a40acaa3070e0e441438aa113561e943d18815135a13f465b486790ce05b62ad89a3139a27c43d28abd0f4627cc33789f90b46314c4fb40d9828a05b42a080d91b860cdc1c38391050e387c46089431362276c568859909ea1b2c4fe8ced144207143d18a2f0bc63a0c4b185671bce27b2676c9fd0f4a1e8c50b8a2f1d06258c2b3855d1846282c69d85bf0b46135c62987390cd228a257ac0870102113c49048878b4e1f4a06cc5411b860e1c1c98391072a0e0c1438e1f13b603644fe482b8b9e0f7413e8cc2867f168c501416d870e0e4c1c8839507060514143816d067e23044a18a3713b6036419b8ad10b3213d42ef81a51cd103664d88ecf12c602c417d8ebd128623043d28a170f4628bc4d8894112021b1441087cd0cee19a466189ed145209f462983d907ba169c2d182df0622063440989631056036219fc38707220e0c194833f042a221c4a389b313ba2594021c1a506220f7c11e837f02be056c2ef812109ee010a443c2fd066e08546fc83870722221c2e089d31162256c1b78af5034a330c5a4c4f50bbd221e2e082fd042a0e1c1c883290d8a221c2cc815f15ea0ddc1208dfb1ce92bd65688023004a22544448ae1834a0c44090488785fa08541c388870b821e2c31e8cb315a213d459c83d30bbd2b3e4e989a91d9e256a443cd6312a2357c3c5854f0a8a193c4e585078a0e273a19fc38707220e0c19f8e6d065d216e1f48408867f377c2e0833e90431b143e68cb3198609f41ee85d10e85164613e83dc867f0bf41c88d5f0f16153c2a285530c7a193c72f838707061b14659833f1ac6272c4e789510a0f38a44ea416d93fa0bf41c38391070605140b68df913fe249c45289a3139a27d436287a3067e0dbc5688cc309ea177c2ea83d107a60b5459c873f0c56099c26b870c867f)))) (q (q (q (ReplayFast.packedGroup 6 0x39dc2cf850f113a3b1642388949cef143c44e889507161dec7948889000a002400383211196157414282e11cee14e25f5c7e70a9e1e32190c009000e00147948889064215a476288851e52222444a850f113a1f8c1c5834b05c200940118beb1e1204627adc7e31eb3161461c4ec58a1e227444a838b0012001c0028f2911120c842b4884f0f020a141708f170012001c00287971d8a1e8c4394f5586961f8c1dd4321914a22543c08f291112143c44e82e10012001c00288750a8a0c842b38b5b153d04ae0e0812a9c031db41a48e0096b7228401480270c7a19645ad42018402223220cc5ab0832149a190c2970a1e3ca4444852106423d527abc6e10fa92fae44a8781050a143c44e82e1018a2faa7aac0250046001408e812102f203ca7a9c3f70ff93d463eb851f0b5d3d363f3889c9e870d2c3b38b869e532254142850f113a0b8457d876d01620aa4287889d0012001c002834b067222143d3883e90f719ec43d4a99863e1e6a287c009000e00142878a991dcf1e9c4424ebd81620aba54cc007000a00244638ebd11822a642a08ee71152151c7944ee7801200140038f4310e2150401480231e9222c47a6847110f610bc7734f4d8012001c002867b0ce63b9a7a4c679156d3d0e2a085511e533ca44444a99800e001400480270a1e3af44608d4310d6225454c88b11e86219417280b11e9222847a6859f109e00ec08180c5019e232c7a7c55b0a713d3601480270c2e002400380050ef619d4335801710c63d2e3f08b2e99ff079c67f4f498052009c33c86169e873af47a288c095333af44608a991e853d162b48f289e7319ec3d04a99912a001c0028009004e143c75e88c11a8621ac54c884e9e0f1d9c3df4a9981621d9c54c4ebd8a1e00940138ebd11220d5c15f4ebd8a1e22540048007000a213c75e88b10f4e3c1c4424f258dde2062789c0fb00793c1e17388cf1dd300a4013863d0c2d3af6173877b0cb63af432d82e70ec21dec3c54ebd8fca22f454f88a50aa622240d28ebc82e71dec1cc82c702e61f5a74dc3511d35032e3bd839901960b1a43dc029004613dc2ac84748bf71d8428d82ab0bf62a7a287c8951132143c783887a9d7b00a401280230012001c00285410a8a153c08c8ee9119521ee43d88890012001c00288751d7a2212774c87109ee3c4c2364ebd834a001c00280091e6a21ac1738391051a1dec0128023058e031479281190a82213c5ae8a9e90f700240038005118e00140038009110a21d41798f3510d60e44146877b004e02c4162887b1dd222c43628dfb1d7a218a43dc009000e001443a886b002e1f9443d4ee98ec23ba243dc5530ef621ea783c005000e002428788851e0e2252797c391051a39d2783c007000a002479a886b11320e44146877b1e8a3c1c003800500123cd443587a311721e5c76288631e5a213a794c31d1ad13bae0048007000a156c2b4856511523bac4324afb8012001c00288c68a1f226444a850f11222bec79488c095f7225428788911e5e1f7c3ad877b15f61e32757c58d0f792bee0128009000e001401382bd062e3ce4452450f851a002400380050ece0d047a28eaf10ea1f7c57d82a9172a002400380050a1e231a57dc7df0ece2bea757cf4507220a343bd8009000e00147578f078ab615a478388a89d5f3d143b3829707220a343bd8009000e0014757884f1e92005c3f080949e9300240038005109e0c744328f451e923d141468ab710953d2633a8cb111613abe1a08009000e00143d08f491d5e231a7a4c767052e00240038005002e1f840a24d69804a008c6b44f478ad235a21e1c2bd07860afa7a2c2e705ca23047a1c8031111212e53c88a890070c7454943559006212c1aa4f418c7a00a4013865316b53cfe2a288c69b37195c6cd4f3d81622d32794c025004e3ca279dc75b0f153ce62a988649e6f1dfc1788a889e5b1dfc0f38f2d05893cd601280271e670db415f4f318a9e2292797c2df05ce3caa796c2df05c63cae6ad88909e530c6415e44478e3a1e2422386209e4f09741404f25804a008c0d2856702313c8e3af8bc682930efc0a483ba9e43158429c4b018b562c0278fc553118d3c76452875f0f153c6e1cb825315093c664278f1794ea218a07ec18d018a0094011854101fa04644444f158cb61e3a789c5350bb93c4637c8e389e1f196c4464f0d85fa2232785c76115953c260c683bc9e0f29e44324f0585de32a2781c55b16413c061748c129dff18c477ec6370e0207da77dc2730fde35e2718c77b1c613be62f285e70fe90abe0e282ae9def079c3bf86229deb156c5504ef38012001c002866f10c631e44274ef184e61b8c38f482f804a008c4174ee79dce005a771cee310c93bbe1a582a89ddb0d2c60a4eeb91420ff46f14ee98012001c0028bf9109d3abe33a8eaf116123fe13988fe9dcf110c4314ee385f6223276ec0b11db71db41544ed9883a17a47344ed189f63b3e2a38a729d93168c5394ec58012001c002863d0cd619bc45880171b36213a75ec1e7109d3aee3b687589d73178452cc41d14b13ad635280169d5f002400380051832213a755c3ff07ee29aa745c2eb1ce93a264548e758f0229e2738c3730f9a090c15c4e6d8eb60c1c57e4e698dbe2962631c1c718c5399e36186c100c51b6e02f805d0db529763b38a5c9cbf1df42954e198efa) (ReplayFast.packedGroup 6 0xee445c8027116203f40e28f67062a219445280b1054a0d2c7734019804e22c44418019093a0fdc43e880c9ecf009c4588009000e00145dc4f65804e22c41dc80fd0012001c002831317732ee443a4f6381d20b727a0c353015a0a92798c5651e713c7612c83de9e1f140c7874eeb801200140038d5b10d6229401388b10ed63bac3cd42af838a0abc3aa8a9699330fd42f2860490fb21f400c828b05121fd21dcc007000a00241dc8c9910e93c3e2d185289dd313bc39c40fb81f6138a734c41708950ee601388b1114a1da40048007000a356c435879b0ad215942ad83b910c932ce1c7881a993322e401388b11e1e1e4245cc009000e001445c88c696b703f42b1882e9173001c002800905be356c43588b91553227417a888c917322e44608f4505be001c00280091ab63b8c43548b9911a009c458865b112b1dbc545416989f614aa0b3c16702d21f5a416c3410f7d1e3618880e31665143e071855d161d01662a28afc804f00a40048007000a009c02c882d10ea22e444287eb117a143c0048007000a20b443a8059117222143f688c5109e1e3477488950eb62e6c43148b98012001c002882d10ea016401480270fca22f43628618905b016407e8009000e0014416801711720c4c3f4889c917300240038005105a005c659886316b62aa445c85e90f321e6c31e86791142156c7344b5b8012001c002882d002e01643f08884905b00a40138f1c80b300a40138b5b1182016441688bd0d8a3262416cb5b118220b43cc8027005220b430d869100b22aa445c8009000a001c5ad88c11966218c36f80fd0626213c796889c905b2d6c4608cb300b22aa445c8009000a001c43186df01fa00a4013863d109e20b4189889d04e61c7c3488618905b001c5ad88c1196620b46f5800501fa0b640c2879b0ab615a40764deb84ca07e2659c029004e37aa416ccb3113a016455488b90052009c416861b0d220024002800710c61b7c4278f2d84e6192c38f482d80120014003886319662d6c4608679105a213a734c8a9083a39a2416c89d000e00140048b5d10d60bd4450863d01fa20b416a82dd062a0314432803b114a1544750482d800e00140048b5d10d60bd413980fd03ba3cb418a882c9e5b03f416b80c50f36150479688a9083a397c27d88a49e5b001c002800916ba21ac17a80fd1c5620b64168864996703f45ad88c1000e001418982d505ae1e6c3cc866b03f201e412c83df021e156c0764059800e00140048b5b11822d744358029004e22143b38f2d196619ac42788630eee025441f80590c313cb60028007001222145ad88c116ba21ac07e8029004e394c64c889d1e3f1a445404f1d8cea185a78bc26703f12d7607e8025004e016e18782bc80b3016402d87ab0f4e1b625adcb5b116a009c01486170cda22840048007000a213c7748b5c97670c440d283d696bb1e34798879096b700240038005109e1e3477487711e3922560048007000a225479f88a8912b150407e88a50aa62224188882e909714c46ac478d85be0bf479543219e3e2192125c251049506ae0d681ab054d092e12583ba81fb22340048005000e1e344588b5d10ea03f42a08f631dd20c843c8450f8cd2185a190c009000e00145ae8875064222443c688b1176622f478b850f113a225401387ed110a3d9436288991bf60a34796478d912a0024003800516ba21d43ba80fd0a823d8c3ae878d1112159c5ad878e8f1b2254002800700122d7443a878d0eba1dd407e85411ec6212c4508ec58cb21e3a425cb5d064222442878895000a001c0048875113a1fb44428f6511320a3478b877501fa3d8c2ac884a8f1b0024003800516ba21d43ae88950eea03f42a08f630f1912e625c84e29d130fcc5354bb38012001c0028b5d10ea143c44e87f101fa15047b18f410f212d760048005000e0c844488025004e0af418d8865057e3d8c287889d112a0e2c5ae888506c622641468f671d112d760048005000e03f47b68ec50a1e227444a838b0ef600240028007064222440128027057a0c6c432884f01fa1e542a08f63110621f40148019019e16ac2d6856511422d7401d861711620b2c16381df03c60a4440e8bb30ff93b16287889d0fc63b127b6c55b11953dae27d8e4a9ed3033c1654ba38f022e8a7b3c55b01fb03f43bd889481fb0c84448850f113a22540048007000a03f4146883f1eca22143f183211122009401382bf066e22540028007001203f4146883f1eca22143a587c10642224444a8005000e002407e828d107e3d9444288a50b0a20ec0048005000e225414687ad107d3d96012802706c60afa07ec0fd1e2f2254287838b113903f67b180fd00120014003850f113a3c5c3f480169e5b3cb44314f179eca23047b18009000a001c427889515463c5a7b2cf6301fa143c7a64f638642224416f8d5a9ec31d7c4634f5d8eca08062c287c081fb225416280fd1eba230207ec895058e0b1419088910a1e22740128027057e0cdc1de83bb01fa08043c84f5f89fa161428c4f5d86422244287889d112a00940048007000a009c15f8337109e0eec0f38273116a2a8c45e4f29883a079c3718d4883830d1c0e082a69e330d1c1538f0984560eea73bc4c10c410c860028009000e0c844658f291112143c44e889507161dec2ae828505c239dc3f387e9118222f45518f189cef)) (q (ReplayFast.packedGroup 6 0x35ac66185b90bae05e429e4d6b8dfe16dc26c46398e0218e412c873c9ad3356c48b8671085e156427b8d2d1a8e2d926adc9170ce210bc2ac84f708e6344c5798701198616e429e80e10081351e00a86310a6e18dc3808aa89a37153c54f4b5b96b61812475c76311d5345613e83d89987245c006800b001e22b265ec7df0fce2772359c05110d21aca654c18501d53296485800d001e002c4324b71850a0b841624b5d830a03b25adc7471a292c6e4c48b8f13192bee5758781058a0b1c0f380cf12b92bae5028ca913752b462328b6e800b001470f4aa9800a3aca433c00510cd2a3e0028aea94df00147334a6b800a388a534c0051bfd293e0028e2680eb001403a4073800a01ca01ac005006901de0028076806f001401b4903800a35aa01cc005007123060028d468dab001436a48bd800a330a45cc0051a3522d60028cbc916300145b848a9800a2c6a452c00515a122860028a8e913b00145374063800a018a435c6491db11dce251848c8773054409d41bd844e091a07ec237043d01fe00280fc804f0014013836d00ea06f403f83170502017411d80bd057d01fe0de836d0772001403f82b90476330a1dcc005037a009c03a8e71050106f60028037006a0ee416c8005037a01cc03a8772877300140de807300ea0c2c3b9432186da0f2c19041bd804e005c1b683d905be0c6443a884f0cc2009c00b88c70ebe3332013c00506da01d43d281bd077220ec18c831710ea219443586cd0f461f343d38581044e091c0e988c710be13f42a98027195521ae00281bd06160ee41b6807300ea01fc43587cd16361b143d381d707620afc43ec15507b921ae002807f19851dce3d383b0877306f418588ad063221d43d2836d04fa1e9c3ba883b107e0a341dc87a30d8a21cc42f88e7118d0ee6002807f0ee506f6002807f06da01cc01b803500ea06f413e83b90ee7330c3e643b98d8a075c15c41bd86da1e9c0de83d88643055415d41bd85b20ec207ec6dd0dc6351c431402987fe0fdc5344027800a217c01c803307e20ff443884f708da213c42f85591196231c2b288750ee61d7c2b388650a820c1c78a402389ee19c423740198a5613042944009838606f45354007837e0a241554005800e001400483b9003200a443a87e7118a3cd443580271162008c43186410eba0c8442782fd173500a643e80fd0012001c0028029118a22462b28aa0805321f400c87e9117a009633d8346804721f4448887d00321f9445e8671000e001400483b900321f9c4628f3510d621f401180290fca22f427b84750ace219417f802711621d74012877906423c5442748919772230243ec007000a0024463887d1141222616f878e90fb00640048007000a21f443a8f4d000e001400483b91e6a21ac427802711620024003800510fa21d432c80250ee60c845c4487d81fa21f4444888d8ad2366243ec007000a00245ae886b004e22c41fe802509f61da41908ea490f702c415743b9800e00140048019110a0ee43f1889c877300140038009110a006401388b101fa1f7c3f088c1117a0c4c7a288a51ab6213c432886b05f602c41578f3110e100960048007000a232c0038005001203f41dc801710f623042ad8aa1004a227243dc7e500310ee61dc888c905f03a416b43b98012001400383b9105e21d40048005000e008c07e88c5181e219418380271162196c3ae832118d120be0048005000e03f41dc88c506263baa1dcc0fd0032009c4588009000e00143f388c10ab621ec57d8b2311421e5c3b4886b07fa3bca190c01901fa002400380050a820c8444483b910ea21f4465882f06223d3243ec009000e00141dc8f3f10e90ee619088890a82366407e43218a8203f40048007000a22942a385510aa6232c43888c110f6009455088c4804b00240038005002e1fa400cc0fd0012001c00283b900322244012830f061a0c8443a40259e5600661dc854100320b7c01288891ad22aa2012c0251152002400380050a8e231a012cf0d11820b7c0048007000a2d6c77140198772150407e8029004a008c0048007000a2bec00c88750a9e154c2a288711112232c071811910fa22d4217853d0b9611b243ec027116200240038005003221d4427865b0ed6293a00cc88d077215043cd80271162071457d876b077203f40048007000a0c541898865113a15442a380b110e2232c48188630c8a006472e43b9804e22c407e8009000e001445c83b910fa222418a8ca490fb03f41dc88b9004e22c40048007000a21f4448830f194903fe3b980fe90fb0014004800710fa231a7b3c17f01d93d962d18bce9dcf1cac2ed487d804e22c41dc88b901fa0024003800510fa23141898ca590ea213c32d879090fb22e4058888d194a009c458876b10fa146a157c65d055d329601388b1038a1dac3ab82aa90fb009c45883b307720a5c07a832710fa22d40048007000a0ff44388bb98ce60d1a481c6730052008c217855f08e10d1e2b287968033009c4588347152a0a9400c82aa868f0d1c0e382a49133191420e8ca4869313dc726401986920062441c76b120521f60048007000a213c43e88991eca2274441802711621dac5dc4e69807639a2441c88311212ee60138903116121f60028009000e220c43e886a9107001400480070772009c45880fd061e2ee243ec009000e00144278f65113a) (ReplayFast.packedGroup 6 0x1884322863f12f93f3e20584b49f9b038429c4fcb8bc22f0a7e4c1dd12853f1e1728e749f8b014c006800f00162212238c47108e612a42064fc3830a2a0a7e0c26714d13efe074853894d3014c5344fbd96fa2582021c2970085007e3b1801e9eef0bec75e4daf8d2636ba72ac77718a51ae617586b897d71dbc5f54e358cd638d25bbc68716ed2d861728b6098c718fc72a4b038d3e318a384c77716051c1e383807d0e1134fe3b18f76803f1fac69f4009803e002207fc7e701fd00a600f80289c8700c47214b4d850e2d320a2c297028937560178dd49eff153c7bf46b98ef21ae244cc54711312fae3af8bea9f770a1c79e4d278ed6349a6f1c76d1bc53c2e17e8f0a9c6b344c71a4ddb9166376a7c6c7ef1f193dce3bc8f72909b1dec4264b618f022d827a1c2f71e8510663bc84189d371d9c74d4e558ec639520e0c2f503813b0632b8ec098c71dac6314e6d8a9a39b2741c76d1d052c0e2f48b0291d719144754b818bc62e02775c6e91dd53c8e2a28f2295f31de457c4fb98eca3d7a7dbc7791e1d01663af8058800f1dac0034fb58fc630e2723c76d1c8d380e3b68e029c67097c71940fd836603f252dc0a114b53ece029800d0016003c4314fb18d4a3ebe3f78aac9f5b0bd46584fab80a60034005800f11892d3e5a78fa89ecf02847b34fa980a6002c007800d11813e9e0c382dc964f014c5934a69801a29a27d2c31510813e0e1a582f71f053e8e1c88b109f4300440e888b49f3f1d9c1a58c2f85c230ba7cecd2f08113e6e1c581e716e13e660f385e91c313e5e0d886369abf1d846af4f9581c60c3416c4c29816200ec6144bbf8eda2efa7c9c8b51efa00447794f91802604ea7c7c0b105ca0aa27c6c33b11fd3e2e0dc8a9c905b1d9c4164f898eb61ef2292c52514e53e16335879c98ff06e46084c578366075a620c0a5058130ee00880c097a30e145e84bfb802206c445a4bf3802a10325e6c0cf05930a141644afd802a10e2565c6530eba2f32559c0ed1de5251e5598630887f393421f847292871784311493f85aa24de0d881d692670c0c491492b8d522032493c77b0bc2191453f49238eba2b2a48fc6e119bd014e029892692171d6c3c445c18cc603e634a8bdc811f168c5c7405381f2251c029808f0fbe17042b48942811f023c02980f9128e1d942e085690ace250c491876f1215246e3eb890f82e214a2485cc7f0f11023e2a085c0811b1d941a7808b8b1e1f02038c7650b1a0fe428a406d814a031408c405381f2251c03680530fbe250a029c06d0b8224ac27d890b0a8e03e44a3808f0116014c2b285db1246167c3f087e3127e247c4878c57011a023c3a0874309f6151c37c8f851ca62fca037c66b0f3101b62e0892b011e0234045877900da24fc03885db0b3e1f4c36e874100de243e495890b0a8e159433a866f124624cc4878899126d01c6029806f8b8224ac290856d128601b449f80f9128e1de448585470eca023404587f715fa1e2448f82df0c7a0f7c67283830dba2a12036c0f9128e24ac48585470eca01b45fd894280db1c3c07c894712561de44858765011e023404580530bb6167c48d891f00da0c64620406d8ef213ec2a38bf300e201bc0368913011a022c189814518760f7a48dc59f0ef214847c4804d12353e26038806d0f5a16fa7c3c2eb050a1ae27c1c0b105493dce06685ad0a513b160e882be97f72fec57e4c5b8cc62cb601d8301165929e61f88612925724ac53c8f73128529e64858a790aa603e463e894684031f7c1004aad86761efa53ccbfb121512ee25d84c30e3924ee3708bf68d730e2c53c40f98b8215047c186911f0e250c49d8aad1216159c49189270ebe2f2c49f86c50d7224cc07c83fd0cb2180a5e5c76f0fca316a49dcf8712861dbc2e08541127624cc7c4875d12561564762892292773e1c4a1876f1f06023c0458bcb0bb6167c36286bf127e24ec3f28bce9f13023c0458bcb0bb601c4036852117613e1e2e0855b011e022c5e585db00da01c45d84f8592660ff43b48691127603e42f186069f07023c0458bcb0bb6170403680711f06250c2ad8bb09f0701c4037806d17961f347c187e7123e0db4489808d011e1f9449f87430c7a1e94493876f011e022c5e585db0b8201b403885bf0aba15644858923155a346a7c1cbcb011e022c2ed85c10a8201b4038876f0f4a16fc2ae890b124e2ab45254f819062064a7bfc65919053df615e809d116908b611683ba9ef715245c740578d2a015a7bcc5850f793dde35285fe96ef1d8c5bb4b818ed219545c04d5b84e6356a7bac5a3125d3dce2ad85c09ee30ff42c28caa9edf1dc47b6c64d0f1d3d362cf8a7281e7048408f809d01e53d16348873c9e6b11cc21f847495d30e74185805d1e56053c0aa833507ae1eac12b8ae905713cae18582ba9e2b0cec4ce45258f021d5c2924f0d933a37244e14ef385b237ac16b4eeb8eee1f52771c15d16de3ace00980bc9c4f0af415c815b1c4d3a7e15c8e7186be0d840314e67857a0ae430a861702b612c4713c24500c5388e3298d72849b093474f4e1f8f7a1f043558345101937fe18d80409ad309a41d8807b0e15356e3f7871e9a8f152c5c74b818d262e02285c4b302be018a284c5090a15245e2bf87ad02ee053409d463989ee19c448b842f0ab234b46ad8d691a8e10341bd84b10c72))) (q (q (ReplayFast.packedGroup 6 0x1ea433681f3081206dc0308222a24b1eb489380150cee102403d8011224944b6204912b88ca118c2eb51298ede1df451451278f5a01ec1bd8011002a1034892c05f027616cc2bf5123a23e4486647904b2235447e50e8a031436279488ec41d0e11446e3028b77132a07144bd511999a61f5a88bc789222b1d6c3ae8a22a2270f2439f4bd78ec62f5a813d0d3204d44465178eeb1451320e3ea910f1906393e7278a2ea21f28743748a1aa21b1d6c6b9510b945e2ddc510510993de442451a4ff5944e28b450f8a092202334c7fa5109941a28c44358a2aa20f2824513910100a944165138bbb1459440e4f78a0d1456351c4b25101944e10744f54cd38eee334a815c6e92055323e6478a1d0bd2286a87fca31177628aa87ec7e313b143ee3b78f0aa1f3102c206846521ef12a42ea50f5946a28dc5188ba5144543ce4fa89f913f62e944fe50f18ec61d944fa50efa1de1e043bf8a04a1df26943be89aaa1db107461a50eb88c643a623285d488c31184873c4a9081143963f087d2a1c71f7c3eb42cd8ef60b32870ca2b0b0a284286fc05f00c20dfa86ec08902413db63b786df0bd2191c31046ed8ede0bfc7b6462383ca1bb431150db895212bc2ef50d987460f7a86bc7690bfd2e6e3ae8b9aa1ab0cdc0fe87c121a71f7c3f189daa1a32f5428a84fd1401433e03181fd1e31433625484f896a713dc5a950cb8b0a015a6cac1251b29432613281f6a18f036c19350c58e9a1d1464550c381c60c4416d50c18a6a0b7285fc69510592d3605889b5169a277285ec435007142ee2a9854f12a542e60fa81f3155142de19382d8a16b3f0431b50b381d242c6554853ea13b10dc1d283a3213942be21a863aa15b38a4855c089181d42a627c85de9d533aa408150a78076040a852c25b0e7d428e55490889c7b183c7be4191832238f2850c0e70a7d427e1d28b2706160e8c7e982d8a13b0034847509b8152002284cc7050e063f4a84bc6ff0e023f4a84ac7410e7208fc13f482990522042849c6d50e79424634a8d5aa11f10d421b800b007142360ab81a6a117003c005800d119542260fa8a6b0a7d421e3308978900f201c01f44b9889612e42275085808211ca841cd0f144941f683e908182ba02f283ec0bd00be055483e507f86fa017c0ab815f20fb13e42eb507b958e22d405e805d03ad41e631981f5169d41de11d8280a0eb131c21c4cc984fe3322839c089023d41c60e98e270c3141be2ae8dd6a0db038c2ae853aa0d713ec3bc8758a0d309641404ab18cca2ac2792c6f11e49419e1888b329e3302ec15d48378ace3e540718dcb18462c2c59341fd86d60da403141eb83ba079c7ca89a883970d2c12583bb0ece0a9c78c81fd03d620dc0e55065862a0102677c5df19de175211cc2390445368e3198da30c6d418e020846ca0c318ec319866d0871417e1ad835900c541763368b4e86cf0d9c1b28062a0b711dc40d505992e6196c50150578696343a82ac39d05a9414e4b98303139d414620e85a313c5413e2d18d469e13168c7bd486d8ede2a1428f886c845b08cc116422f845e3c22826c2df0f15412e3b187671321412616f82bd1af93a7e74f89770c9e286a74fc6410cb625e2285ca230cb62602029c0530a1537fe0298dfe9c4f014c7134e6780a63a7a663c0531ccd001602980049553014c554486780a6219a547c053151d29be0298a6e94d7014c5354a4f80a6293a006c0530019002e029800a801f014c00746d580a61b525b6c053198d22f602988bc9173014c45c4b4380a62db2458c053116122a602988a8914b014c45248a180a62282541c0531505018e02980628ee31dc45a150478ce21bfc2168634a08b2be450c4bd78bc62f5a72bc053001e395a821c4d309ae2f023fcc7f9101e0a240e050418716276281fc745162d40f63b38144a07717642ee84ab09f140e63bf8c349ce3014c738503781760c5c15d50359eba25d2819c5370a7e15840754e5980a6003c72c4fc380a60b6431b8fc30c6529963b88a64a0631fac3f689d89a870e2c1c889dd1a862722604c6450bc21dac604502f84ce07da816c011154e0c3c04e8ac6a0571ddc3ed502980a60034005800f107d409e65e8a36a04b26d43f389c6a0471f7c3d1899a9bf3079c6fc448d899a0fb42465021802603b280fc5d90bb6156427c4fd782fe3f5a6b5c43709de35aa80ec155034d406e3348632a03319b431950178c82264a80ac25b0e79404e37489949fe713dc2eb4a7b83123fca41bc817106d1dd63ba8a7a84e30d3413883baa02306942ee500f91120f62806c27d07c1402e2d187dca013014c39d873904fa13d445e88a50f9910fe21f804180a60102803c8df13110b361c8828d0599401627c85d49c0b151c70250038886265a800c23504fd3ffe02985cb034622e439f4ffd8ab614da7fdc1f50c653fe61c887dc9fef10747fac6e916693fce2d989129fe31ba44934fef8a862e3a7f6c1f506260b527f5c0530aca1f8c3f08987132e19ec27b8f39063a010421f4fe9971e264a7f3c5430ef213ec2f0841d0c862e3c3e786209fcb014c33d84f70aca3ce42ea831d0082393423983e916c93f8e33d856508d53f865c189949fbf261414689829fbb26fc0e2896a9fb70b8417a89689fb3271435289be9faf028409d4fd58c8618fc4f54fd380a6002c4334fd18bc2) (ReplayFast.packedGroup 6 0x439c88950a18b66427a46dd0b7074643dc2be860f2142236c85f91ef23e147ce7fa89df0a9227c28f8d0eb0d0547be33b8d3b095213bc0078408a17f45fc8af863d0cd219b48c1919d211e42fc8ef91e98a9215144ef5183a30628dc3f28a34a33b457c8ce908f939205144cd48db8afa183c87b90b7098a42841d1908f23d244c431e91e52356150446d51ed89460fac20448dba2be143c46d918323d9236e5158a37146a266c4b282ff11b547b68c48789217d46ae29c91ab0a6d42fe4e38a2f146642fc4cc51eb93821b8c4e251e98afa43dc85b84c5074619dc8f284ef0bb60f340d183cb0e7e3bcc26891e79fae15fa8f2cfd3237b2cc429f50a1a2720c2c25182bd229215fa847d0f7211e428429f91bd1fa60b4c48b863b0996176a8f1d19d23c3272451b898113361dbc04a519da33a1e244e3903d133146763b7919d145e1a545194aeb934a2bac4b951dd83fa0afa85bc7a5216d47667fa89cca16f42dc2cf90f7075e09941d5857d0c1e0e0c8ec86750cd616c466991dd223227244ff89dd146a266c3b687e90289446687e9118a3bf26ec81e898ca3bb2a9c18782bd239e042c59151db8d2a281a8ecd0b70b3e0e0c81391d922fe1f5a8ecc5b1216d475e3b7878aa3ab1d7c3ad89fe9beb167c3c48ff51bea26e28e9c04d13b93cee8bf8f3b2221474620e8ca2a39f3df416c50b7a1ee1e9485b51cba26a26ec4ce89b713824536725894ea25b27e44f889df13ee21ac4fd50f780f6321c8a650b7875615f430784c507060ebc03e826904ca321c2bf9149216e004c050813505b2472c8d4863b225a3a143ca90f6a25b0b7c307863d239e0afc1869167034e44b28e7d02719a6457c3c59110a397183c29f853908aa1e542049167057e143c19350b7875e01f4643857f22920994134860f00ea245c09d83e9080610140a8863b057e472c85b8675238542de1c1902722be42dc88851cd93fe016450651c389f2176a85bd149075e09941d5863d011242dc8e1854102320b3c09050b7a33e42da8e5c63b070614dc2a0855b238947263bb8a2aa38b18f4813915f2389471e4ff8a3712ca08544cd51c5a222470e8c48788a383275c77589d4a37f079c70c51bd990e0fac03b51bb8e8a1d343bd85ff135146b682591aca3733f744c25013a026264a8dbca21145e27b45058ff7145146d64d9899b141a2d844b251b386162b1a8d8c6e90fb946be17d8cb0a35b288c3b5899aa357039c2188038a35311548d051a78fc6274a8d2c9d70dd227528d1c6710c7646861f48438a33f0284076519d8ede466e4e3882d1331442e3ef910aa33328c43748a2aa32f26fc4e38a4d138946561bc8246a327002c00b518d86063962523c1e702d915f63d6857c947b28f44d882e113b528f651e8a469feb32142a789e08afb45bc7fa81811a9611942be85d4a2273f4c386911305b13fd67fa837b231a15fa8c8c5b3001d463e143906aa31b06241d783b122de16cc0078b271fa6102c16c84652301462e3b4875f144145fe3b7917ea3131dbc3bb8a28a30f288c5188a35130246166cd899aa3071f7c3f08a32a293027c8a4517f8ef2282a8bece7512b5457614690e989f632e27fac26504d201e48b7916507061e9431d917d22f245741d1917f21d216c47fa84650f3646061e585de9feb18f488487e11fe945fe8a990e90b3e1f5a874d16f06f615fc8748d4aa2bb1e948b1916504ca09a431d916f070645fc232915d0ba945fe8b2826504d218ec03c837b0706352c2bf915d8b3e45728bed16504ca09a431d91790cf945ee2218a32a2f309a412d916f0e7d45de4ff8c85141945d64f491738a9e27e28b8c76f1d21352e205840f0026352a8b7c4630952103a8b6c25b04d207f4254873ea2d7245c2eb5169990a27e28b3c05f00c20df28b2c45507d2102a8b1d0fd146a1fa44ee516193a60d2c4c84cff944e25f44d7896119fe28228afd15f0eb61d9c4cc452f8a5e10e28afca370ec2266a8aec5b12231456e3b58604a2ab35448aa8a22a2b31f5c8abc76f0ef626c2262c7ad098943f63f090fca2ab28c43498a34a297286c7758a1c990725cc49989ce898b1314641860f22961ea46435151812a26628a7c75b0eca27f2641c4c5229e118c22a8465002a0fc4206837b229a017c8a58061002204ec2bf87a9001a09a41c187a522a20eac6418b2103b5454e3bb877b1355320e0068d6f191e43c40dc863d0b62320c3028a230fbe2882641cc8f21e2320a8a8c2691ade096c0ed8b230e7e19f2641c60519a627d45018c830a8a4442878d0f114461da44ff4a7d944628d453e8a30a29f005420584090c1e128c8a5d14b229b06240c0857ea29700345938261036d45260a7813aa28f01f403d80110f5207cc0db90430446017409d857f228b13342688bc0a28728b450f8a3512fa450634d8c02a24b26344ca886b1311131600a912508fa131426790e9081144fe514897f13b628bc51b82730dbe1c7e34a871ea27b047408f8155018144a63b79129141544ee4fd84fb141144be4fc85e913ed449e51b8a3513fe26044d98a2b0ebe3cda892c7ad224e01ec03e83b1224a16cc897513983fa44de18582b8a26b26ec27d89b8a25f44bc03d801500221ea42bf87070276017c204845508c61362899c015002215fc09d805f081244c623284550a6d44be307807d002a)) (q (ReplayFast.packedGroup 6 0x3f867f089969ad318f42bd853f030a47346b4901d164e18ea8e6c5810af63e648c191cc8af73e648f0918322fe45442bd91df028a262c9038988a39b0fc429b850f0a8247328f0d18323c147366b9920a995316048ca8ca907860eaa654cca9239a143c29f82cf116947368c1917f239a27fc4f78a0d240e28da8e6d14f21a932a615f82b9061a02f20dec0c3098a004c3d28a7d08060fa430784af0b020e0c1f8863d0cd219d42cb81bd07560f0c8e685370a7e157465451cd9f3247348e3d1c70fbe27fc4f78a0d0a8647fa8e3c9fd141627b42a191c6a39b3e648c491111afa47321e1c3c303fa480e05e8b89862e0ae20dec59700c600546f580130b02480c7cc92090a82173c2e68b89037a471c906c7df13fe47fc50651c793fa2f545054b89a14a4624287853f030a0b3c1d7827d07c20cdc8e3920b0fbe26045c4899aa41727f44b189990162145a8e3cf990f82471a904c0150a6e06f4813827d07460e94113800f048e13bc1e385dc837b3e648c48383222215ec90487c1066e479413e83a3037915ee4dc89b70af6150c4dd52038706480c287853f059e473a901d139204e462488891d5240602f418682b921aa48264ff89ef141a481e2a18a8aa40b3bac4fb5203a272409c15e82df23121e2a8cac15d02be0afa8bdca2b207e28d280ec07b22f52b464dd80cf129d030e53e860f098a12bc5b78ad11d0a119c22a84630cda19dc2ca80c2981b1d843af898a8af72a2c4dc40c3a31212bc8c180c30756449c8a785370af63cec0fe82b88af70f2c2ee40c3895e15ec0ae8063203a44e406080c3013a0694606501d8bba05ec80e83af04ca098412d824706f202dc0db80748af7460c3839189095e165c031919507460e942bd52018aa615144ab457b8af60f0c26c90291f8a40f448951958bba05ec0d383af23ea098412d9194a3ff1d7c5ea51fba3f647f64ff8a0d190a28da8fdd14f0f8147e6824878aa3ef0a3465c509192fe28cc84889daa3eb0c3415e4a7d8f5229f28f8c1850302028c03951e586820cec4c351db945628dc3b88980a3a326fc57689d2a39b1e2c4e3897f1452464674a89b0a30314dc23284af081d429613490a4a2f701f41d8516d939226cc4ee8a2b11ee26028aec63b191d445688a8a210ec628da53ec4c50b2a29f287ac9fd1442282c27d8caa956727d45458a2094fb1314257840f16ca45bc1f88ab3031229f48c850b7a2aa1ef253ed0f10b0218f485b867b0ce6323c53e8c8f22aa43c43de87e10bfe287a85bc25b04d242dc39f90f4a16f096c13490f10b021cfc85b4ab387e21314257837b22ca45bc5b2840f08ca43c42c0863d22ba2acc33d8673191e45b2559c5370b022acc51189ff141a28dc27d854519552ace87890b7002a004c338917b0e1a01ec1d783b10bba40441e58ab2a2f71364007817b0bb945e602c8a06a2bb1314257840f08ca45941f8916f21e2160431e826904ca18ec647915d0cf645b653e91550f7a43f42ee83cb0f35457626284af081e11948b2853722de09a4132863b19a6096c31e915d13fe283451b854515161cfc8c1515d898a43c42c09179216f45548c187bc898b1ea42624b5f9ce20afa465ca21146e45ec51444c58f5a1312431c6e92121072e46388cb10e2467443141ab8356072a262c7a5098929ee51789ed1452282c46dc5e916bd15f64f4897b144a281c8e8895e898b42dc2be860f0c7a236c26286750cd619e48a98a7b22ba3e642d891591e7545762cf915307062c842a085b122121f5c3f0913b220d43de89d84fb23b542fe51889b3145637244c04a7ba1ee0ec403e8b31190e15fc8a483c314f63e6485f9159a2ba1f844e48a31136627fc5068a2b22b2266a8aeca2d141226bc51391011b39456614390e8a17f3e64850d1531e753e667cc89ff0eda266a7ccc7670eca262a79dcf991e7626327cccc95028a270c89a899d1972270279dc985130626544c5915d132529ee29f85370ac6296a262c8db21ee0ec412d8269216e15f4262838307e229ec79d915f1f32460c8ab863d1bba45427ccc59f0c7a19dc33485b10e7e136c8ac919f13fa27b45058543217d3cee262857d216e236c53d90f7076201f413282690c1e428479d868308ca118c20381fd23020ae279dc59f21ee236c1d890b70afa183c1c1863d0cee45b415c82df0b623cec7cc919f8fbe27fc5068a2b13de467627d8f7a9f3328bc4f68a2912fe26c47cc8a0a9e77444479d91cca14319b431d83e90a5e10e429a8b0e94f7455c87b83b100fa321c13282690c1e0e0c2bf9149078629ec8f88be1990e15fc1f8863d0cee2cc45f08d3b09b612a42048013122e17642a090a1217e1f7c5068a2b1d1e27ba85fc9ed14523a3c50550a1a2be455c6ee91109e7f2704786cf0d12d52f8629f85370aba296a53dc63d0cd242fc31d9183233a42f42a08be091b742dc1d190f70afa183c26288db0cea19ac33c81f923da3cfc2d88cd3214216cc53d800f001640a47e2801722271f8481e50a186262a9c7c982bd0216366279fc66b03f20c4c33c857f1e7e2a842b4919f05b13cfe8f2855b2355236e85b83a321ee13141c1863d11b616c48bf90a122be444c8c191f522221e242d9800f00163cfc84551f58b6647be3858fa8a2a3271c8a8897ea22715f485b88db098a0e8c33b866903f243dc1d185b3001e) (ReplayFast.packedGroup 6 0xa1c942c5e9178541368a79189209a49e64e3897f2222010c4cc504d839609ec82683d88397003400581caa4a3453c8c4863d204e3a4491451f58fae47d49134a4f949e45242bf85b324f2409c92852798616490413d873f1f8235c493182daa4a3453c8c492439bea48a28fac6e924f9293e8fa856d24a103c692387a9044a293c07851f98a72134c21d51a9a09a0ae2078c0f12306271c5178a331be226c2078d157230603c48a3c59f227f358493c89c281e318f4307918322ae03c48f6914f0afe45248fc5127a2ae460c4e38a2f146624ec4ed40f181e2431e2d8913081e318f48c1866d229e291c20391570c1e431c79d81fd224e2e2407851278cda460c8a7912722ae3cec2338465227e0694921513f8c7a49b488650c7a1d6455c8c1859f19b1293e92387a9044a030c863913f0d06183c0618a4f01ce00d48a38c8723de35c446085352265293e9438a4f05b944fe8c1860f0c7a119422a866d080e44c42de914f23120b7c89f9139235144fe8c4914f230644fa863c7a9044a030c3079247250a431a945c9c5028a265a944c9c3028a2652050c0a10069431e86384090952017c8f6914f0d0645fc8c1863d25123f5c2bf85b323de07d416a82df061646a63c59150a18f10248b384090952017c8f6868325123f5c2bf85b3235247bc0fa863b04c606dc93182bf218d4a2694391ef0b6617542ed82d7022a15b2943c1f505b94a163d4822508ca118c336917f23061754941c59f21e532a68a7917f230632a2940d22724ff2eec93ec9c1070e2752923c7a9248d49ee0c3817f0afd491e03d8c87248e102425492769a1f0cdc68752778b6a49dc2bf525ba4b61f4a93ccbcf138949de0bb85daa4eb298c4d84e1b9c362762939cfab009a40a2938ca0514e62572937ca7312bd49b69008a0b13fa151c4b15201a40227c42a68954a4d70d2c4da52698f1228da3fcc7f914a9348e0a88d22960b1dbc5824aeb937626944e7838515d5499e4d08b8f135544fe3c5913f1465497e2f4879290fb056c43e514fa29e475451b482991ee26c20e4c82903913ea692f89a29adf0a344d848c19f5235bc46052658ed60aa2931c09d006949863ae89f4a4bf0e144e642258f4a08925d2c9a9135a26c45d289ae844b1ea4112525d937e298c4d4525ba4b21b8c4d78c51138949664e08c511355495e50689ff13362bc44b24139827201ca92ac6a51059494e5108d5d145d48ee4d48443135d45ae22189d8a1e748543e94225844a43cc36e8b6523061a14875859f0b6245fc3e950f396ca460c34284550cfa445431e863b21e645ac2da85b30b623ea48bf81f522a235f4912516ba1d61a12879c40d00c219f434284550c7624dc1bd8b652306118c23283f10c7a49448b58011013e02dc924857f0b3e16d42d990f323de07d491e9201247545ae4608d6f22d616d42d9800ca4a30af415f916707a2177a112c7a90449493e4da838b133949360ce8dc2a4970bf446752498a76027448150c785ba0b548638034a48f16d48755245a2920afa7efcc951fbd07be16b82d5006a07bc7e95243862e047a112c7a5044924fe1c889a2844b030c1f8863d044a167c5b285b50b62102c232846708c619c449f8d03a48645fc88a9245204e177c0d28d02a48b45fc912920f05be03cc0d28d64927f16c48bf8b65222a0fc449f90270bbe0694681910b146d340e3ef8981141a25941838d02927f0fc449f9243944228bc5bb8a36927f2d942da85b30b6245fc2cf840d00c224fc92181a51b85490e0309167244a0b7c6bf82d5126e0ae249fc93f1b862b641ea827b24833f4c16b493fa44a0b7c6bf893f1f2548fe4ab854912a548863809220a47b271c62889b0a44b44543c54867a44a002c4338a6905b9489638081f5234516f62dd85bd0a7635347e98e6f12052b6656c873ea41f462488a920f244948ee8ab9116a46727241c889b2a1f343e41c89232a47327bc515804b141948de88a8b79246b272451b89b3141a259414683911aee39d25bcc7df14422de45175233a46626fa87cd0f9135148ce5bc89c2a1f326b46ba8d5c844b2d9487c41fb881a0dec030857f122e13640bb8011001607ec112826aa46326fc1c389d2a45f27241c389dca45b1ba45fb522ba04e48a64e389db070e4442913c9c3070e275a912c9c713620e448885223838a266a910c27b0e7d487e5b285d4a43b3214501521b870a274a061c7ad0185486651389eb141226bc89d8e4b12c1485e3ea9215a42a1b8c3708a24a42b289c3748a2ca42716cc26c426184c2096c123405793fa28bc5198057146d48465158b171469483e6bb878aa41328d43f889dc9c27384c5015205830a3f4a523d189145e25fc5148a33148e26c28f0c9ad0d2a26ba8acc6df1ab5030e3d480c29953481c8a891e114fb32148ef44c58fce1f944ec43c38b2e018a061c0c30af213120dec9ff09f62832061ca7d0c1e1314257858107e218f4061801307d60fa420187a5037a32a4335870707863e647fe920522c645641d183a51542003c2e684d8a40b334c7cc908f19a6481c90291df0a8626dc0a28988a40f26e40a2898aa40b334c5ea91de878746541e183ab061e47364468f92a2f747348ff876522f547fe4fd903f13ed473666987c1146227bc5068a2b21da28d26b4d20513f132a63d2860f095e18f46548d690d05))))) (q (q (q (q (ReplayFast.packedGroup 6 0x44fa915c9fd09f6282a907d17f0f5243ca7fbc2f113452b6695987ad0f52490c2cf8013018618f42d985b10b6a45fc0078ad908ca118c33891f50b6a16c42d9827b1b861cfc0d28fc101da0b749074ad98b6245fc2da85b325661eb43d49243222a167c061863d15b23fdc4338df524793fde8bf8ff724552b6695985b30b6a003c2d8917f0f5a1ea4921859f04f645bc56c5243818618f420184050cd246248a785b1248646242d985b5001e167c13d92ef0b962b62977d1890b6616d4007827b229e4b9c1ef81fd05be1e2c93cd18924f14bb68c4914f0f114bae1818058a437486c4df52e98ede4892973c5b307ba09ec00751f5a3ea1f4a972c27b07b94b8e2628a330fd2276a970ca2913da27f446b8a0aa5bf262c0e28970a5bb28bc5108a330d26494a96dc34b18314b6612c8246a5af27ec6428a08a5ab26c41c589daa5a7274c42389a8a33b07145eb4ff7a5a646747fb8ff5222d3fde4f889df1fee27da8ceca1b13ca280c8ce89f4a5a727a44fc8a25140e45d45f252d18a92273a967c4c909ae1cfa966c9d7108e26b2965d15321e54b264d68a071da2257a963c9790dd225ea962c9ad0716275a961c4d309ae18ea960c285135e366c4b452bf850a32e295ec7e1144d488e9118980a5771b8451a5041a08226ba95cc9d5071626aa95bcdc91365452e4d489d30716452a95ac9d30d36275a959c7ad01e14ac63ca85691169044e15f811305714abe18690c6a55b28bc4eb893312f546ee4fb8545140946d64d187651365352620e8d48a2cb279c2a48a0481e31e940785143a462452a88cd1bb227d431e93d80ec9d0b0a347424feb8dc6249a677c443137d33668a189968b7b19bc8b185bd19ae33622deca7d081707d416a41fb872239d2078c1fb01e2042c20586730cf611948b78b6507e216f48638cd321d6177c2d981a51542318c6778feb0fc227ec5048de312c1318e95592a918c533be91991b48b7b07ec078810b081619cc33d8465081a017c8b2837b22de2d9487880c30f5218f48b185bd223242fa2ded1630c7a29f43d482d505ae07747eb857f0b3e16f4677514793520e448a541fb81e2042c20586730cf611948b2916f01860a0c8b181fa8507119459041fb881a4ab48a9806105061ea4383914716ca07ec2eb52ad80c20c3c24b8b21126e459c15c410b8f4a042a955c9c9145628d46f789b2a55340f44cb89931bde260a953c6e3157d44668a98863220740f44c98967130e23dc4c1486392d627044e289b510c6270a742c2ef1ce935864eb89ad144a23dc4bd410b81e219e430780c31d0a2dbc8f6805f00c212a43d4810b21be358488c910321d319ac33c86751fbe3e64850912d0ad249fc5158a31141a27fc87489b2a4ff19d43f089c512fa27ec4cb896123cf0d04741512d8f36175418e859f2259446633a831305aa41a41ec4d619f3219ac33a91631ac24284881c55b2205358633a91631f3219ac31e8d610f2a0b5416b81dd1fae15fc2cf853119df334c6774d619ac2440e2d891e69ac319d48b18f990cd618f46698a7d05aa0b5c0ee8fd70afe167c677d08f19a6446493f928894fb0c54677410b895219e48f68b6f0cd619d430792a706320af40858f0322a64a9493b91490afe167c8848a7d220635828f3d1e70a71042e18c810b1f254a9e02f9167044a0afc15c80b70f2a33ba896d1092207440c3f0913aa207440c89687e113d628242a19106a54b15a4590410b86320af4577810b16414a8e50d897913aa220c4c94c63937e46e44e08c6313894a8650f897d13b2220c4cb529f91de26ca94ec97d13b223bc4d7529b92ee274c47b89a894fb26dc4e08a7d138933fe67f899694fb26ec43589c2844b0afc15c831b017903c6078859501e2089453e866d16dd29f6078822514fa4a6c8c14a7d81e2089453e929b8cee2dba94cc8ef136129f607884af0b02089453e8a2914661b8c51b89c72312183c8a7915115da276c89c927494fb03c41128b6f095e183c31e90c714f94a5e2d88536a4031f048f289851f6a26d253ed14f231245dc53e9295252607f46b98b8924014a563c5830325194a4e4e68c85139d29f653e9206a52347949358984a413037c7e95031a062482265ac7c10f7a32d434a89c515da2762947c96b1382271479bcf3713394a364b98c8512e1491e5fb89da81e31e940785049809a386c3e94d9d828a293e5fb8986839728ac51886e9247103c6527822501e219a433b92470f52183c31e81cb229e47b4204805f231216c42bf91491fae2c3c29f8541082241245178a291b3a26c2899c5e919414126824878e839718f43d4822501e219a452786772352102425481cb226646248a78ddd235328bc4bf8a291b9226c20e5c22501e219dc33484090952072c899d027233e34062cf8d3a839718f411280f10cee19a48c48a4f229e10242549247018644cc69d859f0b66072c13d878b05be34046bb51338812183c31e91672351293e11280f10cd219dc92380c3149e16c489952879b963e4a899c40900be47b4899857f1fae14fc16e843b00fa07e2928ca2b141a27bc46d8a30a47f1cdc1ef410985aa042416e479fa47e1e7c2a689e0a09b26dc1c389ca949f08940788677081212a48f6914f0cd2462492387a90c1e030c31e8a4f21be494469d859f0b6641348cf89c7145e28a44fe8a0b1332) (ReplayFast.packedGroup 6 0x89c8988ad921e2005423280c307e218f43d68cd30f5222242de8b2119b116f68788cd3111216f45908f3a911345546479163242a1f542ff9230844f042c878813b095e103c0e585810c7a1ea48989189044e232c8c191550f7a45da113c13b095e042c20681cb081e44c43d687a9002a004c232916f0b020fc431e8ab3044e165c808926d017a22248d99236844f18f41f8810b21e21ea409d84af081a072c2079131231247f455987ad002a004c232916f0b2e4044031816f24da02f41138c6d158e0c2c87c4ab3a3121eb43d491b691134624113920d21e9089e8fe91211565044e4ed834b1331042e09d8595022604ec2578ad90f5a042c20183e9002a004c30781cb01863ff43d48597044e16f444481fd044922267cc80c11fbe42844448569034a0c7486e4889a4fe44222dec31315420b542e78f1d03f1089e31e858122c6018c1138225066e45ec2de922f0eca27341c389b88b7b458c65a922e844f458c1bc8f992142089c16e82d50f2a0c54076807b02f240ea113c5bd03f1044e09d85950f5a042c20186830f52453c3d6810b0806183c0e5813b0b02030c1f8863d0226471c2c081132386462400a84af0b2e018c113833723f5089e13e83dd048e1744113826302dd044e8c4914f07d2004c257858107e214dc2a081130b2e173c2ae859100c608f40fe83df1112482a2c8c5970b9e164403141138a8246248a7902724d2160490090d5232a0afc08980bc995f25cc5028a07134a079c65751c5a29e468a8e1d189236f453c813922923474a54949519f8ede28a43bf89b0a30b39c411251418ba20f72896c97103ce268a893c4ef242544664bc92b915f543a634d89d2a18f19ac339840e9fdb27ec4cb876d2515352e4fa8d9b13152c6e58d89929a071df468b4c939926262c3b4899095b319d433d840e916b26dc4b789e7134223bc4e545bd84be4b62231c9e70a9e27da141d18b24c227f20e5c5790277030c9598013002a0fac1f481cb0f521e9414185bd0f5a15fc48b85db1ffa118c25484f922de01ec03e860f0cd604ec56c81f9116a3e648b190a105ba0b5418a90c6916b348c3ca85d88b7b0fac3d6857f0cea19ec6818d4a85071eb445a92b30f52072c06191410b3e005400983f10c7a16c487485bd0ce63fb48b1828319b13fb62d8859f151516f68b783f1081e018431e867f03ae16f48b1912d19b3449c66c45bd80be18f47f685bd22321e542054fed8c7a3fb488c512da5622c82874c5b1228201f41f580150026183c201866b080a13e48c29163233e43a4958912ca33f0c4c5508ef30ad2431a8c2c5b10b3e19ac5455119a2aa44628a4c4d70e1545062d985b5001d44ae4fd8a09135e3b444b051278fc228c44c0918514452a2e66990f294fb27a44bd899513f221ec4af48b58f4a4acc2da85b3001e1ea406181cb0cde16c433d86750b3e0054009863d0f5a29f48b7840f00c2075c54587950ad2172445a90df25ce449a545c3f1224e323c669827b16422a8439f8fdf0dba2a2c91c4a7d8cde16c4669867b0cea167c00a801307e218f48a085cb0b9243c4207805f0f3644ac53e90bf21f21f5a895cb21154244aa8a0c66f0b6219ec33a83f10c7a45bc20785df00c21e542b481d71ab222d416b912ba17e3f7c5455127a19a27bc4ff8a2b2237235c50650cd8fc627344e789d511ae272a6facbe113c215444ab4be18a86151c4a94b7993ca27d42a8895a951743c4647911b13ea41ac50144678fc6274c4eb89d512da261c1dcc69b1759072e95981cb0772004c1f5891722560fac2bf87a50f521eb4009891707e2119c6a5807b1516150486685d6951718f48c18df522aa445488b925288cf0fac3d487ad0afe004c48b83e9080a119c03d91c288cf1e948a7860f230618f456c84670a6e15048f14867a40e2a2c8a844678f4a18f42bd43b9a5660fac0e587a50f521eb42bf8013122e0fa406183f10c7a119c81385db0bb2219c25487370a820ee40fe83df24f60b7c56b917f17c2457c3c78b79146d2f861f583e924f62b5c3d28013122e176c27785d921d6409c3d48669224e15b43e88c2317c12b661dc924488cf4acc00983eb0396245c2ec846503964acc1f5846715b2340e8b7927695b315fc3d68d4a88cf030c9598013002a0fac1f481cb0f521eb430784030cd21e942bf89170c7a119c29f853724f615042ae83b9229203ac15f8867064e0b540ee92812389219e1ee87370bb5119e2bf846700f249ec0fc82dd0c7a46a42ec854125d9119e8c4914f0c7a0ee48a482bf24f23a4469d873707b9072e3d287ad0b3e4acc00980c307e218f456c91830f52409c2d985b10b6a003c13d91270396119423384630ce2370c39f81a51f82356416e8d028397167c8c187a90b62449c81385b50b66003c13d917f01860fc431e81cb2442219c38084a90b96468c97383df03ba07f416f919f0fbe28bc510897f228226628cfcfdf24660b144d941cba2fe18f464791b70fbe072a893c4030cd22e968cf92e095b31eb495980c315b22e926fad155222a1d343b785ff14412e966fa87a907d6004c1f8863d0b6616c42da800f0cfa32a4893911522fe4b745d2922505e24a326fac4050806183c3d4859f07d6004c31e85b30b6216d4007920f247a32a46fa912783ea0b7495782d49beb45fc8a78df5224d48f68bf8ca92272)) (q (ReplayFast.packedGroup 6 0x33627b6c083010a0efa72cc00b1cb13c4e11e827e9e1707f41ed48898d76015c4444edf8a46203a085c7a902150d36358834d0f7d3a46185842b084e427c6a681ee9bbb0d3c3e04cb383ca1bd44a14c5789ee315c35e816e98af018c0d18ff491131aec24287898b2612d2207c031005e1892045c3530115042e8c4863d081e042c3c4897a8f1708dc62b478993f21e243c58ddd22d215042a982f112be375c4d64867811a32ca291c3ff0d5e17fa207c0f1050507ae5fb89be821746240f58979081e18f43c587d705be0bc41838383135625746e5810a881f18f42cf87890f1615041788307135625746eb810a83d7103c0788681231218f437481eb10ce1f4c3d2859f222e150438484110a4614dc4b948678f161e94178830310ce2eec0ff8bd7111242fa433c867133d07ae3d280f112ee103c8c4863d03d533c625880c283d727d4678830712b62eec0f5921c9a0306945a94cf1919e288a53dc35d0f9905de0bb814d034d219627b85590ba9103e3d2840f01e21a0431e918910ca28744ca8f0b12f5291e27b85590b6205bc1e185d490cb4624432897913263c2c50d486797761e2c77581dd05be31aa432c6e92312219451c87d30a8249b42cf84f720212196374870914721f4c208854119e115ee4bb8a7f1351103e07891151d2103c63d287a9196a462431e840f2306409c33b80f10af646a48f9830b20e20f0c4338d01174915ee33b8cb50c7a1f7c2de830b23e641c41e1830b196a18f492885b10a1e176c7c98fa1034618347798063096a039c240888481e34624078440f8f4a1eb43d491890c7a103c51b89c70af62194523903d133228dc5178a290dd22fdc4ed914f1e260c2c2ac88370b622c3c29b8fa110eb039c213803890cb1a0c2bdc40f0f4a32d431e87a90f5a271c33b91a90af621941859071231247cc53d886787860c2c28785b11f42176c77981a301ce018c43a8481122d21963d487ad245115ee4bf8a29145e1ba48c4915f1332010c3ea4507a176141c4aa440f8f4a475420787a50f5a219c3d4857b0c7a462476f830b0d061e2c444928310c937762d8916891130c2c4c09177060e20dc4b24865a3121e243d487ad0f4a3b7c4448541251a25c429b85391bae154c43248898f1215043c587ad0f520c1c4448f6d0a6e14e46eb8865884e039c7d08864911326e44a78c850a1e26ea433c7a523aa19dc20787a50f5232d48c4863d10ce37741859071111147ce18584f50e6e13bc0fe909f07b1469684f82d691131e248d285b1111141c60309070a34b15041e185d90baa068c8c0c4f500c53cde4db854f1371219e3d291890c7a219a207d189081e1e9431e91d50f5a1e943d48f371dbd4286181830512913cde79b896d139a1e2c64283072142273a79bc78b23f64a5276fd0bf0eb63cda207c7a50f5218f433b8ddd0f5a1ea4207875b14564604518440f8f52462476f840f23493b7e8f98bf7139a3b7c4e5440f8f16103c8fdc303060a143c4a451f38f4a1eb44e489b512d626dc18188229bbb377485f4e91a31218f474851e3981a45c28edc9b917ee27328ecc9c514c626ba8e3c97b135a23bc4eb50f38b1e16344064f13941611045198a2f0d2a28a43718941120243cc76a8e450b5a20144fe88570e3a3abc78951c581b600d27b6c10b22de43cc96b839507261e242b791690d2a12ec8e185231ed9470e49488e90b5d45a68b48a06a31b18343608e268bd717ac3104f378ade42fc9478789242a43cc8b78a6307260e5446a8915135e47844d184bb0a8a16ba654cf3712d515ee8af9183231218f4945857b231a05144c989671952143c8db8a50a31b4a2c4e0896b130a0bf45284ae587220bc474a486790ce457c572898113360bf48ed4ae5a31a462428791c312ce252417f8ae4a387233c8dbc2fd060e252a8c6d15f0af546069178eea968b0e0c5a24ddda21a233c6ee82f1231937764d0854f134532d630580c281e303c48c0457ba3123772078c0f1146e26044f78cb5133503c63ef8a29145e25fc4f6899913fa1ba40788d170822282c2d8850f0a6e14fc4b18541018a15ea8cac0b105f6040a8c6c96f0a9e25c28c0c5bd235145ee3eb87d320821b8c95c516fa42a2a12898c383150d43e64f7841d141913a6274873ea1eb0ea41d3800c918b463446250d5882203c2863c42707dd428628789509feb0f0c2344ea183ba05b2234c5db08d2176272bc317219d33660058e56996b0bf44ff8ab18a9e2ac21e1c59307852b662ae901095670e7c9724889a3e61e22433c789251a1e2c7fa82fd13151e463c487910eb6260418389649087206442182748ee30c1c3c745bd8fbe42fa2bdc2fb00763a82207c789252a47621c0ca2b130228dc4ee81cb86061dc209dceeb145d03e6120838081e328a43848a2e80af04ec25780c3218e04ec2ca80c3039604ec25785810f521eb407883e900ae46048bf91150c7a103c338918322aa1ef48fe4057802612bc2c0863d0c1e19a4336918301f245fc2bd8057232a47140fe920323b903e6334918307d2160429b853f01f21dbc02b40f98a8219a48c1863d0b7a15748a7866d0cd2183c1f484af0c7a3b8c71e91dd064a0b4431d86dd0f1225fc5198a3713b603e451745bda29e460c4334227991e1812061c13b0b2a030a085c9f7190a2812061c1cb027612bc085840f081a) (ReplayFast.packedGroup 6 0x27944a9869b0e51012e2908cd30cea323c31e804a887b13bc29080570cf61b74811859308fa176c48b9127002610f2970d28319a64b643b892e112de27a44f2869b06262f5c5d68bbb037226240ee92a5239d4b86647804b083a4abc88784fb0a860ff472f80c515de448249fc93f13712e168788c8f25c227845068a0713e22e1450152e1991e4b8496c9282a5c343c41d183a51f8a0034005800f118e21c442f8b8510e54b662908cd3191e4b6402592dd92de27a46e489a0a5b3148466992b10dd210744bd8df913594b5e3748a068ee328c43b889eea56716045ef502380ae407427786750cf618f495784fb221e4ac42a183fd17ce16042ea85db0ad2068c1e3806320464482958c6e913d14abe37489f8a53f27244c0929f13b945368a6899ca50743c46478a25250628aa94cc04b11694a564e69293934623bc4b8528f847609041ee5283943627dc5c289e6a50313d40fe527f85c6266222ed12908b949e64e68987177e2542934d29d144d49868e38a24a4a7281436f8a08a48b01644e751fb8c7a475a51cc76f147146a64dc91a380b226ea8cfc76f2345464626a84d107de01da8bbc63d1ae5442e3b792929fb347443de87c11fb21a9419d89d89d6b002c0068eb510bd43563b79176a0c728a48cf9298a01f26e48968b111345242e3b7863d12153ffe520899e9feb27fc2a28a0c9dbf24d4909892099e30034007885e98af286c4fa8be514052f4e0d185da974b47943df4ab581ba00d233ec5e1152a00a42ff45798bc2313a26cc15502ae0aea078c94f12a22bb44b2405780ae03c433e448b93f6110c4ff44699412110c50640578f4a015a22ecbc31415042e1c387dc80af03c42bc8a211452042c8c49115204e28dc02b84690b3e16c4505845d13da235c4fe445d8b6228a431e897f091628bc34d84d9138e2e9422e81a512c61a6c5058941117e2ad44fe445d945216cc2da8cd909ee25fc245827b0c7a370c22e91a9074633c476f4ba5866e16043e1448b92fe13dc2da85b319b209ec44486fd03fa1cfc4cc8691175911a6085902701e246242bc8a21222a015c3408a371452250445f863d12fe27f42458a2f0d3613644e3900f141611a40d28963156b49b4394c4fb0bc21d646ae8ab51ee62eec14a83f71ba911a64fe84691fea2d4c2c0836917a6258a26cc3571dbd122e4fe888903fa315c4cc87290df61bf42458cd9141606742348b530b022f7c4b140c384f61bf47ff40578af228dc085902701e22884514863d174a28bc34d80570b6616d466c827b12fe46a41d183d906163b7a02bc579174a03c45108a3713fa042c31e805713da0ff4885405781e215e45108a37174a28bc34d8a2912fe3b7c2bc810b204e13dc0788a37174a18f48d480c308d2068c0ce85d508ba1364185805707b11366398827b04fa3364031847d09b1015e08584f701e215e48138a37174a18f48d480c30baa1174234819d034606941e683a319b2408c031805708fa418a811c30b00c20aec89c80bd06f702740e68ef2818725fc5108a2f0d3628a41e1827d2046173c0d2819d00823b7c13e84f70c7a0c2c1ec83a319b2435423680c306f6418e39484d8a0472edc76f500f92fe13dc51b8a2f0d3628a42ac85dd033a3b7c2ac91a91d2214da5e9cbdf13312e962bc810b204e28a48c48889174a16cc2da8cd904f61bf47ff83e107ba48d44bf82df07060e8c8c889c6974b042c2bc902701e24624340888918ae1ca439886fb0dfa122c66c8a0b033a0f841ee8b5305be0e0c8fd83a512c6271c5e989b08ee3466468b45bd8b92069483145798f4a408c2cf80f10506042c3ef91890c7a409c51589ff0b6216cc2da8a0d1f8a151427d827b0af22e9402a84f70822260480787710b7a33c44cd82fd0f1d33c618581fd07be17240d2804119e211b2807c3a30b791dc631e900e8af3042c81390230b661f7c2da8fc504f627fc2d88a0d0a8a03c42bc828323121bf47ff86810fbe18f46e189810ace1dc44b2524389f6268a91ec6cd06de1f32811c7a5204548de0dc8a9680af13d402b84b50e7e429423e870ca047042c3ef80f1144628ac81385790c7a1a044c084f708d217540d2854112ca0c1c5cd45798af2408a91ad05f073e0f72811c0f10d0216543d680f102161f7c8c4863d204e288c4ff8593078609f481185bd246e159c2e789651816266c0fe8bb6a047164c27b87df0c7a315c37d86fd1f8a06745a985dd12ca156491a83a50b22302c0fe9022a473004405e523789ee28ac4c0863d202225941838553173548a65fb89d2a44b0ce417c83baa43b26ec143898c98a7314c4f44e999d322612909c087010224a420e844c911313d4444520f87fa2dda906c6f5128609443ea520b932a0d044e143438d620d0c3df52038a9e2732620c1b9188147f60d283e0a223270457689d498d705740314a4782ba0b02085c7a5021646243d48a471452314c5174a4793fa03c45108a37145e1a6c4bf8a290d0218f452389db18d63b7e5d6899898d728a45178dc913620c2c5dd8eeb03ba31aa523c0f10b3e18f476f8a4714153b7e5148a21145e445451b88eb0bc2250448088bf0b5616b4888838d14aa2ebc1a78ede948f156486a8536891713dc2d88559148e122c2ee86fd033a3362433c38d10cd47ee1cf83a119b1122e37d84ed0856122a8b4c3a9074e))) (q (q (ReplayFast.packedGroup 6 0x26427e8d26913893ae64df896b130a366c4e1404b8f4a012a6a4c9df0eda2622687c56b1b31247e349891e8afb1fbc609404b8afa28ac4fb87651382012c51392bd1a1e264c1a087a92105343e025857d14564af44e08a2700ae18f43d48a25242a1a546a489791ab627546878a631355343e95289f71e060c643b28fa11de63ae404e8d0f0575352602b857d0096289c51587a9144a485434a863d0cfe25e46ad92e113a932be8778cae90c70b8c17d894c8c433f4c005913c8afb188402b857d009618f47cc8863146a472484791631ffa156c55087a9082226cc81c8a3090c715f43108057009618f44318ffd0f5210446a487e1135e28b490a91329b3b454c8ec89969a93454c7cc8d49186a4a22431c57d1f32188402b804b0c7a156c3d48aa110c6458c6a492150eee4a2481e869512ce356c4c34d498eee3fb2310ccd300ae188433c804b0c7a352451a89ef141a107461a87a9146135262be8f9919a6015c31086790112012c31e91251fa2470c8b18fed23be1b8c6ce903d12d626744db81e71a913f46669918723b2444c7e889b6a3b326143f092a8a38715a40d2831d207601ec0795125809615f402b86210cf2334c44687a9230e48543f09187224a18f48ef903d136e345c4e15187a30e265a6cecd9d130946ae1d18280a30f27144fd897d224625826cbcd971cbd41fe5d6896c94ff1f848d54621a30e015c53f804b1ffa10448a9863d0f52323c3104a7fa30e15f4025863d0f5229fa747c44320fe1f8492e40fb99a603ec221922881f7334c50488bb127a27ec50f89eb0a8617841fe85ff24023a3c358849b0b1e3b0c07d51aba2a6318a8c3c04b0afa461c33f889100ad461e3bb9163235a3fb4847919319dd36763718d9c9e771f843de4a7fa2a646b479d9215230e1f8453f51938886453681e8990a1ef1b8c51a507f8dc6287a83ed299195d3c3694d89be8c4348543104eb9861e3bcc0768079074a3a860fc84969c9323dc4d94d6189f6332a65ac00d232515f665a87a900ae012c31e857d22a648547818ffd22c610448ec8c351ac2270a2bec057196a3ae433c804b061e39242be8fa103a63bcc0738e49061e3c0c2ad91ab20fe41f415d4cb58f52015c75c8679009644243d480571d7219e465a804b0c7a15bc75092dd19a63c3490a8a7f195e107443589f91ac226b427d92a51996257a53fca2d0bd229fa750ccd3242a45343f08ea113d21f541c18e0d092d3a86669914d242a0c3c87b87e11d4226ec3e987d51daa12ec1ca91c29d4310747508c3513853a8620e87e117ee3a84062886b13f2150c0b489f89d430c3c7798ea11f424a944eb50f78d221a5430c89f9140e074487b841d0a8630fe61f8ef2a29b48545048a2d1a2e27aa750cea1154d3f464dd913522993ae69498a23009628d475c86e32392015c33f855f0a6e10447e8457d861e15f2949ceb900ae14840258cef2526287c3bb86e30fc22fdc4e98b6916414ade9318ac6a527012c31e87a9256e110c8fbca2d12fa37244d75147847608f415f4eb9a1e2451c4ff8a0d09f6288c0258a351392015c31e86e31d7227bc2b287a914622c8c8fb51478096015c3d48cef2526287c3f0867f2546451a949c04b19de334c02b867f256e4a4c970c56516414ade02b804b0cfe4a8e2b28b22a4531f843719229137d4a4e221929ca3ef47dc4d94a7f92fa29fc4d74cf1801633c2677ccef138948fe95189c0a3cf2704146895d05de2bea8d7c58124013a161c88e8480971ea40255123850e479a80ed1231fcf3f9c4b8898b235e2552782d01d0bc21ddc20e8fe71e0948de7ef8758a41f25cc4e7898d05ea0a1c60c51c792e2262c44189cca34f1ddc44c895111de25328a1c67b01120c740d28569023e17740798185247d448e4b989f112ae2634143834122430bec60c511f92e2262c96f89550682364a811c5430a96255280ec973134a119c4ab4f0592e237e44d14c7587fa2a5c620cc410a352cd691b82b890bb21744b941efa13e07ba48bc5e1152d1dc65dd8eeb03ba0e0c24b457d9c923e4a233c3911e09012e02b86750cf618f494180570cea012c33d863d0ee215f42ad8ffd164610443cd877705be2e1423389c9144626044ee8c751335119e3bb8467166a245c4e589b725622fda59ac709143915f6669857d141a27bc511841d23322cd22beccd3203a447c6698b8507fa483c503854322462c8c2b4857c970b27fc4e689b9255e32823b8c0570cea19ec31e91530ee24a7c8a98b85203b272c4db92b119431f8c5fb4b859942454c9078b849943469c8a14b85a38e270a3b8c9cd252626e2394d2d90ee1012e02b86750cf618f4025872912f2286c51289f7140a279c515869b1e060ff460189928e53012c02b86750c7a1ca45c2831315420b542ad8b6903ba334c96b8942970b012c02b86750cf618f43b88f031ffa10445c28a31256e26025c2cb850772245c96e4b85991e26a48878ca0922f0ff489043b993f227d44b883b913151dc68a992d7195d1ca602580570cea18f43948aa10ab62d9c5b48a0d140e483c4f8472980ae19d433d863d203a2e142ad8e0b1ffa2c3c21d8185087b004c075404b80ae19d433d863d2506148466980570cea19ec31e90f125c24b645c2877100ae2a842b485410a42334c33a867b0c7a10f4025896f113e24844f489df136e) (ReplayFast.packedGroup 6 0x445a311c5e90c451bb62aa86ec906f0c3441b42718fde09c2930c7651ef1007e3b7801e9eff1dbc7bf4a898ede2a226a2c76f1a89302e3b78c0aa4371b340b742158ede08525cdc641173532163b78c849fc713dc7f14da58ef63692491c76f124524ce3b7893294d707d45354d5f8ede357a3fbc76f0fed2a7e3b78a9e949b1dbc5264a3d852e28f23cfc30b16a11dce3c1879e8a5f134c29743eb87d61dca029c24500a50f060418085078148661f88bd4a39749c44d548758abe14e443a8536a24b192c6e440198f4a006267ec9bb224a2612025ccfd13e100660258ab7003144668e4908ea107192c3134fc79f8e1944324897c9f8f27ac325896e81f7270c4e0899d07163baa00cc04b01f62ae400c4f8f937227dc4f88955134644b406782cc9bf307446634afb895e184a00cc0fb00962af47cc80fb009643bc6ce8019139228344cd89b312ca0b940678da4900f079c1644019809636747ef87a9003227c44dd89a5131a255c1a08f8e8033012c8778d9d1fbe2bec48c89c11372236489a8985133a253c2a380b105ca033c08180cb0a0a0b2429580191032079c20e880695f7012c6ce8fdf15f6264c4d5895d07223f1a57dd0ef009636747ea84fb1fbe2bec4c1894b0722151c06782c70a560b7c20e87a10aca262257dc04b1b3a43bc1a08afb129a3a0c4b44afb809636741c88fc712be17a457d856512a610746fc894895f71e8416f8afb129141f637487d49fab262c4d1893f16c225527d4ca05141225cc3258cae9ed70e445b040fb809603ec4ff8a0d09f63dac5068a2b068e4bdc43f89ef1f5226ca7b5c0fb13ba27244cd8339050e27fc0258f6b1b0a260474189649ed703ec5068a2b1e7b1df494f40fb81f6012c1a392f70f5221fc8e58d17a5ee334c79e8d170eca4a544fb4f3d93aa3dac4e64d17a5ee334c6aa8aeb1a2e13ec79e89ab051a446279ecfd51e7a1ae493088b50eaa25a4374865120f93f564a688ef1291345e3f18d1713ed36ee058854715e236ec1524d17a55e2fda07dcf9901f6012c1a390831b0a1e643cb82df0a821ea47ea8d17138227dc4ea899325b625727eac9f11376273c4c692db12ad345e6698d171396275c4b688db8ca2236a68bccd31a2e26dc4e1896b083a19443844d179f32479490c84fb23ca3f548e38989132a259c80986511a2d3f564a582871fa948664ef898b12aa25c420e86510076112c6dd8c76a107012c84151a78ad21e5a8bec2e51db9420e3cc87970ad20c7a7eaccb712bd3f2e11d87429f53392c4b24f6b939e25444e58f6b133d3e2e0dc8c2e9e7b1d642f492609d1f07445464da99f162a32420c31b10810d260f3820e81f70d2407d4b37966e28d207dc0fb13fe2724878804b141a288c5158c63051a0a1c4d992f71335318e3be8fca94ff0c6c3ce40fb81f60d262ad91a681f70d2402580fb14fe286c55e8e8f143d29fe1a48fd514fe0d2407d8c6313ce289c32a87a9250536762b48da898c7012c2b287a119a64af4189831918c529fe07d804b157a03ec1a4804b14fe36743d0831d1d1e48626cec5690886486253fc0fb0692012c2b287a105be0c646ce8a7f253103ee1a48f3d1f52286c50f8a03210615944f2864922fa03ec4d4517d8ad2256c4e989bf051a486c175917ca10726fc4e9833b1436012c3d08f0d05864bdc9764fa986923ea47eaccef13813ea61a490f125ca420c1a48fa91faa03ee1a490f100964bdc8b180faa5ef0c3c3cc52e5944e3ec44ea52db8676471e1438c6ea10715948d34f3d869243c44dc89f513f63ec44e64349a1e2012c97282df238e0d241898fe506320c7455b8fdf210626fc4c88f3d12b5420e7ef843f20ca26144b5894f25de26da832d065131a420c4b95065a1de3f2a21fd2f713250d260258ab725ca471c025843f061e0c541a489bf130a25ac4a792ef068e26da1a4d2e5087e419418a830f238e4b6c50d8a05132625e44ae92ef1bc6279c1f8856506914b6e972843f061e479416191c725b64bb65a3899112ee4b761438e82a5b7012c3cb92e5087e0c3c8f291c7241e4b9421f8565061e0c5487891c705be1df496e894b131222644b3443fa5ca471c16f92ed137e44d44da899d087e0c6c4c28fdf25b625aa21fc9bb1382012c4a78e4b136e159421f52eda5ca0b7c97689d5135628141c2828d1cea257418d923ea5db43bc7d489d3135223bc4bb517d8ad245f27d4cfa9234f012c3cb443f89ee17742ea8159034e01ec21f4fa9a1de43c497291c70ad23ea497690f10aca15a47e5828d1342469c4b451c793ee471c18c87a90771471e4dc804b0f2e27d42ad85691d160c3c8e352f792ba279c4bc92ef85f621ea8f3c2871fce3f2c80e8b669fcf277c7f389f09e0b1e842ad8cd30ad215948f392ef1e0a2d9c4a989a112de0a341c880cf25eb0bbc16352f3a24225ca978c5fd0559479e4bc89ab0722479a977c9f516d226a44ad8f6b13c94bb64d2846712e53ea64a6828d1f514b768f292dca5cf0ff46f152dd850e4b72972c04b0f314b765c38fa99f96255a745c9cd12aa3ea44d189f1051a3a2a94cccb112f94a4e4c389cf17be2542934c48b13e91ae614686b8a453090403151d9813e053c05e51c38c8a2f5a8c3c2871e8544ce46b89eea24b2f7c4a75113896612ac3a150838682306281cc65112ed401e4c9898b200e)) (q (ReplayFast.packedGroup 6 0x30e13d86fd01860f840fe88891a19392600c85b31a2e167c72488d7063200642d985b510e23c1413d863d25b2030c4448ebb83fa0f82724cc5111ae2682597cd1706324c3413d8b2f1542427c2e483de965f27d44ef864313e24b647c78089018629de2b480f290fb0064669859f10fa1e944cd8a77132e39048724a7781f61e947cc898b131a264c6698e530f523f7c942899490fb00644c980fb0b6616d42cf899110fa265c22187a5133521f64c5898d132621f47f38be117ca262207dc01919a6167c53b89c1130a26d43d289c90fc603ec5974d9785d2213207dcd970f4a27243f1867525ee1ea407d4d97803226e42d9859f0f4a27044dd89c919de3f5468bc67b1b2d29de00c8cd30b3e44a453b87a51a2e275498b8a2a9a2f0064669859f1c9200642d9867510fe4bdc6cb87a91a2e3aea6cbc56509ee1e846ff8f3491f7159447d4a7794ee27546cb89f714361da494c869b0f52289253bd1290f4a29da83fcd630fb929de00c8cd30b3e41fc00c8cd30b3e29dc2f089d3262e288a53bc01919a6167c53b8e49a2c64122629c7250d4e00f25c2d16b13a529de5c2801919a6167c724830f25ee223431e867b0f523e4c0dc8a7724a2433454b8c529c93358c3eb8e4909f61f8c4cf88d7139619ec43f8ecf12a12e163d28cd30f522e12894ccd3130e00641c3859f2252266c3ee87a3202544a64c387e31d31419615c81d31cad3cf693789ac9e3f25b4892899e9c93277472489809d773cf45064b4184f61adc37e873a893f13ec1438eba877344a424f83b9138217a43d489c287731d1c66985b30b6a167c5a087a5077228ac78f8fb3140a27dc2cf829710fa09ec4ae8ed113560c4c72983a3191e030c1ef4f1fa57a05121dcc7a50e8e0a5c2f085e907723c7c832913323261f84987901ca327334c0a2511f8bc2288c5018a1f0fc24be2832c29710fa419472987a92591419698a8a029e3f334c14b85651fce051478f867915423674832923321ee1f72832c7e122553c7e5119193143d2d063d28cd30b3e3c7c4ea8a2b24fa2d0278fc59f19a617a43d48a31244e2d044eb4a77944648c45a089d2926b4a644eb449fa252334c2d985b50b3e29dc4e08f1f1b2e27dc66989c1050e0a5c1a0849f10fa25747418978893f27041a0876d126a22cc47a8a27257a20b43e987c101163a6c3eb849f0dca367a78fc9d5009a1f8c6cbc7a5145529de8948cd30b6616d42cf8a77137640a478f87a513721db4814913513760a5c83289b7083a150c8358fdf06260e8c6cb506593920a5c7f38f4b13893c7e4dc87a51e3e3f5646b89b69e3f26d44e487e3165e26d44e48f1f169529de3d2912919a616cc2da859f052e29dc1dc8fd5141a235c4f785651fce43dc3ee8aa124653f9e43e867b223d3f5614b85b50b66167c53b83b91f32334c7ea8fe7050e2f0c80ec7e114113f9e14b8a7707723e641438cd310fa3f9c33a867b203a2f0c501501d86820a1c14b9065203a2782832c8d712a63a0c4b74fe786820a1c669911f1fce2f0c4ab8a031ca645f44d24fe7850e334c14b91e70f420b7c18990649fab0a5c2da85b30b3e29dc1dc8f9919a63f548ef8cd31fcd3f5614b8a7707723e64143887d1faa474c5018e5318a226928e9ccd31785447e2b284f700823cd243ec1a5063a15a4988808901e6048408f80db1fa6030413d83a310f93f9e1438bc29fab0d041438fd525e6255a7eac28725f50ee64f889ff261a447c3f089fb1faa1f844fd827b0bea0ee48e98fe6a23f27fc7cc8cd3240e27c488f8fd593ea394c33a8d9d1fa9447e13d85f50772447c8e9c1a5063a15a41ef8089074603ca1dcc27b0cf6339437e83b894ef0a5c7cc8cd3263229dc83fc9cf262e283253bccd323a6458c83f8a7713ba0e1c3ee87a9233129de143834111ae49cc2b487e313a6272c33a8fa50f4225b46b18a77133d49ce98d86750fc60d1c4e5507fa2c641fc4ee8883130141fe46b92730fc6272c5a5869120fd49ce3f18faaa3a7334c14b91d311ae2e949398691263a41245a5c67b09ee2d2a98ec04d13954c6e4e98c6f12b54c664e689ff262f1f8c0264b2f965e271298ac8d713c94c4e637895ca6230c7479cc56b1e714c36005800f261921c6005800f001a21c2987c8d713d54c3600688c6a6171b7c4fc5309867231ba907c339241d44ce8998a0ca60f0ce41438c6f11062522982c67b0ad61e5a981c56703361762894c019145244a42f487a9145d4c062038062a5ff163c28c51298032271c1438a0b13fa13ec3b691290eb12cee2798b3a90cf1f8c4334e1f9d3a387a8c9c7e12325415e3f79056a06f0dac81b52fd8fd236b21a6c7e3069932ce3bb8cb295631dbc55846ed8ec21bb2574c36115d136ee3b68dba8cfb1dac33e52a9a2a64aa22fdc76f0bf54bee3b48c62a3271c3c8c94d1b8ede346a97cc779165d4bb63b68bc6a4af3e6492b52e585d22fa296dc2fb177d2c063bc8b008b7b172c2de41ef861607ba8a1d1431b39210e04288428f231dbc3c845918b261642946c76f2519320e3b78c82a53f1f8c57652998fc62ab294ac7e30f792d6e3b58b5aa4e31d747114f878f023e1a734c6511cd1025614b809494971dbc52547cb8ede1f2a637c76d18dd3ad60078eb486871d8c1a1434d8ec60d32659c6451965148e3b1852281171d9c04551178ede) (ReplayFast.packedGroup 6 0x2c329f7c30315114bee97d89fea7db282464293eb8c9e25f298ad31513f54fa66be84bca7cf178c4e953e585e24f8e3278c68a7c317a464653df8bd230929eec63d18d14ef69de8a08a7b7003c9ba53d987da10e29ebce75139d3a2e74589b8a7ab1b2439e531592c208544cb50f38cd218c2790c0e11e413a7600593149c3f3a748798e1ea7a706d40fb53d19d3e35ca11bc23704414e7e06f939e82d300c4016816911d14f3e64288e8a7774eec4e153af8cbe19844b74d57865a28cc9d78a1e865b355c196897ea79b4e3c5199393943e19644f5538fa7264e3c4f653cb93da0ff45105033802640ca9e4c2f112f14e4e3299392a067109c8194a4385da290a9e3c66b1a2d4f165c989d281ab00b406a53c3a72e279c9e0c6591435238e4f889f711c6277a907d20f13194efe5398962a77b1e044d753bb936e2e044df53b9882236d29dbc05913fd4e769ce89e70cbe289a76cc9f113f6277c76c89f6a76b3a7c8eb53b392223b4c48653b19d3e45c294dd29b14354ebe32d897c947f2604352897c947b28f451f8998a75b074430c4d6787da359a9d5ca310bc6288a9d4c42907dd4e9e020846ea74b150463d425784ae03f29d1c9ef141a182451153a19662184a9cfc30d05ad4e76323864d13d54e6e32691d6a733073c30a53978c8219344f253958a82445a995c87d190e184c872932aa727197c4f253919afe12f29c7c65514414e3651a865314454e2e5178a210d3628da9c4c6590cb625ba9c3c42908d54e1619c83ba920f241c039538385ea252282bc76720ad4e0636f8f2ca6ff17848df537d93aa276478f89d6a6f727544e789cb12da46fc4cf51e5986e47949355379a37e10743a98ccaa6ef28946cd8992a6eb10e468b5373951a37440ea937180c210229b7c9b7138a198c4b5536d87fa35729b5c76525313f567ea89cca6d3271458889ae96e72dcc00653678fc22f3a9b2c9dd071626ca9b1c4d309ae18c28b0c7c10d4a45829b0c3e91ba14d7e12e82590c65171e2e38796a6bb097c1318632a6b7265c9acc9fb26af287c4b0897d25de27aa958d2b113f54d565f08bd4a6a717343cb534597ae4d129a8c9eb0dc227a29a7cd9b12dd350602f8d40a69b0c74211534b87fa178c86b53499a2e2c9c5418632a68f09a43854037806e00e431b5315801e003498a5345982227a29a1c6370c62099c38550b5a16a2302958c6e113f13b866cd89d69a2f18dc7e0863090fb13442668630877318cc26a863681f70c6c54940f3a562279a061c5431955006606185b10f5a0062061c78301e61eb41dc801901f621f42d983190f4a345c47d80c31dc14d068b18a23146a27744c0891f14614cfe19b87bea67b192c6ad5337933e1fa44d74fd5939e4cdc4cf40f38f0603cc3d683b9003203ec43e859f17fe030c4dd89c11faa26e281cc4ef0b661d0413e83cd0786176a5aacb552072279299dca0313ca286c4d491bf12ed29f653e8a1ca07340e450d4f1d9e3a262a8a5c9d30fc6452a874cd75258a0e2c874530d994a39646788871261a4bbc4895339802a374299bced112a1442698685c9a11621c45f28fb281e71e0c3d683b9003203ec2d985b510fa17240794ee1937e27044e28443139103ce3c183b901f600642da859f0f4a03cc7c787a92212334c7708a09140e40745e74ee199a613ec5f08ee1220d09de13b923481e70c740d28569011203ca770c7e11dc129de18e81a514ed05560aa83e0a66b15a4999c67f0f2d4cc621f8a1aa65f28243f489cea65b27ac3f489caa6574c7c30984a700c5490e92189a4a65302c406790a688d311a4502517d850a45f2993c95d12c2110c4ad4b85970a2752992c67f1b094c8e3248708a643059c1de531f8c2e090c30947298e5226aa98ed2150fb940a68148cc31cb232942338fb2a007264c4cd900313214c6695789f6903722dc47c893910354c5e45788f11262206a98ac039006a14fa987c1b91cb94bee4cd89b3050a266c4d9896525e70b945df51d381c60c548e98dcaa4df28ac51185e124dd3e6e515899b13ba26047cd89b2a5b31d0c39c825d04fd4b364f289e7256225bc49389a0a5931ba42f486511ded3dde1428f76a50b27fc4b2899b1446260497789ee922f071448b52838d362652939c0e91fa549be3218a96a4d349a495c87d69e870a147a152699caa4b3292cc31b10f149465538b2715dd3f1e7e38a2712f2198c4f352419b92268a91dc03b0209489e17082e912cd479e4d489ad0d2626ba3edc7db25721f6c72a92c4a2f7454c8bd51d3964e0b628c9c035006e0b628b5c5e10c862cd26d3c2851b4d3d4e3ac851505220a3c7a947718c8a1dc28acc69b252944ce32591588fb748543ed5129a4d227da88fc6c719c5439602f805d0db1433602e81d31141399e7388e670576074c05d80628bd71df420f85ea9fcf19d473e4f1d92e20bd44d1912d1e0b0a144264e498b1e2f1a597c9cf1f6a2832061c0190b6a16cc2e487a50b3e030c5978a2b257a49625e1c3e104b60f6a597c7a5165e11a62348a02965f1ca4146926921e2334c88f8bc29113150c4f54729a47626ca061c7a5003216d42d985c90632167c68b87291f66030c94192590c7a3c12394c0190b6a16cc2e48729165d172618c8aa1213e0b542e48f1d24811ca600c85b31a2e0c642da8e491406422c4f086430e52)))) (q (q (q (ReplayFast.packedGroup 6 0x425a5f7cf711ed23cd42a38bef13f53dc65f78a089ed329cc79acbef12c13bfe79a807b1af63a2e2ea85dd02b2069a6b0c4d508e5353e32d8c689a1b168c97c4cdd958e027483d4ba187d23bfa1d5c65d26d90d7e14688e6848b280c3b489f081df2dac3378ab910fe2adc97b87970f3215042b28245002600545d08cd701de1e9c3d287a31ed23a2c34890d705963bfc20882248597280c4b989e11c260df2112c5a31b6903be3378ab725ee091400a8eff08221e6416f87970aca21fc55c80ef0df218cc0ee81f726be1cec34887a90f56339c7458d4f288e267c9b5899c81df2dac33792f715720b2c3d680ef1e2a0d7a077c66f0f2e2ae497b8245002a3bfc16587ad10fe2adc2b283ab174210cc1f6801301de1e6416f8d0d0dba1c0400793db024604c466e83370449343677f84110c660774a2342cb8cde2adc97b8cd716d61e5c8788ba1048a005477f841100261e6416f85650a8221fc55c8ce71a9e0b2c70993e70dba18cc0fb935f1a1a1cec34886db230a358c6b090950f7d0b2e5b5866f10fe2adc97b87970aca091400a8eff0822335c5d080130f320b7c55c8f971ee21b7431981dd03ee4d7c686873b0db646146b182ca9f2f268c4d4896913420d841be4f718a82339c6a78cd7249e3dc4a2989ca9ee33dc44e7944b157d3dc66658db50b4625626a7c9ef12ca26cc6658a0c9743091433792f7002a3bfc219841110fe2adc00980ef0f320b7c3cb85650a822dac55c82b1056a075c8a382430e761d0c36e87010df2171c2e685d319ae003c3e68f970f5a339c6a7896513662e845064d4f99ce43c466b85411ee2493c6a78b6912b6332c4f24d4fa2b228046a7852aa2b31614a2789cb22b227a2a27c3fd21a13dc64d189a913423dc44d353e7a7ce26a42f189aca7cf1d549f3944f0fc61f529f3d2c507164f9aa27d3d712a13e5e1d5818b02463e5a84acf15212a513a7cbcd6319ae3e5ca2b8f15933e3c544d95457a89e503484a89650d722832a27c9bb226a2b442955095867650327cbccdd06bd091633787970aca2adc55c9095048a3e5c33792f715722adc3cb85651dfe425621c907500fa4252122c66f25ee091477f524f934627c40258fb713e5339e673942513e1337666b892b19ba35d21afc99f135226b44d987e3175d09163378df30f320b7c97b8ab710fe2ae400886310c6e1b7437f8fc103ba06d41228f6906be1eb4a278d639ac6493aa27ccd70596267c4d98ca113394f6e2da857f0b9e062a6bac9b50fc627221b0cd7513650b2e5888ad105950d7e5b5866f0f2e2ae443f879900223da455b92f719ae15943d7835f23b202f41b08383289e4f6ca2aca0f14321a6c50954519a9e2802a27ccd721ae4f6e9ed87dca8933ee428d944393de0ff451153db8b46513a86bca0f13e625d45098d4313c50d7e15f8b5f06be41fa7b4cf69057e0dcc002907f89ea4b627b4c2b3017a05743e642458dba19bc3cc82df0f2e15942a092f7156e21fc5b58ab90d221cac12287a70f4a22a42cd81990bb6167c7b489a313e225546738a729ed3335c83f89bf136e25ac4e18d438bc60df61fe865d21ad09163488cd7002243c436d8225066e09141be87ad27b6512ca2189651366350c7b454438fc627444e685850f854f6e66b90f10f7e25944d98d431ed2283293bc9a7071627425b5c66f16d600540e887970aca2a3284ac6ff2129339ea128ce696d7510c33792f71dfa1e641f486170c261b5436282b11fce10cc1f6842908221e5c2a08b6b219a2ae4a2486330e021cac9ed927719ae1b74a289454a4ef165c93b5455934e28644e894538fc62afaa28c6dd0ade1ebc0978cc507063444a27d44b0fa95126a21866f25ee3bf4214887f0f2e2dac3cc83e90c261b14348841105be150455c81dd19ae51243d6944f141a27c4500944b24c1513e68889a713e6278c4ac9425199551364ee858513995126a24944b1ac335844cf87e31365512e50687e3139d3586a2587e312a2272c6b089cca89727bc4b28d6113fd5126a23899f136646d4556899ca88f335ca22894f136e26ec89a8ccaa88b358c58854438cde2a9497b87971dfa159483a843916c607dc1dc4b63a6be2d8a77ecefd21e5510687986ff278d0d861b08334a87f16e47a7526b8ef61f520cbc0df032e02ec08b4f07905a49ac783492b99b6493c3ea46a78d4e24aaa1ec0b12877154428d543983a6018aa1bc015286b06c46d15433882e106c52b445f88be0222a18c2e7285f196468d542d866e3d72a15c76918e950a62298408891f21f424754278852100c2374ce380c62a3c671416d946628a40b68a2ea84b13f427d8a0089cb10b4272846ea847321450454218cda184aa0fc4cb09ae1772a0ec0dd217a18eaa0dc58517253a7629c80e11d3915f61a5857ca83316145ef54178822332aa0ac9bd105a263aa09c99d105a260aa08d4110f4a460aa08c59f22ae1e945188bcf1469503e4e785451399497670b925ca7974f2c4fe47ef939227143f789b4a81b267c4a8828d27ad502e11f824507b950260e98614996b003c65a540780b22822a02c28718dd500e178897ca803193c4b453ff98d24ff6327896c948327344cf8a4100b14fee35086a3102121ce007800b001a21ca9fcc96d060e25429fbc03d0e393abe3558eaea7eb27e42a28a06a7e70b7c63d53f18a8a) (ReplayFast.packedGroup 6 0x22b64d589a10822454c3cd87a70f4626744b489ad0dd222b43cd87a70632358c5698536915b260c97788831b8d22162d1805490e7269466b8d2890e30c643d0483f852e324c19c82a7107e4c1c96f485f8b46235a41fd31b13e91886397935283df1d642f08f0c80734c2c4fd403387fa254a013c30f0575005e3c582b8801f0c641878fd4801b26b45c089a88017396400b8cd90c420034007800b00661f7c3f388851f5607bc013891305fa00e44388d4f10bd00e600b8cd900661f9465a883f1f660034007800b00721be44604871907e3ecc006800f001600e485a866923dd213e32d919c8c13163435087bc8067005c66c86210066396400b8cd90c42003c006800b0c123eac0138d5f1225182672c801719b20c0c304483f802e336472c883f1f560c0c3278621159920fe72c801719b2193c310800f001a002c0f7883f110a009c48982fd18d120fe0f78e59002e3364327862110771f7c6b947d98ede2b92260cb190de613043134609801a003c005801719b218847b084bc8b930bcc63441ef802e3364007800d00161d6c3b08885004e244a03fc8bd0f9900de3f28a64806707bc7e24017801a003c0058033002e00dc3f48fab00fe182484586211cb21f644568aa1118e00642b28f750b911f66006800b001e00cc00b807f1f66192c01b87e1110a1e8c97c471584121c544a1407f801a003c0058039278e00dc01980170fd21f847d588851cb2003c006800b10be009c4898033002e1e8c4274037801a003c005807f110a00dc7d58fd30fb2244c9288cc30716182484587a5107501fe01b8fab1fa61f64489925119860e2c304908b0ef20034005800f0066005c01c807f107e3dc458b8fb2907f01fc7e987d9122649446618e590c12422c006800b001e00cc00b863d0cd619e47d98f2910e101fe72c80371f560034005800f0066005c42f8eb500fe337a3ecc60921161de4006800b001e00cc00b8fd314d21f64456807f1a620b723ecc0371f561824845838b0fb220ee57c892e8fb3002c006800f006618248458779118e1eb43b68145107d00de01b87970c12422c3bc8037001a002c0078033002e00e4590807f0f360c4c18e8e59198632943ec887126f23ecc9e3930c8fb318f4007800d0016364433c8fb30fb2217a01bc00d001e002c01c85690aca00dc3ca883b278e41ec9864037801e0034005803710771824845800d001e002c01980171f660064686892e8c13156c0078902806700cc8c9887080670034007800b118e20ec3378019125e182442f8fb3185a330c3bf8e5900663eac43988850f4e23bc41f487389fa21ca41dc00f001a002c304885f118e00cc7d58c2d198639641748bfd107600643d680ef107e244c7ef8c7297fb0034007800b1cb230b45fe88850f4e20fc884891301de21fc8145109985a330c14680331f560ba4007800d0016182442f8c73118d2ff6006800f0016231c27e860910be21ce3b483fd0c42161428a4609801a003c0058441185a330c01c94410cea3ecc72c8bfd1fce21cc2f491bf0c112ff6006800f0016231c01c9441003224bc01991091f8a16143b284fd0c422ff2884c6750d8a184c678c4090952018496c4609956e422a019c00f001a002c72c8c2d198600cc489831901de33c433d867510e2217c304908b180241ea304cfb30c7a079c3bd860899e300cc55c891280671884006800f001600e48c287ad125e464c89e908b0b4600cc6789441221100ce006800f001630b414b80330bea29dc986524f8cde37ca89ed19310e20034007800b118e396414b80331fa6327c42f92ef194a0c742b1913ca3270034007800b007200cc6ef5185801a003c00588c7107e30b46618e5905c60a1401c9185288219bc42f8799038a0c745df8ca4a30b30b466183911cb20b8c142877b230930b67e9800f001a29a40058aa7122630b4729885f157a18f433d866f1cb221c47d981c50bc22a5c4634c2d801a003c00588c71fa629a45538913185a32940588fab05ee464c8458b15001a003c00588c71cb23f4c5348aa7122621c41578c9f19e1464e006800f001630b47e98a69154e00e401991932882377c98651938a42006449785a3001a003c0058621007200cc8848ddf8aca377a616c3151859461653a8fb2985b003c006800b2325213e6cd88728c4346142a0800d001e002c01988c7249e422c2a38ca5109e03ec310484f801a002c0078033007215048c288c7249e422c2a188711bbe005c2a38ca5109e0b7c18e831506363eac66189131cb209cc9ed86790ce6217c7d981c518594f9e28882aaa7b74614006800f0016231c927908b006600e42a0854310e23b2c2384ddf8cf6377a97ccdc910e5493e00785411207002c0068902a30b33642a0800d001e002c46385451206422a462c4f708d9213e4628fb3001a003c0059185002e192c4275185a30a21c42a0800d001e002c01c863d0066377a8c2c8c51f66003c006800b0ca2213a462c00b14d2003400780390c7a18da0f7c00f001a002c63d88c5001e0034005884f001e00340058d5f05e2244c0f788ac96271564589515982be16728a3c4a9095e176a554c42f08e2005431886371d46099c55440dd81c203745b98034a12f14d40c38d16a12b02bc28c502f838618027cbc319092e2b740f98cdc9ee336847b4d02f0c6d3cd67128e3901c2)) (q (ReplayFast.packedGroup 6 0x27329c9c66313ee1b8c9ed89f11e062cb44e64cfb8f4627fc3f08f9921e225c415c86190c2e0c64348866b139a33ec5ee52e5802a3e3c4fd89df0f463e6487889710cc6255401d83e927260ae4187831913462734972912d13ee19ac7b853938f5227cc7c789fb0f4627fc3f090f11f321d1430793931ee2368458e86dd0ab634a44f853938f464e4c7cc4f8f8f4643c47cc80ef0cea4bdc55b87ab1f1d3c6618d8f18988b0bbc6224db38d6e36caa20c3db07c2096c14053d797ee26e299cc7a321e21b0499c84070cf2184a99cd0f1267227dc9eb867513f61b8c87893d70cea27ec7cc933913ee25c44ef865113fe1eac4dc87e127b627c478189cd070e40fa9edc74714b14f5e7cc9339272727dc4ef801913e64e4c55b89f0a7271d2420e85a300aa150453f9022a6731e8c7cc90f112e22dac4fd89ff0f521eac4f989b90fc24ce44e6833b04e60e1c9eb93931f094f5e16f83baa727156c57c89f0a67319ac55c4b2b887241d459543eb89a6061c00542578e721cec27783eb04ae1a3a37ec3b90c6e368c8d093388df71bec37e800a9c5f19144088e2f1d554e3e0bd817905b94d4e57c8a08a637263c4c3898b0b0a4a5269ec7031a790ebe03d807d075d4c362908cd30a514c2e7648952a5f327ac4f789e50886279a979c38b15f1490e14292f29d43152488b4e89861e3bcc03c81851d4101c63b284fd0aa23ee428a8071015e02a474452038dea0e4c54251ef8f5212343475193878e42328c2ca3713b64a7c4e34d7183e235c43195097886a422e29b85b719eb14ec84b85368ee71dcc50589630a9627b2382c1790bad1316370895e864b25842a989fa81d7141c936908b0a8214ec29b859f030e44f414185b10b6e0c9400580eb216a39cc31e86710dba1c149a3840b05be0c2c2628a33144227f450b89db145e1fa43498b7f138e49843d38a36898b13148eb43258a0e01042a0908b24da14dc29d81870026464c67a80e7002244f48c28a2113fa285c8f792030f9a4adc1b68324a40728cc8c1941b146d461628380410a82422c93685370a76061c009919319ea44f48c29183098a0db43e691ef96ca170c23651858a0e46149368541211614ec0738d770c7a14dc0c3913d0506475a8c2c541211649b428385370a76061c009913d2309470645e85dea32744f43389185808211c267ad26d0a82422c29d85070a6e061c67a913d8cda42d267accf524da1504845853b01ce00441928cdc99eb00449368541211614ec29b81870a0e010485a866d221244f42588cf4a27b02748ee51098486075a85ad3631a2d422e936842f0a0f141c4b189fd0aa227b27d9cfb3141d41ee51a8a151f7227ea814c7030e0a002a7ffc3a100153f5685e863123224d0a7e9c63307721c2a7d9c653142932460c48c9080ef01dc51c4fab8dc228ca03acacb142901ce03980749eeb033c7db4077a71e4e4a03ac07700ea002a7b0c7731ae53ca635d84f50e713c3682f83a107b93ad62a78c6890f30c7443c4e598ad22a8a708c9fd0b0a285a6e3c7010dfe002a6a7c5db0bb213dc2b64cdb8b46286266cc8a507b532f62168d6c996b255c4b989e113e24bbc5014bfd941e195c4ba4acd9446195c4c04a49861a372a520ca49148227645668fff151225b2572c75b23ad290652089cf159a1dbc5fe89dd0f461e9c6b18ae5139647046368e3898e719948eb4bfd8eb62ff44e589cd1482273c5668fff23ae12f42a989511e6a30a69fe89d497fb480c7ff875b159a12f256fd363212d29065208acd933e2b344c38761197a1e9c3d187a5136a275c4e88adf13a6178c5fe89cf0a0632325fecbfd0aba32f43d189d715be274c26287a71ac626d456689871ffe267c3b78da5018a14e42cf87dd0dd2275479a89cb2862273256fccbd0f46275c26287a71ac626d45fe899f1ffe1dbc63989cf0aba30a456f8da498e71e944e887a313ae168c614c99f288a1f740ee86dd0dd2406c4ea4bfd92a22ff42a989cc97fb267c566898712a232f43d38d6316c2273c3d189d7136a3ffc3b78da5018a2ff42ac85390a76167c21791b113a92ff64e58fff159a261c3b08c28959b3ffc4cf8783159a25445fe896d064a131465e87a7136a358c14693d709ee15646398ca5994a16e42ee81790a71329600585b71d1531ce3d189d700f2069c2ef88bd0f8a09e439f87430e0218f46e489d4834f13640d34ae592da3ffc5724c2d836207da614c96d0cca31a25fec96d1ffe272c572cab113992b367ff84c5197a27344b68acd1562272a566c96d0f46275c572896d0c7a196c56690cd13a52b964e6875f1ffe267c6e48c6913aa3cd4a074acd89ee159c45e92d90bbe068445446598cb231a2534d261139924be3489260922700b401782c911a909563e982550fad240e337814480871d8402148ef81623ee2456c9ab0f4a269c3d189ad12d223bc33d89a3134223044d489ab0c8a217c4d2855b180225342a888ad0e1123be3cb8ab70a8215944d29243110a10744d048c19182231e33a86c5219a18543cc88bd05621f32460c7a5134e26ac4608ecb06323c0c4d0879b134a15044d185a317c923064d589af0dc61e9c8a99337125522b68a9879b0f2e26844d58411115a26a433a89af0dc61e9c4ce88c113060c6499b8cda91831e9c4ce879712d219d43cd82df0eda051499b8c291c21) (ReplayFast.packedGroup 6 0x3b6418787a306321e9c414870f0e8a358c77e87e9242d3bf641480390ed2275c78f8de49db3342c0074ecf8c2632be202806297df1b746d04b9f8e8a3d5a460d2531f51003e3d187a710521d1400789bb140e1b845cf866b157223025cfc8290f46003c50386e112e628143258caf001e20a43d18a070dc21e9c4dd874525ee2e7c460ce93139d003e3a4800f0cd63b3c2d18bef0f3615042b48fa111823bcc062930c91832fbc3cd8569001e2e7c76785a30cf219ac414870f0e921d1c4604bef801e2e7c76785a30cf219ac414870f0e921d1c187831b118323045f7937a973f19e418c836d057218345cf4ecf8f4620a4007866b0cf21e944f18a1310d62842749c7e917ed003e3d187a50f4e20a43a2887f25ee2ae43cc8d63001e168c4e8888994261fa47ab400f90521d1400787e90fad20a601c87690eca1d7c3b68749105228cc4cb8a1f146a1e9450a8e931412168c444887f25ee258476789ae9113282433586791112441a749c7a70e8a2adc781855b0cd637fe5918fd099f726bc5398a08905320a467d415586da22a43998155057533ee01c876921e2324c3af8a210f4a283c3a3874501de286c3d1910f004a27945aa885f16d249042bd482980721d943af8829146e3e645b5867519f62c5447d84f70aca21fc18c8dff1dfd33ee01c876513de3e643af8a3716d628ac33a87471e3246d44c091bf156e2832414c82900721d7c3b689991d9600e43b6875f13321e944c78d4919f61886a2c862099f71db44c9875f0eda266433a885f156e2632606c23b04fd20a636280390ebe231c4bf8c0d0c7a19a433b882906da2e7e5cf87cc813b4204009809d23f249225cfc36d0b3222f40e991dd0c320ae418b8ee2905300e43af87a3145e28a437487a5142e27b442f8a0b0f4e271c3a289db070e1f742cf8b9f0aba375c4144b9f8b52167c01c875f0dd227b442f8a0b120222fc4a0874512c6141c180803b0c461c247498411286614fc0628b9e981b1b1430a81d10c26433401c875f0f4e231c4e3897f0e961d14a31836d0f9a12bc72b806312c605743cf82bb13620b7c1c88c0d14ea28a2606c9b11dfa2e845b78e75085e282a1b1d0cd28c500e676c8cfb13ee475460690e700720d8c1b689b9139a0e1c3f38a848073518467d8c0d007247543c1828300fe27343f38ed913ee439c3a293d680ff0c2c15c860d03a601faa30ccfb23aa3b644fb80390c7a268c3d189f9255f37244b850e78f464aba01cccfb0f060a0c8ea8039139a518436290e712e1517e05d945ea8c300e467d878305064754606945728c2518e45e92d90f9a13d4002546199f63b644fb91d5007227343a289fb0fe21b8c9ebc7a727ad517e18682ba807333ec3c1828323aa303401c945d86da1f34a2b88bc807333ec8ea8ed913ee1e0c14186bf0d8a27ec01c87a513e61e9c3f2945e9db333ec76c89fb23aa1e8c3d287a7256227cc4dc87e528ba2734a2fccfb23aa30343a28a851a520e0c49f89f115fe0c2c3cf8a490346353405e545d8fca1d145fb545b817201caa2bc6d12811439e67d91d50f060a0c35f869113f61fc433092b117b93b6667d87830506475460686690d8a433445e87cd06da00145ba92d888a311448734cfb93fa3b6467d89fb28ae3e645b590f0a8af27f476c8cfb13f619bca2b8ab91926516633786c50c2a2af455c9009156e2ee43808c2d0df9515e4fe8ed919f627ec0778c930c4319bc36286150c2639645dc8ab701de2eac18f86fd03e64dcc0ea83e9048208ec87987cd0c421d0a704cdd10f320c7c7048f7126e610cc8d05453a3b20aea8e7c30f239d511e18d85691f0933eea2389cd0fd227f467d89f90dc23b643a28bf7179e1f544dc838b0f5a268c4f985a313e2156c3d38f9921e219ac58e544793fa3b6467d89f90e8a1b84a2389f128a619ac55c8abd1f321e943d389f3127e402aa29d44713e227f467d89f90dc23b643a290f119261e9c59087a50ad227cc2d187dd07063e5c49f544793fa511c7818c92a88f27f476c94458cd62ada76cc9fd1db2511281fc0c51f6d3b664fb8971207e27ec3258cfb13f23b645509446a88b27f481f89fb12e227dc67d89f9288a511e89289a2a88b27f481f89fb139a1fa44b8827313ee192c67d89f9288a511c76cc5650ab63b62a23d03f1646262c4fd89cd12e24bf43d389b8a88b27dc4b8903f13f6192c67d803913f21c7c4ff533992e2268c8968d96a4832c8c64991ff8cea1e5a81fd03f12e227dc67d89f90f361e5c31e867519260c3c920503f8ab600644f9854113e227dc2b289df0e92023a78ccf9921e219d497b4e0f9a1a27c267dce0f13be4ce43d18f9919f607f487889711e3219ac5b5903f236a0c3c66381b913f6273462d8d8512a940fe3d18f99267233ec0fe89ff21e23c645b589fb12e227347388f8d13713c664fb87a31f324ce467d81fd139a39c44dc90f113fe3c6481f8c9f13f540fe1c387e3207d3c6670789df12e227dc32889f1003227dc70789df0f463e6499c8cfb03fa273473889b921e227fc3f1838727b647fc36e86b71fce19d412b8db299f73c6467d8e0f8aca1e8c70790f09e331e8c8788f9926720c6c78c9393a8720ae2972c2e91af13e3e0dc8b2c99f73e3c4fd89df0f4625c4331895526724e4c0dc8cfb25ca10229c9d0f11f324e4c3358c5b1572))) (q (q (ReplayFast.packedGroup 6 0x1e1611a87df0fca2604141897c8c1725ec34d8976846b259c17f8d7f1afa0b7c305878481b70f5c58d805d046a0cd43d68c2320ce036c09e4785929206944b387610ede1e143c383df07b61dbc3b08787047a2c6e83482d48f0f0e740a2896a8f0b25240d2878508aa25c44a481a50f0a16044b389810f0e0f6c1ce8b9512d51e1e4a481a50c1a2c6c00584ef0f0a1dbc029878707060f145aecc6d0e7d1e1e19b8981129206943c383de9637308c4a44787847a0f0c81a4785834a18344b387850f0e002c1d280df07b60f7c11e88290ace022408b815b20ce0dfa414c1a51b8641ca3c3c981034a1d84277813b0bbe176c4b785410aba16cc4b9885d12e225d42c2876f0a2a089422288948f0b069430687610ede308c00584ef0bbe176c2a084d70f0a3364365917720111e162cf8af68c17259c17f89491afe06946be82df0fbe1f944c0897d0c1a308c00584ef0f0a22f430585de8f0b0dbc80647458f9a0f14967460b8aba182c4b9460d84f64362305c2df1afe259c17f8949034a1f7c4c087e512fa11543d289750b46140c3d1897b0f0a1e1c3b084ef0276176c4b784d709a63dec4b8897921e625dc2f183fd09bb2a5c151851a88ab1f2480688bc882709740054283834a0c5c1b683e1206e09f445488bd08c904ee0d285670bbd00ce01989548197125c5ae8aa6818f25f44b5897b0dc23a4a03fc9eb13d241347ab40399ed218c2007c00f229e00e43af807f0f4e271a03fc455105200e43af800f0eda26648a78283163628bc3a2807f0c32074c45e8db080ff003c01c875f163628bc3b68999229e0a0c414870f0d9e2a3c368800500fe25fc09d80c701961fa451489db224a068c4d88aff23562eda09dc383070e0e444ed89b103462bfa065c0390ebe003c3b6899905060744306914f151e166c367845510522c6c51786e10e1e1d1406387e90f4a276c50b81a30fba167c2d18a0b1faa407c05c807d07721e7c61640c7905200e43af800f16362e7c517407f801e453c1418455105200e43af876d13322c6c51787450c2e01fc7ab800f00721d7c14184550c2e04ec33689ed0eda26644bf914f00fe18f454781410d9e1b4448088bf128220a43a587450fd2276c8ee91391cae389c05289b112c603ac16f8da5058a032c0f181df0076031c0838195106220643fa841309ba0fcc224413b80721d7c0078283229e1db44cc807f0d9e20a43a58745145204ec3f489db2272389c4d882df14ea25fa09dc00f00721d7c58d813a88ab00e43af800f0506453c3b6899908aa0e1c1c8807f13b626c4a2e836d0616184415c4455801e00e43af914f08aa22f4414876d13320a0c58d8a2f0dc21c3c3a5874517d2276c1b687cd0d9e2a3c30586110572395c89c81a305be258c4d8897f058a39d453a87dd03ba282c514859f0772407a5f4c82900721d7c0078b1b145e1b845f44ed98cda4d0a6d8c6e11d26276c232c36d0f9901fe1c3839113b626c41b6807e88ab003c01c875f0eda26648a7828306e61b443e680390ebe1db40078999229e0a0ca2b837303a620a458d8a2f0dc21d1415c8455062e36c222ac0390ebe003c141876d1332074c8a78373057e02942c0805d07e23b8c05e840308aa1194008924924da145a6d8ce9313b52fa63a28e929637003c3d1914e8e930c041dd42458dc63a4a007c00f00721da43a489d3048a279464990f112ee1e9c4df92a3177226a447b8a1a8e93003c01c87691926091497089e4848b003c01c8769192643c4414870f0e92110458d82450a862fa44e9831906da1e9450785a315722c84952895b0cfe29cc4d4879f1f2e0ae41d1907707c20c842e780bd0f9a3526008910897d32fa43f4882897d3003c87880390ed22fa43d28a0e97d300e43b4800f21e21e9c5f4923116362be41224be98072003c58d82450a861da464990f110521c3c3a4831906da1e9450785a31a1a286c590856912b629cc7db89a9018a3e5c55382b9074607cc83b910907c2173c3e64b1b801e324c781800f00721da42908c9321e21e9c414870f13a61fa45b48b230f464972007c0390eda003c58d8f9910521d2c3a28be90fd2261c3d38ab70ab6259c4c2866b0f362a844c982df1b62260a5f4cb1b00721db40078f9910521c3c3a287a70ab62aec4c28e411d26298c4c38aa113052c6e0078f990f4600e43b6898d17de00e43b6800f0e9226345f4894b0a8e29cc4c188290e1e38fc6a4866b0cf22c6a6a4c0390eda003c7cc87a7130a20a43a28abd1d26261a5f7c5a30f4a263a5f4c00f00721db44c68e2d1a922fa44c9801910be263a5f4c5691575003e765800e8e8f10445f7400f80721d94007874713de2fa45068ed91d1e1d2497b887f236a3dc4a0b89648e8f00e43b2800f17d2283476c89ef0e8e28ac97b91b5237e26025f4ced9001e00e43b289ef1e06277477f8981105200e43b28a2b0c9249645f44eff8072003c3b2898100721d940078f0313ba3b6492c896513de20a43318e8f1dfa0c3c7b884351f1e2a3277ec55b0f393b6600780390eca27bc07d8ed91e0600e43b2800f130219ac515863d13ba2fa601c876512ca0c0401d8829165a2fa40dc81dd03ce473c8da4ed98072003c3b289ef01f625942a889810cd628ac3a487470e8a28348df841d236a0c3c7d08c3e801f003c76c8ab69d1f00547474ed98cd6) (ReplayFast.packedGroup 6 0xf1c8a987930f4e1e8c7ef8c8f1e7e032c9988b9f1052156c3cd82df111615ee887857a9117003c65a839114ea25bc4b3887b92920ff4a1e4829a662323c5f7933b17d22f842d18f3d1b9232d2065c3c7019610fc33d80891c16069418e8a770ad2450c22a818710511e4e21f80cb001e311418c836d02aa1f3415d858116420294399c5410a310f1e0658313087e0f1c45487c70e6634d21e3c0cb15420c4c1f2855b111a371421f866f0f9a229427a83c70c1a176c23383a50e8a16fa233c2d705aa119c6ac43c787a60f1c0ce873f05ae0b54076826708cf00440fc43e58b9e1152113c5991149043e08782da83df32ec00540cb887e19ec065896f139607bc4a983011b8a278c33789e70eee11843d389b7209a38f43d180f3044e2d9c5918e951341089e3bb900a83df10fc33d80cb08c21e9c07d8e3c819707bc1f280cb01f637143d3843f0cde28444ba83fd001e2f94187930f1f25032e0f783e507fa003c21f866f0c7a118461080cb061e3e4c0dc87a3044d032e0658c2103de0f943d38297188a10fc337863d08c2454c6b18c570ab622b43d1879b05be119c4ae89491d2a253a233d153001e119c3c989c088cf15446b19153001e119c445890d12d625ec5888bdb171a07a42c385830d3e072454b446788ce3cfa065cc2103de0f943d3843f0cde1184065887b15d6315e3d18c8e95d710fc6aa87a70cde311433d863d115a1e8c7d48aeb1382392c4dd40cb887e19bc31e8461061e3e4c3d18c8f166a0dcc49b902d0195308607d81ee90f7003c4cf89d5139e26d41468c6287cb1e9c21f866f08c23c6444684611b8a10fc33d866f16f20f9419f8c5687cb14845b48b2283df10fc33d846103de0f947158c21132225dc4e9895b05ea1e9c7b8887a984307bc1f28e2b087e19bc6108d969fdf4bbc4ac4d97932625e4977895c984331140f783e51c560ff40078c2112ce50f44a44c2183de0f947158e271b2e252c21f863d188a308446889110f46265427083010aa200ec1fe800f0a360644734909a98430ff40078e5c87cb371421f866f08c230840078a0f12ea28441f2898e98431e9c21f866f03de311433d84611842168c4468fef26613dc614382f7107d365e1fe8c0883df118421f866f22a6003c62287a703dd31166e2843f0cde1d5c6738fd5203e40d462284fd134e079c7b88e0b1b2e27427b8cc4509fa40d421f8dc50cde1e9c5f24c45a06a10fc3378dc5203e11848028f71139a31140dc92df201b0c641b682b89ee31d5c99c4c45887e19bc6e2901f206a44b44d1867b201a3f54673863d1c1631147b850359b8a339c81a882b20cf156c59150359b8a10fc33d900d08c240147ea87530c7a071454b8dc51faa339c7158f7105f640d42308757139a1e9c41f89b8a06b371477a8ce6a03f284427e89f6a01b278c27e89dea00b283c27e89f49fab25d427e89709ee3255427e89589ed328145dd8a069c5f1bec39f41c198120ffc0e281c11c020aac0558e2e9e334a6c4df4c219842280a71ecf7113c9251e4a389f49b8b10fc3378018996b260c4b489a3129a4bbc4d04b9f973e269a21fc7970ad21e5c2ad843e97cb25d44ac89bd134e119c5084b9f941e25d44c789591eee27ca4a3c98b139a3c644b8482b931e13f44c5443f973e00943cc82df0f46118453e843f129625544ad882b129110fe23080250f4a339c5cf8bef0f320b7c3cb85410f4e21ec21f83b306263f7c4a381fb17ca26a25f7ccb513192f964c1896925de268a4a3c9e113c63b246e2443f88c21e9c3cc82df004a2e7c43d843f13ca26244ef9307139510fe23087a70f320b7c0128b9f10f610fc7b48990887f2e7c71e879905be2e7c23080250f4e21ec713843f1106262a21fc4610f4e1e6416f87970a8200943d28ce7173e21ec713838725de483c3bc8bef087e03944a3443f97ca10fa43dc985137226fc4b5887b136d2e7e012879905be1e8c3d38461061e03bc45683191ac6323c5aa8b9f1f522bac4dd89bf12d626dc9bf89c095d71ae45754fa992ae257c4a9895d0dd229627c7c07b00f21c327b8c989136e25bc44189ca9ed3274c143883e9e33220c4dc4eff92d60a1c4b34e3d929225c44b992e712cd389e4a8898725de2732610c98d184225ca6d8c9d1070e26f2610c9bb1106273a5f4c97b12de44744b940a3814601ca5cfd40d1369039636e87dc806b039401a4b1b801e1d62463c3912361212e50285a314210cfe19f8a0e83df3f7c0f7923e8c4326a4610896888c319d43cb86210cea1b1430a823b0c2622f43e688c70f320f3c0ea92d9002a1182310c6c50cea1d0c39d862100f209a413387a50c2618540dc87a7118e1e643cb82df0a822adc2b485cd001e339c23087cd00260cdc07682dd1fbe0a9c4a5898f131a3b244c146218d8a19d4699873b0f46188438647878fd22f723c2c9891702262a1f7d03b00be0564802437b81d2038c07382d303ea07cc535800b00e61e1431890f31c7a41c41f7906908f60dea3c2c0730016371c3159191198e101483b81d306f707f403181a307ad0c8633b911e81731e14850896d046a35dc16f87df0fca26044be836d16a20ae4190827d117a119445486c50e6a13645e980b9126e177c42582d886430db415c8b51176e0f64190819d213e22a427784650e7e22f48408dc706f51e163c287e712d9)) (q (ReplayFast.packedGroup 6 0x39043718eed1f6942068b187d4a0e7386c3ea4fa58d6e1afc8b18c450f521a448388fa514d34d9453492b89b2f365c4c14a69a4ee29a4371838b267a25a27d2c6b70d7e31148a9907122c61ea43488fa4a0e328d40e0899712c226bc4ec8f4313f5416e4e884fd1399413e87791cb24ce14a45c780cf12a533ee67d89609aab35544a8896d05de267a81ac1d1036d40b64ea89cf12a2267c72589ca9fb70fc48684c458f5631127dec5a3134a0e2c4e74fa5962e003c51589d513ee438494a4f3f89b2096a622c6bf0f521adc3488c45231a1e6278eca1512ea25644e88ef198b6278a622c00f06320c3c8b1916d0f7a3bb46228585142a25d43258ef0988b454c6224ef1942a25d477889d09ddb43844fb425b87c2096c1ed4e2da6a628526dbd08f0ef626ca6a4d08f0ef2283209ac13500e53366544897898eb37e4a2d82ba988b27ec49f8b1713ed2c2e4a5903d129d2b1620193868e9706942b385d68daf002c3818b4e875b156458540bd8dae265c5a8836d05721d2c3d18465188a26bc1d680bc8e971b5c4cb874b14651d5618384bc8e972d440528db68daf0a1c56243ad86da1b3c54781a319b20f841d19076817b27ec15c82430eae1d543a58a1f075a1b5c2568d49017a069409d85df13d64f342a08c749b6f0db415c8581117a27ec11d81d3039a0f840d285cf0b8a337429c8f23141131161468ac58f4e2712421c4b307b60f640ac823f00c50b863b7865b1589096e12d9076838315a40e082e1144e1e5c6cc863d135e1e8c62241c190860c741708019142a27ec51a8585001e07044f58e0b1412150c5e380a51a0702247a3484385c2003c4fd8019142a28d42c289d922c6210c68187ab253e2712681cadf242d210e421899715be27ec1708019142a13f40e089eb144e0e0c8208aef018a038c504841d19f3168c296484393b20b8400c8a151b6e27ea420c63d1a05130632281e7041205cc65984c1108507060e0856b863a15ac3cd41c192fa0b8451381c1135e079c4ec8cf9208238b45b88841132d38b60e0897d05c2289c4d78e2d143e249c3d5921489170ba41428eec838307047d28f1d132e0b8400c8a15143e27641a582e1144e1ec487e8f5d09153c762b588809e330c542b580e314923bcc58590f49c5b223467c82e11fa137fe2c289fa838328d44ec844105c2289c07a893d11fa22ec6ff8997001e27ec4be8d0f1fb626bc1428e2d0382287a6ffc2e10f4e33e42b58dfe9b8b0dd415d4db79eb628d2617c1c50ed630ba170c88d05c226bc78c89d91b6e287c54982df063625f44cb82851b893c6618e806f13f6287c21189eb0ad22c844cb897d01120b8c71ecf47014a0aba704c66b1b0a36de3358e2d10fe38246db86fc85c3158c44085631b1635344be8563132e26bc14289d905c22aec50f8dc5838a1dac6e08a350f4e371256fc76f14661ddc3bc877b144e28244d78adf1a9b0c542b18dd714a63c646a68e3c9e33158c52984371bae06248e94adf8ef626bc3bc8a090eee289c3b78a3315be3c6478e866b1e7e3ea6074943e9e7f4d241dc93631e7d3dc684e83a50c6e42d479fc2d321113c663bd89af0ef228243b7906714652b7e3bc8a090ede28cc2ad8ade9d2b0dac1eb4adf9d2a1dec4d7877914121ddc513876f14662c8c78e85370a7619ac56f4e958ef626bc3bb8a270ede28cc74a8f19163a18b424b4f199d2a3c6478eccf926b53c663bb8a270ede2aec5194e958ef228243b7855b146538f685e853519a136460c4934899f33644513877d19f228226e2c883138936463b78a330aca1dbc6c88a3299f31dbc519855f0f2e19e44be8a1f13f61dbc5198dc514124ef43be8a270ce64bdc4cb8b7d12c20c5467c4dc58ede28cc2af8e1d144e1dfc3cd89af061e0c547de89969b2f0e2c4c34d598aca2a8a35cc6b913b100364d7800d13411ae64e28a0912c21ae44d74d35970226da65dc77b196a26a2631c4350c61315e0ad8241056e0dda622c0cb12fa37245164c21997226525f4c987050a32e44eb4be18fd22e7e3bf92a6973b1dfc30e89871c822afa5c2c9b9129e26dc4b592ef137d2d367bb895e95d71f844b089971f76271253bd2bd145529d686f83d122b242a24a3cb8513b922b62c292009117156c54c4829905225449c1894a905320a417d82f712d920a64c3830112cd1fee00789f70eee481a3c9c953171a256a3c2c9cd12a22d344c34461932e1e144c8443f801e27e44fb8cb913450fee337855b01de0c7c3d043c788f2416a19ec779139d08461438d8e81971e9c41483c70196311421f866f08c2003c4fa89f7131617844dc8287042238ac4f8877d0eb1084606587a7137220a423089f5087e4b7c4c5866f13ee25c433d89df124a228c0078793076618f4387895505f600ec2f082111966456c19e8b9d04ea0fec3fd4829878e1e4c1898aa1087e0db40aa83e50f991e4e1e3879320ce1e9c0658461128d1e4e3c983c7019631146e2843f0cde27cc4fb888d13e2413c4aa4793819610fc33d89de878f20a43c983c7019610fc33d846113ea277c4b889a3139a17848df89f118023c72414c793078e032c21f867b08c2382c4fa89df12e2268c9bf89f08f27032c21f866f13ed0f1e065843f0cde27dc3d380cb12e2268c4aa89b9225a1dfc177893f1621032e6228dc5087e19ec337863d08c2) (ReplayFast.packedGroup 6 0x26f427e800f069a3c0c2ad8e0b130a2a844b5894f05f602c44ce8fdf0076154496d8103197206e406289c30a7614e414088150c310fbe3f48b16869b0d344ce8019137a27041f78313112226e44db885f1a1626ea1f7c34d133a00644e089bd1372003c1f789b710be26ec2ad9333136a2b5c2b543ef936a2b5c2b283ef0ad7032c4e48b2311590fbe4e28cef13924a8c3d18eb8869b0fbc4a789c1137226fc1a685510a8e26dc4dd8b1512d63fac4e2434d938200644de83ef137e003c4dc8d070eee13f42f08897123223646cc863f019615ac4e489b50b0a1ef4046834d0d5e1da4408463f9a0e0b0c3bb89c519de1b8c4e4863f1255366616189c10eee13f42f092369a0f253c4dc89bf15ae26d46838cef13921e8c6cc89c28c7f26fc4e2863f137213f42f08f0306320db44dd942b164215949854d999fe225aa683c56b130a46e4921456b9e060c644dd8f3110be26da1f7c019137226f427e89bf07de158c2b589c10eee17844b58feb138a032c4e4888121ea26122b5c3ef0ac636644ce43ef938200644dc856b136a2b5c3bb89bd1376168c42f89b71a0e267418a8f3907dd341e4e089b9003226f42d1856b136a2b5c423456b937a0c742b589b710be341c4dd47f9803227044de896b15ae26144dc800f0196271444b891911b222343d1894f13861fe476589b68ff317a417a86e30eee13f42a8803b0faa06441c6838f204a0fe41f98759159e0a2c3fc50258aa202c45554f53834a0c441ef4f3f8aa6292a708c64d1a3530462a289ba860b253c1828a4c8987130c12788188d53195435481c3182135d62a780769553157c020867315512c4e32d8d7290cf16e40708b12844b0234112880d10ce3c945424ccf871e333a648c28b01560aaa56bc3b31aea40943f480cb13891c4620193a886f706742ed437594660cb431e8f53146625fc3258663145227b456b837b0f4628bc370927513da28cc3d18a2f0dc232447a98375248d1a36217855921150dd6a2b8ce306ea017c1858f3f22710dee31e8a3312fe192c514866313da2b5c0078f53146e0dec3d48a171c221c444d8868d14164a7c4ed830b1bf204cc36e86311ff610b42148b4f213e241a388ca37001e298c38887bc8e97074c2038e5686f728dc31e8a3312fe192c514866313da2b5c7a98329145e1ebc99586e124ea3d4c5198a2f0dc2324465089db06f634c456e437b8616331c0e9837b078649ec3a5842d0016427c205474ba4f618c49a1913d099615fc3a58f6686f70c2c217837b0c6d32468bf9157085e2ca47148637176a099c020868d22924d0c29f84cb284e0302346c42f0c6e2ca41338bb50dae1a340748c910c2a184c29f82d7056a100c0c180a295af003c7a98329133245448bf9157085e2ca431b8bb504ce374420180c10a7e42d48a48ad70f4642041a08a36a1ef00d409680a29ea7271c3d687ab145e1e9c51b8a33001e38445c147698ed23d4a6e0c7671b813bbe3b38eeea1eb1d9c61246bfa2c61afa645c76b1915439e007931a907f0ecc41f47158c7e1c521c0d15f0701413e290904e80ff4cb403f4e1f8eca387a3edd1530fb5437e8a99268a1b3003c90340778f0601da2bec2f50af9010e3c18042974300545d0491f8fd2247a757c54f112934a63278dc88c131de47b242258eca182209fc779044904de3b28eae82671de46944073826601ca096c12d00e5039e09b80728183039c03940b5816a01ca05bc0b700e5027e04f80728123024403940138026030209ec013027902fe009813e8023004405f50bd802204f2076c01101d92cb651a8b2d130142a651a898113ba2cb659689eea13725d42c28970a11351344e85081942e27f47ae8a36a0f710ac2b0853ca0e7003c25e5031a062475a824c21512b93e960c685d69b4f29449f591d6988b003c6344ba9942a1f8450c46bf936643dc55f89dc87df1f4c82491ea85030a0462287a90d8629bc36086bf0d6e0fbc8b18aa1111a068c189854128820cdc82f8ba90fc2265c4b089fb016241ea5d4c00f133626044ff89651d0e27221f7c00f0d7e311435b83ef0f5644621f7c7a9188a1a441f7898f24c2262a1f7c28107de2ea43d48691150223ec189926113a12ea662286b70f561fea1f7c281188a1b0c53786c10d6e1a447e383ef13f627dc3fd89710dc6356c4e683130346417ca204b0b838225821f7c6910f52311493087ab28290a06765828122a61afc3d48c450d6e1a441f78a771616266c4d98da713012c2e3f081c1132e25844fd8a150f2b2bac4f543ef87de1e54508926113ed2bae0588a758aa23ee23cac3ef0f2a1b8c4fd926114291e568a987d487df454c908428187de41cc1c18fa5188a1ea435f86b7156e1eac49f8a750502014c575884285031adc35f87a9188a41cc7d283ef156e0e0c7658a6f03461eac49f8a750d861b043ca828107be2bae16f8aea94eb454c58592aa8f2b01f403c84f917510fbe8398ecb1f4a31143d486c314de1b0435f86b70f560e0c49f8a75034651041ee82df0f2a0a0403e83ef0b3e4204575caeb246542068a9925a94eb45640ab908107be1e5453a85df09921762840c28100fa01e427c85df0bb6156c2df50739d9602241c18fa514de067c18e83db02b63d1a585d2a91616477c4c29419137936fe0d18dbe94d3458c8388a6922a63e6c8b190732102)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0xd846778c411846371c348909f0fbe267416d86650a16153c88b44e983fa0f142744d3f988207fc3058cfd27160bc41b08cef18c20b7c8aa86911a7e3e545248deb036211ec0718e77078a0ae273bcd33259e41ec3404d3f83fe345473b8cfd27163a7c69f4e7783fe33f49c58d998a8a142a69fc7df222d34d62b38dc2923716b448d4d15940e1a6c5014cfd988203ec6304c4183fe3184677860b1a5e0bf4401938a81871a6c1fe80c3140d142e4fc869b13e90b6e4f4869b13c907fe6778c6122aa4eac511898103fe266c91182fd27164c444f7865d152e27fa0ffc98119de31848aa82db06c20bc49c5931101de2d544ff8c0121de07fa16dd15505be318467782db234a037c7e281a50c1913b61d183a5001511ee84f8a4885b711ec8aa8c6119de03ec9c5850b0d2213b416d8f9520f6077426b899d21fd0b6e8aa8c4105b513b68aa847b09da318467780fb27161a4406280e3188228344ce873900ae51547fa8fb685b728348aa84ed05be03ec9c5876f14621a444ce87391456466402b94550b462eec0ee8c5f05b5310626b8d0088f73184677915505be03ec0448cfd181e28346118dc727164eac3488c4108162b7416a800b018a07cc8e2843313de4e2c2a48cef05be455456b847b224e341e7db9454988327bc50685491846371c2858a2301f6445484f84ef0e7e0f144ff81bd28862a5c16f8c4099fb02246308cef181e318407d938b0a161dbc4c089ff03ff28ac4f793a303fe49ba677cc6119de26044ee830305ea4e2c07d899a99df31843058cfd19de274a67ec60b18c21a6c4eb8cef86060bd49c580fb1a5d318667e860b16320c0495a8cef06c233f458c860b05f634bc183938b05be45545d58d151a0e3182697d283132134561ce8bab1a2933f6677836122aa26044b282fb06020c1c4cd89dd271603bc67e839d1a2b00643d74d0781de018489c81cd19ba3bca67ec96513020c044ee915505f6266c16f8cfd06d2345267eccef06c226044b2830727160bec4cd915505be03bc6304cef99de2604177896499df182c1778b1898c3125c49b8f929633257c34d895a95af07f41ed83d9034609f40314ad185e20b824cec67109da1ce20dac35715d20c2c1ce8b3305aa267419a825f036a08dc583499d933a05fc85e499d814205fc09e46f396321bcc73b48ad9f860b5240ac2e7050a05ca3fcc6f315811fbe3b78f1a869b16a41c787d682970bf454f413f84fa502c3a1405b902a04fc02d94450296267402d855b16460d3202dc9b91376052c4ce83bf138a04fc446894f00b627243d189c31a6a26fc3358abd115a26d202dc9b91376052c4ce83bf138a016c09f87e1172626fc3358abd25ee1fe44da47a1939247944c2463f86261e821a6c14b133a26144468b8482970efc4e2813f029625ac4dc8673136e19ac4df83fd001e36bc4e1834d0f4627221a6c34d0c7e0efc09f814b0cd6003c02d8fd88c7f0d3456b89b4869b052c09f8673136e26e431f834d0aa2150c4a78e0b137518fe4dc813f0ce626dc33589bf07fa18f41df89c50ea613f469f8c60869b26e409f814b0ce626dc33589bf07fa003c02d85148297052c55c834d1371052e55b89b9234e253c4dd854715a20b0c1df863f0fde26d41758d63029518fe8d3894f13722adc4dd8ad10a8e1e947db89bc877f0efc551813e877f15a44dc805b027e253c077855b0c7d0e261c4818f077d335618781f319a9016e02d89b899ab0b545538ba3830a03b244bc1b103a9016e09f8bb900b5052e4ce877b027e24ac36e8ba280b7225c09f80ef136e016c18c806f26de26fc0a589c90f460db44e18b178bc62cd20a5c05b027e225c18c806f01de27142c289bd0f524eea02dc13f00b6156c0a58abb137d052e09f889712d626dc07789c5001e0ff40a589c90b0a2c5c4de414b827e25ac07789c50f46052a58bc7a9029736bc4e1405b936e26d409f889701de27144b5936f04e6016c3359447129e00ec1808c5b041e06e40ee8a8d1a5e185a02dc9b5137e04fc44b80ef138a25ac13989bb01f6253c01d830100b60314067899d1b062a9a02dc89719de26ec89a854307fa04fc07d894f162e03bc4e28bed014a052c62d89bb123223640dc8009082a016c66a4cef8b1a160c630c9c90f4a26f25f6c00f0a352c5e00780a90a35225e09f8985069a19bc3358673138a26fc4b58b85100626d446989c91b361e8c4e1434d869a20543cb8569112e26d455e8985129e02c44db8543133a033c4c282e5136e429c4b548978f2e15a444b89c9115b032c4e287a30f4a270c4de8ad70c11225e3fc894e902b2ee409f47f9930a378c7c183f10372185c8dc456b885e4a5a1a6cab7137504fe1a68ecb027e26d456b856a8c7f18fc4dd456b8ad604fc4da8019137a26e41a689c1102a271444b8585139222b43fc4897902a27142b58019137a270444b88ad861e1e6c686855b1375225e2b5813f136a0d344c287f91872272240ac56b003226f44dc834d019619d44e48585156e361497b8cfc8c7f2f7c4c2456b933a04fc4da856b0ad20d344e091ff17c227122b5c9c1133a04fc4da89b7069a253c175856b0ab647fc4e2864912d600ec5f6456b933a253c4db89b90aa227043bf8019137a13f44dd8ad118c104fe4e089b70ad626ec20e89b90a86006409f89bc8ad727044db89b90032) (ReplayFast.packedGroup 6 0x13f40448c051e8d05e628581491aa22c643ba867b05b6182c0bc8d2f168e3c0c34d8d15113228923bac50b0f62052400c945509fa2d1c34d8a2502f234bc97b88711e060d842b28d151c960b6a0bccb470a161ec43db8d5122fa0d841898f3105b64bbc30541499aa21ec40bc836102924e2c33787750f6e1f8c95a80ef1b3a142c697917d16311dd643087b102f20d843ba86dd02924e2c53188798f5a016a430c7b128aa218495a887916321ec40a4938b1aa219bc55c8d2f02f20d8417282852096142c5a380b10b0a13f45df85fd0a3921e63d8814927163544337945510c24ad43ba86dd10f204cc68a48618f6205e41b087750ef61b7455f47758f6205249c5877500b6354433786910e7203bc27b850b0f5a34bc16d945510c22bac58c48618f6205249c58e591aa11dd66a887b102923ba49c543bf85ca3eea0a4c3bf256a1fb43d8817906c20bb43ad8d510d2243a4430877515e218f416d84f7150e1b7439e826d02912bc61df92b50f6205e41b082ed1ced21861df8179256a1ec41b08b0d077e05e48748a870dba4ad43f6876f0a3e2e146a8886118c2333c68a8e3919fa0b6a430c3bf02f243a454386dd1aa21bc48b982db1c722bc21dfc7b1077e1f7c0ff8c7b10c22bc66cc8d14877f1ec46a886710c1607fc16d8ab10a1505e63d881790c1607fc57883bf1aa219bc55e43bf8f6205e430581ff077e2bc25c2c6af0d4228724cec7791a210efe3d881ff256a26746a8869101de19bc6978b85077e0e1c39d826d1ea92e166a8866f170a34540778d2f20961ec43d69455154636142858541163202c4683c585178d318e169863a970b354430581790f6207fc5528af08a9b2f0463180c10a992c263d88b0895e3208c9c5499d9aa2371c4ce8d1501d216e429f87b11aa22bc49c58dc7133a345407486dd0c5e44c416e4b098c1607fc4114af19aa2371c4ce8fa91a2926766a8817908822bc40778b09133a1f8c95a499d9aa22bc40778d2f0ef214846e386dd02f21104044899d01be15a418a819b023d2c266a8866f0f622d1c6ce869b03fe29f2578c7b102f24e2c2a4907a933b142c305844116324bbc69f8b850f5a0cfc3e9454d8c6a07d485841799aa21a4416d8179081b1bfc4ce417985b635440bc8429081a377c5848040881b1ec49c587b10fbe420468a81ff21fd05e616d840d02f2010458c90811a2a1ec46a88d07209634bc726938b0a9a008c1f88af10a1539366ef8d509a0f1ec46a880ef271605e458c90811a0e34520bccd510ce22ed40bc80b7061a2b1a0bcc179210234543d881ff1c9a0b5c1888315256a4e2c3f690fe9c9b13b480a440d85b605e46a886710d22103427b8e4d061a0c4480a82dd0c5e1ce280ac7b11aa22c249c591150ace13dc3388691202a0ea484f50159b8e4054005509fa56a1fb40cd8189235e175a726c7b11aa22c249c591150ace13dc0bc81ff0c1619c416b82d909da2c9c3ef8d9103360ea42eb858123a2196c5724b09862a108a206c2db00822c646a886910f6213dc584909f27162d2c2b2800b1c9a05f486d840c961335440208b190f622c249c5909fa10234543d88d0783fe312e3ef8c4a961313dc2b2910682f3420468a87b103fe3544338869102f210b42148b09256a341c58c8041213e4e2c5a5856509ee0fac883d21f1c99427e3f68c4a9a0f037c5b991c4961303148408d150f62354433886911d7213dc0ce81870bb61d0c2ee827d0a820f0c6834179a1021ec40ff8d510ce21a445da909f01be05e40c28187006a010431b82d1220e19c46ef84f7004610041ed8d4f0e862b5c11e905f1611441e3d88d151aa24ad43f18ddf271643fe02c850aa13f354433886911b8e18d40fa899d001542066a88f398ce210bc5da908101d23ce2840c42f0ab214ea83dc7df0f6207fc63d5025a72e4f02802c73b1a661c327c1ca1b0d362892774c0ef1cb234bc2858d3f16312d1e6a88b470cde3e0a5a3cd510f6215ec58c800f0a160064a2a90050b0a2d1c69780b11f7214742a08b7907e213dc0208e4c968f006480287b1001e15ec58c8a1b1aa23c0c18c8d151e620b6c20e8ccb06c2142c3d8801928aa1614802857b1632286c6a883131e620b6c5bc885f14063c0c5c88d2e95271d6414780708af71e0c3d8938b1aa24c1450d80f50f624e2c5498b470efe286c647831516aa15ea549c7b115264e2a75ccdc71dd23ae27c1c8611b3a2c642858d5101de34bc68a87b11a7e0efc3d6941928a93a861898b329a7f448c30548619aa21ec43488f1b1d4210dc75c8f830a6621843cb938a90c335443488ea1086e3ae478d842f05b63e0c3d88d3f06c2038458c87df0aaa21827c1c7b1033a10d429c943f0a8215749c58b191f0642740c58cd11f8b039c09c87ae9f071ec41b082f318f93a863d886911aa23c6c7fe938b0a7e3a8c29b82db0aba3a840748bb51e73371c63180c09e3716dc2dc8eb89d432c643d88ea106c13ae66e3800b04f61cea750c2f31cef142c2a78c7c9a7f10d421b80e916e6030267ec54f0a1533be2dc800a81bb10d421b80dc98c3310450e86b110353106351869b262d07fe0ff860b19fa4e2c178836118c2310473b8a491a2a45546778d3f18460b7c205800b1b8e2b7416a81f3238a32f416d84330c6218f43ef8ea09cef455469f8c6103fe182c67e938b05e2)) (q (ReplayFast.packedGroup 6 0x24d43d2863d0dc2178c45d893d161628544be89eb171a154401d83fd0d3e1a7428a84b90b0e3b0a53ed2150cd619cc9588d990dc225ec70b89e925de257c40192150cd619cc9588d990dc225ec70b89e925de257c70a810d14f936660e0935694fb0a5c90a86730cd629f40e0935a94fb0a5c90a866b0ce624d43d286e10fd2284c503897b0b460bd44238a7d111a26b2564cd9b130524d66dc92150cd6377c70b91551b3218f45168a310ec64ac43d6805b1592257c401893495931eb402d89e907fa1f844bd8939116e23e401d85510af6281c2d88ac91ff915ee2a883fd09f61d8c2bd4ddfa42a19ac6dc8a31142628b43f08a1d0ec64ac4621c585188536e695d92150cd645546cc863d1c2e1b844f587631aba0ff44fd4ccf8ef2333a6dbca0f1b36263a6ccc6732429122e3b189d5091626aa6cbc9790f2e4a8c33c899314361e8c5138d9b144935ee4d789ad22a630d44d54d758cd6184a6b0d42d004d3546309836b14dd3526276840b001534fea2d80a29a5f0db468ac25b05713446332830718d1342e2208d7499fb0e3437887d4995b0d3440c8f25110d32069ae90010e792e7636e87171b0618ea44ec0610d9e2272598ce250ac2038489e853694d3154c634482b87f629a44cc43fb930e0c7c1fd8983244e2cc44a58983130e033c3c08d9710562be44c787ad17a2016a415c7e91756265a1fdc31f10560fec47d898887f720ac4c9894b12ce260c9bc898d0ab647fc72083fa9057259c4c18993063e252c415898926f22cc6685898c9057264c18f898312ce20ac4c6855f166120ae4c980191056262c4c180411296033c2a38e5f0822377c3ed4b3193221e7433d8feb132d29a64c387e71296261c3fb898a87f7365c4c389830ef629a41fd89970fd21f52534c9871b2e29a44cd80cb0fb529a64c187e324d51f6e4c389970fd22e72086cc0102191886310899f12d226ac4d691e12701188690b92b907163c7c962410d9c1607042ad810d156e1f6c446879b266a0b7c3d38fdf1ac618844c389830fd238c2310c05b0c42274c4b68a5f8f463b82310c00f0fd20ce4481877b0c411f6e7058ab7021a19fc6a691ad0382458c534805b1b6e297c8d687db0a15297e4d4899f14be260a534c10d1902458c0e087ab22aa29a46568a5d1662259a656c96d1dc2261a640c7ab26812cc648f899494d326444e98a5d14451f6e3bd8144821b2adc335855b0112382c446810d161e14e429d859f0b6e2cc421d8015195a33f40d085c514d2186444e82410f9a458c3ed8c8094d31a445478a6899fb04642ef815d00253206640805a8fb71eac3ed4cad89f212b4030889c821b156c3cd810d195a167c81d85dd098e3ff2656ce0b0cd6223465687a722c645ea656d15300b6358c64087a3263932068a9916322063e6a5cec993173a260a460c8c1140d318634a9132982b1d64960828513592e161349204887b10f421d4b4b92e63bec5044b47929239d44b94b198b4a289a586c7631f612c266cd8a1295d725dc7c689d295ab263490e9308952716146404a8793c62a1c3878fc6950f28448768a1290c3218c4a582ef130507c637e880700fa01e40f8937526c24f1a403cdb90df901c62c280708c4b3a3c01c460b92b202c44f945a583ce32b22d0caf9131d142e4c889970d4a46b419485a10b4a142c7ef941307221e6c16f8e308b4b16844cc899713221a94801898b24c2263c2b587cb131116864c88967235a15042ad8b131331142e4c886a500b63bd45d24361a35a0d8402d8d490a161a9492a888f11a224444b3898d0cae2e9455085410ad215944c5894b131213ec1fe857b9c3e17fc28d80a91df1142e6c3914c86c32b7c94542db9ac21c32061c7b102924e2c6a880c3004a0b6a0a4c179256a05243d8875b0fda2c32197c5b91f7d079626a870c81871ec40618b09271505f61c7932081871ec40f294550a161614543817d06c21dfc56a800f09fa030c58c8c151262052464788f1143a1a8c54940c3818634542b1832f110234ba197c1490af61ec40be836102f24ad419785fd1f3d0cbe54381490af6190c647915b038a182a0bec17d0186156c68a417d81863454220832f1bae0c540718a530112047c269817d23a50cbe5918d2f0f620794a2a8b1915d6142a0f2c1490031030e0618d2f100e2a1c20e877d088205e495a8149191e2e143d880fb1632182c0ff8b550076142c00c945503220cbc2d085a518c20794312432f91ae2a1a061ca87088205243058b5510c200bc0618b19065e447450e432f82f24ad456a869b038a24e419740c3829214842bd81490f62142c00c8ce701861614a2a4861829211045aa8a87083a1df46478624900f150c2854775819e201a0bcc7b102f24e2c43083190a161dd45438d511e063cc468a88d705b521866978b4b0f6205e49c58b470a16052400c94550b0a003c6a8931110c12d2e30587b102f24e2c5a3850b029235443488b1900824bbc16d867b09ee2d2c2b28fe50e7235ec38647759aa21ec40bc938b0292167c007850b003251542d185851a2a2d1c7f28f0305b634bc3ba860b25de2c6260ac55117cd05e63ad817902921ec4586c1ff27692bc61858ad6950f05247c141798f6205e43ef938a8f670a1460a41798f6a1ecc0a48d510f62142c00c945502f24c442bd886185b61dd61fe9311063a) (ReplayFast.packedGroup 6 0x11423f93170c7a02140438f9f128219bc49e8af50a82360c3d189450d4a2c848b187269b0711fc31e93b295eb18f404280811b063e7c4a086730cde24f4023804900ca019c034804508fe4c5c31e8e2112420214040808715ea11342fe84110c763ec636e87209f3f011c024806500ce01a4022847f262e1d7431e8c691f3e24f43388fa99f0624827cfc75d19993e6e2a2892488ff19b433589410c7a11fc48882fd153e24847c1894088ff19ac4a0866d124218f423f8f831f3511fe3358941060e11fc4844f9b988a250223fcf9b0cd6250416f830305e2247448a918d18463e7c31581f303ea122400582bd0576074c1ab81fd043e11fc3474f9f8c76426416c44898c5607cc0fa80b70016122434787ab1c6603f403091389f37104433689210cd6250431e8f830102021c2264f838a9e24927a7c5ab0b4e280278fca19133a283278cc19d0ba238ba787c31723f93bf62ac856a9a2315546884efb8aba48aa77cc1170236159c0444ee9806a002a770c9f50b0a283a761c55d1f99295e48088bf14ad2bf639c873b0c6618c427784f726be2bf40fb4d91a6c63642172c29710c225a417289489cef274472989a69bc325546f082fb12e137861a08767050e0aa454e82971962378496f4e5f8fc24952726c1b91b6538fe3bb8adf22a6286c72989d498df27ec6378b0a9c6b248449485490c2a38b631e8a9e9c4b335c0a24deb84f606948fe83df00a642926efc06100ba16726dccf951bd6372a6cbc64d15c91b66309931f0db1015e33680569abb038c16e81f51aba002a6c6c40b24120b5a6aec55d065d02564ba898f012a26f25d9c4ed176529f695492aa82b709040ad80628d7329f43d686b890eb2ee443a4d25a5e6268a53fca7f0fa52afe19f895b13523b4450148bb8f5a24aa43ad2e122c63b2c0078019225221d445d8d250fa61ddc55f91c89a4b44a40078df70dc62afa45dd129128e00648b1800f142a28d42c2929f00b622ec59bc7ab00d522ee56f87d290eb3b2c89492e1128e00648b1800f10ea23f445d893d12fa287c50a8a35144e191447585e10b52169c2c28523196620646ee880c90eb167c76591290032003c6ae8b3710ea2afe6928a1a90eb3b2c89492e1128e00648b187770dc6110c507858510ea2afc3944875928e003c94f805b061e21d478c8bfb1a62125a59bc5651d9628ac5118d09166d3576234833f1096168c2218a189a4b1f8422186a521c21ef2687c4ed1f2d21c62b2887098b32c2c4fd8a15283228225f4c99b14624afc4d94bdd8eee3a4a5cec585253d2c762a38f7494ff1f547de927694fb41047164a7589e2101c23a4a5b9a4a27c249cc9fb13f236245e74879868221e247cc0a5004d0efe1df86fc907b2a4c02d47b38f56016a1dfc3bf08950d1e0ce8f0c848b00941a386790ce6016c95082df0f66343c2b28d970eee09144e9896d130e071414392788f67003c8a98fd10fb61ecc0a28339266e1e8c4ea905b17d11ece3ed81450fd24cdc4e987b312d91f3e1c5926a8e2f198c5ee457d87e23572262c0cd0192295a25cca0d13e22e4c501444b8c2e06c46e8406b80d62c2c56f8389146a1e9425c84c5135e112c38b8a09019e3c3a225c44b0a821e5a262c06b1616070490a844b0dba4bdc71f8bb9156e4d649588a0918b207cc6e883bf87e2378a1c4c06b08960e2487e87cf157a070455b912a87134ac40358b0b071238fc0589215098a26bc1df87ad097216145ef8a091c3a29d49a843bf96160efc02d44c580d60e2456f8fed098a0c4c958806b16160e2471f80b10f5a12e42be85411f7115f6225879c898b4ac40358b0b071238fc70a9187069627143d68f5d09710e260358adf0382485422586dd098a1c4c2be8c5903ba0e2470a9041107a1eb47168efd1c6a0ac4616935d04ca0cd43eb8a5b0b3e3d3a41ecb0b135e0bac8208adf26d11c4e55c90fc8afb01ac58584c5135e15f450480cf2562151c22587130f5a3edc25c471383822ae435c457d9c2e4ac403581c1242a2aa49a883fd145a178c3d89155001e2d5c2ff44c588964bda1c4c44b157109c66d2805a80d7112c138879d0dc21c4c518806b04e20e244bd831d062a3854962857c8713112c53f8e3e84e315a4035c6e112f6112c90a86e114fa2ae470a84c50e2628c43f0893911f21b94373861d060209c41618b1d0aca156c9a88a070cc600ec667827300d620f40f6427188961b8453e8ab91c2a26b437386e50e2628c43f084c5001e4ac4962830104e60e246c6827110361aac2c6929494fb4ac400786e1098a1c4c51887e1089638fc53e858514261eb402d920b280a385455b8abd19ae4a2253ec00f0dc21c4c51887e1242a29f455d90b694fb1b842628e3f2562156c5ef8a06831f0e3c0c78b3e8e27112c8d38712926b10444ce47138f4a12e495884fd0e2638543f486e108961e643cb85410e2e281c2d18a07126a0c3c79e4935940e1de400787a725111c5e2258ab68e271e9425c86e108961e6455e8797063a15049588713156e281a389c4fd0b463cf2225c44b126a1e9425c84fd256112e650a86e11425112e9588a7d1c7e12e490a897b0ce627a407d895f007615443358e1707fa24d4516863d0dba113c22587170e2610445c6915d173a07741778301041626b470a81b906da2f1225cd2b1001e48543358e170ce6))) (q (q (ReplayFast.packedGroup 6 0x343c48e40438a1e06e40218921094625045b5893d0cc624c47104b6b8946250433580cb16d6251448889311882396455b891d12122494494834b1b7524c616f806e894724c43f284a312792bc60dc8e209263010c4908665008e01a40248067008a01940ec881b094624f43708ed68947010c49086650a1e06e471086690a1e0bf41788303060e244448a891d1212074c6118e571b8e114e5ba86c70e71010e229850f0946356433686371ada1b746e38701036230b4859892912820c8402187e70fbe24744a2819d074a213e57f8723a51e0752021c76f0e46168c49687ad12322a145fb83830086247457889108e471dbc3e944a38372128c7658940894724f43368661010a020431b81dd0415114e2168453127a3b2c4a086610a1e06e404280811c42082c16f82f10606077448a891d09da0b52229c4531ab22502229c4290a1e0c84336892509462514362861308a2114c3918fcb00c51c8e02e92d9034622f46e144a3885e24a428783210852128c48881d303a2018ca2d87230e4f1f7c02c472385be0c0c15d836b1239143e02380690092019c022806503b2206c28789110e4625043938945109e39fc49844a3808e01a40248067008a01940ec881b109e24c417e8761094624f47998ab1124139fe39189410a1e244417e87610e4e2514251893d1cfe199449089251e671f7c10a8059121224a4769c8671b8e344a74bcb63169d39fe39189410a1e244417e87271b07233c4a247278a1e244439189410e4e24f417e804700d20124033804500ca39ec98b81c50cb63882393c76105fa39aa391c04700d20124033804500ca076440d8723128a032c49e87270d221a4c74b89308e4f07643918945019601ac49e8085010e2ee449086630e411c8e2878911008e01a40248067008a01940ec881b0e4e39fc485891d1b0602140438c41127a01ac3914e7f85c60bec48a888d1211360e3f0893d1b060b7c5d54d838fc224f4620c66f0102020c6ce8d591212248449280b10aa2041a485c34b05ea1f8c1e0472780d2019c0328049008a1a4474b8c408a1f143c4a0872701de24f43f08945201a1fa448e47278a1e25040ec872701de24f2393c04700d20124033804500ca206c387806b010a021c3918ed70d221a4c31e86151261143e28789450fbe011c024806500ce01a4022890b262e143c4a2875b0e4e2c4a485c50f128a1c9c3ef890b27e6331a287c50f014a1c9c040808315ea360c3f3891d06da0ae418b81071211360e57a872720e52d7e3ae8b1295eb0b7c18182b906da2472287caf512120c1c5af850f16be2bd448483070e4e31ea5afc7e7123a1f7c799894495eb2bd448e83030fce0afc19b83c095eb0c5c15e47278e4e0bc41818307122a247448487ed9f363e0c494883712411c9e3c1804700d20124033804500ca1c9c3f68f8312422bd44a28b5f12464c5a5afc0eb0cda02eca2b8ce295eb3e0c49087ed1f3624a42a081d90eb62bd4492856b10ce24b42c28b291a26371c544893c96531d6c23f4af58f0603aa3f6c7ed0fbe25123f6c7830fce24741b68af505711c9e39387ed128a0afc1b687e712391fb63c187ed123a0af457ac31701d51c9e3c180850e4e18f4330865b0cca24f4498892101d6331c30a8321062e0c343628b5f123a24544a28d7912311c9e572850f928a0afc19b836d0782247223fc0c30f7907663d1894508fe0764287872715ea2ae44a0875b1ae625047d48541128224940758545125210bc5948867216a426429e4af58e4e076423f8af51572250257ac72708fe1e8c0ec850f128a198432d8665127a24c449086b706423c44a048e57125239b4484472788fe1e8c0ec850f128a247439389410eb60c0c544893d23ae19944908f11125201644924727923a11fc39382df06021e742b489088e4f076448e847f0f46143c4a283c106761eac48c450f928a143c48e90fd0fda03bc4a0450f95721f7c4a041d98f462514042806900ce01940248045010e011c287893d03b24c5c35286571b050766287893d0f462514488876703b22bd44a041d98a1e24f40ec87a3128a11fc04280870e4e185436e86911f3d1c9e287893d03b224443d1894508fe021404386150d221eac48c87e1207a1de439389290cc639fc490450f83b22444034806700ca012402280471bfa4c5c23f820703ba2dea103c1c5010a0204103820b05ea0bf417d865d123a250448493111241076e32d924a83b311fc034806700ca0124022804711e6143c98b81d903b606c403082431da624f437c91ef0c693b4e3d1894508fe021404386a50cae3ec4319448d8d6e123473e450f91e6244423f850f1da639f449e4ed3922223cc28787a3128a11fc04280871da625046ba844b0d2218cc36e8f9f8fc21c8a287c1b90c221e8c4a2847f091a24f476989410a1e1eac54e89189da71d9c57ac2fd09471fac544448d8df21ea434784a3091a37ca287c2df0f31122648882fd1da511fe3d1894515ea0b7c023804900ca019c034804508fe4c5c31e8f9f12820c0c18382f105fa2474484891512221f7c9ca8c23034a1d8c28786910d4a24f433891f30c1a0224808800b15c21224961450f8fbe18f43de89250b0a24b42878c8512513e7e023804900ca019c034804508fe4c5c31e8085010e19bc49e86a51b071f843934af5808e0124032806700d2) (ReplayFast.packedGroup 6 0xbe601688f51c3a238401788f11a9a300446a88d1119a0b8c32e8c4682d3154471d402f805a511447a402d8eee00bc01688f10c8a2332016c16911d200b40178f4911c21944466402f82d223a4016802f0062103c2f088f10c4e1b8c45d402d801e240417c88d5121200b417888cc805b00b401782cd11b2233c3d3890485f305a447488db08b60be4466808927c60c0c60788dc8efb16dc83742f988b605a447488db0ac20be49f188cc88b7236c22d816911d2038c1d6890b0016066c2dc8b530efa2332485c8db02d223a42a0845b05f2038c1d6890923ae1f943f388fd11ba13b413d8f529213193c466445b91c2153c47242f985be05a447480e3075a0be40cd85b9023e177422d853c85f305a4474800b05f229246bf90c304b23d4a17cc4ed164e23747ca82f891db16e498148db9192233418393e30aa62392469c54119d51df63be88fc9177327c47e477d8eee00bc01886e32105095e1408fe71b661eac12b416982d223b4281877d005a00c467c4169917624043be852111ca15140b442f985f2234245dc61d003121c6290854302d1218e4d185451349206e2a08adb0a0d1fb661089928eeb47a44f0854f13e11c9631e86131475195e50a80cb142d143e1c593c526c9128e3f08c588913336c5064207840e26ca226ccd707690f061dc908911a63b821dcd1610f790ed645d8a7e8693185c1f48a8c840f2e4c4d442038ec616346c041d98aa602c42fd4087801e2942040c42f166101a63b786dd163e3b9a033c54f097901960cd85de80931f7c25e40478fca2942013c027121901162598b5c80871b3c2324027804e250404389291f36021c49480271282020418389090606247416f876f00ca019c0238069008a01240218ddb034a076440d88db1242159c10187e50fbe24f44a2820588aa370a101c06500ce011c03480450092010c6ed80271282193c44a892483b3009c4a0806500ce011c03480450092010c6ed864f03b21e8c886894483b3009c4a087df0f462512043c02712820204183890905e2245417e891105be0194033804700d2011402480431bb6193c7ca8db903622bd44a2875b0fbe35cc013894101020c1c4848303123a0bc448a82fd0fda2442040c06500ce011c03480450092010c6ed80271282193c04380811b05021e0328067008e01a402280490086376c01389410c9e24f43f28e5a8103009c4a0876f00ca019c0238069008a01240218ddb0f4e1e8c48c881b0dd2020448e87e717ed020602380690092019c0228065010224443d1881b004e25040218ddb1a5224543278af1010b0db489b4081804e25043b0829700ca019c0238069008a01240218ddb0c9e475c3f3891d0f46206c69489151c424ecc0dc86c50c2a19dc49080891c6a34446078908804f009c4a280cb127a021c0138945010a0194033804700d2011402480431bb6032c49e864b03b2080c040891084070194033804700d2011402480431bb61ddc0428921004e25143d18f031036236c49441d9954224540ec8b2112210766021806500ce011c03480450092376c0138945019624f43258348810f24743f4806500ce011c03480450092010c6ed8027128a032c756893c810b15947658027128a010c0328067008e01a402280491bb64c5c2f080cb127a1b8c3258085010e1c943f4891d0f46206c590869319162442013c027127a1f840328067008e01a4022804900863ab46ed408381620812040c0430102020c2a08edf0ac6242449282fb192d009e013891d00ca019c0238069008a01240218ddb010607644888203040e24843288edf1c16242449280b116b10d260328067008e01a402280490086376c042808105c60d22103c06500ce011c03480450092010c6ed867b26222c5455e890910c624a487787751229080e488806500ce011c03480450092010c6ed854115422454171877f03ce080c9888b1512122f34494420380ca019c0238069008a01240218ddb0a822a8448a81e712220b8c04280811242194410741d9804e24740ec854116410766013891d04062ffc0ec42038cf621c20ecc06500ce011c03480450092010c6ed93170c8a009c48e89211e06484a013c0430fc6242c4888027124a00644968f5d05d22454180890905be1f8c0218337076a2f1457c89291b7206c47ca4027921624443f1804307823db419b833b07062464013838b1229009e5e28027092e2bbc0d881f91d12498c12f83350f5a053c09e4043808e01a40248067008a01940ec881b0a1e06e402193170bc6080c4a08207127a1a4c5334207808e0124032806700d2011402193170406250432d8489040e2514023804900ca019c034804500864c5c10189410cb6143c0dc83b91c421f9c48e8307050624221dcc047009201940338069008a4c5c32d875d23ae0bc41818307122a247448487ed1ae5081e023804900ca019c034804500864c5c10189410cb6143c0dc81d917ae206a101c047009201940338069008a010c98b850f0372080c71086570cba24f46ac89208407011c034804900ce011403281d91036010c98b8085010e080c31e866f127a01ac34987208407011c024806500ce01a40228043262e0ee432b8203127a081c07789108773143c0dc80850102082c0ee82df0f3a15040218081010e18dc1dc8411089a2484211890905f60bbc1808911122a)) (q (ReplayFast.packedGroup 6 0xac0138eaa8393009c0e44915804e387a489c02727f5035601380d48ed300ac3b4467d804e00ac33e4355804e0d522d7c027005616ba436c027005621b2488c02b004e3652486c02b004e3c92284c02b0a1100260158027001100a601580270051242e0138e42921300ac6f44905805638da480c0270056367a400c02b1001000e01580028ffb00ac3fe47f580561fd247ec02b004e295240ec02b004e207240cc02700562062402c02b004e2012409c02b004e204a028c02700a120460138810901f009c407480d804e203247ac0271ba923c653e805a888725e44bb844312f923b6531805a91d3194452c48e5965e2632470c99113a63ed4511448b932625e42458a2a91bb4e246ec897691b72f5c46cca2313fe4eaca218604917725fc45d8a2091ab19c434648d186060b82466c96d15a2267a464c567274d22ee51791c314511e2e16c8ba305a9125e5538497111a2e8a2b0cd6f138d0be66bb832c847f48e402bceb324c500be17c823f005e003c3c1805723f61a3217cc23f062e0be40a4c1a50ac205246e142f98f0608fc02b800f005e0be48eb81fd034a158418b863d1d3e37e42fc8403263e510217cc783047e015c0d2800f005e0c5c27891d71d3e101c2b0863d1d3e37e423584270bf1015e02b8561062e0be40a491828f13193c51341d797e6075a2fcc0b7156a046a24cc64727d511ee7538a08865b1e0c634832d12fa0b8450f403d893200f21f5cdff142909864b98661141108fe02b802f0f0611ec02b85f909e204ec25284b30b02159c0d290db0bba08fc017831711921ebc19082610c7a2334347878b11760af2130c31704c2003c2c080570ace069439c846b0df20fac74f811b014a1e22466c6fb0e6206241ef48c9862e098402b85f909e206942b385dd027612cc2c0802f06ae0f6c1d0800b09ae1ce431e82bb1177029400787898f123c8c54d89fe8f132a6c50645f98ace08fc0d2802f0bf2370c6ef8e568bf31e0c23d456ba836280a11fc783047e34043d29183047e340401783c2847f08fc18b87830b3e16cc2da800b04c215aca0887a3230631443d689c88ad70c5c2d985b50016098401784c98f061ec423dd1830787003c1e18973151228221e1c00f00b2475c4b8866113f509862b381a509ee37ac6e1423f805e015c4d9875b04c2475c4b4863d0cb608fa130c7df1365015e2b38056847f19844d48169135d00be01782f10ace015c4d983170fbe06943b7823f0b3e09844d78dc307862bdc1ed43c38b021d6c5cb4261805e1984387823f0b3e0bc418b856700ae26cc3ef81a50ede268c13081fd06ae0da427885df096612943e986dd0dc61b844d589ad112a1a3c4318e33085e18ea130c0b904b651041ed82610312330c26485b31bbe177a11fc567034a0c5c2ee8d0109e207f468a420589e204ea05cc3e1047e5102017c31712e200bc2a0854512e6069402b8981040a370c4be80b90ad616c44bc85d7088613c44bb81fd20c902e60178541017206941028dc300ae2604007831721360f0c2eb84f103fa11ec832897688f7260451f87bc87871dbc05c802f0a8206941028dc312fa167c6e780b912d21eac628896a85f3069418b85d911da04ec2db84f1001607f45e14205862e00bc2a089710a8a25cc0a4897d00ae2604102856b0b260f0c4bc81fd088625dc0e982b8840b00bc2a080b912e2015c4c083170a8a25cc0a48581001e25d46ef942d0f7a28fc4bb82b90576395c0e884af094a431c05b414989ee40446f581118b6e33ba02bc1a5062e0814697402f817225c4017805708f605244c08895062e0ae40e6903700c62d4405289770ca625f436587a50221052602b80b9147225dc329897d1176003c3de897712e2003c0a485f905f2217428a447b80ae02e401783170572075c11d8f0e82233f544ba8971001e3ee428c89810b02119202bc0b9005e0c5c15c82bb03a2074c05b8e57064225f44b8800f112a299431e897916ea509c0888ac4805f00bc0fe836d13020cdc3c18407001e1efc3e086910b02426ca108057034a13c42b387890bae11ac2d88d66805f0db44c081fd066e25c4017897b08f6225245dc58109e7069469a447b92ee18f43298e9f12fa1be427986bb0e710be64bb86531d3e3c444be402f975e25da016c65f199900ae46688e50056240401688f5005e18f4332865b0cc2238447888fd05f211ec46e87e71176016476988e8917700ac480847b11ba1f9c47287f7119121c6217855908e511ee017863d0056240433288e10cb623c433088fd05f22394007847b1192154c19084bd0fbe241436288a509ee1f343a1862784fa22f223dc02d11ea00bc31e802b12021994470865b11e2198447e816911a20be43b7891308b7308c207cdc720f10be60158901060e0bf418188c911a223740b4c3210063433472b402f91ca003c0158901005e23a49e7854518d21f943ef87e7060e0bf447e890511ba232414188d0805f00ac480802d11ea00bc178830705fa0c0c46a88c911a22374071847b1f2a01f421b81f3216100be01688f511ca003c0158901199a2ac463491d711fa23842a085530fce10bc33888c911ba069427b8d2d1a02219c84b8dc3227a2d92015c02d11ea00ac5dc88e0805700ac47488e50ef221c2015c02d11ea00ac018802f11e2387447082f91192233432e816911c9) (ReplayFast.packedGroup 6 0x16c3bc877b1402269c2ad8379131e23fc50c8aa10e920ce44e843798ef228043bb8a110ef6269c6a68959055a25d41f78f03178a2aa44e881b91de1025604a83ef141e1a943498a190f46284a04ac70f0ee2003c04a8b710ee21c3c007809511121e1c1bc48898e1e25d41f78a0f25c221d44e887a3123e284a3c3c0f50f0d0de61bc8a008f0f1dc4387809500b625d42ad8f03164627444d38d5304e61e1c6bc806b0f4628621bcc3ef141e27cc4f1877100b622ac2bd8a190f46435a156c77100b60fbc50788ab06f2222450c82ad01f62ae478189590c7a27cc4a08a0113c6226450a8ba90d4a15ea44cc3ef141e0de415689f3111225044f18f03140203ec4ac897501de226450842ad855a263a3b1c391194d0ab64448a1911fe28543b8805b050e25d41f78a0f038a1d8c1bc8337153a0ab416f82fb014a3cc4681895891ff1dc402d83ef1cbe283a444c37912ea0fbc50787830cae0db44444379866e1dc402d89750f0627445cf89a706f2195c3f488fe86f325d44e88b9f134e0ba43b8805b051a36c419b8a1906f21f8c6098a1501de329c5084b9f866e2e7c3a4c7711b6227444ba87830cae223413987e90e9225625cfc771066e0fbc1bc830f173e315c1208ac7126e2c8c2ad8496973f274450c87e30ee236c44ba8b09142a304c1808b7181f62562584c30f01de4732493c1c50ec60a1417182a6868f1cfc27784f5068e002a3b8c7ab0f4e0fbca2a8927131e1dc44e8894121ad1dc6493898f07de283c50987a728aa28644ba87e30ee228440778a1500d6337a493c7a707de284c50c8975141e249c50a8a8123392bde4ba83ef141e356433789e313e636747f74a8192ea0fbc507865d0c8a278c6ac8a10924f0fbc5078d9b12e922263d18b09131d1dc64ba83ef141e1ba43b88927134d1b9637288fc90ff25d41f78db68c4b2e044f1460b8ef62dc22b1c0c524750fbe3c1860b13a22a043bd838b0c4a28442b183ef0cad158e3128a110ac62564540887f142a25d44448a0126f200944f1488990fe327c50a487f8c16274450c87e30c4a28445cf8a808c4b158c4ac8a810586182c4e8866b288a28045dc89e319ce21fc50c85a1282e189243fca810c1627441c5877b0f06195c3d188888ac7182c43f8563142121fe4ba860b13a22a041c5877b03ce2dc44c7887f0cea2f8450a4a81934e2a0450c80cb0f06195c30589d10f4601ac57b830f0f4e01bc02d8bdd14212bde4c78a811432182c4e887830cae1fa44ba8af7183f36b402d4af795021e9c50c4a81934e25d430589d10f621f8c5408a15183e156c55d8b2314222bdc3bb8c611842025260fc9a715023b2c3058c1f061e01bc07d8f9303723c7260fc9a7150228043bc8a150c1627443f187b1131e2bdc04a905718412a0630589d10fc619d46c292f712b2263c55b89f31402333c8c3805b14021de44f9898f0c1627443f188ab150202346108cfd14ae2a1c7a78818950f1de43f18a57121a1f4a2b1cabb0ac63822305c7831d962a1c3058a10950f278c50b8c1f10062a1c78183191f4227cc4ac85510c3a339c500841d1c9630fc4d34a8793c6285c4ba86510c3a003c60f83b312b23104500841d26f2269c73b8313142a1b8c5438c7120a92a1e50a8095150e1e8c5d44c41942e003c60f8c4112ea3bd455b89a70cea285404a91251d9a2ea2620ca1713c625d43288ef5134e079c5dd8c218f56284a305ca170cd601bc55d8ab9157a0b7c18e8541131e2564335897517722adc4f1860b28a2429a60fc7770ef6284477289a6980350d430a4bf38dc619249ed4bd78cd212325e6c39117870bbc6534baf9c661a3c3158f16974722943e64b978d961f325b5c39120152d76854896496b303140814b518dba23a2598c0c11de52cbe03587d495ef28643b3898e95eb01f403c937495e325dc3b5896695df25cc48f8a0695b7254c32a8b0a953727843288a04951b0b440514a7f80ba4f5411d88a094fb50e489c471f8c9e25ba38ecaf31b8e3fec00544bb9a1a264a223c4b10c2244e201ec647049a17a437187770eb6111c01e424d8dc61ddc25d87d2807b1d6c32386e3049a1ef401e871c849b191c12686e30eee21543e98777103205d483e424d8dc61ddc126871e94db14dc21b903a916f01ac53648b391661ba445b4a779d3e1e42536cfab145d299e3bb8fc905b1295e35186a1101929566be897f24fe26c251fcab50a7124960e88a6c91f7339c0078925140227844c689570b0a307a22fca1113ee28147768bdf12ba367418e8a2b001e117c2a189e71b563cc451f445f93ee28147768bdf12ba367418e8eed145627dc5088ce7001e3ee428a80a507e23d1c22f80891fc623ec51fcc5914ee08ae6218a1a841b079c01d82ef041a083c67b822b00e125165028a091e9628324a0c3191e6221d249ec7f5101924c64aa89f11c96277a118ca1f0196288a0e4c3fd152e17fc11881c88b431f8c1c58f870b4124b640c880c91c33b84470448b8916286a494d2b915f22842492c5a320a2278c66589588d6725f43f08980804f009c52b44c5804e1aca015c02b004e1312490c02b004e3d422bdc027005615ea48ec02b004e32b21e3c02700560f1a261c0270056130a260c02b09810e6e015802707350896015802704491a9e01386a68257009c015812a80e300ac01380709233)))) (q (q (q (ReplayFast.packedGroup 6 0x323c7ea8c1485d7032c5dc85650f2e19e459087a305220bac89289a885d715945908ac901962ee42b287970cf22c843d191250523286c4bc9377144d09c65dc85650f2e19e406587a70f46016c035937d04e2286c4bc8a27123e2892138d37d22a64a748a98e92819f033c01289ff04e2033c455809509fa003c35f8a2310ea266c14889b30ef60a141758c1714550bae70e80ce852309c40678e1d0586033c43a899b0d7e288c51a8acd13020a4413888ab012a110400791c9145637dc0a285e10de632cc3e987d50b520e6c40c8cdf04e62154629429184e2033c2af8a350d7e288c8b18e1d1e064724515898124460a4455089b28523079c571871484e3033c35f8a2304e2006433985650522458c55c8d9d0c7e488c97d429184e21eb45068779019e003c43a908e84e309c404a8a0d146a27fc35f8a2313022b3414889650a8e0bac5158df7113226cc1898423a07e299a175c0cf13fe0a444b286bf141a06f42a384890ef2149c208804104e219cc2b2863f08e2005401c4291852209c451a86bf14460bac6708a2a85d74d34067429183ba033c138831d130212245068779084628ac6fb81e71366317c16a4271891228348b189dd012a1de40268133166e2722067c0cf01f609c2067c0cf133609c435f8a2324461aa471582eb052227fc4f78a0d09121de42a188d71b6a28ac208924e8d531afc51189ef13021974067827113fe0a4404a84fd2886003c4618a350e8e353450685431d82181464c86a90bce1d2428d474784e21afc99280ce84e327fc148809509fa1afca2189ef001e25942a882711d4a266a138c0cf0d7e1d1c0778b57106a06e41388ef516b909c606787470d7e0c3c4f789ff12ca1544148809509fa510c0078270906b033c35f89ef0522025418789ff12ca154427e9443001e374c15e4747852202544f789ff12ca154451580cf1a6e20d2175c981019e27bc35f8a230cba0bac9118747106b419c50647478d7e4eac4ff8291012a13f44f78a230a86023c5c68a2b01de4552175c6bf144627bc32e8a31001e236a148c6bf019e0a444469284852300640778a350d7e27fca21800f144626043d48daf146109c666a81c99ba62b1a067c1c90ad207242a089b312ca156c50680cf0e8e25944d9898105de07242ad8a0d019e1eb413841c993020bac4d986bf13de288c32e8291050a0b8c0e288350f5a07244ee9365110221348b188471c621222426c66f16f607744264881801e2362426c2e31e0907264d981c905220b8c18e808913de27fc35f8e3d144520d614881c900b620d46c589dc906b1afc44446a7906a064a148c29103910bae0e486bf13fe510c5118a2b13023024148c881133507264d986bf13fe510c4f7800f144625942a8893d13ba4d9417586a71456006404a84fd03920a444c0803b1cba39a40c88eb70011072635f89ff288627bc2a88af70032025427e8a231456190c2f082eb001e230c5548be7015e160c4268bc303d2072257bc9ff01622aa2353c9b312ca24f44ee936513de27fc35f9443001e288c4618af7133603bc51a9163268226045668afb012a1a9c3d589c88d4f154401d82eb03221dec4828b2d069a1a9a596c5a718a12416373926a8d4f13f447e88190d4e2e3448280a928752bee35f80ef0f524d0257bc9b312ca27fc35f8a231eee2602554c9ff001e00645558094927b1afc51189ff13023ddc590899a913328ac6fb8898924f065441ac813106923fe26982d903122c9a3a3cfb701291afe47f86bf141a1de449e91630e8e249c540c7a9165d249e3a388ff127a458c35f904514191d1e47f893d22c63b2c4f786bf141a27fc2a189270ef248bc3d6809509121d1c6da493d924e39640778ecb13de1afc50689ff0a8619ac37e844b07e2495a493ca2b11fe1afc5068019012a249c2a091ff146a458c68649278d7e00647658a2b21f23c7a47fc9ff124e3b2c4f78a2b0d7e23fc244911a924f1afc5068ecb13de19ac77289b313022ae46ce89ff133621844b2902326511d1e3a3813291ff1afc5068ecb13de27fc00c85430cd62ae46ce89810f322af44cd896505be4ca44d946bf993e511476589ef146a28ac32491c9021a25942ad88ff1642277435f830f1f2606e459648ff9d9604344b289ef130200ec4ff855113360bec0588b5913fe156c00c809509fa37dc51591c9001e14e42cf87d30fba458c5508be90f5648ca455cefd0031097e12f93d29133178477b41b1836207e2444c8831445207e40f83da90ff29141e147878d8e2bea3c1c06303fa057415d4771818620b23a4c0ab016624f2218c43119d1195e7208132829b04640a680a286f3285c3f389d0855b27cc0078095142e22548eb8c850a9e0bc44f18a01106e269a04ac3ef012a2ff45408a14812b1dc402d897507de283c3c180950cae28641bc89d1055a3eb44c742ad93e6025450a80ef142203ec01289e3055a1dc41f78a0f17ca0c3c8b543798f06025432b8a15055a0fbc50789f306f2263c7818b21063203bc4a08ce70a8228444f185e128550de604a8a1506f22bdc50843798ee2016c3c180950cae28641a0897507de283c0e289f3142a178449389a706263cc454b89e2812b0ab41f78a0f0e1e0de404a87e9175227443d18a130bc61d247818b21063215042b289f319ce50ac4f147498f4621fc50943798ee2) (ReplayFast.packedGroup 6 0x36141dc43ef939e34344ea43b985d602542c284fd04561d941388989131a252c2a885a326aa1ef41f886911aea3fa2138c27101290bae11580190f5a19ac02d82eb06be0ee46c283ef0dfa07cc225937307e20fa46d086dd149e2fdc4a88de3139d0fbea228018877308ac00c866b156e040a1afc66b156e2af408142eb803219ac1758ab719ad0bae3bc8751003219ac3d68d85157a4a4455b898d12ae3a0c4b9422b9d9608aa171c56f04e2261c4c6894b0b42260a138c2711eb62542138c5851eb22f7c4e7422b804a08ac02d87b110ea09c4455809506be0a1c1a08e610fc21acc0e08e8312c109c63d888750456016c3b2835f04e21f843599123161509c602d83611c4908ae3d887ad04e2009443a82e304560d7c44884a305d50d7e5dc900285d7025462c941b157d08ae17187b104e200943d680951b3a070433987e108d2343411542e38f62009487e88750f5a02542c282e3132e3ed44ec42e38eca16141dc4271962a1ec413887ad012a16142b287650f56030c5dc900305d62a843948f3b05c50bae3d89003018643f452e894685c707044b08a1f1eee25f2138cb1510e90916010801d0a3908c61a58351133e25b414282e3038a1302115c765045507c61a28900825725544ad85e10f25032606780c9025609140f8823104e226444b3891f0f462652138c2310fd2016c1c387a507de09c43d18ab7132a19ac775899284e31fa402d838708e108c602d80cb0f4601ac1188b23061e156c138806f19a63a4a138c7a30f4a2c8c2ad8095019601ac3f48e9302662bbc6c342318f46032c035805b046226b44b4891f13523a4c66b944522a508c63d180cb00d61fa447641f1848a0324095805b019e032c56f89970f461e94516809513f607c455b855b0f362c8c16f89af12fa0d7c118866b163107c606587a5012a01ac56f838703e10916095805b0192033c12280cb05d609c419c828718dd09c602d829704e2032c20d87a300d63a4c3bc8d8915aa255a20dc00f0fd2016c19c8287052e032c55b866b028a1fec3bb931285d7032409580cf048a0bac02d433d801e0a5c65d890285d70a1c14b83b304e220a441f429190f625ba0f8d00b141105962a88aaa82571e9c06740c9819e1e9c067824504e2032c02d82910f4601ac17584890192156c77a879b1fbe0b7c09589a919760e440b2412b8ab61e6c16f805b05d6122477a8fdf156e18f413887a5012a1e8c065866b22a604ac21f81f1135e26b44c1894d134225a44d580b10aa200ec6158c3483e301ac1c8855b02cb0b1c0628ad30a7104ae27e89f913463f5480f912513f5032606787a519ce033c122805b05220bac2448271019204ac4c8895b14063dac4d4412b99ae1e9404a80cb0f4601ac13881031182168c7fc894d1342351c4d541038cd607c2064c0cf048a016c14882eb09121e943d1827101962a841898abd0a8218f4064866b19a604ac4f0898d140e28244ab89f112e6281401d80b105f630d420d80830206188c7018165124d04ae3358cd3012a01ac2d187dd070640fc16b40c9801e033c12284890f4a02543d182711b0e26444ad823113ca22bc501833f143a27d414380b112ee0bec70280c90556380c8c785ef02561a5c19e44898f4a025413880cb16423c0c18c854119ce137c4f28a030912023c04284a11435137e18c8b21019634bc2e781a3151e1192244c54104e226a44ad8a03067e29ca175c7a5012a1e8c02d80cb0bea0bac5908ab91e060c641b6863d19ce137c244828d201a268c4d091e718fd137e7818ab916420c642fa82710196021433f84a19a5e33542e7910908c9122631e85410bea12244f08e13285627c2244ccd70a82003c13885a31b1e3cf2175c2eb13161e8c4fc80cb13f6366c4b844618ef6362477a89a285d7003c3d1827101960bac4af896100662b6c75f42eb81961e8c17589eb13124d3c4f442eb8f4a025427e800f01961e8c1fe85511d4a17d4230899485231e9413889511396032c04a82910f460bac4e9905b139a1544244899f26fa19ac55b8ec9139d122659192f70ab6379404789ce87f3074c45e433d8b060fe426f847709410bae3d182eb13ad0a4613880cb13b2272c3d189d70522032c02d8987050e25444e9833d001e416c4e680b10aa212243cc82df1b7912264eb806b130e25444ec863d1bca30d4414896d028a17a452c841100764cbc081855b184d0cf63bb833d1bca2ada175c0cb13b2272c148c6550d26178c5c689cc84e3032c2b480fb03821e6c18e829104e21e94175896d14be261a175c0cb03820a4413893350ad21e6c18e888d021a469c07d87a7012a1fa466b805b1ac60bac238caf913190bae3b58902852315a43cd831d111a032c0868cd7038203ec3d38abb0f46016c46087db26fa1fa46d6814512de2fcc4bc42718ad21e6c18e888d0196043466b81c101f625dc4e989910fd2307c3d187ad143a0cfc5e742458aca033c1048aa125461e6c5dc80190f4e0912104c5650f2e19e45dc80cb04e22c843d1829104121e9c02d839123ce260c4d48bad12d108260658bb90aca1e5c33c827116421e8c148863d23ee032c5dc85650f2e19e43cd82df04e22c843d1829100d618f4175897b135a28744ca81e7038a2eb4935871b04110bae2b2827116421e8c17585650f2e19e44bb896715e2032c5dc801922a6)) (q (ReplayFast.packedGroup 6 0x25a435281c2876b1eb402d8d63067e335c1158aeb0d4a2c344e5889b12da070e1fe8b9316023b542c7858d0fae180c2d681c312590cfe4e789a512e60cec780409381260b1a147c0950b0a2e4c19f4207841a335c03587b1051e02542c284b9040e168c28787d6851f1eb402d820d00d60a3c4d48b0d133d0a3e106828f12a201ac4e9822b1396195435289cf11361eb42bd805a851f1eb402d828d1ac608347c68d55168d083607881c10d7101ae11880fb00d618f43358019012a08341878b231f42156c7448ef32042498c6b0425792a215444e5420d8032025411580f104ae25b44a889cb133e275444d8e1b0419095e078915304ae25f44d78a2703ce3f443d5910484af454c00c809501e21d9431087ab107901ae11880f10f2e1e6497b855b05be335c03580950f520e241da406b99ae03c41da806b0f56016c6b18af9139e2d2c4d240f1846203bc00c809501e247fc5ff86750ab64bdc66983b50dba095c86f85a325ae212a078c23101de006404a80fb078203c455c831916423c0c2a08cd3051e03ec07783ef161103c61e0823101f603bc078855b07722c2418783ef83622a9c24b8cdc877308c4077855b0a82006404a858509fa03ec115876507710fb6030907e81e308c40778019012a2c8c1f683c109de002c0b187970eca209493080c30f56358c11880ef22a6147c495805b046203bc07886f5049e25e44ea92e5135503c606186870e1e2074402886f0dee08c40779153003202542c284fd01f608ac3d887651eba1eac07891d11e2a22d42f085510ed10fb61e0823101de2c8c8a987970032025407d822b194a37d4147c28f24c10f0611880ef003202542c2876500f20f0437d847e878308c40778019012a0f0418c8b2104f60fb4497873e87db174c27a8eba878301e403e823101de03ec11583c10ab62c8c1f6859f1ffa10f429c43eda1be1eac6b243c180f201f411880fb07820fb4187925101da33721f6c22b046203ec6fa80ef00320254930823101de334c00c80fb051d0cfe19f92d2851f02542c284fd04561d9441285190a2a2afc01985f707fa1ac405480af0eb226841478918878308c40778019012a161427e80fb04561d943cb92f70a820ee61dc87ab00b62bb481643b98eca4b34a27914a86c305742ef43558336037c08f433d801613bc2db8ad8848b1d941228291038a0b9405882fb0a3a001c1528c911e820d4448c42e5838a1d94122895300661974601851d152e326435886af0bce1d22138c95b16f202c4a24423185ca08c413880950b0a1d9423f8b950f650b9611880950b0a13f4172827104561d941754231867a08c4138876500321eb4337805b157a1ea40618ba4867b08c413887b1067a1eb402d83610a161ea43b8433d812a1614172823104e208ac1aa9357067a2e4c550895b17be2da21aac58513222e4c4cb433d8eca1ec41e0935685cb2234118c23110060b94138822b0eca32ec19e903d00b61eb404a85850f5611fa19ec94b045626244cb89910d4a223c5ab87b11726161404a87ad00b6142c2bd8bee85cb09c411883b304560b9419e8329012a161427e870f0eca49847ae823307720fb444789911312252c3578551212a0d521f6c76508fe1a1c65d808b07da309465a43ed915e2de426283d5893a14521dcc2e5012a49847ae82330d2209c42c2876508fe08ac1dc93310bc217b445789e500e2256a1dccaa30cde1be42ad8afc867b02542c284fd04561d9402d8b9505d726444c48c1d12950b9613880190f5a2a8c5d5805b0ab60b7c3d480c31fbe20b4a09894b03f62632171c66f1546156c3d48bab0c6218cc57e86db05c600541f681f700f22d8c7c885c70b9a15fa171c55b0a5e10e483a8b2b20720f3c1ea85910bb508c617582311532156c171809500320c7c5d5423185d61c3c17282710f621d9472c801922a6122c47080950b0a08c43e042eb84e20b943d8907105d61eb402d833d0ef640f219ec9a90d4a3c1a175c7b10eca0f02172c27113221ec417290710d4a1d9487387ad174a016a172c9830ef6261c17283fb1cb2264c4b392270b4a1eca172c2e504560bac086838908990bae1728271018608ac3d88e590032323c9668b55171a2382172c2710456222c171809500321eb402d882b063e0cf43cc427184560ee42ad91ff021a09c4172835f063e3e12172c22b0772156c3d882eb012a09c48ff810d11e21eac965859f0a7203147fe84110b4e16a47e391530b0a13f43b282451af616143b28f5d0f7a3f8411982e501160a1428288fd1032203c52b86ab14590ee613882eb012a13f41158103077247fc2a0856907de106e2d1904e87df0ee48ff8569045609c4081898d134a25cc5028957050a079c54d92db1c9a3da21dcc22b04e20bac08183ef04e20bac115810307710fbe04a858504561ec44728803134a281466b87b111f625121dcc3b9038233fa1dcc095097634343d8845f125109c61758095077219ac33a841b04e2195c4c64271877219ac20d867505d602541388b0b087e15a45508f5907dd10fe4ab8d0d12b909c604a858509fa1d9407a80b104e21ccc550441b877219d4175809504561ec477a810d105210fc7ac87850f56106a21fc3b90cea3bd433582eb012a16144c389931c821ddc21f8bf70f650ee655b83b8887f1d947f0441b93b2432c4eb43b9957a) (ReplayFast.packedGroup 6 0x27cc4e6812b13f647fc55b80250a8227c469b89de825700344b887770fc60a5c3878c6121b21eac4fc410d801a27d400c89f300d616242c589f7139a1f8c4518971196623ac054c80d0eee0d34567881880d700347da89cc806715042ad8d38801b1d94115800d0fc601ac05480c30066272c4e989d7075625b2019c12b015200343f0822b038200cc08684fb227627845b4898d01de081a086c033038215a42a0812b00d602a4061800d0fc208ac3b281f1012a161408681b5041a513c50f895b1352280c0778e4b143508364a98b67163a26820dac7651312513c4c8410d806601ac05480c3001a1f841158abd036a04343379006836b01ac3d881b50f5d07c600c81f106262af45d5863d13d6287c9a58a2c83e31eb402d8019059607c407789eb143e2d5c9b68a2c83e3259c4a589831fbe21840fd4033838215a4095806b0152030c00687e104561d9414b9359041a2fbc0f885850f72025400c87ad0cde2eac02d8abd05be00cc4ad8f2f135107c609581c10ad202a414b822b03e208362b480a90eae339c43c823080670a1c1068291038a3a0c0198606846313ec42e8b692242255a0f8cbef048a2f7c4ad41c180d602a4061822b0f621d945908231012a07c46478b55200e200c0e041f1845600343f080a9164207c2118c22b001a1f840548b21046104ae054800d0fc208ac2ad8f03025608c600c81f195460432095cf030ab601ac05480c3001a1f8c3f0822b025626244cb899103e22a8c46f9330825702542c284fd04563c0c2ad806b0152030c00687e10f621d94095810d0cde367431f8231196a0a447bb82e4846313f4138420d8bc6257c4bd92ef13d1070627e827119162e344b7412b812a3c0c5aa8803266213f409580b128922de45d68290815301ac00687e10f6202a42ad91ff0f361e5c55d90fd071228b495e83130c7a17a44d78ef70d6502a600687e304561ec405490fd1396512c8ff86750ad225440e080ef077e261a0e0c54309f600644ea808f012902a62fa806b001a1f8c3f0822b0eca02a400c8e3f012a50940e091ff17fe394c2a08569041a26345028a0727be2692106d4250835070e4ca80b112bd070600c9425001a1f8411581c1203a37d40e140a9845619ac054835e838700343f0822b00324af48808885012901ae00687e1045601ac3d480950386083407d82311bea08cc5ff89eb257a34dc80e42338456003410680fb046237d403585f50fc21f8c0e18e3f0f5202543d889cb289627542d18be284630834035800d0ab63c0c8ff90fc841b08ac03587a9012a00343f0820d0cea265c0e0879512c1083603581c305021ea404a85850eca1e5c30985410ab63f6a0e1c22b00d61ea404a8585001a1f8c3358abb0ad2156c054835f252502a600680ef0e2501ae00687e104561d9403581c316423c0c2a080a901de27ac50f87a907fa0832054c1c31e062c8418c80fb04561d9400c8095284a161405489e512b6286c5b48e4b17ea26a405291b317f61e2a054c019012a070c781942504562c842a080fb040e227c4a989e712de2d9c2d185850eca1ec447594490a2a029405480af123206a48d9904e840f006404a85851e062c842a08765289d070e00680fb0fc608ac3d890fd1396274c12b80ef07fa006482d9089195501ae00687e30fc208ac086806b16aa070c2b481f11006272c4e9896d122e27520f8cd8b130d070e3b2822b001a1f84086806b003202542c284fd05d608ac3d88765001a1f84086806b0032025427e93310b0a09c40e1895312de0bec0e281f1177d070e1fe81c318f225220f8c2870f65070e1fe8019012a13f460d410d9b32265a035c06b175503c643e93d880d700343f087b100d60c7418980f1132e258450f89af1eee1aca078c06b063a08ac3d886f90cde18c420880f1012a2adc5f78df5133903c637c83130f5a0b8a035c00d0fc608ac87e89cb13a625b403583151c4d01ae72c831e801b08c4006831900d601bc00c80950b0a3c0c0788cd30eca3d74930833704660ae40e9825b0346018c24a810d141228144538b830dc62b3c50387d503e21eca086c33704620034781831900d601bc00c8ce7012a08ac9528df50b463ee447c904e80d708c40068f03254a03c40358a031b0e256c08680190f5a1ea402d838912ee3a144d48d311f2d04361188f0314064a940788a1f04561ec43b280951a1a286c04a8a0309f637d4a248abf014a33548d9406b846200341158f03254a03c4035809519ce16146fa876524c21a945ed89ea80d700343d48231157218f418c822b0eca030c9a281b9267e0ae2006c0f1045601ac0e1855b021a081c04a87ad161e016c5ab87a9051e030c06280f1046208ac9a281b91efa0b7c1878da500190a3e061876513a63ebc50f42078b0a03c4035876508fe1eac7ec41c380d603c40e18a09139e280c14786a524c202520e1c06b01e208ac3b281c30382287c4f58df507fa081c106c3eb21a1081e07881c313b21de43d6805b0f520e1c10341c38462070c187806b01e208ac106838305ae031418d80950f5a0a3c91887a9209a2d5c4eb86a526950c6e11587651f6e150c62189e4851f01ac3b287ad00b61ea40618fae841b1de457c80950f52081e07883890fa9070e03582310456335c10682070ad20c6c3ce863d051e1eb402d8d63067e0ed44d488931342))) (q (q (ReplayFast.packedGroup 6 0x1b546e3845e87d700b403a898f012a285c1f589e312ea0bf420d8a190916193c50889f31b8e06743ef848d1a02206c525448d812a285c20d8a19005a1f7c36e876f163d122e20d8a19012a285c03a898f249625d220dc075131e0fac4f1897509ee106c3e6813b066e0d744ac89bd25ba27ca20dc095142e01d44c783eb13c625d417e84f7005a22f44f9836f04fa1d0c31e8a9f0aa615144ac8a01034a340420d83dc891306241d8443d9a3a2e8a20dc26902210fae03a898f012a285c4ba89f305fa2ac21dcc2850fdd0ed627b86770e7100b60238a1507d625d40168a19012a285c3ef83b90cca193c4f18a111c720ed450043b9812a285c01683b914310fae50783eb12e90fee05082dc87d700b450c8075131e02540ed8a16877f1f7c582402d808e285401683e507d6283c36290090cee19a44f183bf114a13d439f827b02222804508859f012a285c6738f7a877f1b141df848887d700b40238a1507ca0fac1fd83bf0b961cd41ee43fb87d6011c50a802d012a285c0a587cd1152068c1ed85df05be1504170897487d7011c50a8095142e01d44c788a50b3213d436587390e7e18f41e989750bbe0bf41fd43e587ca22942cc84f50d96176c1e9873e87cb09c41df88a90e6a34121dfc4f520122e8c39b914084e3052c3e68bd31151011e04a8a1704e201d421e402d812a285c03a898f08360e0c03a898f012a285c3b7802d14321f7c02383bf142a13bc27b84ed073e278c4d38c95102a1fbc63d85491241011e0168a19012a285c03a898f0ec20f9450a80471422285404a8a170fbe233c32f8fb313c6344c1f543e5812a285c0168a1907ca2ef43a0402d87ca01d44c78095142e00b41df8a150e7e1d040a588a90c7a068c2ef83fb8a822a7a1dfc095142e09c63f28075077d00b61c1802d09da269c1fd82711429112e2cc84ad0f9909c64f98075131e025450b876109ee278c138854f1c5a40221cfc39f1ffd0fee04a8a170fca3b34370926a805b025450b8075131e1d8427784eb142a00b44f143e587ca0e0c04a8a170ede112c50a87e507f63d5c76643fb87ca112c03a83fb1431112e03a898f012a285c27b87370e6a25d44f190090cca492c50c43e587ca28541c18095142e112c50c8ecd0dc21f94542444b87ca28541e68383012a285c3f5876f0fae167c9d285dc87f7025450b8a150fd60efe1df898e87cb0f341e28383012a285c3b7897507ca167c1fd8a0f089612260a586c50f990fee04a8a1700ea263c0ed8a1902960fec2ef444ba1c628621f2c975079a0f2404a8a1700ea263c2ee85db0a820f9450c81c18fbe357a03ac095142e01d43ef8075055a025450b844b134e233c0e08a1503e20c2c04a8a170c7a25d4332864f0cb6278c5088a0f06422d8c18e8477874a2b5a22fca0f0c822842225c075055a025450b844b119d1136357880e88970b0c03a82ad012a285c4ba86650c9e278c508802f01d631ea1dcc2ad119d090e0528ef8839b2f0463190b0838301d404a8a170fd60ab43ad83b880eb28643d18a130382283c03a8085039a27cc31289f308be025450b8653134e1d7401785c912b1073650c8075010a269c3d18a130382283c04a8a170896285203aca190382283c3d18a1306da025450b81b900ea1f3445e823b039a2b2c50a8283089a269c18581f119ba486c3a182d90c563bca03ac1c10372283c3d18a13012a285c03a824303821f14141844d1152442449b89a703460c2c0f8860d0f1604445e9444d8f46284c0e08a0f012a285c225c28312b20bcc4ba8d29142203ac17041c18f46284c1b68095142e003c0e081d3117a010c4ba846503461b1412d8a1505be39aa0e0c36d012a285c04282b9134e0c5c4f9897512b234a45088e7b142a1f940e0404380c622f402143fb8a820b82156c3fb055a27ca1fdc0950fbe285a156c095142e11344ac843d067e117c2258a0f12ea0fec15644719daa206448a445f812a285c2a2854f0aa628044f183c112b1113618389748897025450b875b162625d219fc095142e0cfc4e843fb92ea02541fd8a16887f160425a443d931e025450b841b85fa25d21dac095142e25d47368959076a0c0c17e89d1131e27cc64283fb8c7a19843328a1502d2278a1dac095076a285a1f7c095142e28044ba830307690fae04a8a17076a28021e0c837005d0efe3b083b9951225d21dac05913e50e261c48975012a285c8eb89331512193c5078a151da628421d5c8671b8d0e2604a8a17067f0c0c4ba431f80b2262a18ac31506690c766e3905c8637371c80d4315a6ba0882189c2d31f850c3e0c3870485d71ec406442e593460b8e00680c885971b540b742918d8a39ec33481d328c50a3e00790d30f7d0a0685093f884e3153c3628659141d095e24686f9190109160d2830d06ae0e741ed423380d60322118c9e70cca25e2115cab113cd083613e8f0c840f11dc2c1857283e30c2c27a84ef09da2b5a0e0c75f0aa61d52095d2150196393c1419319258e404c17e92150196393c36e81a5025606d455880f2836b13dc6e1814ba43622f2095d2150dba04ac45e85cd243504ae2a092150196393c36e814b0d964024232863d0255052e2b380f30a8248540658e4f17461b1481282830257404c0a592c6821b0e3c775406b801a00644fb806b021a00344e681b50cea04ac1f541b5801a) (ReplayFast.packedGroup 6 0x28f2303c00d14a9180e0068d568ac300342b04027801a009a2fbc00d1df517b600692e28b93003439245c7801a22ea2e0c00d1cf10dd60068374817b003405e45a5801a46122d0c00d1a9d164600687728a0f003428340eb801a03aa0b6c00d02d9163e006919a8b0700349e5457b801a4e2a2b6c00d22d115a6006906288bb003422e4381801a0e022b2c00d25a9044e00681128abf003469d455b801a455a2a5c00d2305151e00691888a5f0034465450f801a45fa282c00d232d137e006918a8983003493644bb801a4ab225cc00d22a112ce0069026894700347584327801a0c9a250c00d12fd118600688be882b00344ed435f801a28ba191c00d06450c6600689b085eb003451942eb801a28da172c00d13d90b8e0068a0a851b00342b6426f801a27f2119c00d13310826006896283ef0034341418f801a28a2081c00d144103ee006868481e3003434040ef801a28ea04cc503013215d2067ca452769032e0788630819300344d893bf1415023e9c6806f801a4ba2035c4f108dd016e006926d18f5012e0069091145d00ce00690d5146d0096052816080332014437400d80d6032c047805b01923c0c952800d1b1225544b8801905ca24fc146804b25e90066064800d019601ac9528f031b120c6400c80ef00de27ec7cb87e107062a043f0810313e1006606580c9001a01ac5908025003227dc019802c8197033c04780c9001a032c0fb89fa819f0324006846100d5032e07d8025088201ac1af80cb019e003403580fb0cde36744c5808f031e016a0ddc81f07bd03ee00c80fb05c627dc2ad806b05c61ddc104880303750826064808f0e1e07de3f090d883770b8c047805b0192262c4fd91ff031f37844fa40fb85c627dc01682e313e200940358d371006408a012c02505c6277a012cecb004a063c0dd867b05d603ea0ddc673031f01ac2b2863e804b2ee4012820901f7033c006912881ef02c463340a781763712035c0c9001a01ac25189cc80d7023c02d80c9001a27344b8806b131608cc97e89fb014e39644aa40a781920034047805b139a25c4035898b25fa27ec01289df070e0cec17a83bb04de0ef414382331146063c5528d8913e2147c6e08eef0a9620740dd80a701ee10543fe406b819200344b8808f00b6273419d838701f6255418081f7019200344b889cd094203ec4aa83010ab6023c02d838701de01ac4fb9153201d1286064800d12e2273425082e906020b944468954894303240068971011e016c4e6833b070e128407781f68943032400689cd13e2023c02d83870032040a0fbcc1313f5040e57c802c811f12840648767001a040c04782e5050a07dc87787ab0f5a339c897875889431284064800d139a032400688031316032400687b10206023c0fb82e50f5a339c4fb8941126108de0d9823689431284251c7e301911286064808f05ca0e2c00681030f5635a224bca9b12e512363bf8c2483ef040c3d5808f05ca032455b800d0c7a27e495789f682f3300437e8af503ed040e17180c9011e0b9408189cd07161f8c3bd87ad02f219bc55b8a5b0fad05e604782e5020627341c587e30ef61eac597410382062a9408189710f5627e44fd855b1e062aec6a541039772023c17289f10f021eb43d589f902061e9c07780cf13f6296c9b3410393be023c4b887ab13f2262c08189f50bc619746cd8c8b13f605e406580ce8837097c864833487df12cc252868e81f323cc07c8334819b1f8c099408f8f560bac067800d12e2023c1f780cd0766156c035841b1d963874894406b801a2a8c591806b1315106e00689df13f227ec95885c0819b0bac067808f001a03321f7c00d0fc6033677a89cc811f0bac067800d0f5a00b467389f1019a1f8c3f089cd13f62af455088910cde15044ef808f13ed03363d682eb019e00346c489f114b627e4066898b08364d9c4fd40cd8f5a00b417580cf001a296c1f789f113f2033430489fa819b1eb401682eb019e0034012888d13be25548118fb70f5a00b4067858b001a228c06280cd091a3a84a26448d950e29721f7c00d13e224e41f7841b1f6a262a20dc02513be27e407792f713ee4c6442043ef801a003c4e68e5308fd0fae02d89c6812f0b645fd8ef28127025c049439b861a0014a2f9392871307cc5638ae7016d0de614587fc84a309441cd42ada0662ad20d5c00f1ae502564868a6280eb0c2c16a402d812a285c01689d100ea1fc44f9875f27de25d203ac075055a025450b88cf06f201d41568389134e28544f9802d13a2025450b81ab14223ce420d4379805a02541bc83ef13a106ae04a83eb142d01d650c81ab00e9117e27b85591d1501d650a802d012a0de450b89f30ebe01d48eb4389812a285c4f9875f005a2744176845f097a117c04a8a1713e61d7c01689d10a8a154c2a78a0112b20e244f1445f805a274404a87e7142d106e5f589e287d7193c4ba433f89ee19dc3a041ab805a0cfa03ac975005a025450b863d0cca196c32789e3141e284427b86c51cf63f2c96c40698696182c14281aa808f0c446c6402d805a011c50a402d805a0fac2458a1908be16041568095142e01d44c787610fbe01a420d91d689171cac39686cb115222942cd81a307ba176c134818909ae002a22fc095142e1f7c1f58691012a285c03a898f0ec21ef220dc3eb005a025450b81a3033a)) (q (ReplayFast.packedGroup 6 0x12843d2818f0d16079c82f8ab3177618a432882e50fde0ed438684d7283e34042a0855904120b8c2d18524815f048c3bd84a104de16141af80c30f6213f404a83190d220504106832b00c602bc3d2868b89ea0d7c0c784a10e861ce413d8f8f0016135c26a914708d64b2417240af89ea09bc0ce81a50412010405783310cee101c1da874300d609ec26a800a8657050413784fd00c209f42ce832b034a08240578331070b13dc632433184de003c2838518865748d47869005068e002c39792cf0bb508360a0877b0246030c04a86910cd23ae40ce832b041a018a195c1230ef6030c348814284d30d4c0598eda828719a475c819d00f237ec62e8321185a10148a38f1b1b4504a63bd80c306be118434886dd0c1619a475c873b0e72058c13e84f5121a018c0a08a568247156c137835f0f62118420a84b3024604a4046c08d14ad04a6378891c8247156c3d8856509661f5204ac35f02520bac35086a30ac20fac137800f063211842ad83910c12156c09482eb0af620a41c2856107d60c641af812304d22c6c34586910cd23ae40b1846107220cc419581430f6e025452b42698246156c1af8561001e084e65b818e824704a42bd8385105209bc18c835f0d2213ec171812304261a4441a8612842716c4109818f0ac20fac18c82690c1e12843b182df0c0e0bbc15c820903fa13d456c4269831e16c41f5861504d2069441b4269a28e018c13e928f0e7609a480242138cd2317446a8eb9033a451c3948408824709bc27d82e30b621d4c09482eb0af60e14414856107d60d7c23086910282165c5e98a5709ee2424091866918ba3ae48f681af82621162091c35f04260c641c8818f03d206bc22c8123066106be8f68619037206ba41ecbc3041120de2508bcd041120d63d284a082531584137800f025220da2b4ca910ea904a63d8838510521c3c1d9856107d609bc007831906be1a443aa855b09fa20d4094868b0eb104a61c884fd066204a42308a630fe615a443b48358dba182c334900890530fac18c877b05d609bc3aa855b06be0bd42b0800f08c20e4434b86990c1313f470387590be21a2c48883308ad3381c41a8758870b0fac18c835f082a0e1441485690c1208cc18c83eb082a0e14007835f107a15ec2fa883f85d6105418c84b31dd601a241ec3eb082a15a411983390632003c250883d11ee063c7c58e7a907b12841f5841506720c6461781028ad31584137800f0ad215ec41bc5c10eaa156c548456987d61a4441b883d1bf615a4250483d86320fac20a838510520d7a41bc31907d610541c2835f106e20a617a855b105120de25083eb106e15a62b48414906f105417481d103a60c641f5826f001e0a44175833b106e20f417283210ab612cc031945b17a2031405187c10b0a04d241ec8370d223174334844119e120de3488802906b17c43fa48298bda3d5a412c321219a433a40fc30d1bf21aa240dc1131eb9200e3348ba10c251fee202889c8ff33eec10447f184de003c54842b5856a18523f7c31909420b7c177860704120c8473347e983fa31d453e41b39bf619a49cc81b316e6018c09783348fc320643d647db90d60b8a3d9caf905c51ebe5fb83ea855b375c29c8f2105591eb634c869710191ea602888690d691e9631e86691b92063a3cecff106311e6e97784a087130c3452482651f2a038c65f83888f330bec10447979dd6063a3cace55031d1a26119857789461282093c6ef0de21a242bb8127024a24b23c9c5610eb1107e20f8db48f0b01644fb4781a75e25f433289ea8d270d7c17a869302051dfe631853e8ef70d7c34a82f48ee728349db82ea8dd717a43758ac08ee33d744c5476d990a26323b5cc8513150ba6521831905d2128218dcb2706351da60718a5311fe375a3b3c67111591d860f988ac84cb3e541328a488b7f06842cb85d684af19a412b40db873a036a26fc4fd09bd05a6336816886270b3c189403d8d2a00f20cbc30d032d15be2b785be8ebf15bc3d7459d8ade1672249c56f217904f62b7813c817f15bc05f44918ade124209cc56f092500b609c802c826b04d40164487890e00b2098c13100591206240802c8b6b16d401645b38b6600b22d8c5b10059165e2cb802c8b2b165401645938b2600b22ddc5bb005911f623e802c890b121401647558f4a00b23a4c7ad00591d1e3d4802c8e53005421a803889571db46de4045895601121dcc2e70771095e35b82568e4b0e5c482471b802a3002379c7770de51c563bc891a81b70c4406d44df89be5122389cc932761116e338845a8e0b017c6df41ef862207ba35fc3e928511ae62ad892a8d671dec87a46ab8ab644fa103c4fd040d00f63f5803c803b00743a446a9861a36e2235c8c908d500ae3b28a928003000401546858eee1fe2341c77f118d008601089188d03320c171404789da011a33fc77b1f4519ee18591a480a7014c42146798cda2b1233ac6ff197919ce336942684ef018413b46399e7218e2130c26105c519be43183188cd71b0ca0446578b723b0a192c32505e91956a0784148c7f3fd417546259e6e0faa311d17506bd18868b2818e88a30fa4228457f948210520bdc17b232508d611a84a0898f32144e644598afe00b221dc53f098e116421d428f831e39541af416d85ea063c250864b02d90036006828e8c1700347274609801a) (ReplayFast.packedGroup 6 0x8660448c0f0412141c0078b91032907e6113857b0d2207e20b0c095025202b43488219056a058479c871d074a067407485db15ba33445a184f50e4633b20b0c2b5012a1a440b083a3078a40120b0c2b5012a04a434881610e721cec277827b079e05ee417800a82c31a4404a8129032a128419b800f1f1e05ec13d82671ea605841048e8707d505ee09480ad012a1a440058dcd002205ea15ac21902520cdc05680950d2219a433b84a10112303c104801107d605ec27692dd0329088696e84a0832b08cc18581f1250e01d40ca81b082f70fac10484a1066e13bc5e985db02f60f441e982d70e7e3f5c268845925ba08cc1b6875e843304a405686910af6229421e84f5033a06940bd83d30baa0f943a185591b8e03c2094c0ad0d2204a42778219042e157c2ed857b1a0205ec1e988a516760f9487584d10969086634880ad025213bc10c82e302be086c0c7860b056a0884113857a856b13bc699873904fa13540318593095e168c235826b91ae0b92110c677094223a4172421b89de1a4437f814b0e7219a42bd421986be17042f48217031e07e60af86691bf61e1c914412985c609bc27d82e3015a0254348812904660db40f881fd0af6085c0fc85412022130210bc5db0abe0f4c63241f98b2612bc2d18c5d015e2ce439c827b0e1904a617180ad012a04a41f5905f03f20824959801083f313d402381a516a6063c2ed82e510be164a094c297066e025427680ad06520a1c0fc8129041206941888f530c1a09f4005837f01be348c0c541f9866e229427a85990bb6069410481299d061282056c0950d2202b4094857a83c713b41ee4129825204441d1827b03c62e8c3e684f50e8648840ca80f105aa15641e88dc2825304a410487a707d61d5408181f909da15bc250819d030e2bfc16b823305be0a1c0e28bbf04dd07e610487a707d613bc26b814b094211943e6800f04660cdc0e28d9282531d542cf81a50622308c22a860d174604440058b4905c6143c3a2854105ae031462a40ad8b3e025434880ad0eaa06a417280a105c604a42818c2304de15bc2a180af0419028608883a304f6078c5d187cd09ea02840ca853105aa0f445a441e38b8a1f241ee41a989ee19dc19087430c4e2e8a094c75505c6140c2cf8591015e402410686130c2a13b42b791a1033a3e3c5da884e815b025405686770cd2063c0d483a304f63d4c28380ad0c7a19a40c7835f1c1a025417580ad0cee19a40c784a1035204a42d883a304f63d4c104807504663e6417d81e30b02327413741e38466082400883eb1f7609ba094c12905ca0d7c2f488e905c506a6172859f0222078c17140ad812a0d7c34881a9031e1ba404a8691041a13b41af82eb0352063c35086a30b3e11840fc800b04f63d4c3a1820909ee07c42e185cb05ca08cc7cc80110c1a0f742a383eb09420b7c19b86510dd61f7448080ad18cd083627784d70e7107e60c7859f0b723e3c17183b505ca078e46b826e83533ae46c8819d030e2b7466887230c2902be3348677031e2e3c172401180221d22050c4f505ae0b741e783d1032a02842ed40118d2229ec04a857b0022417c27a8a7b013e3e6411982eb041202bc0b08195022217542a0826f01623d7a0cac27b04ce1cfa0b0d05f09ea0e7482a82dd07a22d2429885da815f417c27a820905c6140c2d180af04f6488459c818f0cee078a057c09f0466082425082fb20be13d40b085db031a06741e883d3015e03b45994161a0be0e7405083cf1666119c0c3813d8cd23ae2050c4f516721cfc96786690e19004604a869114f615ec04f8233073a08241af801107ba068c0ce80a109260cd410c821b032902861ce83d909420b7c1ee819d0346063405780a10e7e13d40318217066a09ac09e81dd05a2172c39d86690cee063c17285e91c3210ec17140a180fa3f0413182dd066a04f405040af89420e741a3800b0dfe132c26b8d3303f2175433b82dd0a82158c1724011812a1a4453d857b013e0bac1ce835f08c209f413d80af0282244c00881d5044218546fd83350e6e07e45e982dd02223d9a008c0af034609ec04f820908c206a4284820d001604bc0088160841b13bc5e9859f2086044426b818f05c60ed40f1cd4705c902be04f823304f609f41ce806309ea02bc0ca83350926060c1bd419580c60c8410482370c3209bc28383f10162050e27e8bec815f07541108dfb0c320cd40fc840507f5027e1ce830b06ae2ba458383db07b20aec0e981d1033a09ec11083350e9204f404f4095812a02bc3a4412389de16cc2ed40af812a02bc3d382ea815f0c641af869101861dec25081230f4a02bc0d1819d1d72063c0f38bbb0c52194420882e509ee1d0c235827d2601041603882e4815f02bc09183b306be1a8423086a3101e20cc3bd8319012a09bc061855b0942295c3d286910252083475c8163032a0e840a182e503c60b8c3948f1b0cae082428382ef0076020c0828233018a3a3c107c0e70315078e27e85a30a861f7420c83971031050e091877b06be0c6404a826f09fa030c3518585094202bc23087a50d22083475c81630c3a244c41c880b0d361a5422084f70fde199c3a1826d0286082400d8d01041e167c0f183c70ae5050e27b874304fa3ae407a814305690cae5ef82e2856b0e8482f806307b604bc19182b51d8a0c52106c35f0632))))) (q (q (q (q (ReplayFast.packedGroup 6 0x105208ac691015e00443e68337022a13dc27a8367000a0fac11982870942128c60c81030cd239ec62e88971f39045634880af012a045439f87431b8e18ac9c785db03123e9a08ac691002202bc3e68195012a4b6413f873100f242940fa810f17624304739410f8bb617548468115021d065603e84ef0dfe0436789873e815f004404a86910b0202bc277810d0b2a22f42cc859b001e09bc27e81950dfe0d64206873f0206160c172823d0476128412a82c194e20b8a12ac26f00fa044468c8437092242bc3be853f04123acc16892ef058208ca114cc890465065604a80af021a063c1b48595002210542c088bd04de151c30582550b460b8c1a382e509fa08a43d8870f08c20654250877d0ca208242838301007606443d4849b093a113a0cac2e504de1df40ca43698c16151c0868011082a167c12a410d815e13bc00886910af612cc1ac860b021a16cc2db822086b301f437f86690e7a29fc13f410d86be025400880af031e151c305810c835b06b46848628869f2f7c10442db861a399a086c2eb0b02105400785a5021a0b8c0668748821b12cc25b834705ca0b6c29084b3082a1f4c3ea810d071a16ba1a3c07b075a038c22f42db896e1104230841505d61a8c137800f0b020d347758383071a206452b82db065741bc28342db88c201c47dc820901662924119407189fa17a43ac80710a2a06b45dd84450c51088609982e281b319a47e58dfa815f03642e1859f0022105434880af022216e411088bd04f21cfc36e8dc70a8e0952110c011012a0d7c2bd84b3015a1e52057c35f012a004420a80d90b3e003c11082db04de0b8c27d85c30b021a44287856f02c6062419580af0b821d643d383eb070e0a1c14a829304664e7c3ee84c10dba1bc43778739004e19c474082e486570d7c0078011082a081c17542218b02088216dc00f01b2170c2c08011082a0b6c110c59504410b6e0c78cd304de0b8c2cf8011082a1a442b7860b1f1e1ce442f82e50cee15ec12ac7a702160faa093c06100ba167206cc0d9024e02bc17582e3001e1604008841506be1f8c1038aed04310886175929f04331d241f542078fc61de423085a3040e0d3c52b82551239081e3f187c0815f09bc171800f0022105404a835f08c2165445e85990b361e9c287822907d6168c1c380af04660a1c1038608815f09bc17184fb0736074c26080af1141049e06c82e30b02004420a835f08c215ec08185950d3a1a7c28785a30f4e0fac1c381270fb9036600880950d2203642bd816104320cbc7c785cd0ab203c439c4219a0de09bc2ca84fd0206160422f81e385ca06562838be682c309bc2ca84fd001e160479c858320de04a6283851481b3025434880d9025205843348f3918ba2d0c5b74161801603a445e870d076a058439f85cd065d058611d91bd0c3104a604a8011082a1e9c1f58387117a08a4137859509fa1ec42fa800f0b021c3c03c8249015a151c30581610a8204a20b0c079015a151c12488bd0b2a160483784150f4e0fac1c3822904de13f43d885f5001e1c3c74584f70a0e04a63ee85a70b52201443483d50d69036604a826f002210541af82eb01b207e4094800b015a092425985470c1611843e9808d8b4e16a440c808c82531a4404a801101b207e4175800f0b02105403c80e9025205842ce84af0b4a15b416e81b10c3105862c0819902a6062c2b6929f07d504a604a80e900220bac0078581082a04a40cc8153031615b41f584b315d904a633480d903f21e1c2ce40d98b02018402e859d001e1d242d240ad8cd21c72008c01104dd027e52c82e2802302b404a86910252027c3e682eb01b2176c0f884ef046613b41ed82df062208240088fbb07d503660948691013e1f342bd80ad012a068c0ce81a5041200441f5813d02c20e8c27683cd07964014277873f09a2086411982b901b229f20b0c1a302c208cc0f88a7d032a0c842af4161834a08243e68218813f04a400780ad012a1a442c0809f0b2a22f42cc859b09fa09f40af8161034a1744104827103c60f6416f830b094208cc05883310cee040c0e282ab050e086e3d383ea83c706746e385470dba06941048383074613b41e58a8303c608cc3cf808514fa48e40d88cdd05b1078e27e800f01621f742d1851911a60b8a0b0c09f117a09f42ca84fd012a1604094800f015a0f745db83e109da08cc18884ef04121774058873282bf1d0c69985d103c5027e2c08129015a0254348857b013e086c3348eb909da06741ed831106160824119832b033a19a479c80e9168633445b787230c35027e2bd8129012a1a440af82e502c2022460782090a0e088413e81f905b608cc04f875e85b723bc175422189420b940448c0f041200ec283809d01620bec10c83eb073a0edc1ee421985d60d04110409d84660c2c5db82b903a23cac2e7809c82c30d7c0c785e905c6150c0b084a116a205bc69b81f98b26165c031416189ea13bc2e884ed07ba09f40318d370b2d057e2bd80ad0d2213dc33b83b51a021d0c13d815f05c6130438684f70b02003c26a921908d5057e33b84f70e8609ec6808041076a156416d4129815a0254348812902c2089c2bd81f902be13dc33b85590e860f4c2ee415f866e0224607820902be0d641b483eb044208ca0afc15f044e160403182190b250ad64778232843313f410c839d0ebd) (ReplayFast.packedGroup 6 0x16dc03e807b0d22045409483f1068e009411980bf01c60824058850717d902fe2db853e804b14fc071850707e222dc17a835f08ca1e9c20a85ed07d606040128f7d05a202fc15f8755014a050a05fc005047210140db80c0804b038c1f8860f03a2074c7498fd301821d3c3aa82d1080a2fb405f81a700c60014012412985ca128417a86910c3206e429f80c501c6082401d8507232a08cc2328c5b08290456250800f117a045430c81b903a608cc83687a7041237b41f541158b2a13f42c0800f07e241b4094410f802a11943fd8ba2819b003c2c08ba70b2902be208843708560bd41729323031d023603882f50d261dec17580950d22023405780cd021e07dc31e8411086a18b416e82d51aba14d429980c10eaa13f40b28327275a0fc408a416584120c2c81d823307a202c43e685810661043e17284112742184c25083f10cc635740874105881605ea066c41106be10bc0c7870905ea192c25040af80e21a4c0828ed9012a01c4349877b020a0234175835f001e063c38385470bd202bc3aa87a709fa0fac0668075045103362ac8537022214ec1688259019a16f41ef40af80e21dec08282eb0f4e01c42f6841507d60e1c0574105811a01c404a877b05d61a4c34882e50942041420a85ed02ca060c8368208830701c42a3818f05ea198c1af8461060200ec775838d071e15440c886eb0fc106061c3879682cb1a4404a80710d261dec175808d06be0bd4082841505ca12843318d5d0412141c01d8d5d04120c0430e8273058611840b2819101d21eb40058817049207b2082c089001e1d5460787a709fa082428383eb020a0594074800b03ea102c03a82df046602c41438bed05560fc40dc861882cb14fc85c82dc820b12843aa84fd03ee185430981b9020a19ec119828725b504161f880e9001603341858bed016208ca066ce6f05aa2cc412c8405114a0f62046c071012a1dec175835f0d260e0c27693470bda02343cb863b18c62f0473990b0815f01c41af86931a261e5a046c4ed0bda0e0c348808d085e1e5a046c41109da17b420a856d07d60e0c17a82e52646063c21a84a104e6023407182cf018208247d08301270a08ca046c38309da15b41f585ed05ea10441729323031e10d404680af0942198c20a80cd07e2102402f81050c5a04547ca83770f99045625082e5021f08242838ca2820b003c3198d91269207cc83791f104121d540528164819b0b9417a84a104e61044991818f0c32184c0dc862d05b20b7c1dd833904660c3462d8208811b0bd420a84a104e60184204808c815f0bd420a84a104e622f45b7808d8c32074c119833909460eea038c26f06be02540088415015e04540c78691021a03340c085470966182c0388bf7043101c617586a3011a13f43b2906f041217a4230875900e20cbc29b81ad001610ac08240718b0a1d9423085410ab201c4172408d85d610542598461049202340874181821a063c1af859f021f12cc72a40cd8d22025400880af022a04342598115019a167c14740cd812a1a4400880af022a033408741778c163282066ccd305c60434175818f0c1603341af82e5083a30cc32884a0819b182c20a84f70cee0ed42ed85d50e863e3c2b3825d02ee002c26880cd08b1055e27b8677219a4b62086c4150f4e151c1f5860b0eaa0e1c0bf87cd0f4e182c0ab826f001e0fac19b841520de08240c0810d0bb613d400291c7046504362e9908d00f23e3c0864181a0de0cbc84685d882ff402c1714157882a1e9c1f583870a8e2b4a087c115031e02bc00880950d2215ec3e6810f00fa09bc0c085b309ae16dc0ab817e830313bc03d85db0baa42343be85670eaa05fe171813190be0b92087c1150d2200442bd80af0f9a043c386813102af13dc0864131822a15ec34880af0f9a0044098410f822a02542bd8691015e1f34008810f0263040c20a84a101e20fb41b3800507d6220c119410f80f21f3427b90a502621cfc133810e826313dc85280790f9a0964087c10f0eaa15bc2ac82dd0bbe038c8464115802204542bd830f026219a411d80610d2202541ac8079046e055c057817f00f619a462e86bf07d20cbc21c84f703021cf20bfc691012a004408a857b0cd20c3c1ac8131219a1054175815700f208dc2508233094606e41af817f153a0faa098c691012a004408a857b0cd20c3c1ac807b082a0bac0ab8079046e09fc62e8c87015e0d7c0c08bb502fe1d7c2da8459026232bc016417f84de003c3a483a90b0a0cd4103818302fe14fc171418180f6321c317818107520ac419a41818ebe16d422c81311fae060416e436988a231721b2c0e90b7214fc35f85d884ff19a41ac807904fe1cea1accdc71ff6002c2778c0d0e790c3e08a857b0d2237ea158c17f05b9055e08a857b0d22055c6fd415b8cd2371c8798ffb169e216a0abc1150af6025405780110d2219a462e815715e602b407485b9065e14fc15886be82af3174120866906b201ec6438157080a0fa4031863702a2225c738875f0b6a11620abc24118ba0d64334836509ee0c840ad806302ae43dc0e88bb50ec21afc22b8327061e04621b2c07b286e102401a82b1a2ce35042b682b105ad0d663348dc721e63fec5a791a10866332208ac11504dd0d1e27e8754822b02bc34887cd002204541b2824106e60fac73d823302060956250823d9106)) (q (ReplayFast.packedGroup 6 0x1fe007807f06be27a45168623179501fe15885ed0dc201fc3b7841500260b9438b84a080ff1e9c15886e10bda0b0403f86e10f96476a160c7af08290ac64f582f513f6153c3c082b105e90afe1818970856317b40d5428f9952270213cc28906f109ce40085f284cf26fc491896a84c726244c6899304bb140c78442598a1e26342d18e98849326242aa894a848f259c4c989951a52260a11dc6dd0d7108e67ab835e846f013470a87d2845324ec4dd4223923e1282103c2e9148a1052102c175121d07d60f9878a83db0c642ad8ff907d5073e0098d42811b1a1c009826f03da063c0fa8103011a19c425081619a860b92046c1f5039e07b40c7859504de13f40078581011a170c27b82e50b060584160408d83ea073c3d383eb03da063c45e86cd0b2a1d0c39c827d0dba1054046827902220582046c2e30a1e02320fac1cf0f4e0fac0f6818f117a1b340078e7b0cd206e40e9823b04821284119815f050e10542518c30839f07b40c788bd0d9a07d473d866918ba073c06c8451007107d63d385610ab6165413784fd001e1a1c2e0875883db165430e87770dd2027420a81ed09ee07d43d3841507d61584085859f0b460b8c2ac832f1bae3a2a0fac7770bd21fc42ca41ed8eee17a42ca826f09fa003c3ac88bd0d9a1e9c17286e90eee165413788bd0d0e004c1f5856102160a1c2cf85a304660b8c1b9906f11be040c0dbc1d30257186477182be813b063c3bb8687002617a409581b705ca07b42ca88bd044e003c137827d09fa237c08187a707d6217c17187590ac20a1c04e41ed825608240f687a70d8a0fac23287cd04660cdc25092dd04dd07b600782e50206190c34380130bd204920dbc18f025608241d987b10e1e1a1c00984f7094206dc0f686c51152122c08181a317a606d42cf85410ab209bc17184fb00aa108472a87f310ee3dcc659881883db128423281a904662eb408141b7831e04ac02084f70dd21ddc34380130b2a22f4113814b001e09f43668f8f0e8606a431e8103036e173c0f6870d04c615e412341ed8206003c343801309aa15f423641b789ee0f741c190a50016507c2ac817e825717a409582e503da13ca095c5e902562294250826f034a07b43e681b70d8a1cd4277810317661e720f6c26f001e06942ca845509fa0c4418b8319091a08ca0dbc5db036e177a095c26f001e069436585991692119453d855d04660fac8c782e2813f1a1c095826f031e018417a81a50b320814172809f0bb647040dbc59f0aba235c171409f8b32081417286490bd2136c225835d07d6027c0d287770d0e004c2ae85d90b3e1f743908683070609b47a98318835b004c1af82e50206350c13741a78f562eec1af419180c6395c15d828d06c1060e2c981f903fa09f435e8f1907c1060635881c70c0105ee6f883ea82db157408880af147d059637386e48287044474e41298b0a048a092c5830bfd034606980d1004d03b642883e70a5902fe62683ea815f157484b409b86e2338a04ac64b0c8e1282038c29705fa08d2012cc250631004e137835f00e21a4c3bd82eb012a1a4401282e30026063c66987a70eaa0fac04d80af046611941fc8084815f17a424f409b8b460bd436f80be811b168c085401380e21dec175875500e21dec17580af0b32018402f88b7004a143c34880950d26004c04682e305ca150c27d835f05ea1064076861907e2026a076c2e3116e0494276810f0086225c0ea906105aa0b74385831100f203b2057c071116e00941718691012a1a4c3bd82eb0026023427d80af0c321d5409284ed1746160445e81d304760592092c5ed026502be03888b7004a143c1718691012a1a4c3bd82eb00260234172854309f60bd41af83f10832026e3d3812907d5023633694212686185420388b708221e9c3aa850f05c6168c04684ed174622f46da928f034a1302046c3eb0a1e02bc17a4013804a01c4349877b05d602541af869100fa12dc00988b7011a19b4a10861507e21d5483b821b05c6168c28784fb05ea1a5c34c846116fe1f7420a838312023d4c2608114811b01c43bd82eb04360d7c03888b7004a143c00984eb096e0b8c3bd82eb011a0bd434b86990d221d542d1809b0466119405fc10b0829026e2d184610fa61f742f689010276161c1a7408d86be063c03888b7004a143c25b82e309f60bd434b86990ef60bac349809508c216542cc859b0b46042c20a8a7d15161f74250816d04661c641c18395072624040ee81e1050e17ac16e8027024a02cc062809a80271a4404a80710d261dec03e82f505d6009404682e3001e0d7c28788b7002602fc00a914503e61e9c0bd81b70286073c45e417b846e088c9b88618828706dc81a860f097217b43ff8ba2817f1e9c03e84fb001e1a440a1861920ee1d542d180bf097222742f68ba30b02317c0b2c2331ea608240588330817f0fac17a81d3017d050e1f582e5096e0bd41f881298a8613ec34b869908c21d542d1811512021f7208ac00f0b0e1452009c8b70a1e0bd403e808d0942003c38d86150c263f4c0dc90770f4e0fac08a82330972075414385ed00c2017496d84090412004c7a981a506220b4c77c411587d60bd4a2b80bf917a1194057ce930829023617182e506be21ac0c7402586be01c404680af0b6e00942ac8536804b0d7c04a80710d261dec175808d015e) (ReplayFast.packedGroup 6 0x1fc1af808d040e1d54078829706f203fc12a81030d8a39ec62e815b0f9a09041b2819906ed03fe002841504de13f41c3807f011a081c007850f05c6168c10881030d8a39ec3e6824101ca09fa078c00506be004c137820700fe08cc1488103094203c479c816081e3001403f82330f4e1d541f5850f05c6168c2508291082a0e1c4ce87dd08221b746b681ac800b1e8c00240a78fce49f44e0899310da2a14127922480cb1a4445485ff02820082002c20700fe00143628065014e273407886550a9e154c4e5895109ee19dc1da80e30e863e3c1d6841281e3029c03f8005040e01944ea80f11afe003c9ff40f18eaa273400780f10c7a19dc4e5854f1a6e273c634828101b315741bd40a780fe0014362820700ca1e9c3b7800f0fce036407f80a70a9e0bb41148bf70391099e0e5896a84531f9c8b841c99382055e327896a81ff036403f8207000a1b140ab80f10c7a099c2a0877506f6141a078c6c506c503663f3807f040e001403287a701fd01963d386c51cf619a414881b906b21d546bf806501e227344da8987050e03644e7865724f10366334899d08222ed44b681d51562036427b89ca80cb1504197806481e30a44053cd7f06010016103807f0e1e029c3aa87a70392226c4e689d713a627544da8641000a261c6bf8d1b09c22c0c7018a9f101e154c4048845003625b40e28ec6800b273400285410caa154c1bd8950800b27544eb89cd09fa274c0f589cf173600142ac837b050100164ea89d317360b7c32089cd191e272ca1587c701e200120f5c6410dd22e6c16f84228393029c0f587a70eaa029c103807f039208a474f87e704ce15042a9832f06f642ec4ae894f08be0e1c2cf902b12bd0dee524830d0ed1099e3f3889484531f9c3b791f50b46281c4dd922d140907ae3f3871283931f9c07fc76f2632476a078c0f107d9029e103807f014e3ce407f81c9139a274c4c38d7f285e272a0e4cf39001e1f9c46e9170832b141c25e40ff840e01fc0538f390f4e003c46e8389050203ac63440a78eaa1e9c3b7800f014e03fc4e689d713a6261c4da84fd042103fe3aa87a7001e03fc6bf84fd0fce1dbc02c8e13243a1d62053c07f040e1d543d381eb139a275c4e989cf0caa25b42f1865b03920e0c17082df0502029c6c688a90cea065459a904c8393274c03f820712da168c4e684fd0ede003c17082df0502029c45482290a4e1f7420886dd17820722114c3f107fa272c27b86710ece1ce4317846a83d71d543d387e701fe07ac50192eb12ed07ae3aa87a701fe07ac1c389bb12d6151446841eb8eaa1f9c57c87e703d503fe4dc80ff13e1084e4918970840f1e8c114826f0ab601fc007835f04ce1e9c10385610eaa13f410986c5011a1f3419b87a707d6003c73d8291037231dc119426784521704137855b001e1e9c2b0856884531e8c1bd87a71ac6099c1bd87550f4e156c0078229139a275c4da89d509fa497a114c07f0452081c362837b0f4e358c3f38d6917d649ac176c6dd076a03ca114c37b0f4e358c1148267933e26b44d587e71dd508a611482ed0afd08a63d38d630452156c007857f0fce12f42a08e6304cd0dee114837b00fd0e362a7865886f7003c1bd86c5040e19a462e8af311aa15fc3f384bd02871504283908b028611445b1437b91aa15fc3f3837b1352268c7bf89a086f71f9c00782ed11ba475a1bcccc1172d0dce80b89908477003c9da422984521f9c2bf4229840e01fc11487a70d8a0dcc11d83b486e7003c1b8c77509790c063f3907280cb1b142a084c10eea13dc1da80d91b8e22f4032422984521f9c4e98655119908a63d38d630eaa2be40f5c681140501fe2f6807f03d608a4180841505ea1e8c16a818f00261b8c1b3cf2d09410c063d18300868f27040a28992860301fc0f5822905aa1e9c2f6800f060235fc1a3430184520c043d3807f03d617b400782d506ce0a041a3cda7068d0d9e1cd86a90d9e101c9d643478ede49f490b43018f460c02182c20723ad0c063d3822903d601fc16a8d630bda45ba16ac5590cda10bc845423994a23362114c07f03d60b543d382290f46143c2f683671afe08e428785ed05020e6c36784070b92414c2638303018d08e63368d7f0502515c1cd805f19c508a611487a70f4610541f5838705ea143c11c42298f46143c2f687a706e249143d385ed0a1e0dc418083050452281a182c7a70bda143c02c8370860317b4a0342d5840e17b418082e30aca0b52111c4f1080e088a11cc5ed04710c063d187a70bda1ae46b185ed0a1e0c04a0386e122f10c064fc8f5713f509462d384bf0ae505d60ba8250846f16c429b4223890a12d20f5c7a300fe1e9c18082230bda07ac30191e283d71dbc2f681eb046e38544eb89d90ede1ae47ab838314920a045264237846e0d1c370876f17ee1ae47ab838314920c1211bc76f138a2fdc90a89c50ede08dc2cf8ea286e34ac48ed43018a1e1e9c2f6830106cf105445b87ae8603143c3d385ed06020d9c32981eb93a6385c0f54367801e467a1b0d10b06064a321aec01d05550d1e3b784ba844710541af82f50446040a187d42313f50c062f689fb1412180c64242fd9d260faa174d2fd04650b5657c8754839b0e9c2b68703086e073469e42d38eea01da168c5b5001501fe3d1807e85831e040d542b1860625f200cc0190ded))) (q (q (ReplayFast.packedGroup 6 0xc4422a84f3071a25ba004c005060206940048991135227d4038831108aa13cc55889e480131e9c0028301034a324c00489f9132a26b4038831108aa13cc1c689e88013196c0028301034a324c1b282df0c0e01c43068455131626141a384f309fa26241fe811511ce0ff400284f3034a0a4c14a8c23001613bc2ed84cf0bc6001403f84e10c0a01940048ba307c63f3a1b2c005034a0b842a0834706ca268c188860d08aa13cc2ec81110ee90d96114854f0a8a3f7c14389b7243a0d8e1888148868f00140d2898313160c442a7845509e62622180c23d060225dc4b38971129213f42a980b10bf61e9c77f4301847a324c1808a1d13f2257c32d8a6886031e9c11e8c93060225544a5895b129e0a1c1144301847a01046498347132227d427e855301620c0460588dd0c72280c4ce84111792008a1a3c23d0082196c19682e10a8213042a9863913164b7c4fb85e30e12456c20883f111890cb611e850705c10bb617682f485f30be41af432b92d64f8c4e043019d3e1e3a109c21313e908a60e2865b0bc608a454f42ff800a0c2c042836d00ea0f6413e893685f3063c2f487f085db366c1af42e7800a0db4a1542c19da2082214bc5c1024b0494081429185fe2e6a04ec005013a0d7a147c19d074a0f7a12ac39f07b909066f783ea840f25a49f189aa833f0c5c0cf80bb024106c67598b3083332a244b841458f02475a086c4ed020903be13281b11f2902f62768d8c812302442a08005017a1e9c00780ef0086090414782d5021a0c443b48dcc821b003c3b78325047a1f94528834681df024405e800f000a1d543d387a30ede03bc0d2820704aa3f7c14782d5021a06643f2814521b2260c27e87ec851f003c3b7862504b61f940a290d90a9e262212ac2550009096e4fd854f13d5081e103847a81df024405e800f0f4e1e8c26083250a0e1f9416a916f051e24fc1c88553129902f600780ef000a090405e81a50622303c0718089075a13b47a98a61218502f604880ef0482096c2cd82910f4e02f2148c0050f3e0c2c0758eb324722cc212dc091064a1f940778603049e08f48eb424f800a1e7c042830b1a5e119488481a3247102f611e83250fca1dbc86c80bd0aa605144a54241812200143b784c108f6069418887e51a5e1e9c86c85450482263211ed1b7046903be00787a3047a03bc1278607199a287c4d78a2d144e3fc44be424f847a03bc0028199040a093a12ac3171a5d093e6bb8ccc847b003c3d18603012208443038ccd0c0e180c50f89af145a25f44fd89970bc607141428229a7ce2b0a108c00501d6081618b81b9834a34ba05ec7e50ede1412048c0bd01221e9c007876f0372010c10287e5006e0d1a102c00f144e265c4be807127c506e63d18091001e06643f28a65097a4f244d54199935e28b45138d2912f904364e287e5051d024605e800f0122066416a80430f0208f43c0800f0219066605e809105aa06643f280bd01220b54160419993f626bc4f5897d05e22ac2048c0bd0eaa1e9c3d1800f0ede09fc0cc81b90086084404887e5047a0514330896a812301c4161876f141227142d18287133a3edc63484110c7a1e049a18631176a12dc43e86dd0e221f7404882050726035405884aa8423265c4b386610479010e002836d010a0c2c0e9825b0346010a0dcc0bd0eaa09fc3d3800f042226bc50489c503720b9c634863d0cfe34ac4ce42118eaa1e9c3d182078fca1aac2d18a07040e26ea0dcc0050eaa28244cb85a306da06e423288bd19f6074c5c441b9800a1b443678e5719f506664fd89f12562093a05ec7a3017904364cb807118d102f630180bd143e1f940d540bd801e0bb40868199001e1dbc4fd8a2d0bc606e451380bd132e01c45cd40bd800a1d5418584fd017a1d620dcca2d0bc627ec0078211000a1e7c04280a5037208a430080cd0d221192086c10d0fca1e9c92e810d0fca49c2114c63d0d1a2d5a0ccc7a3033108464cb807104a906660cc822901de003c3aa823d143e282451381eb1459066611480ef001e06643038c68833308a4077800f000a1d540cc823d135e0844179802f12c1093e3f281328453093c3d182290522093c007829705db1f94711429780e2265a148c00f065908a650f89910f4e08a213fc4fd1a3d0956170897c849f00141b6824f04aa1e7c042830b04b6068c0d292391d6601048848cdd08ca19ec2e785d116ca10b42364255849e0014017800f05f1081e3f286e1040d093e00287a306da0954185824f16ae27ec50f8a2d162e27aa12ac10d049f1f9403b410d821a287a120c145137508f63f28d7284531f94649876f028a4a244df8fdd1595084650489eb1a6e289a103cdf110e507260df82a68333003c0778c6882b72374634414386fa0b920a0cb8105c904364d78ad112f9042e37c901a81ff077480d40f18ce210bc31a407f8bc61a7c81740058f46001420a820700fe0d7c04680f10a8203fc2a3860b0eaa1e9c1f5810b0b3e168c2ea82e309ee0caa07fc0f1000a01fc1af808d040e1e9c1f580ff1e72141c06c8233094208f408186c50cd23174579814281ff150413782e30982150c17284f70ce2177c0cd81a11b8e22a439c40f1800a0d7c03f808d002609bc20a82070f4e0fac0788547031e182c3aa810b0b3e168c171886505ca237c08186c5021903c600287a707d6) (ReplayFast.packedGroup 6 0x9bc27e83191972063c1f582111d920b8c16a82ef072222dc23286cf151e068c16380c50fba167c29f85db086e13e203fc00500ca0db400486c50352119445e827d03a63c3c095400180023eda032c00500121d543d387a3001e0194048823306be0fac13788b7050e13f403f809d063232e41c8818f013e06945b582e30102052a04fc09100121e8c1af800f0f4e0fac143875504de13f404e83191972063c2c08209013e2f7c16a82e2813b0014113875501221e8c45b809d034a0c441ed838309da1df40bf409d8b0200243aa87a707d60a1c3d18209013a0b8c04f82d505f1027e1378209016216043aa84fd066102765ef826e80ff0014004875500ca024413784fd04661e9c1f582870f460d7c007809f063232e40c7809d00fe2a3c05080810aba1c12050c0910f4e0fac04f831907221d543d188b702fd01fe00281a501221e8c1af800f0f4e0fac143875504de13f404f83191972063c1c888b70f9a01fc050814b8aba2b4c53640a1872205fa04ec065012208cc04f8009000a0c8c04e8a8f0346057a04fc00501221e8c45b835f01420694188815f1746027c0a5838302a9057e00287c70171055600287550f9a01fc0448c0f02fd052e002840b037502863aa80910f4e0fac14387a305f200140048091013a2a3c0d186d10f8e51040508705051a03de07b83dd20d23c9c16e85330c7503de1d182cf213a044429f40a1812209bc10480b109420bec004875509fa1e9c1f582870cda0b5426084aa813b09bc10484a10f4e0fac14387cd01370cdc741407f800a0dbc004866d0135019600280090f461b140d4806506be02740468e7b0cd248f4050943703a9019600480050d8a06a400787a700fe181c03286250656200c07b810f01410196002800900fe181c36281a90f4601940878247029625c44b78e1112f1052e00480050d8a06a408787a302aa188c0a5854f134234a44f341558012001436281a902aa043e4018b6f18b901960028065034a002403f86070d8a06a400787550f46043c5d18b490a82157413f80f7040e05544bd897327c225e20aac00f0f46081c0aa93e51449055600793e30456052a07bc66902f1019600280090f4e01fc30386c50352003c3aa85070646057c3e68ba300ca028419580090d8a01fc191815f0f9a0cdc303800f02aa259c4b880f71291057e00486c5000a1e9c11388bd08aa09f40ce85d107b242941d84155800a00243d3807f1fbe181c36281a9001e1d543d187cd17460cdc03280a1048e05544fc81c305510556283800f02964f8c4ae89e70287199460540a1800a00243628ba309ea1f3433492210e8604441e9843c80ff002400286c50352022403f81a50622303c611860d08aa1dd4005843d041a18f433480a101e301c454f407f8012001436281a90a0e08f4007807f044e22f413e93dd02bd0286131875480ff002400286c50352141c11e800f0eaa1e8c3e68ba309ea0194050843d07a64f743a1406589ea0a3410b8b49033a0f4c967856e801301943d187550b82003c3d3826f09fa1e4c004806500fe003c00287a30c0617040098103189e021203fc0090eaa00143d1806506be004c08184a105060824078826f013a0c6427e80eb1d920b8c46a816080cb00243aa800501220a0c007806513ea256c03f89a901e303c40a1407f8aa625dc18384fd1d92280c03f8c6882870014232848b247a0a0c042830b022a442449b878a80cb1d74002800901220a0c032807f02aa35dc0a18971180e25220aac00501e2045424584648287002404880050f460a0c0a180f105c203ac0aa89f90aa6257a0aac14b0aa62534694895c8297268c69489f68287002404880050506119445481a305c215046e18506822b00141b682ff03e20e8c088827080cb0024048800505061d543d1836d0982019408a82df1aee0c1c15c80f112be255c23281eb221205543b0895c80cb00243aa827f000a024414184c10eba1e8c3d3897b12e225ac4b985e3191a25a417f830b03d60e94276897900ca19d4173896e822b002400280910506130417040f18b36001414182ff0f3e0c2c0f884ed24723acc95b814b0dfe3bca03fc63d1d3e1a3446e40098f460024048810304660bb425040098f46002408185c106be004c137823309420014046807f05f60824279814280ff0d7c2508005011a086c036c1c5050e379c5df82e509e60822004c0090ea9019631e8e9f11ba371c27b8e968013001400482c30c0e01944bb896712e20a1427e943112de13dc0ec8949034a13cc2b3807f044e166c45e814b115209f4a0f870d214a0f72032c0090586181c0328991143a27d403687a7137d03961cf800b033a0f6a036c3911a52286c036807f11ba346c4f2407f8ace03c2036c04112b6302c31e88dd09ee2d844388a0280cb1e9c0028c93001201940d282c30c0e01b44e1839105c215043118d01036a167c072406d85863f7c0028065034a181c03f81c5045226e469489f705c2150407880891b4a01b415540f1800a069427984f70ce206d445e848b1ca101fe161860713162614123839115a22c442a7854503ba26244c683ab01e1019603f87a700c901fe4fc8b4d132901961618fdf0082181c0328229127e25546948e75065a27dc4f884f70ce221c2032c98b1296154c56840099926001418081a5001225dc4b4823512e2)) (q (ReplayFast.packedGroup 6 0x19f403287b7039102860558e470f724992032c67d00421ed428a404f800a0bac2308289051601941fb82790142013c05cc6b10cf902861ff83f710220074724402785c613ec2a3818f0bc2391438a920d08ba13ec230828505120a2c48580270a560fdc6f180d480cb13ec6f1820909e61604655405180a2203442b87f509c60fd420b84488087010c4fa800913ee01940028641119e27fa032c0711315010e032800900863a7c00280bf1445027e2d8886480cb010c0048065013e1f7c00290f10012010c03293c30141027e00293c313de153c078406580123a7c00290f10012010c032809f017202fe03888ce8173001451585e1017212cc68083630b6226cc27e848c81731904050c07123ad027e002804300e20024878809f119e190450285450091027e0218071000a0024515863f17350196021800900ca1f7c04f86412091027e11e88ce80cb00144b280050aa60a445154043800a00244cd83730fbe010c75789888087001400483730086266c0328607119d01960028373133601941b18d7f119d026e3ef889480cb00144a5855313361f7c1b99116808700144cd87df0ed90026021826f046600240328f350b06026c3038f3501360c64002810321e23cd417284a1038a379c32e80050bca179c1758285017e071460186af06b9026e002855d05d6038c0448091181e16142598c3908290196021826f0466040c17184fb00ca181c18c809b000a12841758cb1013b1eac1f5409b800a0bac2e086b280cb0014021826f05c601942a182e50ce20bac004809b0df21d1c7fd8b4f184612cc40d409b800a010c11981030012128417590f10026027c65883eb0136044c0064065800a010c13782e304660024878809d00ca160c050860706320a1425080050b060b9413784fb02060bac32e82af0172179c2f280bf0406007205fc6b1180502e600282e50206197413784fb05d643c45f38c190f760492050c00505c613ec17580b91ba6028205cc00505d612cc20a8c390b0a1d1a050c08909f60694188860d022e037c00585150b0204a2032c09d00860194171409d800a010c1198103001243c400985c1013a181c04f82e509421974092409f800a0bac25084a309e6026c2c080be813b001402185c1002609bc1198103001243c404e81ad0941027617184fb0a1e009400282eb094232c41f5809b082a12cc0028a5d05d5026e2798311008e0e74029840c8087010c4c580050135019637c8747126a35b2021c00500120194021854f013a3cd44f789e50fbe43ec4b7409d800a151431f8a030fbe43ec4b9404380ca01c402140918b6214e2021c043000a027a021c06500e2010a032c00900ca15142a7898d1e6a2622032c00513361f7c4c88b5f12cd0026032826f04660824004831902063ddc250400980ca082413780091e720b94119879b02050196002809100ca026e4ff87df13ea021687d897080cb001404880651446256c3ef821480cb001400480851e22141c032860721e2026c3ef93e88137001478890f10135021600280650c0e43c404e8a23010a256a04ec00501220194303800921e2027406180a10a82141c21782370fbe3de2050c0050c0e027404fd0f10091027600290f11366259414281d909fa16c4751809b871a27ba048c00500ca181c878899b1316252c042c7df0aa612f2036c5b11d4501960048f390a0e001479c90f1047a056a004c0090c0e0194081823304de082418c806d094101fe1ad825480db0a1475e40658012001430384c100ca01b41df89fe80db181c260806d0c0e31f2036c0051366288c4b281bd050a0762032c0050c0e130463e899a801300140048065082a0bac081823304de08241a582f701622fc42504065800a13046bf90f1096612f2004c005098243c400482eb020608cc137820905c602c4250806505f60abc37c82e50cea35b433884f709da10a45bd8ffb0e7207cc36b88b9006a04b40ce818b1a0e16d2032c0050b8209bc17182090162040c17584c121e2128417d82af05ca19c427b80650e821ce413e88b100da0fac683874880cb13046e383a5033a23bc2da85a1027e07e2021c00514460b844c04009801208f400284c10086288c0e089768087001426082e1077e2602004c4c1132208f41708966800b0024032807f0ab6010c03f8005001201942ad830b03720024032807f0a8e143c3b7800506da156c185860302061d341378b3505ca10bc12785591a5e171429b407f8012151c004807f0ab6143c0428005011b0b54855408580121dbc287826f04660824058807f05aa141c04680cd01090236004876f094208cc3a8809a810b0014004850f0ab60b5403287cd0da22a3c0d1870501ee02e203fc07f0012156c3b780850412143c8568004810b00243b7826f00121dbc11984a116fa040a032c009000a156c03f806506da0214185808d0d8a19a40e987cd0f0e1e0a046c009000a156c032807f0a1e0bfc1d28dc7022901fe2a3800880cb00243b78233000a1e8c1af855b0942151c2878f39011a09bc04482e5247a303c10492ef020639ec33480ad112e3dc47b14009800a019403f820500120014032807f01221e8c1af836d001e1e9c02185610eaa09bc27e83191972063c10882091d920b8c16a809d117a1f140db409d80fe0244250800500121e8c1af8065001e1e9c02185610eaa) (ReplayFast.packedGroup 6 0x9c213ac12b097909c63ba812d04e202e47b780b284e31dd4115c12d00910856053800709ee19dc10a812b0456099e0668059015508ae9488007025a46a425e8541098219541c3804d17ee0eec2cf86dd04da16fc8494215800e04b410a80f1017206e403f8287040e32dc08a42078cee13dc35b8065070a06742da827d040d0856003812d0fbe05be27b84bd09823404279859f0b2e07e43e986d50dba05ba103c1f90bb5029e11580a7025605c2053c22b0256029c4c98987025a049e0e58966814f08ac948812b0b62148409680a723ae081c0938a2513aa49f467e8266814f08ac948812b0b621c3c096868723ae081c09389d502fa029a093c1270c9e25a44b8906f042a2522133c17d124108ae003822904ce262c078899313121f7c1154267800e08a40968255000e08a42d8812d0fbe12f42a085070ae21892114c5b110ca08a42cb86d484c7262432688ce84ab02e4066824f8166091e3268eb48457193475742298b6221941c2827d03f1089e327864d12dd086e8eb84bd092e18842a4871e80cb1adc0324217877220544868887103108465eb88f31bf9082e4e681cb12e1081e4da82671381081609389a08407160461b41759dd639540ba8bba83ff16a43eb412794c6187c33f4005800a049a0f5c0051f8907a6002883e83c300143af41dd800a16720edc0050ee5076600287a081f3001407c41c9800a29da0e3c00511c9071600286d8838700140ff41c1800a142a0dfc0050b4906f600292f88377001426f41b9800a06f20dbc00508d106d6002932a835300142bd4181800a43920bfc005225105e6002863e82e300141c04033800a00ca0b3c0050f21057e00290f082b700142a54155800a14ba0a5c005217d04fe002922e825b00147cc412b800a12ca094c0050db5049600288c2822b00145184107800a26ca080c00505d503de00289dc81e300144cd40d7800a2592066c00513fd02fe0028a348173001451540b3800a27ba055c00514190286002837e813f0014511408f800a1b4a042c005130101fe00289c880df1ac422640699dde040459f40658df61ce439d84ef0035014600289231301013e96889ca80870e2c034402991ba2b92013c6f90011007e0d1807e803b0014037401b84f6002a004c4f70ce21ce2003c005000e152c0048103000e0bd41378233000a0bac3529261000a0bac72f8218801300140038009131627d44ff89fb0fd60212004c005000e00248788603000a35fc8184009800a002400390f100e2006c50f86031999006e0048007003635140ed897c803700142a5808e801b180c8eb4009800a001c2a58005000e265c4c8899b0012181c00685530a8a252c4c6878d0a162612006c005003e266a004c0051322266c0038d45132d001e021823304de001c006860700120b94283854305c642ac2bb4009801a010c1198577000a006c006804304de08cc081800921e2128416f818f0bc20bec104814908b9006e0218233001a0024002828707d60a6417587ab0b8d0036002800d0086001c081826f046643c400e85110035007600280090086040c0c7823321e231e4250401b97f21282006c005008600240c7810321e2001c0138233001a00140c7801b04de14341758a95053a1f0a00dc00505120a2c137851105d61ac42fe802106a60a92006c233031e17848ad81c50941001e0028043020600240c785e104de08cc878800705ca160c321800d0036181c26e84fb09fa0b8c2d8906f007d006e002818f0c86178417584610e1e151c00d850109fe007454b81bf0ffa00a40e3804f0b1a2042014c35324c90076002870f08c20bac00d84fd09f60b8c2d884ff0a0202c410485f71bae0c6446f80b101661ac4357880f003a209c0f482c9058a05c406b401b8c8617845f382690bfe146c2c686b101561a1454b81bf00a1003632185e1001a0a64302400d84de1d5c28d864305420a7c5ad4007800a0024021818f04de08cc08190f1000e0b7c3038029001a13ec27e82e30ab216c419782370122375c213842b0412030400582f71cde0e8c20a400d800a178411982eb004e060400282eb04de080c30382c3088208cc387801b0a3614642c0806502264bc4006406589e600fe10482fb0941006e00285e105d6118405980b101560a8c407915b1012211442485130042006c7da83091966078413a820a8053063c013800505320a2c14485e104de0bac302802901720082014c0050eae0a6c97f82ea800f010c004818f020609bc00380278c8a1282003c0050a8e063c119810305d643c40138029007e12cc032800706a2071c1534065800a09a41754007800a0bac03284fd0b62340443282090b0202c4003804f8a02008428b403f800a08cc175809f000a0bac2f085230466022c230803f0226305c28084ff102207243fe403f800a11042f082eb08c21bcc9068523101e202447e816702e60c641b1820901622efc08381c5007d00a600290f1020608cc01382eb0eae0a14144828b0632013c2598363041202c428d92ff004200a41a882a4809f0014119810305d6013c04fc6b106a2071c693404f800a040c8788233004e001487881030466013c20a82eb1f6a16042c2809e809f0014142831905160a243ab82eb06c60824058851b01160082013c005031e0bac17184fb004e12cc02780a104d219f435880658142)))) (q (q (q (ReplayFast.packedGroup 6 0x5f41374069809a0fac119818f014e004403482e501420b8c42f826e81430a1c124818e80d306741f5810104660a1c0c7814704de0b8c2c28bdf041213cc6808005030e0624250876306320c4477c83db02ba0282027c585186d013602680ff017204ac09682aa809b03fc095801125221dc406980ff0256029c0b18011000e17d409680490a82233c0268069065e1884027864d070e2be44f04069825601a414c89d480d3052c467404d825a0124948844100d207a40b785210b46013432a41e9a5223d744fb416f8092480c567881310b23d742ab40d381fe04ac069801081ff029c07f80f113261f7c4c58727131a051c6cb8988828f067427b814681ff029c0088007025a03fc0f480b9019a093c0f4819d09ee051c0bc80ab019a02e40b7858125da2f7c05280d70ace3404042818727ca046c188810682df067427b8147015619dc06684f302de035c35b8a791bc507a63ef80490682233c0f484630c9a3d744ef41e98a820d04101924c81ff0674096807f0fbe03fc4dc84f72346051e2dc85590bb9029e00880a70202118411983eb050e0d040f4812b082a0e1c026834d17ee3bbc6e08b3f077608bc0a384c3101a16245ca41e9800e004411981e905ca0a1c0c7826f10be0b8c124c249094202243b18c0f0631092613787f90201081600987c283d30a1c0c7867704de05f403282f8814f04b405382a104a907563ec81068297193410240a7800e04b433b814b014e03c405580cd03aa0194095805883ab01fc14381d4814f052c05382491319029e0a580070cee13dc0538581002204b43ef81e90fbe19dc032816f1a0215bc61e820c855b04ac7ae414b800e04b415080f10172052c09582ab8552475a0a5c0cd017219dc032814b0553193c042414b9816035c1b1814a8543029c2c082a11326233c327896685431f7c5ca815680d31f7c07a855300d1055e4e08157119d09a60ec824b817202ac12e80b283b31dd402440a783b204ac053812d049602e49cd80b28497029c096804908c6089c46741d9814e04b412a80a7000e04b43ef80490a82141c0d288cf0bb218f42cf80650fa603ce079854f263103fe4e089b9048e26da053c0a70556076409580a70592159c003867709ee07a407f807e83d304b415741d9814e001c33b812d00ca13cc0b780f1131a312c4a5416f898205bc143804903ab02e405580cd022a17a4835416f80fe253c62589ba814f001c008812d0032029c078898513162e744c340a7800e006409585590022029c00380d3025a03fc94884bd1eba01a614389cd12aa0e1c03440d380fe26e42c281d8814f001c00c812b0ab2029c06980ff8cee13dc05c80f7027e0ce491283bd04da06342eb859f1caa045435b86fb0e75034e0088007003204ac053929101a6167c0268f5d1399034e2ac867709ee175c0d086d5055a4e641908062814f01fc4e0815715c900662ac84f71b8617540d181110daa09ec1c240118e9205bc1198007014e04b400c8581037e04041f58341053600443e1401982de0064065c209020208cc1f58341050e04b45c3826e803305bc0968007014e08cc00c80cb02c604041f5828701ea09bc13480ff025610541c38f55009a034c5fb40ff800e19a414e80790552201a065c3eb00da0b8c13780cb0b022f7c10482a1037d032e137806d0b6a04041628209230e10540ce85a0803305bc11983eb000e029c334812d0032032c2c085970daa3ae40df40d3967e130c7c040cb814e371c0b780070cd2034c10480ff06323fec00580070cd213bc57985b305c63cbc18c8633019618c40f98459086604d453f81d51141034e0b780a71b8e08cc0038669053a034c0058ffb063203fe07f867e81a7040427785b30e8e157c009812b105900666e3810107d60d04334861d0bea1c3c68982e320f20c641c88f2f1b4a19fc10480d3054204ac20a86b903d2147c1258018858b13dc08082a10ace04ac20a8387009a2cfc2cf8fa482df1d240b741938d6e009a0b7c0a702de064c155c98d01e209263ef831e832703c43ef80070cd204b4036829d049212f20b7c0a7025a05bc09582ab058a03dc055807f027e0ce40268bf7199e0a1c91283bd098620c40c98c4901ad064e07a81931c020332162c2ab014e05bc0958007025a0b12164c12d05110b161b8866909ee0abe8d484bd0caa0e1c9128bf704da1b747a2882c8557029c0038669053a01b40b7812b054704b40ca429d8aba0a720b7c16f000e033415382a301650aa618881a5024602f2153c66909ee19d45b1800b033a16d42ed859703f21b5472842a189ee340427985b50b2e07e46e382ca82df0a84003812d0fbe05bc1b842a1854201b4152c0b3019a0a8e55880848543001c334822b053f01b42a08507053b422c06e8090853719a45eb86b7168203f46fd4299808626aa148c78514090a2e46780590c9e25ca144c4c109790a0e02c8a04814f1d240534279a7c6021213bcd01034a13cc2d985b503f209dc0054271819a39944b842158dda02ca053c12d014e08cc0c7826f07d60a1c10a82e309f61d1c65b835e842b09bc2d8812d04660fac0808341050e09c410a8b87041108560c7855d1bae085418c42718b6204041a0828707220c648378edd0411085665384a082fb04041a0812b082a022c8c3838717ee05f41de851f0dea1a9a053c0a7042a) (ReplayFast.packedGroup 6 0x2241d684ed1b990346038809081971dd46b940b58b6241ba053ce9b026e022c4074091804a04b411c4025800604b45138025132d011e2d683950fad00960388da68007000c0128689000635fc012c003046a009401fd1b70f3208ca012c0030c0e00940238006804b000c0538233007e029c11980030aee024405382e3000600940c7823505ca194420e80b50e120d7a05ac26f10be1d1a012c0030c0e0b7c00380a70466040409684f30b0200941f58341040a19dc2b384f3034a019410380df000a046c1908c6a804b001c05380910a8e009413b40a7814e03c43ef8091131a264c00182350c9e1daa053c071000502460018091046615dc11980030c0e0b7c027803e8123000c30382df1afe013c11e4053868a162c3e0404f829242aa026c1cb010901269dc90f28023109c6904003800e04b4001874f0ede143c2ad8547020208cc05680e9002204ac20a81130092013c13740498cd2118408085f50e1e1d24048829d07d61504104838704de02c4045882d0a36004c24e822d0d0e1312008c0030a1e151c003855b015a16e4334876f008e06741d28b4302c6032a001c0030022029c001812b00a60124008804d014304ac133404d825a01342c284bd0a8a071a026c9f11a4a2732001c05300920044001804d020208cc104826f28320b8a026c2c901421f7c3e880ab019a035c76881068007014c008804904fe013430e8007025a0844001823304de0b8c18c835f050a168c05a85431f6e106474087590be2034412983970fb902d6080828505c6168c2c287590bde17c405a87dd058e2c9437880d0816b17c42f782e30b460e641cb80b508f215ca05ac0d101da2072001c27f0c3a04b405a812501e202ac0bc80cd020e021408a8003156202ca001c285088213cc2c0906b1c8e17bc2f8800310a6267412883e6816b04b43ef84bd0fbe069409685410eea19bc9fa8dc30b0202d42a288a7131a022c10b8a570f7902d609689f102661b7461e8008814f0404053823280a701240268011000e049c0958139016a0c9c02080530cd21d8427b840f0ce60ea448340b58272049c095804d0092001c00880b500a703e40808053046503e60968775272102d633484f70cea159c33c840f01be0ea466882dd1b1a039c54680b501f2228209cc049024e04ac008812d0272096409f81d9014d04fe09f8af9015504e609384f702560124003804d0cd2004412c81db025a0abc05341278092001c0268139024e011c08783a5033a01ec33486fd03e61c8c6fd88a10692007c39686308273001c0268049008e043c0ce812704220e9403d866906423c3482f827d00c604bc18a81f303661cb480c4127800e0134008829b03c1043e3348dc720f23fec879828d001610cc26990750baa177439c81590da9011e0d283110c1a043c03d8046821f19a46e3800b0c6643cc27781f308661ce48e286d5016a3be2050c0a10fbe03c4142810681431f7c05580d71cea041a024c007009a0124050810f024e0c9c0a5882b02720c640a1810082970ea44174143882a08247a1826e8273001c026804902560284087866902320a8a093c007009a012409580a1021e19a408c8507025a12f4065411989ee15642179084821f16e403c86691e6a15740cd80e102da022408c8c3b02ba1762050c0a1000d019e33483690e790126003804d002202840a38067009209bc1048507056a0402024c01100920132033c127021d012600380a1028e04b402480f11312262c3ef80668093001c05085b9028e067403c866915e604b4024839f02962d0c108813902c60c8c072833706b6417c27a914702861b5421f414382de02cc0a180cc82df1f7c3e0416381d23344107414381ae050c04241278d8e16e40a380790cd22bcc057855d2022052c204872b09da185c61686328093001c0508147025a19a415280490a82189484b8da8821f16e40a3819d0cd22bcc2ae814b0bb213b408740a18cd22bcc0058d1716e62d8c2288dd0809b0044050810104660134053c12b00a710547ac826e809b02840c7804d0022001c05382e30b4609bc1358025820209bc2c282e304660d3c33b84f705c6140c0c78233025a13cc02983a10f560d7c7c785e9004a1ce2029cd0109e619dc17185030b46063c032856f06be182c10685e90fba0e0c012c05306220092053c0a1031e08cc080804d0022001c034826f014e082428388ee814f01a4172878d063212840f38651034d0286050812b025a029c4c98127130d054e327894881ff16145c540d3819a1fdc06b40a7814204ac00880a7017227dc7ac89d4814f02840958171025a0044050812b0416233c3278f5912d902860268011000e034c078899301fe263412e89890142029a07fc0f11326001c034826281a704b400880d304d2034c026801101fe0e840a5815301ae085405c41538a0e08aa0a5c5b9033a15740708ad90bb2062c27a815303b903fe069812d04aa034c0268007025a1f7c0ca81a5067a09ec91a8b390c7a2b92069c04d0022034c003806902f202e4096827880d3051c03440d3800e013400887df01a6051c14880a1828e0282069c7df00d20a44053c06901431f7c145827080d319dc00c80a100820524034905f079e444a050c0190ab219dc27b847314ea10ac0ee800b04f6007a034cd01034a2acc088404d809a08cc0c783eb00d2)) (q (ReplayFast.packedGroup 6 0x43e001845b06163ce4087832108ed016e22d8f3900b5058e0758c7a82bb000c338830b0ec237cc33a840f0852056601a867a82af000c0fb881e809b096c44a89fa807f000c045802e803b0d143e14019801e007400c80f7017204ac026401d803a1d6c00c803f1382275419d820113ed00fe00e875b003204ac01f815703962e744b84139875a2c9a01fd3fd119d007601f875b003204ac00e8239144d021e4fb855312b900fe00c803f003a27544fb89ab010e4fc45024087803200744ea89c1067627dc01f8d630eb604ac2d89111077a2fac25e8581031a279c2a08ff2807f0064095801d13aa27dc14180b5007d01fe3ba8c7a803b0064095876f119e193c3a3896d12d64b1c5fb4019803202e400e815b010e02fa00ec01900fe02e404281d5003a0064066800f0172044c12741258006069418b855d023d00660928019099104b63a3800300ba0c2c90b83831d2a41a403a412580321f7c3ad821b0006007400c875b0fbe04940178288824b044c06d88ce80bf000c02f805d03460dac0c84113800607c4185867701160104089805f06d631d456b840309da109423741138006022c020867703e21b5453e83b5070a101c13d846f1cfa0792035c06b01e3000c185805f0346165c56b812309d901ae001808b00821d1c33b81f10daa29f41c283b50b26101c13d806b096a1334386408b80060c2c33b88248033000c3ef875b003a233c31e80f100324e741e0808b00060c2c6fc80d18022078200cc00301e2233c31e801d01b6044c01780410ab2006427b806514ea11d406881dd0c2205748ee4113803a006c078c003119e1f7c3ad80f1273a001c017808b897a022c323832481ff1e244be40f1919e007411480db844e08c2008c003061615641978b311d22100c00885370862120c2de84ed1e15034633b855909ee0e141da847304f60792032c677028e019200dc003061607c40278fa1012e3e4c59880e903c21adc03286fb0c1e1cfc218801a813b000c2d8830b016a001c7d0809d00be0dac2cb8f2b23b2516c0fb84590e8e07142438c86813b000c05a830b1f4216c453e85930e8e485c1c182d7013a0302053c0030b620c2c05a81f1012e3e4c7d08b3103a607e45e98a7d013b3f5c24084588097000c185805d06d61364a20401d803a027c05c86410096057c06840918b3e157a025c15f009608ec095801d0172027c06680031736091c2a980b3005e035a045c00313ee118c2a9802f12b9020e00185b1034a0c5c2ae81830bb1012e001815f003a02e404f80cd0c8208ec095815b0616013c53480d6807704ac9da401d9d3e1f7c00e40258d2238bc0614007800615641978e91046d000e0038003004a17b41ba8007094200ec04e8003000e0bd401282e9082900ee0038101004a000c45b804a800f00946bf80070006265c01d866112cd001e0018007017e0244021c6610109001e0128d7f000617b41e180db0116029c0128d7f000e17d4041861d000617b409680f100860242078c0db0106022c0538025000e000c2f68d130dba024433087cf12d1036e0128d7f000e020c00185ed025a049498a40438cbe010c4d0408b811600946bf8003016317b41e1403b8006009401d408b811600946bf8083000617b404886610f0225c47148f3f1291022e05880a70006022a058c0251afe000c2f683c30122020c001806d0f01029e012800313b20244330896c812300940018d7f0075022e07f89fa8107020c11980250aee020c0c780250466151c137817d07d609bc0808025082a08cc00185ed1eb21d22041c0251afe000c01285ed012100fe3fb895c807717b409691d6804b009401d82e30a1e000c0ad812d097203c43a4403b810600ec3038025000e023401f4083804a00ec01f85470006056c012803b0c0e040409681a50972036c19b87ab0ef61efa038c433238900fe01f84a080770094080800302b600ec13787ab0ef649843a4403b804a01c42a3850f0ab6029c04682090942000c0ad82f50466118408083b307d609bc04580b1172a163c2c2858d0d5a01b440782e50a0e20cc01d8ea90105029e0388003004a0bd4119810102061a942508603218901c6012813900e2029c17180f1804a000c0ad82f51eca1eac1af40a7804a04e400381130006056c17a8233025a029c137810108c2056418c87250fa6169c2d480f082b30b540ac40a7804a04b4001815b0226001c09c82d505ea08cc230810104de056418c828502e6029c0b24159820209bc2c284fd011a08242838b9082871dec09fd26104dd04e63a48070826f164c3608222824f011c58084708227000c01282f5031e0254250807102b60ca4001802505ea04041d987ab0ef60d7c126912502e903c605388fc80e30094001815b025a12e2012c02501e201c40128003017e056c09680f8804b044c012800302b6049c4cb898d046a19843b5412780e2044a08ac39503fd044e012800302b60f0a012c00302b60094089860700e208f43c6808d03822612089c127022a044a093c00302b6000c0128007010204b40a241138006056c089800302b60094003812d024b12f4040825a822b000c0ad812d022a3cfc0cc411595122522089c9611e7e27ea07cca89010903460bc8c68804b000c0ad8091004a01c44c9402581a2009407c898d0c8e1daa07cc0910c0e08f4076cc0f01c6) (ReplayFast.packedGroup 6 0xa03dc003006a006416f876f1aee00bc044808b0fbe06942ae811e80f3041c17980d680e3038406e8dc70c6100d6001801700320b7c01a828100f219a40c18df900f602240388d8d06360c4c0cd81971df21b5403180b7080a3172038c0030cd237e437f83af21e601c416b407b800619a46fc84f70ace103c33c819b01be02dc08d4079803200d400b80790502045c022875b02561dbc07c800305be19c42b38675081e1d846c6819b01be0e0c08d80b7085231b43184079800600d400b801905be0a0402dcdcb04ca0ebc65f80e315ce01e201ac003002e006416f81f1009e00d43348183021e017c03186d50f0e1ce42af86ff030a371a01ac003002e006416f804f00b607d4075804101ea1f7c047802380060574094807b074a19ec56b8035080210a4011405b802e006416f804f08b606043ba808911ba01d40558fb7018a016a0a3c7df02cd013e001804f021a01ec37f84370b6e02b45e08cdd02f903e646e8d72811f23740b340178032005c52280170256006414080d9022e0114001801902320a0416f808f221a18f406d864f1bf24334190896d12d625c403180bb03423be48e280f90d224daa08cc9790606275208bd0530a8a0afc32a40d981b2000a022c0f70606021200bc019002e011407ac0d7060e021206ac6fb11721cfa04cc52912862d143ee4045802e0064022808b820e0bc40424045802e02e400c82df008a02cc076818104ba02aa022c00301ea02e43b7802f01160b0c042809f078234042798181015605e40dc859f0b022abc04c8fb7196603540b58574802f000c00c8119002e35dc0178044802f04643ad80170fbe06440c580178232005c02240758eea045a022c0db0eea1d6c3ef889511c5005e02284f30b0200fc0d28b530b3e00643ad876f0fbe051c3de8003000a0b7c0d2869103860634252807507b60e9437d80170d1d01d600183c50fa61b743478e3300e9063600180050f05051e7a98383028d0116001811900320b7c3b7818d1aee00bc0d287df011206548fe83df03fa0e0c02284f517322cf20cac00304f609f40b281f902464a042af418d82321d6c00c82df03021f7c0c6819181b63d820c6c01905be06040c5c119022613040c5416f80060604078827b04fa05940fc80630b4205bc1e9800b08fa514c22c418b9d3e045a0c0c00303e2069430681650bb6164c0fc81fd04fa3c3a0b2c5b305a1051e3b790e28233000c00c82df0ede04646bb802f0aba06943ef8089023f047c070833d04f60f841ef81fd070601145a4411980320b7c07687df0232006c0a285070391051600180ed008215640a38e91118a051400284af03fa07740eb8a46828b000c2ac81471d2203b402088c510ca208408884ed1cde2b5c2008b308233029c07680070a0e1f7c0e441178eb620ea085c00309da07bc33d8e6f238903e633b8cf2811f1d6c9e84029800649cc33d40198052023c05580190166152404286651889016e0d280cd022e02940dd4019800600a404780ab00b604ac0ad801902f203e40b4810f01ae05947ba810681f300a4047809f02f20b84042408f80b600a40ad801911aa0a9202dc00f0052016c07c80be80b700a402d80b3010a003c639405b8052006433880cd00b202ac79a81188053023c095805b0eb605140148019021607840c04173800619a47478c5d23da05ca0c0c02900b60064334818118f505ce334818303f237ec62e83590b6a05cc22c8063080a07aa0c0c29f0ee9023e047815b011e016c3ad814482c7096c34a8622811f006402d802902161f7c0f080030cd2060c0fc8e8f011e041403f41598cd2184c8f68180826b000c1858159074a0f6a082c6690b621ca4082818108b204d436a408f811e058a0c2c1870cf5056600186690c2607f45ba84050e721bfc0ac8dc6830319a43098183027a16d40ce8173228e018a085c66903062f5c719810a803b162c00e417d80060c2c16c8add0a7e0e94535417182562b92091c003062e3c3c0d2827b04fa048c1ed800b030a16d408b855f017646020b1c003061607c42af85b50b663522082c729091e13d425385db033a3ae2047c0030b620c2c0f885db033a371c047810515ae11f46b5408fa13a1dfa014c7df00b600a203cc00314923e540f98b27016e47c202dc05b011e43f41e18003003201e402d808f21fa02040b1408f800605f402d815b0032062c0b88003011e19b40c0844714fa2dd41e1842f1c524e9a0c5c00302fa016c0ad801900f21b0c3608e5702c505f6001805b02b600640b1801900f2000c33694210e96185203cc05b02b6180c572405b8006016c00c812b02c6016c00c80791e6a1a440958c7b02561d6c32a8aad02e901e6001801900b604ac0b1801900b601e427b86711e6a05f20c1d0cd000505f66b1812b0ede05f432a866f02ea35e41368bd90fa905f60958c7a82eb30444dc40798006016c095801900f2058a0b9c1f90b6a06ba03cc0030032016c09584f70ce2159c186840f0ec201e40cd939f01be32fc08d85d7016e160421486791be62ca202dc7df00b505960018671219a0c84031859702c9016e001801900b605c6017816282cb000c33890cd0642018c0d1816502de048c6e3800b04f60cfa094c6711b8e3ae4672812904f609f4031800b096213920b7c19d0b6a16820b2c6710231016e00c87df00b5))) (q (q (ReplayFast.packedGroup 6 0x5363c18002827329f4001412d9e56000a094ce670005048663a8002823f3c3c001411b8bf2000a08ac1690005041e335800281f32b5c00140f389d2000a05bc0b7000503be524800281d73a3c00140d981d6000a067ccdd0005032e9cf8002818f0af400140c383fa000a05ece57000502ee7d08002816b3e5400140a39efa000a050cae90005026e185800280ff0dac00140758572000a038c2b3000501be15d800280cf0d5c001405983a6000a026c1d1000500fe1868002806b0c5c001402f8006006400b8035007e01140268669005e028479a80891d1e0162026c00f007e021400c80f70256072c05c403f800600fc00b803501120064095804d0c7a036c0178a451d1e016403f404d802e00d43ad801902560134017830480b3000c3348af30aba1ca40b6807119ea02dc380935f029a1b54033402f800619a418682db198e1b1c0178358809b1d6c00c812b060a000c01f8017061a01d40778dcb06660ae201fc017003200d42b384f7013600fc095804d00de016204dc003007e19dc0c18679064239c403180bb1d8a01cc20d9047011640645c280a28117000c7388cc52031016600c8a4500a201641458a0480df3cd401a8017007e013400c806f00660144614812b0ede147c54287ab258e22cc3278a250ede0d3493086a3044901be614838b28024ae2028c9710c9e27da026c035002e006401f8a4502e100fe001832105b500d600c812b006a027c0228050806b057c00c812b006a23741828035003204ac46e8089009a28e4001830d0a821dd41aa8f9501c6099401f404d80060c3446e80170ede01bc6e5838303561f543d580f2807f07cc8514035803204ac01f8035003201340458a450b0a084a01ac0190256005c01a807700df3a7c00c806f147101de001830d1f2a372c071814b027101be0af8117276900fe00c812b007e01bc5228c7a80df00fc00b8019025600d474f8a38807f0064095806f0032291401f8f3500ee233a045cf89004f1a4401380c280ef01dc2a2905880ef25c432d89f480df005c00c812b016a045c11d8035806a000a026c019007d00d63388034807f057c0674035881e00be1d4939e8033000c00b800f005e021400c80bf0cc209140458ccc8033000c017801700320c5c73383570576249405b84050d8e00fc62e8033034a0f6c55983a1067a092a017c003002e00d40ad8245005e1e040d58003002e00d4122802f0066056c3d58163009a01762c28f88809b25c44ef80bd104500d60018019062e005c73383570576249405b84050d8e00fc62e80db034a2acc1ed83a1067a01d2019c749002d00660018017001e0064301815b0066091404591d68067000c00c8603002e056c122802f009a00cc03b854f019635144f2403393ea02f46a240198006005c01a8019048a022a00cc003002e00d400c808911ba00cc122809b017900d600780190112237463480338006005c1ab8775034a049455980e1067900660018017048a00ba00bc01905be005c0ad80330502291402e80350f020d8402dc05b000500d6037805d003200cc5228281002e00d40ad876f1c52045c82981ab0cc225b41c380c715f21d1a037c033003226d4181896a80bb00640198017006a056c0378361003200cc52280d90501014e15f89cc806b0ac44ec40338006005c0ad801905be1dbc0078035006603d46bb80531f4203e402e80eb020e059c31e878104c2198408a85851eca2f1c5ea897b014a0fc46a88f2a822b000c3a3866d036a1c4408a807b09da19ec2058ee8822b1fa40014107800600cc02e803501d6005c0ad82d50f02059a02ec019002e00cc029805d01f7191c843405d80660174260801702b6059a07cc971060e2552068c00314fa068c096405d8006006416f803500663e8400b80531aee056c03781670a0e034400340338006005c0ad8019006600bc02e80bd0f96032e4b782f1134102f67fb8970811b000c0fe939280bb500c4d7403d800606943358df90aba067c2fc8a6f1d9d00ce00b803d017e0214330815b01da00ca01ec03500ba003c00b815b00320b7c01e80bd011a01ec3c080ca80f7139c336842d080e11aa01ec01702b601ec03781ab002e01ec076815b02ea46ec01e93f50e8e383c2a288a70ede037e56780af822a11c203dc0ed002e056c51393ed13f501760018a7d00ba395a037c499210d00d6001801702b600643018035015603ac51c405392c20c1c4be40358006005c0ad8053005e0b4c001801700a600bc07d808900320b7c01a81a50aba02bc09281210bf20384037800300164d249af8d71056e0f5a037c5b7086e14da029c0ed002e180c0ad8033002e180c0ad8a39006a006416f80bd01da1dd42758175002e11ec2a084b700fa0694007815b0ede037c03788a300a501be2a2856a80a7003c0298ed5022a11c447e89f500de01ea06fc1650bae16043a3847e806b000c00b817f01be06dc1e080350379037e0bf860302b63212055c0f5264e0c1c221407782b601da03dc3430f7a014c2c4880e806b056c6854017803200d45228003006a005c00c82df00f635dc01781a5015619a40c18df900621bfc6e380dd09ea1b1c3c38c5d0abe10140c380b71df1037600181a515ae018c5c280bb1df100c63348453000619a401840ab800601ec01a80191aee00bc3ba808b0fbe23740d5408f9a7e) (ReplayFast.packedGroup 6 0xbbc3a483eb0ac207ea010c00d0006007c081800f0942008417280890cba065408f807f018613d42c9855f0b6a009406a8296804300d427b8d0109e637ac0b2401f8006000446a801d85ca1284081826f0e8e007200dc0030002026c078804f02ce06040fa816f0942010414780d5004606b2000c003001a0004095801f04de0084005c01324c10006001826f003e063c00d82e30262000c00f801b05c6168c000826f02260c6400586c70d9202f4160400b8006007c010800102260c6400d82e30b4609bc1da83851f1e09ec00584d71a020b0200dc003003e00840c7835f0002128400d806905ca1944017803780ce026c050816300a500863d5801b8006003400f800f04de16140df800304de007c0008547031e006c171802105f2158408981308043000c00f801b05c609bc0c781310006000400f801b05c6168c13784fd0cee044c1908107063202f410484c114e5006e001801f04de13f400780010a8e063c010835f0bd2006c3c9402180060004250801f07d6063c00d806506321584044800303ce0e4441e8125018a0b3200fc74900060fac00f80210829007e001801f05c6063c3a3835f0bd2003c13784fb006e0c642b08c9a806f000c00f82e304de13ec000818f01360604078806b02ce082409c82e50b2602446a3401f8e92000c02187490006063c00084a104520b9432880a706321d1c00f4001800600040958415031e040c0af8037094209bc00b800d0bc219142c28523196623ac0548ddd001900de3a48003000200dc021c41507d600863a38020806f0034001826f006710541f5833b05590086001800d0a8e05da000c0030206063c00084a10c8a1eac1af8021005e019c04d80a100de08fc5994021800612840b1802e803b073c1af4001800600cc0c781030bc2057c1f5826f094200dc17185a311ae0b9400e80010042158422e400180060b8c2d1818f020609bc27e85e102be151c10484c1083e01542108cb30eb20a4c000402189ee04ec0028042803b000c006818f02061914137815f0a8e0d7c00982f9052a0a4c4758b77003a0082021c04318461bea021c09b00861aec0a6404381360694306818d07de087c07e8e33002a042c063807501e6042201bc003094200cc1f5818f0a8e00dc18c839103ce2c4416f82ef059a082406281490112049201bc003001a040c13784fd0b0a026c0a280ed0006078c13740338e92000c137818f020617840af83eb00660c642b084a1006e0b8c27d8c9a806f000c0c781030c8a007c0018391010620f2019c01700060fac137818f020617840af8547013606043a3835f0026182c250864500660b8c26084fb013216b42d58bbb0bd623d414a845c8067000c081826f000e0582017cdc90631007e6e4835e802f000c230400d8202000e00680330006010c05f40038066005c09580f70006034a00bc033005e003431e801700ce00dc0c180850cca02cc190805700c6068c55980450cea0c741cf801f025e0cd4396825f2031011601b800d0c7a00bc0c18033002e021433280b30642018c03380030082015c27b86730242068c5598dfb070a013461683c900e6022a01bc037006700cc3ef80031aee00bc06c8c7a806700cc017800301b21d6c02b828104e900ce01780030fbe0364019828118f500ce001802f01b21f7c0198d7718f500ce00b802f001a18f4001809b16661d84067402f801a00bc15480b8805f00cc0958003050231ec0068051000600bc2a9815280671f7c001800d008a005c06d80b5006601a4260807918f5011674f800c807719a40c180ad1e720ea4074814b0b7203ac16e8b4303d62a340388314801b000c03d80d7019a154c007803b00f6000c06b80cd001a015c022407b8fbe00340018ae51aee015c140407985be000c05d801700ce01bc6bb80a11d66498c04b4057802e019c001809b014204b405d8057166501de36a813c80bb19a437c82571cfa11443184053825a02ec0d8404581ee04ac3fb403b80f231a2006c00d006f000c06b80cd0aa6027c04280f505c100363ef800d0006036451c40198136013a006c00d02b62b9400180aa801b000c00684c1028d00360af800300320032017c003010d00663ef80170e92057c00193b503920b7c6bb81450a0d0036140803a800700bc00180bf0086000c00c802f001e17b402291d68007006401785ed000621fc006863d006e00bc00b803f0c06014c0b48129019612b4308878108d641e403d8b6d1b19014e006863d005e005c301816d0c26101c3c0400d8eb6006401785ed001a3214029400d801a00cc0018019005e17b402e89f0801b000c00b800d0d2a006401785ed00ee1eac4fc897b27ea0c0c52540778006006401785ed221500de01b802f016900de00680030eb6006403b8117006e046203bc003003200bc058405380a6475a006c003003200bc2f6830e800700bc0068077000602043c040038aba000c3ad8019005e03ea03bc02f016a005c017800d00ee1d6c00c80fb8bda0c1205ac0fb01fd01de03b8156801b1d6c00c802f0bda0034019855d005e005c01f8077016a372c071816b02960224593811d0222029429e843702fe06f42a781ba801b291400640cb8752032a001c37b000505d60cf800282e34eb4001416d85b6000a0b5c2650005025e04b800282d3331c001416783e2000a0b1c2450005)) (q (ReplayFast.packedGroup 6 0x2c006800702b604fa003c009000a002c0068003000222dc0ad84a1000e10541ba8d5a800f000c1f5801104de004c003809b021a16ec0be80e30176028c0608059090e07e422c8fd7029e0544096401180060fac1378011002700040018005001a005c0ad82e30a1e049a008c003000a003c137810300320502007c00900060d7a005c009001a0004001877a80131eac002800d00060fac25080090632002c7c684148017000c00683eb00120c641c885610ab61d1c007826f09fa002c17287590026069401a801105c6150c7db8fb9018a090a008c00307d6002418c855b0e8e003c137839100160b9427e85610eb2004c044801b0aba05d453780108027000c003800d0026005c1c8858509fa006c2fa84a10d0e082406c82ef1f72145433f809307e6077c13940118006001c004874707d60c642ad839100160044044801b0aba069401a812502ea0384814808d003a00540b88b6f23da12a42ea868f043a044200ec00700c20384814811b283a120c5d74011800a000c00384a105ca198c044801b01d6184c01c83f10822004410480d91945002e000800302b61ecc00080070036056c6368d1280130014006800307d6002420a800b0e8d00260008003000a056c00482e30a1e2c04001874704de0fac0008005001a005c0ad80ae8013001c04d801b01da043405d807d0e0616dc21b817d0a9a002430780a2803700040028003001a09bc08186a502b649843a3401980da001a009c61d000d002e015826e800f00040018005000e10542f6818f0dc60d9c0008003001a00140c786e30a8e001c3bd87ab0006001417e8414801303042188028800f000c002818f000e0b9432480090632002c1af8dc90941004601a803c8013000400180050012063c371815b0442000c00081550012002c01b81e080170004004815b0a8e000c002800d002e063c13787ab01be0faa004c003000a063c00382e50c921d1c1af84a1005e0014001874706be001c172818f0fb60004001815502b6151c01b809c800f00040ad8007001200040018143001900260018001031e002c0ad8008801700340008003000e056c0a1800100060014003818f0dc605540ad8221013603b405d8010800f000c002818f00320d7c00380130631001e3a48003000200140aa800b02b6063c04a824d0a8e001c17184410dc60fac76a80d1008e201424a885727ed00660008003031e05540ad8009000204dc02581388017000400680030e8e1dea004c7ab0011001e00180070632002c1af80050006004e89284a0801700040028003000e0c640ad87ab04810026001800504820c62002c00100060bd2000c00300120014000826f0256002c171850f0036168c00982e50a8604cc36e80488027000c004801b0256006400980228037000c0068005000200240958415001e01740098aad0431006600281930001002e001800d001204ac000800504de00642ad856500361f5436e901b04be2f5c005401b8006002420a800f0e921d1c1f58013003d006600080050cd20064075800900ba00ec05680e90b7207845a18173005a023c36a401991aa0002004c00300320c64137800905c6000400286690036168c00e80eb058200040028669030600d40d280310dfe371c06e86c70f0e13d462e85db080a061c05b8ef8803b000c00482e30036168c13780190632001400081150581006e001801b00320c64137800905c613ec00080050cd2060c0fc801d0112056436a807f0346048c2d08f4d0411007600282a70001006e001800905c60014137800101b2150c08a82e48033002400080050cd2043c04d816701d6017c36a813d033a04d2004c001000a19a40c18af30032235439480eb0012006c0f08067073e0c5403980e700ed006e00280010f560a6a004c001000a19a446a80eb0032060c0fc8747020900160068003000a1054137801b0b0a003c94a800303521eac001800d000a09bc019801a800b0034001802704de006c2c2800f004a000c00d802105c6168c013801d04de13f406480030012170427b800100360084171801d04de003c01a84f3000a37ac83588b10ac2103403380e48013000c00d802105c6168c00e831904de0b0400086f900121af43388f290179009e001802105c60074137801b0002150406c8543006a06941728dc30ce23404002859f004e22c475c800903121b741ed806703d9009e001800101b200d401082e304de150c17284f70a8206946e18deb1a0219c400e86f90f563ca424480f88043000c006826f00361614007800100422354012c5831d190086001800d04de006c2c284fd001e00042a080d911aa160c60281a50002235401a90dc803b008400e801b0256008e0068003027d00860068003003a09bc00d8585001e00040d4802705ca160c01180210049008e001800d04de006c2c2800f000203647464021800600fc07781cd00b500760018021003a0b92010c09b000219c422d87610082008a00ec00300860d7c0108103003a09ba021c00d000609bc00d858509fa003c000815d0112160c746851d0a8203640528ae0804300340018001035205742c182e504de006c2c2800f00420096171854317a9008600c8000803f2ab4006401d9a86128200dc003003a003400d8001004e000c0068415001e1d2494c83ea8037000c0108209003e0b8c00d83190942) (ReplayFast.packedGroup 1 0x2000c005800d02b604fc3a480010006001400780070632056c0bd40078002002c006800302b604fc3a480030002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2474027 : (runProg 6 (evenMask 217) (s2474027,get4 s2474027 0) p2474027).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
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
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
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
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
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
  intro h63 h84 h106 h112 h122 h125 h128 h181
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u181 := posOk (f:=f) (i:=181) ((endpointIff z 52 (by decide)).mpr h181)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u63 Z3211 63)
  have u205 := (R u181 Z3801 181)
  have u207 := (R u181 Z3803 181)
  have u210 := (R u181 Z3805 181)
  have u211 := (R u181 Z3806 181)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3877 u212 212)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u137 := (R Z3405 u209 209)
  have u140 := (R Z3432 u206 206)
  have u145 := (R Z3481 u209 209)
  have u148 := (R Z3508 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3574 u208 208)
  have u157 := (R Z3594 u212 212)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
  have u166 := (R Z3671 u206 206)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3718 u208 208)
  have u173 := (R Z3738 u212 212)
  have u178 := (R Z3775 u206 206)
  have u179 := (R Z3786 u208 208)
  have u184 := (R Z3826 u206 206)
  have good : Claims4 f s2474027 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3325,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z958,Z4123,Z958,Z958⟩,Z1720,(R Z2563 u178 178)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3900,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R Z1212 u84 84),Z1883,(R Z2697 u84 84)⟩,⟨⟨Z540,Z3973,Z540,Z540⟩,Z1392,(R u57 Z2074 57),Z2839⟩,⟨⟨(R u71 Z726 71),(R Z4046 u84 84),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1533,Z2329,(R u57 Z3015 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3388,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z1053 u69 69),Z4150,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1763,(R Z2615 u179 179)⟩,⟨⟨(R u65 Z405 65),Z3916,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1277,(R Z1926 u166 166),Z2761⟩,⟨⟨Z579,Z3991,Z579,Z579⟩,(R Z1423 u84 84),Z2170,(R Z2882 u184 184)⟩,⟨⟨(R u112 Z778 112),Z4065,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1563,Z2393,(R (R Z3104 u122 122) u128 128)⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3524,(R Z188 u84 84),(R Z188 u84 84)⟩,(R u70 Z1100 70),Z1799,Z2649⟩,⟨⟨(R Z472 u106 106),Z3934,(R Z472 u106 106),(R Z472 u106 106)⟩,(R Z1321 u122 122),(R u7 Z1976 7),Z2785⟩,⟨⟨Z633,Z4009,Z633,Z633⟩,Z1488,Z2223,(R Z2910 u128 128)⟩,⟨⟨Z856,Z4084,Z856,Z856⟩,(R Z1613 u160 160),(R u112 Z2462 112),(R (R Z3181 u61 61) u190 190)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3757,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1150 71),Z1836,Z2665⟩,⟨⟨Z507,Z3955,Z507,Z507⟩,Z1376,(R Z2033 u48 48),(R u63 Z2808 63)⟩,⟨⟨Z682,Z4028,Z682,Z682⟩,Z1513,Z2258,(R u57 Z2950 57)⟩,⟨⟨Z902,Z4103,Z902,Z902⟩,(R Z1639 u128 128),(R u57 Z2490 57),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3352,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z973 u148 148),Z4128,(R Z973 u148 148),(R Z973 u148 148)⟩,(R Z1741 u106 106),(R Z2567 u178 178)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3904,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u57 Z1225 57),Z1890,Z2703⟩,⟨⟨Z556,Z3979,Z556,Z556⟩,Z1400,(R u57 Z2081 57),(R Z2854 u127 127)⟩,⟨⟨(R u71 Z732 71),Z4051,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1540,Z2337,(R Z3073 u188 188)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3425,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1057,Z4155,Z1057,Z1057⟩,Z1775,(R Z2620 u179 179)⟩,⟨⟨Z425,Z3920,Z425,Z425⟩,(R Z1292 u154 154),(R u70 Z1944 70),Z2766⟩,⟨⟨Z599,Z3995,Z599,Z599⟩,Z1428,(R Z2193 u171 171),Z2886⟩,⟨⟨Z792,Z4070,Z792,Z792⟩,Z1572,(R u63 Z2398 63),(R u125 (R u121 Z3148 121) 125)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3582,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1110,(R Z1820 u164 164),Z2653⟩,⟨⟨Z478,Z3943,Z478,Z478⟩,(R Z1346 u155 155),(R u71 Z1993 71),Z2792⟩,⟨⟨(R u6 Z647 6),(R Z4015 u84 84),(R u6 Z647 6),(R u6 Z647 6)⟩,Z1493,Z2231,(R u57 Z2917 57)⟩,⟨⟨Z866,Z4088,Z866,Z866⟩,Z1618,(R u112 Z2468 112),(R u125 Z3194 125)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3817,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u71 Z1156 71),Z1842,Z2674⟩,⟨⟨Z519,Z3959,Z519,Z519⟩,Z1380,Z2040,(R u63 Z2817 63)⟩,⟨⟨(R u7 Z695 7),(R Z4033 u84 84),(R u7 Z695 7),(R u7 Z695 7)⟩,Z1518,(R u112 Z2268 112),(R u57 Z2954 57)⟩,⟨⟨Z913,Z4108,Z913,Z913⟩,(R u65 Z1670 65),(R u57 Z2499 57),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3375,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z977 u148 148),Z4134,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1746,Z2586⟩,⟨⟨Z368,Z3908,Z368,Z368⟩,(R u57 Z1232 57),(R Z1903 u69 69),Z2753⟩,⟨⟨Z568,Z3983,Z568,Z568⟩,Z1407,Z2132,Z2860⟩,⟨⟨Z751,Z4056,Z751,Z751⟩,(R u63 Z1547 63),(R Z2351 u48 48),(R Z3077 u188 188)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3469,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u6 Z1076 6),Z4160,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1783,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z437,Z3926,Z437,Z437⟩,Z1306,(R u70 Z1950 70),Z2771⟩,⟨⟨Z610,Z4001,Z610,Z610⟩,(R (R Z1454 u61 61) u157 157),Z2203,Z2892⟩,⟨⟨(R u65 Z821 65),Z4074,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1586 u127 127),(R u112 Z2409 112),Z3158⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3645,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u7 Z1127 7),Z1826,Z2657⟩,⟨⟨Z490,Z3947,Z490,Z490⟩,Z1356,(R u71 Z2000 71),Z2797⟩,⟨⟨(R u70 Z667 70),Z4019,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1499,Z2238,(R u57 Z2922 57)⟩,⟨⟨Z880,Z4093,Z880,Z880⟩,Z1625,(R u112 Z2476 112),(R u63 Z3221 63)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3854,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1178,Z1849,Z2679⟩,⟨⟨Z525,Z3965,Z525,Z525⟩,Z1384,(R u112 Z2048 112),(R u63 Z2821 63)⟩,⟨⟨(R u7 Z703 7),(R (R Z4037 u84 84) u106 106),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1523,Z2280,(R u57 Z3001 57)⟩,⟨⟨Z937,(R Z4113 u106 106),Z937,Z937⟩,Z1693,(R u57 Z2506 57),Z3282⟩⟩⟩,⟨⟨⟨⟨Z35,Z3382,Z35,Z35⟩,⟨Z1035,Z4138,Z1035,Z1035⟩,Z1751,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u1 Z379 1),Z3912,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1271,(R u6 Z1920 6),Z2757⟩,⟨⟨Z575,Z3987,Z575,Z575⟩,Z1414,(R Z2140 u170 170),Z2870⟩,⟨⟨(R u112 Z769 112),Z4060,(R u112 Z769 112),(R u112 Z769 112)⟩,(R u63 Z1553 63),(R u112 Z2369 112),(R (R (R Z3100 u122 122) u123 123) u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3491,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u70 Z1091 70),Z1794,(R Z2645 u123 123)⟩,⟨⟨Z453,Z3930,Z453,Z453⟩,(R (R Z1317 u89 89) u122 122),(R u7 Z1965 7),Z2781⟩,⟨⟨Z619,Z4005,Z619,Z619⟩,Z1482,(R (R Z2219 u105 105) u123 123),(R Z2906 u128 128)⟩,⟨⟨Z845,(R Z4079 u106 106),Z845,Z845⟩,(R Z1608 u160 160),(R u112 Z2415 112),Z3174⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3729,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u71 Z1142 71),Z1830,Z2661⟩,⟨⟨Z500,Z3951,Z500,Z500⟩,(R (R Z1372 u89 89) u123 123),Z2005,Z2803⟩,⟨⟨(R u70 Z674 70),Z4023,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1509,(R u112 Z2254 112),(R (R (R u57 Z2929 57) u61 61) u185 185)⟩,⟨⟨(R Z895 u84 84),Z4098,(R Z895 u84 84),(R Z895 u84 84)⟩,(R Z1635 u128 128),(R (R u112 Z2484 112) u128 128),(R (R u63 (R Z3235 u61 61) 63) u191 191)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3895,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1193,Z1866,Z2687⟩,⟨⟨Z532,Z3969,Z532,Z532⟩,Z1388,Z2060,Z2833⟩,⟨⟨(R u71 Z717 71),(R Z4042 u84 84),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1529,(R u125 Z2305 125),(R u63 (R u57 Z3011 57) 63)⟩,⟨⟨(R Z947 u84 84),(R Z4118 u106 106),(R Z947 u84 84),(R Z947 u84 84)⟩,Z1704,Z2553,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3327,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z960,Z4125,Z960,Z960⟩,Z1722,(R Z2564 u178 178)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3901,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R Z1215 u84 84),Z1884,(R Z2698 u84 84)⟩,⟨⟨(R Z551 u140 140),Z3974,(R Z551 u140 140),(R Z551 u140 140)⟩,Z1393,(R u57 Z2076 57),Z2844⟩,⟨⟨(R u71 Z727 71),Z4048,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1534,Z2334,Z3052⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3390,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z1054 u69 69),Z4151,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1769,(R Z2616 u179 179)⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R Z3917 u106 106),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1283,(R u70 Z1938 70),Z2762⟩,⟨⟨Z580,Z3992,Z580,Z580⟩,(R Z1425 u84 84),Z2175,(R Z2883 u184 184)⟩,⟨⟨(R u112 Z781 112),(R Z4066 u106 106),(R u112 Z781 112),(R u112 Z781 112)⟩,Z1565,(R u63 Z2394 63),(R u125 (R u121 Z3136 121) 125)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3545,(R Z190 u84 84),(R Z190 u84 84)⟩,(R u70 Z1102 70),Z1800,Z2650⟩,⟨⟨(R Z473 u106 106),Z3935,(R Z473 u106 106),(R Z473 u106 106)⟩,Z1322,(R u7 Z1978 7),Z2786⟩,⟨⟨(R u6 Z641 6),Z4010,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1490,Z2225,(R Z2911 u128 128)⟩,⟨⟨Z858,Z4085,Z858,Z858⟩,Z1614,(R u112 Z2463 112),(R (R Z3183 u61 61) u190 190)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3773,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u71 Z1152 71),Z1837,Z2666⟩,⟨⟨Z510,Z3956,Z510,Z510⟩,Z1377,(R Z2035 u48 48),(R u63 Z2811 63)⟩,⟨⟨Z686,Z4029,Z686,Z686⟩,Z1514,Z2259,(R u57 Z2951 57)⟩,⟨⟨Z903,Z4104,Z903,Z903⟩,Z1640,(R u57 Z2493 57),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3353,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z974 u148 148),Z4129,(R Z974 u148 148),(R Z974 u148 148)⟩,(R Z1743 u106 106),Z2579⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z3905 u84 84),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u57 Z1226 57),Z1892,Z2707⟩,⟨⟨Z557,Z3980,Z557,Z557⟩,Z1402,(R u57 Z2083 57),(R Z2856 u127 127)⟩,⟨⟨Z735,(R Z4052 u106 106),Z735,Z735⟩,(R u63 Z1541 63),Z2339,(R Z3074 u188 188)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3427,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u6 Z1069 6),Z4156,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1777,Z2627⟩,⟨⟨Z431,Z3921,Z431,Z431⟩,(R Z1293 u154 154),(R u70 Z1946 70),Z2767⟩,⟨⟨(R Z602 u5 5),Z3996,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1450 u61 61) u157 157),(R Z2194 u171 171),Z2888⟩,⟨⟨(R u1 Z795 1),Z4071,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1582 u127 127),(R u63 Z2399 63),(R u125 (R u121 Z3149 121) 125)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3602,(R u6 Z258 6),(R u6 Z258 6)⟩,(R u7 Z1116 7),(R Z1823 u164 164),Z2654⟩,⟨⟨Z480,Z3944,Z480,Z480⟩,(R Z1347 u155 155),(R u71 Z1994 71),Z2793⟩,⟨⟨(R u6 Z651 6),Z4016,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1494,Z2232,(R u57 Z2918 57)⟩,⟨⟨Z868,Z4090,Z868,Z868⟩,Z1619,(R u112 Z2470 112),Z3204⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3823,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1158,Z1846,Z2675⟩,⟨⟨Z521,Z3960,Z521,Z521⟩,Z1381,(R u112 Z2042 112),Z2818⟩,⟨⟨(R u7 Z697 7),(R Z4034 u84 84),(R u7 Z697 7),(R u7 Z697 7)⟩,Z1519,Z2269,(R u57 Z2955 57)⟩,⟨⟨Z921,Z4109,Z921,Z921⟩,(R u65 Z1673 65),(R u57 Z2502 57),Z3275⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3376,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1022,Z4135,Z1022,Z1022⟩,Z1747,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u1 Z370 1),Z3909,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u57 Z1234 57),(R Z1904 u69 69),Z2754⟩,⟨⟨Z569,Z3984,Z569,Z569⟩,Z1408,Z2135,Z2862⟩,⟨⟨(R Z761 u48 48),Z4057,(R Z761 u48 48),(R Z761 u48 48)⟩,(R u63 Z1549 63),(R u112 Z2357 112),(R Z3078 u188 188)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3470,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u6 Z1077 6),Z4162,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1784,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z440,Z3927,Z440,Z440⟩,Z1307,(R u70 Z1951 70),Z2776⟩,⟨⟨Z612,Z4002,Z612,Z612⟩,(R u125 Z1458 125),Z2205,Z2898⟩,⟨⟨(R u65 Z824 65),Z4075,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1587,(R u112 Z2410 112),Z3169⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3651,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u7 Z1129 7),Z1827,Z2658⟩,⟨⟨Z493,Z3948,Z493,Z493⟩,Z1365,(R u71 Z2002 71),Z2800⟩,⟨⟨(R u70 Z668 70),Z4020,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1500,Z2239,(R u57 Z2926 57)⟩,⟨⟨Z889,Z4095,Z889,Z889⟩,Z1627,(R u112 Z2479 112),(R (R u63 (R Z3232 u61 61) 63) u191 191)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3866,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1181,Z1850,Z2681⟩,⟨⟨Z526,Z3966,Z526,Z526⟩,Z1385,Z2049,(R u63 Z2823 63)⟩,⟨⟨(R u7 Z704 7),(R Z4038 u84 84),(R u7 Z704 7),(R u7 Z704 7)⟩,Z1525,(R (R Z2297 u61 61) u173 173),(R u57 Z3002 57)⟩,⟨⟨Z939,(R Z4114 u106 106),Z939,Z939⟩,Z1695,Z2511,(R Z3290 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3384,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1041,Z4147,Z1041,Z1041⟩,Z1752,(R Z2593 u122 122)⟩,⟨⟨(R Z391 u137 137),Z3913,(R Z391 u137 137),(R Z391 u137 137)⟩,Z1272,(R u6 Z1921 6),Z2758⟩,⟨⟨Z576,Z3988,Z576,Z576⟩,Z1417,(R Z2141 u170 170),Z2874⟩,⟨⟨(R u112 Z772 112),Z4061,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1555,(R u112 Z2371 112),(R (R (R Z3101 u122 122) u123 123) u128 128)⟩⟩,⟨⟨⟨Z161,Z3498,Z161,Z161⟩,(R u70 Z1095 70),Z1795,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z459,Z3931,Z459,Z459⟩,(R (R Z1318 u89 89) u122 122),(R u7 Z1967 7),Z2782⟩,⟨⟨(R Z627 u69 69),Z4006,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1485,(R (R Z2220 u105 105) u123 123),(R Z2907 u128 128)⟩,⟨⟨Z847,Z4080,Z847,Z847⟩,(R Z1609 u160 160),Z2419,Z3178⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3746,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u71 Z1144 71),Z1832,Z2662⟩,⟨⟨Z503,Z3952,Z503,Z503⟩,(R Z1373 u123 123),Z2011,Z2804⟩,⟨⟨(R u70 Z676 70),Z4025,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1510,(R u112 Z2255 112),(R u57 Z2947 57)⟩,⟨⟨(R Z897 u84 84),Z4099,(R Z897 u84 84),(R Z897 u84 84)⟩,(R Z1636 u128 128),(R (R u112 Z2485 112) u128 128),(R (R u63 Z3236 63) u191 191)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3896,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1198,Z1879,Z2690⟩,⟨⟨Z533,Z3970,Z533,Z533⟩,Z1389,(R u57 Z2067 57),Z2835⟩,⟨⟨(R u71 Z720 71),(R Z4043 u84 84),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1530,(R u125 Z2310 125),(R u63 (R u57 Z3012 57) 63)⟩,⟨⟨(R Z948 u84 84),(R Z4119 u106 106),(R Z948 u84 84),(R Z948 u84 84)⟩,Z1705,Z2557,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3328,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z963,Z4126,Z963,Z963⟩,Z1725,(R Z2565 u178 178)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3902,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u57 Z1220 57),Z1886,(R Z2699 u84 84)⟩,⟨⟨(R Z552 u140 140),Z3975,(R Z552 u140 140),(R Z552 u140 140)⟩,Z1394,(R u57 Z2078 57),Z2845⟩,⟨⟨(R u71 Z729 71),Z4049,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1535,Z2335,Z3070⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3422,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z1055 u69 69),Z4153,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1773,(R Z2618 u179 179)⟩,⟨⟨Z421,(R Z3918 u106 106),Z421,Z421⟩,(R Z1290 u154 154),(R u70 Z1940 70),Z2764⟩,⟨⟨Z590,(R Z3993 u106 106),Z590,Z590⟩,(R Z1426 u84 84),Z2185,(R Z2884 u184 184)⟩,⟨⟨(R u112 Z784 112),Z4067,(R u112 Z784 112),(R u112 Z784 112)⟩,Z1566,Z2395,(R u125 (R u121 Z3137 121) 125)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3546,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u70 Z1103 70),Z1802,Z2651⟩,⟨⟨Z474,Z3936,Z474,Z474⟩,(R Z1344 u155 155),(R u71 Z1988 71),Z2790⟩,⟨⟨(R u6 Z642 6),Z4011,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1491,Z2226,(R u57 Z2914 57)⟩,⟨⟨Z860,Z4086,Z860,Z860⟩,Z1615,(R u112 Z2465 112),(R u125 Z3192 125)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3795,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u71 Z1153 71),Z1839,Z2667⟩,⟨⟨Z512,(R Z3957 u106 106),Z512,Z512⟩,Z1378,Z2038,(R u63 Z2814 63)⟩,⟨⟨(R u7 Z691 7),Z4030,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1516,(R u112 Z2266 112),(R u57 Z2952 57)⟩,⟨⟨Z905,Z4106,Z905,Z905⟩,(R u1 Z1650 1),(R u57 Z2496 57),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3372,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z975 u148 148),Z4130,(R Z975 u148 148),(R Z975 u148 148)⟩,(R Z1744 u106 106),Z2580⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z3906 u84 84),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u57 Z1229 57),(R Z1900 u69 69),(R u125 Z2728 125)⟩,⟨⟨Z559,(R Z3981 u84 84),Z559,Z559⟩,Z1404,Z2128,(R Z2858 u127 127)⟩,⟨⟨Z739,Z4053,Z739,Z739⟩,(R u63 Z1543 63),Z2346,(R Z3075 u188 188)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3443,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u6 Z1073 6),Z4158,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1778,Z2630⟩,⟨⟨Z433,Z3922,Z433,Z433⟩,(R Z1294 u154 154),(R u70 Z1947 70),Z2768⟩,⟨⟨Z607,Z3997,Z607,Z607⟩,(R (R Z1451 u61 61) u157 157),(R Z2196 u171 171),Z2889⟩,⟨⟨(R u1 Z806 1),Z4072,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1583 u127 127),(R u63 Z2401 63),(R u125 (R u121 Z3150 121) 125)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3610,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u7 Z1118 7),(R Z1824 u164 164),Z2655⟩,⟨⟨Z481,(R Z3945 u84 84),Z481,Z481⟩,(R Z1348 u155 155),(R u71 Z1997 71),Z2794⟩,⟨⟨(R u70 Z661 70),Z4017,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1496,Z2233,(R u57 Z2920 57)⟩,⟨⟨Z876,(R Z4091 u106 106),Z876,Z876⟩,Z1621,(R u112 Z2472 112),(R (R Z3210 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3824,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1163,Z1847,Z2676⟩,⟨⟨Z522,Z3961,Z522,Z522⟩,Z1382,Z2043,Z2819⟩,⟨⟨(R u7 Z700 7),(R Z4035 u84 84),(R u7 Z700 7),(R u7 Z700 7)⟩,Z1520,(R Z2273 u106 106),(R u57 Z2956 57)⟩,⟨⟨Z924,Z4110,Z924,Z924⟩,(R u65 Z1679 65),(R u57 Z2503 57),Z3277⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3378,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1027 u5 5),Z4136,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1748,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u1 Z373 1),Z3910,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u57 Z1235 57),Z1905,Z2755⟩,⟨⟨Z572,Z3985,Z572,Z572⟩,Z1411,(R Z2138 u170 170),Z2868⟩,⟨⟨(R Z763 u48 48),Z4058,(R Z763 u48 48),(R Z763 u48 48)⟩,(R u63 Z1550 63),(R u112 Z2358 112),Z3098⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3472,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u70 Z1086 70),Z4163,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1786,(R Z2643 u113 113)⟩,⟨⟨Z448,Z3928,Z448,Z448⟩,Z1309,Z1952,Z2779⟩,⟨⟨Z613,Z4003,Z613,Z613⟩,(R Z1475 u89 89),Z2214,Z2901⟩,⟨⟨(R u65 Z830 65),Z4077,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1588,(R u112 Z2412 112),Z3172⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3689,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u7 Z1130 7),Z1828,Z2659⟩,⟨⟨Z495,Z3949,Z495,Z495⟩,(R (R Z1370 u89 89) u123 123),(R u71 Z2003 71),Z2801⟩,⟨⟨(R u70 Z670 70),(R Z4021 u106 106),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1502,Z2243,(R u57 Z2927 57)⟩,⟨⟨(R Z892 u84 84),Z4096,(R Z892 u84 84),(R Z892 u84 84)⟩,Z1630,(R (R u112 Z2482 112) u128 128),(R (R u63 (R Z3233 u61 61) 63) u191 191)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3868,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1187,Z1851,Z2684⟩,⟨⟨Z527,Z3967,Z527,Z527⟩,Z1386,(R u112 Z2051 112),(R u63 Z2824 63)⟩,⟨⟨(R u7 Z706 7),(R Z4039 u84 84),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1526,(R (R Z2299 u61 61) u173 173),(R u57 Z3003 57)⟩,⟨⟨Z942,(R Z4116 u106 106),Z942,Z942⟩,Z1696,Z2541,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3385,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1043,Z4148,Z1043,Z1043⟩,Z1754,Z2594⟩,⟨⟨(R u65 Z396 65),Z3914,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1274,(R u6 Z1924 6),Z2759⟩,⟨⟨Z577,Z3989,Z577,Z577⟩,Z1420,(R Z2142 u170 170),(R Z2880 u184 184)⟩,⟨⟨(R u112 Z775 112),Z4063,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1561,(R Z2380 u106 106),(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨Z163,Z3505,Z163,Z163⟩,(R u70 Z1097 70),Z1796,Z2647⟩,⟨⟨(R Z469 u106 106),Z3932,(R Z469 u106 106),(R Z469 u106 106)⟩,(R (R Z1319 u89 89) u122 122),(R u7 Z1968 7),Z2783⟩,⟨⟨(R Z628 u69 69),Z4007,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1486,(R Z2221 u123 123),Z2908⟩,⟨⟨Z849,Z4081,Z849,Z849⟩,(R Z1610 u160 160),Z2421,(R (R Z3179 u61 61) u190 190)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3754,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1146 71),Z1833,Z2663⟩,⟨⟨Z504,Z3953,Z504,Z504⟩,(R (R Z1374 u89 89) u123 123),Z2017,Z2806⟩,⟨⟨(R u70 Z677 70),Z4026,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1511,(R u112 Z2256 112),(R u57 Z2948 57)⟩,⟨⟨Z898,Z4100,Z898,Z898⟩,(R Z1637 u128 128),(R (R u112 Z2486 112) u128 128),(R (R u63 (R Z3237 u61 61) 63) u191 191)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3897,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1204,Z1880,(R Z2695 u84 84)⟩,⟨⟨Z534,Z3971,Z534,Z534⟩,Z1390,(R u57 Z2070 57),Z2836⟩,⟨⟨(R u71 Z721 71),(R Z4044 u84 84),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1531,(R u125 Z2318 125),(R u57 Z3013 57)⟩,⟨⟨Z952,(R Z4120 u106 106),Z952,Z952⟩,Z1707,Z2560,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3351,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z972 u148 148),Z4127,(R Z972 u148 148),(R Z972 u148 148)⟩,Z1731,(R Z2566 u178 178)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3903,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u57 Z1223 57),Z1889,Z2700⟩,⟨⟨(R Z553 u140 140),Z3976,(R Z553 u140 140),(R Z553 u140 140)⟩,Z1395,(R u57 Z2080 57),(R Z2853 u127 127)⟩,⟨⟨(R u71 Z730 71),Z4050,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u63 Z1538 63),Z2336,Z3071⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3424,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z1056 u69 69),Z4154,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1774,(R Z2619 u179 179)⟩,⟨⟨Z424,Z3919,Z424,Z424⟩,(R Z1291 u154 154),(R u70 Z1941 70),Z2765⟩,⟨⟨Z596,(R Z3994 u106 106),Z596,Z596⟩,(R Z1427 u84 84),(R Z2191 u171 171),(R Z2885 u184 184)⟩,⟨⟨Z786,Z4068,Z786,Z786⟩,Z1571,(R u63 Z2396 63),(R u125 (R u121 Z3138 121) 125)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3548,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1105,Z1804,Z2652⟩,⟨⟨Z477,Z3942,Z477,Z477⟩,(R Z1345 u155 155),(R u71 Z1991 71),Z2791⟩,⟨⟨(R u6 Z644 6),Z4012,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1492,Z2227,(R u57 Z2916 57)⟩,⟨⟨Z863,Z4087,Z863,Z863⟩,Z1616,(R u112 Z2466 112),(R u125 Z3193 125)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3816,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u71 Z1155 71),Z1841,Z2668⟩,⟨⟨Z516,(R Z3958 u106 106),Z516,Z516⟩,Z1379,(R u112 Z2039 112),(R u63 Z2815 63)⟩,⟨⟨(R u7 Z694 7),(R Z4032 u84 84),(R u7 Z694 7),(R u7 Z694 7)⟩,Z1517,(R u112 Z2267 112),(R u57 Z2953 57)⟩,⟨⟨Z907,Z4107,Z907,Z907⟩,(R u1 Z1656 1),(R u57 Z2497 57),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3373,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z976 u148 148),Z4133,(R Z976 u148 148),(R Z976 u148 148)⟩,(R Z1745 u106 106),Z2583⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3907,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u57 Z1231 57),(R Z1901 u69 69),(R Z2749 u113 113)⟩,⟨⟨Z560,(R Z3982 u84 84),Z560,Z560⟩,Z1405,Z2130,Z2859⟩,⟨⟨Z745,Z4054,Z745,Z745⟩,(R u63 Z1544 63),Z2348,(R Z3076 u188 188)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3446,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u6 Z1074 6),Z4159,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1780,Z2639⟩,⟨⟨Z434,Z3925,Z434,Z434⟩,(R Z1295 u154 154),(R u70 Z1949 70),Z2770⟩,⟨⟨Z609,Z3998,Z609,Z609⟩,(R (R Z1453 u61 61) u157 157),Z2201,Z2891⟩,⟨⟨(R Z814 u145 145),Z4073,(R Z814 u145 145),(R Z814 u145 145)⟩,(R Z1584 u127 127),(R Z2404 u48 48),(R (R u125 Z3155 125) u127 127)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3613,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u7 Z1120 7),(R Z1825 u164 164),Z2656⟩,⟨⟨Z484,(R Z3946 u84 84),Z484,Z484⟩,Z1354,(R u71 Z1999 71),Z2796⟩,⟨⟨(R u70 Z664 70),Z4018,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1497,Z2237,(R u57 Z2921 57)⟩,⟨⟨Z878,Z4092,Z878,Z878⟩,Z1624,(R u112 Z2474 112),(R u63 Z3219 63)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3825,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1168,Z1848,Z2678⟩,⟨⟨Z524,Z3962,Z524,Z524⟩,Z1383,(R u112 Z2045 112),(R u63 Z2820 63)⟩,⟨⟨(R u7 Z701 7),(R Z4036 u84 84),(R u7 Z701 7),(R u7 Z701 7)⟩,Z1522,Z2276,(R u63 (R u57 Z3000 57) 63)⟩,⟨⟨Z935,Z4111,Z935,Z935⟩,(R (R Z1687 u105 105) u113 113),(R u57 Z2505 57),Z3279⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3380,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1032,Z4137,Z1032,Z1032⟩,Z1749,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u1 Z376 1),Z3911,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1269,(R u6 Z1918 6),Z2756⟩,⟨⟨Z574,Z3986,Z574,Z574⟩,Z1413,(R Z2139 u170 170),Z2869⟩,⟨⟨Z766,Z4059,Z766,Z766⟩,(R u63 Z1552 63),(R u112 Z2359 112),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3488,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u70 Z1089 70),Z4165,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1789,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z450,Z3929,Z450,Z450⟩,Z1312,Z1958,Z2780⟩,⟨⟨Z618,Z4004,Z618,Z618⟩,Z1481,(R (R Z2217 u105 105) u123 123),Z2904⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4078,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1589,(R u112 Z2413 112),Z3173⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3696,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u71 Z1139 71),Z1829,Z2660⟩,⟨⟨Z496,Z3950,Z496,Z496⟩,(R (R Z1371 u89 89) u123 123),(R u71 Z2004 71),Z2802⟩,⟨⟨(R u70 Z673 70),Z4022,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1508,(R Z2245 u48 48),(R u57 Z2928 57)⟩,⟨⟨(R Z894 u84 84),Z4097,(R Z894 u84 84),(R Z894 u84 84)⟩,Z1634,(R u112 Z2483 112),(R (R u63 (R Z3234 u61 61) 63) u191 191)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3887,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1191,Z1860,Z2685⟩,⟨⟨Z528,Z3968,Z528,Z528⟩,Z1387,(R u112 Z2054 112),Z2829⟩,⟨⟨(R u71 Z714 71),(R Z4041 u84 84),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1528,(R (R Z2300 u61 61) u173 173),(R u63 (R u57 Z3010 57) 63)⟩,⟨⟨(R Z945 u84 84),(R Z4117 u106 106),(R Z945 u84 84),(R Z945 u84 84)⟩,Z1701,Z2547,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3386,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z1051 u69 69),Z4149,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1760,Z2601⟩,⟨⟨(R u65 Z399 65),Z3915,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1275,(R u6 Z1925 6),Z2760⟩,⟨⟨Z578,Z3990,Z578,Z578⟩,(R Z1422 u84 84),(R Z2143 u170 170),(R Z2881 u184 184)⟩,⟨⟨Z777,Z4064,Z777,Z777⟩,Z1562,Z2382,(R (R Z3103 u123 123) u128 128)⟩⟩,⟨⟨⟨Z164,Z3519,Z164,Z164⟩,(R u70 Z1099 70),Z1798,Z2648⟩,⟨⟨(R Z471 u106 106),Z3933,(R Z471 u106 106),(R Z471 u106 106)⟩,(R (R Z1320 u89 89) u122 122),(R u7 Z1971 7),Z2784⟩,⟨⟨(R Z632 u69 69),Z4008,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1487,(R (R Z2222 u105 105) u123 123),(R Z2909 u128 128)⟩,⟨⟨Z854,Z4083,Z854,Z854⟩,(R Z1612 u160 160),(R Z2434 u127 127),(R (R Z3180 u61 61) u190 190)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3756,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1148 71),Z1835,Z2664⟩,⟨⟨Z506,Z3954,Z506,Z506⟩,Z1375,Z2023,Z2807⟩,⟨⟨(R u70 Z679 70),Z4027,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1512,Z2257,(R u57 Z2949 57)⟩,⟨⟨Z900,(R Z4102 u106 106),Z900,Z900⟩,(R Z1638 u128 128),(R (R u112 Z2487 112) u128 128),(R u63 Z3265 63)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3899,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R Z1210 u84 84),Z1881,(R Z2696 u84 84)⟩,⟨⟨Z537,Z3972,Z537,Z537⟩,Z1391,(R u57 Z2072 57),Z2838⟩,⟨⟨(R u71 Z723 71),(R Z4045 u84 84),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1532,(R Z2324 u105 105),(R u57 Z3014 57)⟩,⟨⟨Z953,(R Z4121 u106 106),Z953,Z953⟩,Z1710,(R Z2562 u178 178),Z3324⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474027 ok2474027)
