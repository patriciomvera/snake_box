import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s2175833 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 132506789159081) (lf 155653) (lf 155653)) (node (lf 12013854883) (lf 3309863) (lf 12013854883) (lf 12013854883)) (node (lf 33539064504349) (lf 11274715176) (lf 33539064504349) (lf 33539064504349)) (lf 14698569875)) (node (node (lf 1302673) (lf 69826438324327) (lf 1302673) (lf 1302673)) (node (lf 8560118005452542083208) (lf 3408215) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 96718788228421268288241712) (lf 139650862661696) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 119311441666201)) (node (node (lf 118208171532435) (lf 8121032761) (lf 118208171532435) (lf 118208171532435)) (node (lf 12819226791) (lf 57349) (lf 12819226791) (lf 12819226791)) (lf 47834057990211) (lf 1826911)) (node (node (lf 6241394717) (lf 141303956250817) (lf 6241394717) (lf 6241394717)) (node (lf 35737953558581) (lf 14630838362) (lf 35737953558581) (lf 35737953558581)) (lf 7315529805) (lf 9445746397716005191888))) (node (node (node (lf 172037) (lf 1630363545428901930) (lf 172037) (lf 172037)) (node (lf 774711505958748292) (lf 3424565) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 35738356244527) (lf 12482723892) (lf 35738356244527) (lf 35738356244527)) (lf 972894631594852500)) (node (node (lf 1319057) (lf 1080995317913600174) (lf 1319057) (lf 1319057)) (node (lf 102816082649251) (lf 3440993) (lf 102816082649251) (lf 102816082649251)) (node (lf 141300197728441) (lf 128657088397396) (lf 141300197728441) (lf 141300197728441)) (lf 9150593986187708924056)) (node (node (lf 88520954929301) (lf 17181802716) (lf 88520954929301) (lf 88520954929301)) (node (lf 97318524526761) (lf 12482723845) (lf 97318524526761) (lf 97318524526761)) (lf 99135754527527676485877828) (lf 69825364418591)) (node (node (lf 4228128799) (lf 3514795) (lf 4228128799) (lf 4228128799)) (node (lf 35737953443865) (lf 10201735192) (lf 35737953443865) (lf 35737953443865)) (lf 5436465223) (lf 128108474425541))) (node (node (node (lf 1122313) (lf 62129722712165) (lf 1122313) (lf 1122313)) (node (lf 96218610196643) (lf 3309885) (lf 96218610196643) (lf 96218610196643)) (node (lf 106115691405495) (lf 116560447045686) (lf 106115691405495) (lf 106115691405495)) (lf 972895731106496662)) (node (node (lf 1220629) (lf 111225898279994892218925104) (lf 1220629) (lf 1220629)) (node (lf 4094009381) (lf 3441003) (lf 4094009381) (lf 4094009381)) (node (lf 15235326147) (lf 131956025983066) (lf 15235326147) (lf 15235326147)) (lf 121510733373595)) (node (node (lf 7969822186296669536392) (lf 140203773386943) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12282388627) (lf 835589) (lf 12282388627) (lf 12282388627)) (lf 128107668971721) (lf 140202699579551)) (node (node (lf 1318945) (lf 3293455) (lf 1318945) (lf 1318945)) (node (lf 1116998273120780440) (lf 14630469649) (lf 1116998273120780440) (lf 1116998273120780440)) (lf 14966972615) (lf 1612349146718330918))) (node (node (node (lf 1286289) (lf 16175177957) (lf 1286289) (lf 1286289)) (node (lf 89464347826477860678582280) (lf 3408201) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 7084410014100092207262) (lf 125356808634426) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 53332287332377)) (node (node (lf 30238247673875) (lf 9445818464107209818288) (lf 30238247673875) (lf 30238247673875)) (node (lf 3288719403) (lf 3408249) (lf 3288719403) (lf 3288719403)) (node (lf 125908377182403) (lf 16643981414) (lf 125908377182403) (lf 125908377182403)) (lf 12839352759550854397980)) (node (node (lf 120407194837147) (lf 70926084087873) (lf 120407194837147) (lf 120407194837147)) (node (lf 11437260579666835849238) (lf 11275395112) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 120410282221763) (lf 53332555735073)) (node (node (lf 123705863938201) (lf 3195163) (lf 123705863938201) (lf 123705863938201)) (node (lf 103916399648923) (lf 92369177608216) (lf 103916399648923) (lf 103916399648923)) (lf 132505178579145) (lf 62129454227529)))) (node (node (node (node (lf 1204357) (lf 1080992018976014504) (lf 1204357) (lf 1204357)) (node (lf 8338730055520019054755) (lf 3457321) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 11658617006051033448476) (lf 109962437656616) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 5704818709)) (node (node (lf 1433735) (lf 69826438324271) (lf 1433735) (lf 1433735)) (node (lf 32438747504683) (lf 3539287) (lf 32438747504683) (lf 32438747504683)) (node (lf 96718788228420168508112928) (lf 123158724870216) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (lf 123709622493337)) (node (node (lf 7895918115861830975622) (lf 141303956185273) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1450033) (lf 139269) (lf 1450033) (lf 1450033)) (lf 98530627489893313900199942) (lf 53332690034719)) (node (node (lf 12684861595) (lf 3162371) (lf 12684861595) (lf 12684861595)) (node (lf 35737953558569) (lf 15301927012) (lf 35737953558569) (lf 35737953558569)) (lf 13758980293) (lf 9445746397715736690848))) (node (node (node (lf 1220741) (lf 130307900334251) (lf 1220741) (lf 1220741)) (node (lf 1368103) (lf 3408183) (lf 1368103) (lf 1368103)) (node (lf 35738356211743) (lf 14362001460) (lf 35738356211743) (lf 35738356211743)) (lf 1540282755513507910)) (node (node (lf 1543675923) (lf 62129856946257) (lf 1543675923) (lf 1543675923)) (node (lf 837765199746654370) (lf 3539297) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 9445602264933595545760) (lf 119861129461846) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 51133398212635)) (node (node (lf 119307817394327) (lf 140753327849660) (lf 119307817394327) (lf 119307817394327)) (node (lf 132503030849705) (lf 13422362629) (lf 132503030849705) (lf 132503030849705)) (lf 99135754527527676485877768) (lf 123710025195679)) (node (node (lf 86441664369572614550798358) (lf 3211529) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 106115288719529) (lf 1187892) (lf 106115288719529) (lf 106115288719529)) (lf 7449731147) (lf 130307766132933))) (node (node (node (lf 79791760605864921497911300) (lf 62129722662957) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 783718705347707014) (lf 3408193) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 106115691372719) (lf 125356540198966) (lf 106115691372719) (lf 106115691372719)) (lf 53332287348821)) (node (node (lf 29139004497941) (lf 132507192107185) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879686315) (lf 3342701) (lf 11879686315) (lf 11879686315)) (node (lf 14161633475) (lf 15033221216) (lf 14161633475) (lf 14161633475)) (lf 999920078253867210)) (node (node (lf 17044376608787) (lf 1153061708313116862) (lf 17044376608787) (lf 17044376608787)) (node (lf 33538930286613) (lf 16107044869) (lf 33538930286613) (lf 33538930286613)) (lf 8560262138234951729288) (lf 9371954918371161129118)) (node (node (lf 53330676293663) (lf 3522835) (lf 53330676293663) (lf 53330676293663)) (node (lf 34638710399003) (lf 15301640209) (lf 34638710399003) (lf 34638710399003)) (lf 1712209) (lf 1908841))) (node (node (node (lf 1417349) (lf 16175177901) (lf 1417349) (lf 1417349)) (node (lf 128104984289447) (lf 3539273) (lf 128104984289447) (lf 128104984289447)) (node (lf 9371810785588483047582) (lf 136351925076026) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 66526963769417)) (node (node (lf 47832447000599) (lf 1859763) (lf 47832447000599) (lf 47832447000599)) (node (lf 3154468903) (lf 3506553) (lf 3154468903) (lf 3154468903)) (node (lf 125908377247941) (lf 139653681234026) (lf 125908377247941) (lf 125908377247941)) (lf 14832853205)) (node (node (lf 102815008776339) (lf 17249067201) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015777091751) (lf 12214919222) (lf 105015777091751) (lf 105015777091751)) (lf 129206509461699) (lf 106390194929471084095471648)) (node (node (lf 8264866511433774596240) (lf 3522845) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 105015911211163) (lf 105563317338136) (lf 105015911211163) (lf 105015911211163)) (lf 8855378520966094717072) (lf 66528037642313)))) (node (node (node (node (lf 1335431) (lf 61030211084363) (lf 1335431) (lf 1335431)) (node (lf 29140078370853) (lf 3260715) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953559227) (lf 123156577386536) (lf 12953559227) (lf 12953559227)) (lf 121510330785989)) (node (node (lf 1695919) (lf 132507192090831) (lf 1695919) (lf 1695919)) (node (lf 58827831861283) (lf 3473755) (lf 58827831861283) (lf 58827831861283)) (node (lf 141300197744829) (lf 131954818023496) (lf 141300197744829) (lf 141300197744829)) (lf 136904298930377)) (node (node (lf 18143619768341) (lf 140754200363192) (lf 18143619768341) (lf 18143619768341)) (node (lf 35737416605737) (lf 10200743941) (lf 35737416605737) (lf 35737416605737)) (lf 118211393151171) (lf 69825498701903)) (node (node (lf 14832378013) (lf 3227907) (lf 14832378013) (lf 14832378013)) (node (lf 66524279136297) (lf 15704580202) (lf 66524279136297) (lf 66524279136297)) (lf 14832771277) (lf 15369789603))) (node (node (node (lf 73735) (lf 131407411765419) (lf 73735) (lf 73735)) (node (lf 56628003282983) (lf 3522871) (lf 56628003282983) (lf 56628003282983)) (node (lf 34638576148527) (lf 835636) (lf 34638576148527) (lf 34638576148527)) (lf 1540282755446259734)) (node (node (lf 10403094675) (lf 70926084186161) (lf 10403094675) (lf 10403094675)) (node (lf 1053944579064422562) (lf 3359079) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1597507) (lf 128657222615126) (lf 1597507) (lf 1597507)) (lf 1558297154291458074)) (node (node (lf 88520954912905) (lf 1720445434923434046) (lf 88520954912905) (lf 88520954912905)) (node (lf 132504104607913) (lf 14362001413) (lf 132504104607913) (lf 132504104607913)) (lf 128107132035271) (lf 140202833862863)) (node (node (lf 14966595743) (lf 3244301) (lf 14966595743) (lf 14966595743)) (node (lf 136901614297257) (lf 12885426193) (lf 136901614297257) (lf 136901614297257)) (lf 100949364644900102929465414) (lf 1062977070778040516))) (node (node (node (lf 7379454313395251101828) (lf 16175177963) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1384489) (lf 3522881) (lf 1384489) (lf 1384489)) (node (lf 140200686117023) (lf 136351656640566) (lf 140200686117023) (lf 140200686117023)) (lf 53332287348809)) (node (node (lf 117108525670547) (lf 132507057856721) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879686309) (lf 3441009) (lf 11879686309) (lf 11879686309)) (node (lf 46734143692867) (lf 139653010145376) (lf 46734143692867) (lf 46734143692867)) (lf 999919527894007962)) (node (node (lf 50031738724379) (lf 70927023808609) (lf 50031738724379) (lf 50031738724379)) (node (lf 11363464596172608667668) (lf 17046683653) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 58829979623499) (lf 53332690051161)) (node (node (lf 53330676293657) (lf 3277079) (lf 53330676293657) (lf 53330676293657)) (node (lf 1414164371881812010) (lf 15704342545) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 62127843418185) (lf 57731273498665))) (node (node (node (lf 1679533) (lf 1957999) (lf 1679533) (lf 1679533)) (node (lf 128105521160357) (lf 3342667) (lf 128105521160357) (lf 128105521160357)) (node (lf 35738356260897) (lf 117660629778496) (lf 35738356260897) (lf 35738356260897)) (lf 123709622509781)) (node (node (lf 84022336846697872777953286) (lf 991317) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 7449600047) (lf 3416479) (lf 7449600047) (lf 7449600047)) (lf 8412670172895966150788) (lf 123709890928845)) (node (node (lf 837756402579759250) (lf 141304358904001) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 100617327796375) (lf 12886007872) (lf 100617327796375) (lf 100617327796375)) (lf 1053955576194228418) (lf 123710025179345)) (node (node (lf 1335331) (lf 3211553) (lf 1335331) (lf 1335331)) (node (lf 855787295844155546) (lf 119856968712216) (lf 855787295844155546) (lf 855787295844155546)) (lf 14430150867) (lf 136905372803301)))) (node (node (node (node (lf 1597603) (lf 1630363545496281162) (lf 1597603) (lf 1597603)) (node (lf 95119098552483) (lf 3211569) (lf 95119098552483) (lf 95119098552483)) (node (lf 12953559197) (lf 131952670539816) (lf 12953559197) (lf 12953559197)) (lf 119311307415701)) (node (node (lf 270353) (lf 140203773485263) (lf 270353) (lf 270353)) (node (lf 129204361732267) (lf 3342685) (lf 129204361732267) (lf 129204361732267)) (node (lf 141300197744817) (lf 119860995244116) (lf 141300197744817) (lf 141300197744817)) (lf 9150593986187843240136)) (node (node (lf 84628054252200188107210772) (lf 17248919773) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 91880723694654925561987088) (lf 425989) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 963883583378350214) (lf 52232909938719)) (node (node (lf 8117414157133615939732) (lf 3350935) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 66524816023605) (lf 16644104312) (lf 66524816023605) (lf 66524816023605)) (lf 15906611405) (lf 1876069))) (node (node (node (lf 1122439) (lf 1071986469458493610) (lf 1122439) (lf 1122439)) (node (lf 56628540203047) (lf 3506491) (lf 56628540203047) (lf 56628540203047)) (node (lf 69823216705567) (lf 17046683700) (lf 69823216705567) (lf 69823216705567)) (lf 119311441649815)) (node (node (lf 14161207443) (lf 111225898279995991999184944) (lf 14161207443) (lf 14161207443)) (node (lf 7315234859) (lf 3506535) (lf 7315234859) (lf 7315234859)) (node (lf 1450199766641705027) (lf 123159932829786) (lf 1450199766641705027) (lf 1450199766641705027)) (lf 122610379350227)) (node (node (lf 119309428007061) (lf 1720444884026638398) (lf 119309428007061) (lf 119309428007061)) (node (lf 8855301943827497287824) (lf 15033171973) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 119311039013061) (lf 122610245099679)) (node (node (lf 12819095703) (lf 3162383) (lf 12819095703) (lf 12819095703)) (node (lf 136902151184537) (lf 14227767313) (lf 136902151184537) (lf 136902151184537)) (lf 16040730831) (lf 1062977070777794724))) (node (node (node (lf 237573) (lf 130307900350669) (lf 237573) (lf 237573)) (node (lf 89462576903014139050622984) (lf 3260741) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 140200551866543) (lf 116560715481146) (lf 140200551866543) (lf 140200551866543)) (lf 48934106505241)) (node (node (lf 954848892909928580) (lf 141303419314353) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 15906218149) (lf 3539313) (lf 15906218149) (lf 15906218149)) (node (lf 117111478853827) (lf 136354743648356) (lf 117111478853827) (lf 117111478853827)) (lf 53332555816989)) (node (node (lf 50031738707987) (lf 70927023611969) (lf 50031738707987) (lf 50031738707987)) (node (lf 34638307581975) (lf 1187975) (lf 34638307581975) (lf 34638307581975)) (lf 12175328513094859710530) (lf 70925010329633)) (node (node (lf 106113677910169) (lf 3473689) (lf 106113677910169) (lf 106113677910169)) (node (lf 105016045559987) (lf 16643981329) (lf 105016045559987) (lf 105016045559987)) (lf 114912858317001) (lf 66527500755017))) (node (node (node (lf 647185) (lf 62129856897103) (lf 647185) (lf 647185)) (node (lf 128104984289417) (lf 3391829) (lf 128104984289417) (lf 128104984289417)) (node (lf 70922862567481) (lf 12885737536) (lf 70922862567481) (lf 70922862567481)) (lf 123709622509769)) (node (node (lf 100615985504407) (lf 696373) (lf 100615985504407) (lf 100615985504407)) (node (lf 16040468655) (lf 3441023) (lf 16040468655) (lf 16040468655)) (lf 56629748359235) (lf 15101304989)) (node (node (lf 2214830107) (lf 17248952545) (lf 2214830107) (lf 2214830107)) (node (lf 828762948696850582) (lf 14228185172) (lf 828762948696850582) (lf 828762948696850582)) (lf 5436448843) (lf 123709890961569)) (node (node (lf 11476967587) (lf 3162407) (lf 11476967587) (lf 11476967587)) (node (lf 35738222026805) (lf 128653061865496) (lf 35738222026805) (lf 35738222026805)) (lf 14698602707) (lf 136904835899561))))) (node (node (node (node (node (lf 286725) (lf 136904835670185) (lf 286725) (lf 286725)) (node (lf 15235080355) (lf 3375401) (lf 15235080355) (lf 15235080355)) (node (lf 35738221977645) (lf 100066832859176) (lf 35738221977645) (lf 35738221977645)) (lf 8043744303020015894674)) (node (node (lf 1433745) (lf 61030076833871) (lf 1433745) (lf 1433745)) (node (lf 8560118009301034123400) (lf 3424599) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 96718788228421268288241696) (lf 116561655005256) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 136903762043033)) (node (node (lf 118209782145171) (lf 8120901689) (lf 118209782145171) (lf 118209782145171)) (node (lf 16040452263) (lf 1105925) (lf 16040452263) (lf 16040452263)) (lf 56630151012419) (lf 53332690034775)) (node (node (lf 85837127663781805736280084) (lf 141303956119745) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 31339772813353) (lf 15033171975) (lf 31339772813353) (lf 31339772813353)) (lf 7315497029) (lf 8302034753247350751392))) (node (node (node (lf 303109) (lf 131407546245323) (lf 303109) (lf 303109)) (node (lf 1026913085091496068) (lf 3473717) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 35738356244511) (lf 12885426228) (lf 35738356244511) (lf 35738356244511)) (lf 990909030104334484)) (node (node (lf 1450129) (lf 1144046262788145326) (lf 1450129) (lf 1450129)) (node (lf 129204361715875) (lf 3473761) (lf 129204361715875) (lf 129204361715875)) (node (lf 141300197728433) (lf 131955623329876) (lf 141300197728433) (lf 141300197728433)) (lf 1794139)) (node (node (lf 84122774184073) (lf 17181802684) (lf 84122774184073) (lf 84122774184073)) (node (lf 106114751783085) (lf 12483338298) (lf 106114751783085) (lf 106114751783085)) (lf 99135164195684672269221896) (lf 123710025195735)) (node (node (lf 2080595991) (lf 3547567) (lf 2080595991) (lf 2080595991)) (node (lf 66524816023593) (lf 11274616849) (lf 66524816023593) (lf 66524816023593)) (lf 6376005711) (lf 128108474425509))) (node (node (node (lf 40134926082057) (lf 62129722712141) (lf 40134926082057) (lf 40134926082057)) (node (lf 100616656707747) (lf 3309887) (lf 100616656707747) (lf 100616656707747)) (node (lf 106115691405487) (lf 117659958689846) (lf 106115691405487) (lf 106115691405487)) (lf 999917878962077846)) (node (node (lf 29138736029715) (lf 132507192107241) (lf 29138736029715) (lf 29138736029715)) (node (lf 7315234853) (lf 3457387) (lf 7315234853) (lf 7315234853)) (node (lf 13624729795) (lf 136354072559706) (lf 13624729795) (lf 13624729795)) (lf 122610245066955)) (node (node (lf 7969822190145161576584) (lf 140754603065566) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12550824099) (lf 1089638) (lf 12550824099) (lf 12550824099)) (lf 8560262142083443769540) (lf 9371954918371161194702)) (node (node (lf 53328528793629) (lf 3326223) (lf 53328528793629) (lf 53328528793629)) (node (lf 1116998273120665752) (lf 14630920282) (lf 1116998273120665752) (lf 1116998273120665752)) (lf 16040714439) (lf 1612345848116068390))) (node (node (node (lf 1417361) (lf 132507057823949) (lf 1417361) (lf 1417361)) (node (lf 89464347826477860678565896) (lf 3424585) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 9371810785588751548590) (lf 12483084346) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 66526426865737)) (node (node (lf 47830433718291) (lf 9445818464106941382832) (lf 47830433718291) (lf 47830433718291)) (node (lf 3288719399) (lf 3424633) (lf 3288719399) (lf 3288719399)) (node (lf 117111747322053) (lf 17046683750) (lf 117111747322053) (lf 117111747322053)) (lf 123709890978005)) (node (node (lf 102814874558611) (lf 17249067257) (lf 102814874558611) (lf 102814874558611)) (node (lf 1396149973036613654) (lf 425991) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 129206375243971) (lf 106390194929471084095537232)) (node (node (lf 123708011454621) (lf 3244315) (lf 123708011454621) (lf 123708011454621)) (node (lf 103916399583387) (lf 10200973336) (lf 103916399583387) (lf 103916399583387)) (lf 132506252353741) (lf 62129454227497)))) (node (node (node (node (lf 1335429) (lf 1117020815994978472) (lf 1335429) (lf 1335429)) (node (lf 1351717) (lf 3506473) (lf 1351717) (lf 1351717)) (node (lf 11658630518499183001628) (lf 116559507521576) (lf 11658630518499183001628) (lf 11658630518499183001628)) (lf 12544200349672429617172)) (node (node (lf 1695879) (lf 69826438291535) (lf 1695879) (lf 1695879)) (node (lf 32438613270563) (lf 3359067) (lf 32438613270563) (lf 32438613270563)) (node (lf 106115691421881) (lf 125357748158536) (lf 106115691421881) (lf 106115691421881)) (lf 136903762026697)) (node (node (lf 7896026202252887867526) (lf 141303956054201) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 35737416622121) (lf 1187845) (lf 35737416622121) (lf 35737416622121)) (lf 113812943986883) (lf 53332690001999)) (node (node (lf 14832345243) (lf 3187075) (lf 14832345243) (lf 14832345243)) (node (lf 35737953558553) (lf 835591) (lf 35737953558553) (lf 35737953558553)) (lf 14832738507) (lf 9445746396616225063072))) (node (node (node (lf 1351813) (lf 130307900137643) (lf 1351813) (lf 1351813)) (node (lf 30239321546787) (lf 3424567) (lf 30239321546787) (lf 30239321546787)) (node (lf 69823350956087) (lf 14630469684) (lf 69823350956087) (lf 69823350956087)) (lf 1540282755513507862)) (node (node (lf 1812127763) (lf 62129856913457) (lf 1812127763) (lf 1812127763)) (node (lf 1053937981860438178) (lf 3375461) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 9445602264933595480224) (lf 123159664394326) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 52232909840411)) (node (node (lf 101715094462601) (lf 2089087) (lf 101715094462601) (lf 101715094462601)) (node (lf 106114751766697) (lf 13422862408) (lf 106114751766697) (lf 106114751766697)) (lf 99135754527527676485861384) (lf 123710025162959)) (node (node (lf 10805829787) (lf 3227913) (lf 10805829787) (lf 10805829787)) (node (lf 106115288719513) (lf 12214255633) (lf 106115288719513) (lf 106115288719513)) (lf 6375989319) (lf 130307766132901))) (node (node (node (lf 110512261243017) (lf 13429720636300764741676) (lf 110512261243017) (lf 110512261243017)) (node (lf 819747502366670982) (lf 3440961) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 106115691372703) (lf 12214648886) (lf 106115691372703) (lf 106115691372703)) (lf 48934106603593)) (node (node (lf 46731190542357) (lf 141303419363561) (lf 46731190542357) (lf 46731190542357)) (node (lf 11611234469) (lf 3285391) (lf 11611234469) (lf 11611234469)) (node (lf 15235375299) (lf 128657893703776) (lf 15235375299) (lf 15235375299)) (lf 999920078253867162)) (node (node (lf 32437673631771) (lf 140203706269886) (lf 32437673631771) (lf 32437673631771)) (node (lf 33538661720085) (lf 16107217008) (lf 33538661720085) (lf 33538661720085)) (lf 8560262142083443769480) (lf 9371954918370892693662)) (node (node (lf 35736342732825) (lf 3162391) (lf 35736342732825) (lf 35736342732825)) (node (lf 33539064422427) (lf 15302008932) (lf 33539064422427) (lf 33539064422427)) (lf 53331750412361) (lf 62129454243941))) (node (node (node (lf 1679493) (lf 15906676941) (lf 1679493) (lf 1679493)) (node (lf 128104447402121) (lf 3162443) (lf 128104447402121) (lf 128104447402121)) (node (lf 9371806279240076607646) (lf 139650460008506) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 53332287234073)) (node (node (lf 47830836371475) (lf 1728691) (lf 47830836371475) (lf 47830836371475)) (node (lf 4228243499) (lf 3539321) (lf 4228243499) (lf 4228243499)) (node (lf 7822338331541218279556) (lf 136355548954736) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 121510733455517)) (node (node (lf 120407194820755) (lf 141304358969585) (lf 120407194820755) (lf 120407194820755)) (node (lf 105015777091735) (lf 12482723847) (lf 105015777091735) (lf 105015777091735)) (lf 129207314800843) (lf 106390194929471083827036192)) (node (node (lf 8265006124671624773776) (lf 3408159) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 102816351084699) (lf 109961363914776) (lf 102816351084699) (lf 102816351084699)) (lf 8855446076609906966672) (lf 66528037642281)))) (node (node (node (node (lf 1597575) (lf 61030211084331) (lf 1597575) (lf 1597575)) (node (lf 55528357437477) (lf 3326251) (lf 55528357437477) (lf 55528357437477)) (node (lf 12685107373) (lf 125355600674856) (lf 12685107373) (lf 12685107373)) (lf 121510330785941)) (node (node (lf 927837191354318982) (lf 132507192090799) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 10994520702001000833058) (lf 3490139) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 106115691389089) (lf 136352864600136) (lf 106115691389089) (lf 106115691389089)) (lf 123709622395033)) (node (node (lf 31338296188951) (lf 140754200232120) (lf 31338296188951) (lf 31338296188951)) (node (lf 62125695672361) (lf 10201636888) (lf 62125695672361) (lf 62125695672361)) (lf 7896134315035445444742) (lf 69825498701855)) (node (node (lf 12684861589) (lf 3252619) (lf 12684861589) (lf 12684861589)) (node (lf 66524279136281) (lf 16107044871) (lf 66524279136281) (lf 66524279136281)) (lf 15906513101) (lf 15772442819))) (node (node (node (lf 188423) (lf 129207851638955) (lf 188423) (lf 188423)) (node (lf 56628540153895) (lf 3359035) (lf 56628540153895) (lf 56628540153895)) (node (lf 34638576148511) (lf 15704342580) (lf 34638576148511) (lf 34638576148511)) (lf 119311441748119)) (node (node (lf 12013707411) (lf 62129722499121) (lf 12013707411) (lf 12013707411)) (node (lf 1417261) (lf 3408231) (lf 1417261) (lf 1417261)) (node (lf 4765294659) (lf 131955757547606) (lf 4765294659) (lf 4765294659)) (lf 12765570287955624935450)) (node (node (lf 101715631349909) (lf 1720445434923302974) (lf 101715631349909) (lf 101715631349909)) (node (lf 7084346957107568115856) (lf 14362386518) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 128107668906183) (lf 140202833862815)) (node (node (lf 10671579287) (lf 3260685) (lf 10671579287) (lf 10671579287)) (node (lf 136901614297241) (lf 12886089792) (lf 136901614297241) (lf 136901614297241)) (lf 14027448523) (lf 1062977070778040484))) (node (node (node (lf 237585) (lf 132507057873101) (lf 237585) (lf 237585)) (node (lf 26940786663433) (lf 3547567) (lf 26940786663433) (lf 26940786663433)) (node (lf 105015911309487) (lf 139650191573046) (lf 105015911309487) (lf 105015911309487)) (lf 66526963769431)) (node (node (lf 117108525703317) (lf 141303419347153) (lf 117108525703317) (lf 117108525703317)) (node (lf 12685025453) (lf 3457393) (lf 12685025453) (lf 12685025453)) (node (lf 55530236715075) (lf 15301656676) (lf 55530236715075) (lf 55530236715075)) (lf 1810525)) (node (node (lf 32437673615379) (lf 70927023808577) (lf 32437673615379) (lf 32437673615379)) (node (lf 1499191) (lf 17046741118) (lf 1499191) (lf 1499191)) (lf 58829979639883) (lf 70925010329693)) (node (node (lf 87045020344130017658339344) (lf 3375385) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1414164371881811994) (lf 15704662122) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 62128917192781) (lf 66528037642343))) (node (node (node (lf 918828892453732484) (lf 62129856929895) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128104447385737) (lf 3457359) (lf 128104447385737) (lf 128104447385737)) (node (lf 35738356162593) (lf 119859653066816) (lf 35738356162593) (lf 35738356162593)) (lf 119311441764553)) (node (node (lf 84023517546408279781031942) (lf 991285) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11879702699) (lf 3359103) (lf 11879702699) (lf 11879702699)) (lf 8412670172896167501956) (lf 15101305045)) (node (node (lf 981871590655615122) (lf 17249018097) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 105015642742935) (lf 13422362631) (lf 105015642742935) (lf 105015642742935)) (lf 1053962173263995074) (lf 141302345490649)) (node (node (lf 2617548835) (lf 3277089) (lf 2617548835) (lf 2617548835)) (node (lf 846779546229620890) (lf 123155503644696) (lf 846779546229620890) (lf 846779546229620890)) (lf 14698586323) (lf 132506789388489)))) (node (node (node (node (lf 873787397950718084) (lf 1630363545496281130) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125905424130211) (lf 3309873) (lf 125905424130211) (lf 125905424130211)) (node (lf 864795044787617948) (lf 136350717116456) (lf 864795044787617948) (lf 864795044787617948)) (lf 121510330671253)) (node (node (lf 401425) (lf 140203773485231) (lf 401425) (lf 401425)) (node (lf 102815948431523) (lf 3318163) (lf 102815948431523) (lf 102815948431523)) (node (lf 141300197744801) (lf 123159530176596) (lf 141300197744801) (lf 141300197744801)) (lf 8265118743802991411352)) (node (node (lf 84628054252196339615170568) (lf 17248919741) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 91882494582086001678942224) (lf 1089588) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 963883583311200390) (lf 69825364451407)) (node (node (lf 1302559) (lf 3416479) (lf 1302559) (lf 1302559)) (node (lf 31339638497305) (lf 17046683655) (lf 31339638497305) (lf 31339638497305)) (lf 8707854109071898132676) (lf 59930162274341))) (node (node (node (lf 1237127) (lf 1062978719843958954) (lf 1237127) (lf 1237127)) (node (lf 88858040197222780681601030) (lf 3522875) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 69823216672799) (lf 102266795671606) (lf 69823216672799) (lf 69823216672799)) (lf 122609976533143)) (node (node (lf 12013756563) (lf 111225344864161882050265136) (lf 12013756563) (lf 12013756563)) (node (lf 3288703013) (lf 3539303) (lf 3288703013) (lf 3288703013)) (node (lf 13356277955) (lf 125358956118106) (lf 13356277955) (lf 13356277955)) (lf 122610379350219)) (node (node (lf 6789122479188201341064) (lf 141304358887647) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 8855301943827363070096) (lf 15033475168) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 128107132035269) (lf 140202699612367)) (node (node (lf 14966579351) (lf 3211535) (lf 14966579351) (lf 14966579351)) (node (lf 136901614182553) (lf 14228267092) (lf 136901614182553) (lf 136901614182553)) (lf 13893198023) (lf 61029942616103))) (node (node (node (lf 368645) (lf 130307900350637) (lf 368645) (lf 368645)) (node (lf 89464347826477860678582308) (lf 3342661) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 140200551866527) (lf 117660227125306) (lf 140200551866527) (lf 140200551866527)) (lf 66526426882073)) (node (node (lf 954848893111279748) (lf 9445818464107210014928) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 15906349229) (lf 3277173) (lf 15906349229) (lf 15906349229)) (node (lf 125907571876035) (lf 139653278580836) (lf 125907571876035) (lf 125907571876035)) (lf 51133398294557)) (node (node (lf 10404224882845128286226) (lf 70926621089889) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1396149973103861798) (lf 10200743943) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 113813212455107) (lf 53332555800657)) (node (node (lf 123705863954585) (lf 3490073) (lf 123705863954585) (lf 123705863954585)) (node (lf 105016045559979) (lf 16644186232) (lf 105016045559979) (lf 105016045559979)) (lf 123709085573321) (lf 66527500754985))) (node (node (node (lf 385055) (lf 62129856897071) (lf 385055) (lf 385055)) (node (lf 6789194545579406164104) (lf 3424597) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 35738221944865) (lf 128655746220096) (lf 35738221944865) (lf 35738221944865)) (lf 136904298930391)) (node (node (lf 118208171548823) (lf 1675405038791065652) (lf 118208171548823) (lf 118208171548823)) (node (lf 11745452199) (lf 3473791) (lf 11745452199) (lf 11745452199)) (lf 47834058006599) (lf 14832804045)) (node (node (lf 4093878299) (lf 17248952513) (lf 4093878299) (lf 4093878299)) (node (lf 855785096552431766) (lf 14362001415) (lf 855785096552431766) (lf 855785096552431766)) (lf 6241755211) (lf 123709890896033)) (node (node (lf 12013838499) (lf 3211559) (lf 12013838499) (lf 12013838499)) (node (lf 35738222026797) (lf 131951596797976) (lf 35738222026797) (lf 35738222026797)) (lf 14430134467) (lf 128108474212521))))) (node (node (node (node (node (lf 548869) (lf 1117024664621449416) (lf 548869) (lf 548869)) (node (lf 12013887651) (lf 3408169) (lf 12013887651) (lf 12013887651)) (node (lf 35738221977629) (lf 102265856147496) (lf 35738221977629) (lf 35738221977629)) (lf 1744981)) (node (node (lf 1695889) (lf 61030076833839) (lf 1695889) (lf 1695889)) (node (lf 8560118009301034107016) (lf 3473751) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 96718788228421268288176160) (lf 117661166649416) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 123709622493385)) (node (node (lf 118209782210711) (lf 13872528070709319761976) (lf 118209782210711) (lf 118209782210711)) (node (lf 16040583343) (lf 1089543) (lf 16040583343) (lf 16040583343)) (lf 56630687883331) (lf 53332690034767)) (node (node (lf 10805813403) (lf 141303419248833) (lf 10805813403) (lf 10805813403)) (node (lf 31339772813337) (lf 15033491552) (lf 31339772813337) (lf 31339772813337)) (lf 7315628109) (lf 9445746397716005191840))) (node (node (node (lf 565253) (lf 131407546245291) (lf 565253) (lf 565253)) (node (lf 1026915284114751620) (lf 3506485) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 69823350956091) (lf 13422362676) (lf 69823350956091) (lf 69823350956091)) (lf 990910679573102740)) (node (node (lf 1712273) (lf 1144045712696787118) (lf 1712273) (lf 1712273)) (node (lf 129205167055019) (lf 3490145) (lf 129205167055019) (lf 129205167055019)) (node (lf 7121298999747529801888) (lf 136353669906516) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 52233044189259)) (node (node (lf 101715094462613) (lf 17181671612) (lf 101715094462613) (lf 101715094462613)) (node (lf 132503030849709) (lf 12885426181) (lf 132503030849709) (lf 132503030849709)) (lf 99135754491495030974873608) (lf 123710025195727)) (node (node (lf 4228112411) (lf 3383707) (lf 4228112411) (lf 4228112411)) (node (lf 66524816023577) (lf 11275477032) (lf 66524816023577) (lf 66524816023577)) (lf 5302214727) (lf 130307497681093))) (node (node (node (lf 79790579942186610048679940) (lf 62129722712109) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 100617059377319) (lf 3350935) (lf 100617059377319) (lf 100617059377319)) (node (lf 106115691405471) (lf 119858981978166) (lf 106115691405471) (lf 106115691405471)) (lf 999917328870719638)) (node (node (lf 29139004465171) (lf 141303419363565) (lf 29139004465171) (lf 29139004465171)) (node (lf 7315365933) (lf 3539307) (lf 7315365933) (lf 7315365933)) (node (lf 14161600707) (lf 139652607492186) (lf 14161600707) (lf 14161600707)) (lf 122610245066907)) (node (node (lf 7969822190145161560200) (lf 140754603065534) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12550824083) (lf 15704342533) (lf 12550824083) (lf 12550824083)) (lf 7969930299079227113608) (lf 8265145767599913156766)) (node (node (lf 35736342749209) (lf 3358995) (lf 35736342749209) (lf 35736342749209)) (node (lf 1531963) (lf 15033171985) (lf 1531963) (lf 1531963)) (lf 16040845519) (lf 13208364209916567142438))) (node (node (node (lf 1679505) (lf 132507057823917) (lf 1679505) (lf 1679505)) (node (lf 92919941079177) (lf 3457353) (lf 92919941079177) (lf 92919941079177)) (node (lf 9371810785588751548574) (lf 128655343566906) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 48933972287513)) (node (node (lf 30238650343447) (lf 9445818463007429755056) (lf 30238650343447) (lf 30238650343447)) (node (lf 4228259887) (lf 3449251) (lf 4228259887) (lf 4228259887)) (node (lf 125907840344261) (lf 131957099724906) (lf 125907840344261) (lf 125907840344261)) (lf 15101305051)) (node (node (lf 120407060603027) (lf 17249067249) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015777091763) (lf 1105972) (lf 105015777091763) (lf 105015777091763)) (lf 129207314784459) (lf 106389051217826615441096736)) (node (node (lf 123708011454617) (lf 3277083) (lf 123708011454617) (lf 123708011454617)) (node (lf 105015911276715) (lf 100065759117336) (lf 105015911276715) (lf 105015911276715)) (lf 132506252353737) (lf 66527500738633)))) (node (node (node (node (lf 1597573) (lf 1117024664621220008) (lf 1597573) (lf 1597573)) (node (lf 29139809902627) (lf 3522857) (lf 29139809902627) (lf 29139809902627)) (node (lf 106115557187757) (lf 117659019165736) (lf 106115557187757) (lf 106115557187757)) (lf 121510599237843)) (node (node (lf 1433759) (lf 69826438291503) (lf 1433759) (lf 1433759)) (node (lf 58827831877675) (lf 3391835) (lf 58827831877675) (lf 58827831877675)) (node (lf 106115691421873) (lf 13422608456) (lf 106115691421873) (lf 106115691421873)) (lf 119311307448473)) (node (node (lf 7896026205551422750854) (lf 136904835801273) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 62125695688745) (lf 1089553) (lf 62125695688745) (lf 62125695688745)) (lf 118210990497987) (lf 69825498701911)) (node (node (lf 10805813397) (lf 3195139) (lf 10805813397) (lf 10805813397)) (node (lf 66524816023607) (lf 1106022) (lf 66524816023607) (lf 66524816023607)) (lf 15906480331) (lf 15772459235))) (node (node (node (lf 1613957) (lf 131407411962059) (lf 1613957) (lf 1613957)) (node (lf 56627600613411) (lf 3473719) (lf 56627600613411) (lf 56627600613411)) (node (lf 69823350956079) (lf 15033172020) (lf 69823350956079) (lf 69823350956079)) (lf 1540279456911376406)) (node (node (lf 1234000593027235859) (lf 62129722695729) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 1053944579064430763) (lf 3391845) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 9445602264933327044768) (lf 125358687682646) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 1558297154291458122)) (node (node (lf 119307280507017) (lf 69826438225983) (lf 119307280507017) (lf 119307280507017)) (node (lf 132503030833321) (lf 14227767301) (lf 132503030833321) (lf 132503030833321)) (lf 128106595147973) (lf 140202833862871)) (node (node (lf 10805829783) (lf 3178765) (lf 10805829783) (lf 10805829783)) (node (lf 136902151184567) (lf 12215001142) (lf 136902151184567) (lf 136902151184567)) (lf 7449731143) (lf 128108474179749))) (node (node (node (lf 6198790635083801870468) (lf 13429734148748914294828) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 819750800968704134) (lf 3473729) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 140200686117047) (lf 128655075131446) (lf 140200686117047) (lf 140200686117047)) (lf 66526426882133)) (node (node (lf 46732801155093) (lf 132507192074449) (lf 46732801155093) (lf 46732801155093)) (node (lf 12684992683) (lf 3375473) (lf 12684992683) (lf 12684992683)) (node (lf 8338874188302428700867) (lf 131956428636256) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 999920078253801626)) (node (node (lf 50029859676187) (lf 2105473) (lf 50029859676187) (lf 50029859676187)) (node (lf 4094074917) (lf 16643981317) (lf 4094074917) (lf 4094074917)) (lf 8560262142083443753096) (lf 9371950412022486253726)) (node (node (lf 53328528777241) (lf 3211543) (lf 53328528777241) (lf 53328528777241)) (node (lf 34638576050203) (lf 835601) (lf 34638576050203) (lf 34638576050203)) (lf 62128917192783) (lf 66527500755045))) (node (node (node (lf 1417373) (lf 15906676909) (lf 1417373) (lf 1417373)) (node (lf 101716705222821) (lf 3195211) (lf 101716705222821) (lf 101716705222821)) (node (lf 1581121) (lf 109964048269376) (lf 1581121) (lf 1581121)) (lf 66526963769369)) (node (node (lf 47832446984211) (lf 15168323762) (lf 47832446984211) (lf 47832446984211)) (node (lf 4228243495) (lf 3187075) (lf 4228243495) (lf 4228243495)) (node (lf 8412634141899923931268) (lf 139654083887216) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 14832853197)) (node (node (lf 120409073901723) (lf 141304358969569) (lf 120409073901723) (lf 120409073901723)) (node (lf 101717107859607) (lf 12483354682) (lf 101717107859607) (lf 101717107859607)) (lf 129207314768067) (lf 106390194929469984315408416)) (node (node (lf 8265006124671624741008) (lf 3522847) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 855787295844221098) (lf 116558433779736) (lf 855787295844221098) (lf 855787295844221098)) (lf 8855446076609906933904) (lf 62129453998121)))) (node (node (node (node (lf 1335443) (lf 59930564976683) (lf 1335443) (lf 1335443)) (node (lf 55528894308389) (lf 3522861) (lf 55528894308389) (lf 55528894308389)) (node (lf 12685107357) (lf 11275124776) (lf 12685107357) (lf 12685107357)) (lf 121510599237829)) (node (node (lf 1187857) (lf 140203907735759) (lf 1187857) (lf 1187857)) (node (lf 10994736874783114616866) (lf 3539291) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 141300197744825) (lf 139651399532616) (lf 141300197744825) (lf 141300197744825)) (lf 136904298930329)) (node (node (lf 48930482233367) (lf 136904768684216) (lf 48930482233367) (lf 48930482233367)) (node (lf 62126769446957) (lf 11274616837) (lf 62126769446957) (lf 62126769446957)) (lf 927851487757353094) (lf 52232909938767)) (node (node (lf 14832345237) (lf 3285391) (lf 14832345237) (lf 14832345237)) (node (lf 35737953542185) (lf 16107233392) (lf 35737953542185) (lf 35737953542185)) (lf 14832738501) (lf 15772442787))) (node (node (node (lf 319495) (lf 1071986469458690250) (lf 319495) (lf 319495)) (node (lf 56628003266595) (lf 3391803) (lf 56628003266595) (lf 56628003266595)) (node (lf 69823216705591) (lf 16107044916) (lf 69823216705591) (lf 69823216705591)) (lf 122610110881991)) (node (node (lf 10403111059) (lf 62129454063665) (lf 10403111059) (lf 10403111059)) (node (lf 3288703019) (lf 3424615) (lf 3288703019) (lf 3288703019)) (node (lf 5033730115) (lf 136353804124246) (lf 5033730115) (lf 5033730115)) (lf 1558296054712582170)) (node (node (lf 101715094446217) (lf 14093889002892771967038) (lf 101715094446217) (lf 101715094446217)) (node (lf 8855234388183685070992) (lf 14630469637) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 119310502125705) (lf 122610245099727)) (node (node (lf 12819095707) (lf 3293453) (lf 12819095707) (lf 12819095707)) (node (lf 106115288604825) (lf 13422362641) (lf 106115288604825) (lf 106115288604825)) (lf 14027448519) (lf 1044961022799544484))) (node (node (node (lf 368657) (lf 132507057873069) (lf 368657) (lf 368657)) (node (lf 57727649128487) (lf 3424579) (lf 57727649128487) (lf 57727649128487)) (node (lf 105015911309471) (lf 105565599039546) (lf 105015911309471) (lf 105015911309471)) (lf 53332287348761)) (node (node (lf 702645114753925252) (lf 141303419347121) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 15906250925) (lf 3482023) (lf 15906250925) (lf 15906250925)) (node (lf 55531042054213) (lf 128658162139236) (lf 55531042054213) (lf 55531042054213)) (lf 53332555817045)) (node (node (lf 50029859659795) (lf 70927023743073) (lf 50029859659795) (lf 50029859659795)) (node (lf 34638441930775) (lf 1187847) (lf 34638441930775) (lf 34638441930775)) (lf 58829979607107) (lf 53332690051105)) (node (node (lf 87046200935750735069642768) (lf 3408153) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1414163272302936090) (lf 16107044881) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 62128917192777) (lf 62129454243913))) (node (node (node (lf 253969) (lf 69826572574827) (lf 253969) (lf 253969)) (node (lf 101716705222793) (lf 3490127) (lf 101716705222793) (lf 101716705222793)) (node (lf 70922862583841) (lf 123158187999296) (lf 70922862583841) (lf 70922862583841)) (lf 136903762043093)) (node (node (lf 100615582834835) (lf 827477) (lf 100615582834835) (lf 100615582834835)) (node (lf 11879702695) (lf 3383707) (lf 11879702695) (lf 11879702695)) (lf 1630279) (lf 123709890928797)) (node (node (lf 981886983818403986) (lf 17249018081) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 855785096552530086) (lf 13422878792) (lf 855785096552530086) (lf 855785096552530086)) (lf 1053962173398212802) (lf 141302345490641)) (node (node (lf 2886000675) (lf 3178789) (lf 2886000675) (lf 2886000675)) (node (lf 855786745484361882) (lf 125354526933016) (lf 855786745484361882) (lf 855786745484361882)) (lf 14295916739) (lf 132506789388457)))) (node (node (node (node (lf 1089541) (lf 13355938164705535279146) (lf 1089541) (lf 1089541)) (node (lf 125905692565667) (lf 3375413) (lf 125905692565667) (lf 125905692565667)) (node (lf 1564735) (lf 139649252048936) (lf 1564735) (lf 1564735)) (lf 990910679573217476)) (node (node (lf 663569) (lf 1144046262788374734) (lf 663569) (lf 663569)) (node (lf 129204227498147) (lf 3375457) (lf 129204227498147) (lf 129204227498147)) (node (lf 106115557171377) (lf 125358553464916) (lf 106115557171377) (lf 106115557171377)) (lf 9150593986187843240088)) (node (node (lf 84628054252200188107210760) (lf 17248788669) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 91882494649641645491191824) (lf 12214255621) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 1646665) (lf 69825364451359)) (node (node (lf 2214846491) (lf 3449251) (lf 2214846491) (lf 2214846491)) (node (lf 66524279119913) (lf 17046757502) (lf 66524279119913) (lf 66524279119913)) (lf 1695823) (lf 13134568226422339960868))) (node (node (node (lf 1368199) (lf 1071985919098699946) (lf 1368199) (lf 1368199)) (node (lf 88859811084653856798556166) (lf 3178813) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 96114251527134608588390430) (lf 105565330604086) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 999917878962176198)) (node (node (lf 14161240211) (lf 111225898279995991998988336) (lf 14161240211) (lf 14161240211)) (node (lf 4094042157) (lf 3359083) (lf 4094042157) (lf 4094042157)) (node (lf 13624713411) (lf 14630568026) (lf 13624713411) (lf 13624713411)) (lf 122610379350171)) (node (node (lf 7969714099905612644488) (lf 141304358887615) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12550856883) (lf 15301640197) (lf 12550856883) (lf 12550856883)) (lf 128107668906181) (lf 140202699612319)) (node (node (lf 14966841503) (lf 3244303) (lf 14966841503) (lf 14966841503)) (node (lf 864792845495894168) (lf 14362001425) (lf 864792845495894168) (lf 864792845495894168)) (lf 14966972619) (lf 61029808136231))) (node (node (node (lf 630789) (lf 15906726093) (lf 630789) (lf 630789)) (node (lf 89464347790445215167578120) (lf 3260743) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 140200551833775) (lf 119859250413626) (lf 140200551833775) (lf 140200551833775)) (lf 53332287332425)) (node (node (lf 1237015) (lf 9445818464107210014896) (lf 1237015) (lf 1237015)) (node (lf 8707709976289488486564) (lf 3252619) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 117111747289283) (lf 15704342630) (lf 117111747289283) (lf 117111747289283)) (lf 53332555767885)) (node (node (lf 10404368998033204142098) (lf 70926621089857) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1396149973103861782) (lf 10201653272) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 120410416455883) (lf 53332555800609)) (node (node (lf 123708011454623) (lf 3522841) (lf 123708011454623) (lf 123708011454623)) (node (lf 105016045559963) (lf 17046683665) (lf 105016045559963) (lf 105016045559963)) (lf 132506252353743) (lf 57731273269289))) (node (node (node (lf 647215) (lf 69826572574799) (lf 647215) (lf 647215)) (node (lf 8560118009301034123428) (lf 3490133) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 70922862567457) (lf 131954281152576) (lf 70922862567457) (lf 70922862567457)) (lf 123709622509721)) (node (node (lf 118209782161559) (lf 2039929) (lf 118209782161559) (lf 118209782161559)) (node (lf 12819226795) (lf 3506559) (lf 12819226795) (lf 12819226795)) (lf 56630151028807) (lf 14832803997)) (node (node (lf 6241361947) (lf 17248821441) (lf 6241361947) (lf 6241361947)) (node (lf 855784546461073558) (lf 14362402902) (lf 855784546461073558) (lf 855784546461073558)) (lf 7315497035) (lf 141302345441489)) (node (node (lf 15235063971) (lf 3227943) (lf 15235063971) (lf 15235063971)) (node (lf 35738222026781) (lf 136349643374616) (lf 35738222026781) (lf 35738222026781)) (lf 14430134419) (lf 136905372803273))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1117024664621449384) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 15235113123) (lf 3424553) (lf 15235113123) (lf 15235113123)) (node (lf 11658630518499585654812) (lf 105564391079976) (lf 11658630518499585654812) (lf 11658630518499585654812)) (lf 6241820693)) (node (node (lf 1302663) (lf 69826438324303) (lf 1302663) (lf 1302663)) (node (lf 1400875) (lf 3490135) (lf 1400875) (lf 1400875)) (node (lf 96718788228421268019740704) (lf 119860189937736) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 136904298930389)) (node (node (lf 6715326495144419672198) (lf 141303956185305) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 8781505959783715651750) (lf 1106053) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 56630687948871) (lf 69825498701915)) (node (node (lf 10537361557) (lf 9482770504547611443392) (lf 10537361557) (lf 10537361557)) (node (lf 66524279136309) (lf 15301640199) (lf 66524279136309) (lf 66524279136309)) (lf 14027432139) (lf 9445746397716005126304))) (node (node (node (lf 1122437) (lf 130307900334283) (lf 1122437) (lf 1122437)) (node (lf 1026915284316102788) (lf 3359031) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 35738356211759) (lf 14227767348) (lf 35738356211759) (lf 35738356211759)) (lf 1761367)) (node (node (lf 1204243) (lf 1974385) (lf 1204243) (lf 1204243)) (node (lf 129205167022243) (lf 3514795) (lf 129205167022243) (lf 129205167022243)) (node (lf 9445602264933595545776) (lf 139652204838996) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 52233044189211)) (node (node (lf 101715631349911) (lf 15839494332) (lf 101715631349911) (lf 101715631349911)) (node (lf 106114751783081) (lf 12885991488) (lf 106114751783081) (lf 106114751783081)) (lf 99135754527523827993837576) (lf 140202833862875)) (node (node (lf 4228112407) (lf 3178761) (lf 4228112407) (lf 4228112407)) (node (lf 66524279021593) (lf 426001) (lf 66524279021593) (lf 66524279021593)) (lf 6375989323) (lf 125909316706469))) (node (node (node (lf 79791760533807327459983364) (lf 62129722662989) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 100617059360931) (lf 3375425) (lf 100617059360931) (lf 100617059360931)) (node (lf 140200686117051) (lf 123157516910646) (lf 140200686117051) (lf 140200686117051)) (lf 1777753)) (node (node (lf 46731190509587) (lf 132507192107217) (lf 46731190509587) (lf 46731190509587)) (node (lf 90673421238059478307651620) (lf 3309933) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15235342531) (lf 125359358771296) (lf 15235342531) (lf 15235342531)) (lf 122610245001371)) (node (node (lf 1269787) (lf 140754602934462) (lf 1269787) (lf 1269787)) (node (lf 837769598262853778) (lf 15704563818) (lf 837769598262853778) (lf 837769598262853778)) (lf 8560226109437932765320) (lf 9371954918371161194654)) (node (node (lf 53328528793625) (lf 3424531) (lf 53328528793625) (lf 53328528793625)) (node (lf 34638710399019) (lf 15033573472) (lf 34638710399019) (lf 34638710399019)) (lf 8781650092566125297862) (lf 1612349146650951718))) (node (node (node (lf 1286277) (lf 16175177933) (lf 1286277) (lf 1286277)) (node (lf 128104447402149) (lf 3490121) (lf 128104447402149) (lf 128104447402149)) (node (lf 9371810785588751483038) (lf 131953878499386) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 66526426865689)) (node (node (lf 47830836387863) (lf 1859795) (lf 47830836387863) (lf 47830836387863)) (node (lf 7449485359) (lf 3473785) (lf 7449485359) (lf 7449485359)) (node (lf 125908377215173) (lf 136355146301546) (lf 125908377215173) (lf 125908377215173)) (lf 121510733455565)) (node (node (lf 120409073885339) (lf 17249067233) (lf 120409073885339) (lf 120409073885339)) (node (lf 101717107957911) (lf 12214255623) (lf 101717107957911) (lf 101717107957911)) (lf 120410416439491) (lf 106390194929471084095537184)) (node (node (lf 7084274890716363292816) (lf 3391773) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 105015911276699) (lf 102264782405656) (lf 105015911276699) (lf 105015911276699)) (lf 8265082710607389065360) (lf 57731139051561)))) (node (node (node (node (lf 1204359) (lf 1925227) (lf 1204359) (lf 1204359)) (node (lf 55528088969251) (lf 3195179) (lf 55528088969251) (lf 55528088969251)) (node (lf 106115557187741) (lf 119858042454056) (lf 106115557187741) (lf 106115557187741)) (lf 119311307530437)) (node (node (lf 1695903) (lf 140203907735787) (lf 1695903) (lf 1695903)) (node (lf 58827831894059) (lf 3440987) (lf 58827831894059) (lf 58827831894059)) (node (lf 106115691421857) (lf 128656283091016) (lf 106115691421857) (lf 106115691421857)) (lf 136903762026649)) (node (node (lf 1253401) (lf 140754200363224) (lf 1253401) (lf 1253401)) (node (lf 62126769446959) (lf 1187973) (lf 62126769446959) (lf 62126769446959)) (lf 118211393167559) (lf 53332690001951)) (node (node (lf 12684894365) (lf 3219847) (lf 12684894365) (lf 12684894365)) (node (lf 31339772715033) (lf 15704342535) (lf 31339772715033) (lf 31339772715033)) (lf 14027432133) (lf 15369789635))) (node (node (node (lf 1105927) (lf 131407411962027) (lf 1105927) (lf 1105927)) (node (lf 30239724216359) (lf 3506487) (lf 30239724216359) (lf 30239724216359)) (node (lf 69823350956063) (lf 15301640244) (lf 69823350956063) (lf 69823350956063)) (lf 12617996333166656798742)) (node (node (lf 10134659219) (lf 70926084186193) (lf 10134659219) (lf 10134659219)) (node (lf 1053944578930204834) (lf 3424613) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 9445602263833815416992) (lf 14362132566) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 12765570287955624935450)) (node (node (lf 119309428007063) (lf 1720445434923434078) (lf 119309428007063) (lf 119309428007063)) (node (lf 132504104607917) (lf 14228168788) (lf 132504104607917) (lf 132504104607917)) (lf 110514274869385) (lf 123710025162911)) (node (node (lf 12819112095) (lf 3195149) (lf 12819112095) (lf 12819112095)) (node (lf 101717107875993) (lf 12482723857) (lf 101717107875993) (lf 101717107875993)) (lf 7449862223) (lf 130307497435301))) (node (node (node (lf 7379382255801213173892) (lf 132507057873125) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 819750800901554310) (lf 3506497) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 140200686117039) (lf 131953610063926) (lf 140200686117039) (lf 140200686117039)) (lf 48934106603545)) (node (node (lf 117108257235091) (lf 141303419347177) (lf 117108257235091) (lf 117108257235091)) (node (lf 15906218155) (lf 3408241) (lf 15906218155) (lf 15906218155)) (node (lf 1613893) (lf 136354475212896) (lf 1613893) (lf 1613893)) (lf 990912328639266970)) (node (node (lf 32437539397651) (lf 70927023808625) (lf 32437539397651) (lf 32437539397651)) (node (lf 3557072917) (lf 16644087928) (lf 3557072917) (lf 3557072917)) (lf 1663051) (lf 1843297)) (node (node (lf 53330676293661) (lf 3227927) (lf 53330676293661) (lf 53330676293661)) (node (lf 11584834534455803985946) (lf 1187942) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 53331750395977) (lf 57731273498697))) (node (node (node (lf 1679517) (lf 8855504637150434525356) (lf 1679517) (lf 1679517)) (node (lf 101716168319113) (lf 3293515) (lf 101716168319113) (lf 101716168319113)) (node (lf 35738356260913) (lf 116561118134336) (lf 35738356260913) (lf 35738356260913)) (lf 66526426767385)) (node (node (lf 47832447049751) (lf 991333) (lf 47832447049751) (lf 47832447049751)) (node (lf 7449468967) (lf 3219847) (lf 7449468967) (lf 7449468967)) (node (lf 8412670170696942895236) (lf 139654620758136) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 14832853149)) (node (node (lf 120409073868947) (lf 141304358969537) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015642841239) (lf 12885426183) (lf 105015642841239) (lf 105015642841239)) (lf 981897982156300482) (lf 141302345490653)) (node (node (lf 8265006124671490523280) (lf 3178785) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 855787295844221082) (lf 117657945423896) (lf 855787295844221082) (lf 855787295844221082)) (lf 8855446076609772716176) (lf 66527500509225)))) (node (node (node (node (lf 1597587) (lf 61030076604459) (lf 1597587) (lf 1597587)) (node (lf 88255274378863047984037892) (lf 3178801) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953559213) (lf 128654135607336) (lf 12953559213) (lf 12953559213)) (lf 121510599237781)) (node (node (lf 139273) (lf 140203907735727) (lf 139273) (lf 139273)) (node (lf 102816082665643) (lf 3178845) (lf 102816082665643) (lf 102816082665643)) (node (lf 106115691323553) (lf 117661971955796) (lf 106115691323553) (lf 106115691323553)) (lf 136903761928345)) (node (node (lf 48932092846103) (lf 1153058409375531192) (lf 48932092846103) (lf 48932092846103)) (node (lf 62126769446953) (lf 11275378728) (lf 62126769446953) (lf 62126769446953)) (lf 963880284776317062) (lf 69825364451415)) (node (node (lf 14832607389) (lf 3326211) (lf 14832607389) (lf 14832607389)) (node (lf 35737953542169) (lf 16643981319) (lf 35737953542169) (lf 35737953542169)) (lf 15906480325) (lf 1053967672365564066))) (node (node (node (lf 581639) (lf 1071986469458690218) (lf 581639) (lf 581639)) (node (lf 56628540137507) (lf 3440955) (lf 56628540137507) (lf 56628540137507)) (node (lf 69823216705583) (lf 16643981364) (lf 69823216705583) (lf 69823216705583)) (lf 122610110881943)) (node (node (lf 12013723795) (lf 111225898279995991999184976) (lf 12013723795) (lf 12013723795)) (node (lf 3020251173) (lf 3457383) (lf 3020251173) (lf 3020251173)) (node (lf 5033746499) (lf 139652339056726) (lf 5033746499) (lf 5033746499)) (lf 1558297154224209946)) (node (node (lf 119307280490633) (lf 14093889002892771967038) (lf 119307280490633) (lf 119307280490633)) (node (lf 8855301943827497320592) (lf 14630821978) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 128106595147913) (lf 140202699612375)) (node (node (lf 14966579355) (lf 3326221) (lf 14966579355) (lf 14966579355)) (node (lf 136902151184553) (lf 13422960712) (lf 136902151184553) (lf 136902151184553)) (lf 14966989007) (lf 1062975421309026468))) (node (node (node (lf 630801) (lf 15906726117) (lf 630801) (lf 630801)) (node (lf 57727112241161) (lf 3178821) (lf 57727112241161) (lf 57727112241161)) (node (lf 140200551866551) (lf 109963645616186) (lf 140200551866551) (lf 140200551866551)) (lf 66526426882121)) (node (node (lf 954846693886673028) (lf 141303419314385) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12684992677) (lf 3506545) (lf 12684992677) (lf 12684992677)) (node (lf 97926681115943859833552900) (lf 131956697071716) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 53332555817037)) (node (node (lf 50031738740763) (lf 70927023743041) (lf 50031738740763) (lf 50031738740763)) (node (lf 31339772698647) (lf 1105937) (lf 31339772698647) (lf 31339772698647)) (lf 12175256455500821782594) (lf 53332690018385)) (node (node (lf 87046201075363972919820304) (lf 3424537) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1414164371814563866) (lf 16107315312) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 101553901283135817486237712) (lf 62129454243881))) (node (node (node (lf 385041) (lf 69826572574823) (lf 385041) (lf 385041)) (node (lf 128105521225897) (lf 3244369) (lf 128105521225897) (lf 128105521225897)) (node (lf 35738222010417) (lf 125357211287616) (lf 35738222010417) (lf 35738222010417)) (lf 119311441764505)) (node (node (lf 118207768879251) (lf 827445) (lf 118207768879251) (lf 118207768879251)) (node (lf 12819243183) (lf 3408255) (lf 12819243183) (lf 12819243183)) (lf 47833655337027) (lf 15101305037)) (node (node (lf 1286173) (lf 17249018049) (lf 1286173) (lf 1286173)) (node (lf 855785096552530070) (lf 14227767303) (lf 855785096552530070) (lf 855785096552530070)) (lf 1679437) (lf 123709890961617)) (node (node (lf 11208532131) (lf 3227941) (lf 11208532131) (lf 11208532131)) (node (lf 1548349) (lf 10201382936) (lf 1548349) (lf 1548349)) (lf 14295916691) (lf 136904835899593)))) (node (node (node (node (lf 73733) (lf 13355938164705535279146) (lf 73733) (lf 73733)) (node (lf 125905692598437) (lf 3391797) (lf 125905692598437) (lf 125905692598437)) (node (lf 35738356244535) (lf 12214255668) (lf 35738356244535) (lf 35738356244535)) (lf 990910679573217428)) (node (node (lf 1187977) (lf 1144046262788374702) (lf 1187977) (lf 1187977)) (node (lf 129205167038635) (lf 3408225) (lf 129205167038635) (lf 129205167038635)) (node (lf 106115557171361) (lf 14227914836) (lf 106115557171361) (lf 106115557171361)) (lf 9150593986187843141784)) (node (node (lf 84628054252200188107194376) (lf 15906611389) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 91882494649641645356941328) (lf 12214902838) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 40136939708425) (lf 69825364418639)) (node (node (lf 2214846487) (lf 3482023) (lf 2214846487) (lf 2214846487)) (node (lf 66524279119897) (lf 10200743953) (lf 66524279119897) (lf 66524279119897)) (lf 5436465227) (lf 130307766132963))) (node (node (node (lf 1630343) (lf 1941613) (lf 1630343) (lf 1630343)) (node (lf 88859811120685952352403462) (lf 3277117) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 96114251522628260181950494) (lf 109963377180726) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 999917878962176150)) (node (node (lf 7748434236364146507923) (lf 111225898279995991730552880) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7315267629) (lf 3391851) (lf 7315267629) (lf 7315267629)) (node (lf 14161584323) (lf 128657491050586) (lf 14161584323) (lf 14161584323)) (lf 121510733439179)) (node (node (lf 7969822190145161576596) (lf 141304358756543) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12282388643) (lf 15301910628) (lf 12282388643) (lf 12282388643)) (lf 128106595131529) (lf 140202699579599)) (node (node (lf 8191210140627843104918) (lf 3260687) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1116998273120780456) (lf 14362484822) (lf 1116998273120780456) (lf 1116998273120780456)) (lf 16040714443) (lf 1612349146718330950))) (node (node (node (lf 9887797121271134814212) (lf 15906726061) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 89464347826474012186542088) (lf 3375433) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 140200551833759) (lf 123157785346106) (lf 140200551833759) (lf 140200551833759)) (lf 66526963769429)) (node (node (lf 17044108140563) (lf 8892402629997261095088) (lf 17044108140563) (lf 17044108140563)) (node (lf 1433647) (lf 3375481) (lf 1433647) (lf 1433647)) (node (lf 125907840311491) (lf 16107044966) (lf 125907840311491) (lf 125907840311491)) (lf 53332555767837)) (node (node (lf 102815008792731) (lf 70926620958785) (lf 102815008792731) (lf 102815008792731)) (node (lf 1396146674501730326) (lf 11274616839) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 129206509478091) (lf 70925010313297)) (node (node (lf 106113677893785) (lf 3162395) (lf 106113677893785) (lf 106113677893785)) (node (lf 103916399648939) (lf 17046839422) (lf 103916399648939) (lf 103916399648939)) (lf 123709085556937) (lf 66528037642341))) (node (node (node (lf 9961593105864873607174) (lf 69826572574767) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560081976655523119240) (lf 3359063) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 96716463925156082222497824) (lf 136352327729216) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 136903762043081)) (node (node (lf 100615985488019) (lf 8658034777) (lf 100615985488019) (lf 100615985488019)) (node (lf 16040452267) (lf 3539327) (lf 16040452267) (lf 16040452267)) (lf 56630687899719) (lf 8265136760400524181660)) (node (node (lf 4093911069) (lf 141303956250849) (lf 4093911069) (lf 4093911069)) (node (lf 1515577) (lf 14630469639) (lf 1515577) (lf 1515577)) (lf 6241787981) (lf 141302345441441)) (node (node (lf 11476983971) (lf 3260711) (lf 11476983971) (lf 11476983971)) (node (lf 33539064504365) (lf 139648178307096) (lf 33539064504365) (lf 33539064504365)) (lf 14698569923) (lf 136905372803241))))))
set_option maxRecDepth 524288 in
private def p2175833 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x2ca45a88b490baa21dc29587591baa297a6f2c1d11672378e33d8de192ea243a6efc4e10c3937762f88ddb89ce1bcc30e4dd9929e21dc48289311baf2b7c6eacaf515e537463df8d7315bd373e5718ae515a111f639b864488f723bc59e43cb89fa1efa03ec2290226068c06e8251079611ec3e4807d01d22c7423e8b4d1ba216741148b190382051c58580591612008c010801d00022c046e78b2102b60cf44f0837906fa263c1d6841d08ae26ec5928b5100fe07441778b391baa2bcc4d28a1d06a20fdc4ba8d5f924a0fcc49186f90b32357a6eac93912621c0438b894d12ae2cd45a486e50bba1e1a6e7cb190382363c50e89a51466370c59281d107f2373c59c4dd392ee24426e8cb19038236fc6de8b25164207441fc8d8f167228744d28a331b9f0f4458c842516a225b44878dcd8d0e36126e5c6850f153726581801d1b8f0d0419f801a847f2c240018b0100fe08fc4de8dc595ba27f203ec47b0f920f2c08981a301ba0164584800116022cc423e8b4d1af62c7407989cd139e274458c898f132626544f089bd13fe056c6db8a1d134a28cc03e807f05da0f441fc8b251b8725dc6ddc3ad122101f658e822908fa2d343e48003160201f42ce823f1b7e1f5c3ee8b2516922ca40e8867f1afa2ce26d7c90f1b5b19d46d1cd85163111f63ed8b4088f70f2c1288229022607040d180dd00b22c240118021003e00045808daf01d22c746c18b4d163211ec1318a03140a26944cd8af3143e363c590815b067a36f44f0837906fa16744c783ad083a115c4dd8b2516a201fc177835108fa24c26c7cb191616008c010835107ee0fe447b8b25167a0eb46df89771222024425787f1124621b419a447b84522c746d682e300b22c240008b011b4601fc4dd898f13c2056c23d8dbb1b1d37064d28a329b4716746de8da3164136f619e8dbd06f936fe5858b03075a0dec2258449012536f65858b0308aa114c0494dbb934a28cc1e84db992d224826d7c3cb0226068c06e80590046007c0008b01166235ec58e80f3139a273c4c7899313c226f40ad8d83169a2c646db8a1f133628146d782629b6f008c010835111f20fe45968b251b6b19d46d9c9771b630eb44894daf84522c2458082e300fe368e23d8d8f134a368c6d6c41d08e60dec1d68b2488f70c240e083f708f62c941d68977095d368e18481c114662bcc1e883f708f62c941d68da3095d36ae27a8d809b53139c2a64da78a4e36966cf8a0a9b4725344b7898116a22d2443e89309b43149c6cfc9a114cd284642b892287970ba45088b4107961f243eb87dd0fb62d245948b4d163223e45968d9d8d1625cc4874d758d16243a1e5c1a31aea0f2c08980230042007c1318a051336287c6c64d9b90c224826ccc5070c5216bc3df4d97964a074459c4d959272361e5418ae515f11d664988939129a1d64487867b167128460d182e91aea0f2c0878b0316160074128804d022a044c02c80250046008400f800104aa28440ae8d7b1b0e2cc45a08d8f134a29fc6c18b4d16320d4447c88f7143e2cb459e899b14c2365459484ff0a4d3656273868b0fee152448784f512ea18a43818b389b2722044984d918e2a141c3144d8f8046008450e8d8d86a22c626c5c8f71679361e17480dd00b62c24011802100060004580862701e627344e789d1131e264c4ca8a0f137a27fc14a807f047e220c58c8351143a287c4d2899b156229846c38d771651361e6c38d8989ea1efa6c3cd811b0b23e45964d8391e62c626c0c5f10ce619026bfc02500421c043aa8d6f1af3182c5964d77804a007c6bc4a1184aa0ba402d8b0900062c044f089e5131e26544dd89cd13f6284403f82951aee2c626bec97f121d35de089802300420d4450e89a5156235dc6bdc233168135e629385a10a5535de0018001160203cc11f850711061efa6bac05b00b2000c000815b052627945658a109ae72bd45584d7192da1a544894d578b16355a6b7c5f10cea18fa6b6c7b50f66165c43280729acb170c6b24d6b854e20f26b4c8411035359e57a8abc9acb0c140494d6392d6250a6b0c58d1abf0b3c0394d5d85420fd26adc25b1ab32ac457a8a029aaf16344904d5591d60f843654d53852e0fc26a8c45b08b2024a6a7c79111d9353644a89651285352e07780ed1a2135261ad87c11a8f28b46a2cad5156d350e56888b69a83116c3a0894a9a7f0fbc0de86ca9a7b05bc3654d3b81d20d7269cc23306b534de3db87b10ff2088269ac6ed00e534ce20a8d169a630d0c1a2801a9a5f20dc41e82db0b1a01ca696c963128d34ae44d8899012534a64dd8d2780be26be4c789ae9a4b21cc6644d2390e61f024c4c989000d34863c9856d1075347e003805f13122bb44d64d1d95ea289a68dc9631289346655887be9a2f217c42e80729a2b15ac39d86c89a2710d4498450b8a16159c2664d11846e08e4687c00700fe263457789ba9a1b26ec03f4d0b898212f441a4d098bf617f400d4d0781fa1902682cc310fa630d2681c399187934061d18c0299ff191c67a861d09ce33f667e8cab0cd2321267ec6530cae322267dccf9187a0e6460f4cf9870e0e346114cf799ee336467087cb19d533de67b8cd30fa6335a67bc7cd0fbe337a67accf519ee325c3298c9a99ef197c3268caa99eb329465a8649199d33ce47788f1193933c60b8800900e5) (ReplayFast.packedGroup 6 0x8cc58a4e39828e11ec71c8b4c9c77266c55f88209c73044c5a8894d07162c0c00e8975167219ac3308b29165a36046b7850d0e0224cc57989a5148e2c6424183f907ee2c8469883ee88f7191c333866d0cde2cb459c8b290be211ea3ddc7bb168111ee379861d09ce11ea719c6670cda36965968dfb1671044e4b38963167219b45a6407d963a0e2c0028021003e047c4e989a5144e01f420e835b083a068c08948ab926616bc498411393b6268457489d7133a292c4ea899b14f2274c4d28af3028e00940108da502262d444558b4d1be619ec33a8b39165a256430584830da60fdc492411393aa266c53c80250042360c5a68df30cf619d459c8b2d0c161b4c36a8b350bf21cdc365407d93b6268457489d7133a2a8452589d51336287c4e989a515e62af451381a31c6601f40898b511a5710ac1ad4113828e2c2c5818023004234ac4a28947083e1d0439f8b2101260bfc1f883f71b1901f64a6811316a210ac498848705ce01f2719c1a306b238ca71bcb391c6b1cb44a34e3393b6268457489d7133a2a8452589d3134a2bcc55e8059161200045808da51a562d444558b4d1be619ec59c8959090e24cc49882e30b5e1c1c718c07f02ba26ec706caef13c137ce4878d7b1be62c52455c953090e24c4482830910e21f2445588ef16922cf443088dc9a572c2c5818945128e21c4380872d0e821cfc39b8b391a56024c59a8b45112e2d244b084870ed61d9c45986a9103136964a6848705c601f45a8811392c627f203ec94d00b22c240008b01126624c42d7807f1376263c4f0815d0e0e2ce44ba8979169a2d244558904800b044c08a807d000a03a47068da49c5b0cf420883ee9b4b2c9458e8e2d1672360c6d28b4c9c3338645944da5875a0094011801f12ee244448987c9163223e447b8b2d167a1a2c3fc87f116522c545a485d504be36942954e2384d2388a717cdd7126538b65928b1d1b062d341d68983163237344894e2b90fa24ba714c9a515e624ca713c331095938961d88e2384b22c52710c33d06ed387e12f8b149c3b267c5264e1b9a8a1f0a6afcb0b003a357a70cc52709fe2d0270bcae71a8a1f02706c1d1167207045858d83169a2c6447b88f9167a2cb44ba86870de6243c3c2878b0fee1fc42db85e91c0721ac4904df189d201ca6f2c99f141127be39186ca800b2cc406e80051b062d344f78b251c062d446f28b21086a2c741d68b1911f237c26f2cb0b003a2c6447b88f9167a2cb44bb84111bc9380e5858b03003a25bc58c88f711f22cf45968df71ade19d42f88419082e1cfc487864100e61fdc28a86fb09ba18726fbcb0b003a25a46f2c92512461bec37e8aab90da01ca52ec94d130224bc43e8b4893df2cc40e080dd1606074459c89d10a622d424e8c1a300b2000458084250856056c07989e115de27324cac6fb124100160028b408eb319ec0ebc983121d00166c18b4d166201f408a81130346037402c800116021d6458e80f31c06272c4e689cf13a22d444c5898f132626544f789e1137a29740ad815d03ae2c545558b3903a21c1c59283ad0009365e6ea8a1c9557008c00f867b163236dc50f899b12ea281448787c904bd075e5988e0316a2016458483b115562c940eb8707000b0014445893915e6269450e85099b6e2c62002cb09000a2c0403f888d12722be44ce8ab50f821f1c3e4850912221f547064aab8762074459c867b1be62452454c7f91b151d66011801f06b6289c4d28a030eb22c546cb825e8eb30d6c516899f156e289c4d28aab14be0094011801f1bee1f046f28b25076e1d6440187f90ffe2ca459e8b490a5622a43ce4de59be63792709c6751229380e7018e129c2b19d44894e1383822c0c2988b3903a22c941d6896f089a0ddc1bd84ad067e0bd412445318cf625b439687890c7e190c2fd85b5121e14c428a4e11929a25fc4988e0f90ee2d22701c3b103822c0c7018b3903a22c944b7844d06f612b413489109c1b26045a44d978f921f5c3ee8b49165219fc487897f1302365a705c6751c1317c43204e078f921f5c3ee8b49165225ac702c67f121d380e33d896d0e5a1e2431f86430b6a17ec48788030a2938064a88dff8e0e24ca6fec7010c7d37ee2f886710e5a18fa4ffc9a5144e0d6a4fecd83169901f606e81a30226045403e89ff01d22c743138b15045207040878d83169a0ec41bc837b16320cf420e8b211bf627f45a04dfb961600741fb83f9164a25dc48989111246249425788030b320cac03986f90dfa1a6a4fec0591612008c010800300022c041a88a1d134a28cc53f83d105d208ec4fd89fd131e264c4f089bd02ba364403f49ff93fe2cc403e8b151b062d346fb8b409bf30edc19882829bef1f246f28b25076e244448a89810cfe2d243ea8b289bd31d0444b80929aff21844724a7d882e01ca4ffcb3100fa2c5411481150226068c06e80591612000c0008b011bd22c7407989cb139a27444c5898f132a27bc4f089ff02b608ec17682e9163223cc5a683b11b6e0dec50e8a25134a26845198af314fa0f441fc8b2503ae370c2268d7f0ffe2d445a48df592aa24ca6f4cb3100fa2c5408a83591b062d346f48df38ff237ae6f58b3c9be32cb46f7c6751bdb25dc4894deb91ee2c626f4cde5164a0edc3ac8b409bcf2bc453c4759804a007c48a89110cf619fc4b789811672)) (q (ReplayFast.packedGroup 6 0x2c941d680591222244c47c88f7165a2cf434387f1167225545a4498f8882388202cc05916120004580893312621c7c38b815d13c2263c4dd807f111a2d0203ec14707ee11ec03e8b2088f70cf422b83ee85cf007c010811f13a6269457989d7133a292c55e814705ce256459c847b16422c641fc88b088f70cf46af83f708f50b9e1738486957b253455e8b25130625bc59c8b511b071c344994abd929a121c1738a3d92c62d42173c05916120004580893312621c7c38b82e71c612736323865b0caa19645a68b39165225d46f540039b06000a23dc8b1163101f61fc8b1880b711ec598400380b2068c0008b0100fa0d4c07989cd131e27840ad8b31000a2d3400183c91632016c458837f07360e5c58a8b2512ee38e2519c92f13a3375454e48b18046008400f811f06a21eec4ea405b80fa2d34001841d1632000402c81a316020d4c07989cd131e27840ad83c9139e264c4de8b3116162c0c58480230042007c323811706a2287c4cd8a0500b6244c1d883ad162a2c9421089d100fe2d442ce8b411c0e098c18b8b4904ab25146f4894680b7000402c81a3160201f41a980f3139a263c4f0800301ba2d340ae86a31662016c59289d10227044c5a84003969a01640d18001160201f41a980f3139a263c4f0815b16620014001825506fe22c46d6891293ff0c0404949df933a2a82458c2550a1325dc203cb2506ab0e5c58c42558042007c08f89d51336287c2844003969a01640d18001160201f41a980f3139a263c4f0815d0d46056c4e78993137a283c4e5898b142e2cc400280dd0c8e045c00183ad1226016e1d6898312de38dc6988b29165a36042868d6f0b8237243a4844b06ed000e5a68b3100b62c240018b01164a0d5458c8db707f2287450f89a5133628cc5588abd15e629241e8848308fe0b8403f82950aa6191c02d8b09080e2d445a08883103222c418d88f9165a17c470e864104aa3622203c71b110e24e21aac11316a225341aa43578f7629221aacb250a122c245808a1d143e26944cd8af3149224c449984870e360b9c03f407d966200140d18b1d00fa2c941ab835506b227fc4fe8b25004a008c010801f080e047c4ec899f141229946d787c91c9e097c5948b150a560edc3ff8913169219ec2ea8b38880f2c94011802116321d64502899b143e0d441e4805b00b200040ad89df131628f420347598c8e008c00f8e55165219ac59c875912261f241db8e1e9cab243c727c023003e1f244018e1e9bd7243c3fb8dea93ff25dc4fe47bb95e2287a1abc00503460374010801f1caa27fc1ab8e3d023e274c4ea89d9134a266c4cf8af314f229943dd8b5113fa009400f8e4f165236bc3e48e690a4e2ce427a872d0cf6190a734c025003e1f247218e638a5617545a447bb93fa0094010801f1c9e2ca47318e330cf619d459c8b2d0c161d7c3a9852b0f7624e2731c025003e398c4998b390e0219ec3ac86430f9213d42934e4f8cfe393a71ece3d08f62d3271ec6471c67244c1db8e3c93ff39540028e3313fe0dfc1c78393162a2d3471cc91112261fe433a8b3d11ea2cb2556caf1155938ce72a80dd0c8e045c7328b4d0cce2cb471c8e3316a138e63238e65169a23fc71c4e6790d201ca71cc5f11c713996011801f1226243c1db87c9162a097c1ad8e579a3a280a72ac0050346008400f894d1cae0d5c72a811f13a62694579897d16723994731c05916120004580893312621c4438382ef1c61395671b8b290c8e395471fcb4104662c5471f83b71229395e0028e571cc539964b48b5093b72a9c4ed4e6393fe0e1458c4e6192662ca46d08afc93ff008400f811f13fe274a72bc0dd022e395c5a8896f1c662d3272bcd31165a17c4323894d1c7134c633386611a6139565a6866d12fa2ce271cce550c7d38de335866f1a632ce44c18b4c80fb2c7459880050346051c06e8b0b16060164584801d00022c0403e8e391c6e10744e88427083e2d44590815b13c2263c4dd807f0b3a044c4a289470e5a1d0459c80930cd6198417f8b29165a0fd46c0850d1a6139066b98a9c9c6f2c745988e570c8e0e2c5858b031c6e39045a88e331c3a2d34596866116721cb42988643035e35944a14e37871639045a88e1d165a198471b4e1d9c662d343238023003e37ec4878b390f9219ac59487fd10062d2458a896104be0c5c5048e1d090d39067308e4116993986323838b1cba2cb43328b291c1e255c5a48e5f8ffa243a707ce531262243c5a087fd1c1d39765818d6f0be2243c38086410b82394c4998e5b92ae25645a48b390ffa1bcc28a84bb0c39395e58e8e571661396644087c69caf0e2c23d8b4d129a044c4ba8b51167219845968d6f1cab1c044998e5395f22674515835a9ca3138c30e4e47944e391657a8a469c732cc403e8647163a001406e83591c72391c7224da58c8e3692727ce3f121d36964878e3f165219ac3328da49c9b26745714e479662051c7234e4b95da277a723c94d163a0e2c2368b03003a044c5a8847b169a25d459c866b0cc22ca45968d811ade143438081bd126611942348af31a620bf44d283f3148e0fdc2414e399c72391a724cae315ca292a723c6471c8b39046f98b4c9c871ffc71ece3d168139063238b0b003a199c336866f165a2ce459485f10de6187430f84e3124a24840c982db00e538fe5a088031c7b) (ReplayFast.packedGroup 6 0x148c08f8b191326373459c4993875a24443e481c1131e2c84012801f11f223dc5968b3d0d161fc43fc8b2916922d042ea84ff0a56297c53089a513362ac450f87c30452363a291c025003e27644cf8a651632244447c88f70f922cb459e868b0d0e1fc45948e63167111c623881d116721a1c6d14471804a008400f811f13a627544d2899b151629e458c88b107ee2494369860b165a1a1c3748b39166a1c0c358423f963a08fc23881d11672070458c80250046008400f8913121e37ac1d887c916522c542918263140a282c4cd89a114f2299c29585c90f161b4c3798d788a470c5c5a487f11b1508fe58e823f08e336c4592423f803e008408f89d9133e29945048b1d004a008c489890f1bd60ec43e48b29162a35dc293825f04c60c2c27f823e87932af458e83c9121611c44f0801f0042047c4e989a515e6148c1bb8b19067a22c41fc8b208a47253420e8d8314790f261e4847183a22782237c8e9106d0f2600f8021023e27644cf8a0913ae267455089d3134a2bcc4a68b1d07922c944b78981075a2d445a48915131e1c3459089330ed624bc52e84370baa21dc11f8e4f16510f2600f8021023e27644cf8a0913ae267455089d3134a2bcc4a68b1d00462c6445883f9164225cc4b1833d16922d4438689330ed624bc20e842d08de173443b8377047e389212cc16f0da1000659880010a1236b408ac37f122500065988dad00022cc402d80dd022a2c946d88b19163a09641ac8d85004a008c00f85f11bd61904489890f165213d41db87c9162a369c12f42599b622c747198e64822b037402d8b310002368c0118021003e17c46b786410e02170408a899f13b2288c08f81d1167237ec5a8825908e2363208ac90f0f9217c432084f5004a007c53285270229096627a890f1606396c48787c9004a007c6f58e608003037429180011216278420e896316a210942158b211c422c72000c9e1147a148c0d3841d129a2cc406e8b0900022c04212842b085a2c8458e80f3067a0ddc4e7837d16320ec44c98229162a26f412c83c900fd1d66445892e8a4727844a68b3100b603740128021003e1d6433d86750cfe2ce45968b2903a2047c4ea89d713b2266c4ce899f14f22a84532860b0daa2cd44b985f9169217543b585230e0213d43224759947a2cc402d80dd0eb22cb44a68abd004a008400f81d1023e274c4ea89a513362bcc53c860b0daa2cd42fc863f13771c0449947599662016c06e87591add218e25d85148eb31c044a68021003e24cc57989a513a6047c0e88abc80b7273402d425d82de0fd2089c86300e5016e089805b1699045e4d18a0c82272cc408b864701ba008c0108113164a097458c8db1163a26ec1ac8759140628144d2899b1562287c6d7835107ee23e447b8b2d167a17c43f88df70c822d045a48b5109ea281e43b87c69377191c06e811704ba38f4732425d8c8e25344b789811c6e34c45a88b4916522cb46c0850f1ade2d0427a870110ee24bc5798af9134a26745018ab504ba2c7471f87c51c9e1f5c48a83b7162909761d68dbf122a08a4727411396620374089825c880f2b94503425d84ba2ce4323810f160600746f58b290cca2cb42f88d6f0c821cac28a80170976188430e86f501a90976323866b022b37ac594411384ba2c745988117022a000c06e80011602101c0d380f3139e264c4de8113083a2c644a6864716122c04216842500fe2c842ce833d1b7a0ddc11483b1162a09641e4c9a515e60f24497888b16810f26380871b079218fa12cc0230042007c5018a1d04b211bc1a8440782262c646af8b1516822c644a6840713762ce26afc647076222a448a425d9662191c06e8b0b1606357c6d2841d06b210ac5a88947128a2d0439687410e7e2ce4049866b0cc2225c5948b2d1692360427a890f04ba200c58a4da5822e045432380dd1b922d446d28e1d16822cb4330866516722ca4487872d0ffa200c3218b49162a13d412e4dc9822e191c06e890f1bd2255c5a48e430ffa37226f4c1170c8e03746f986471c1e372672e8b290cca2cb26afcb31000603746af842b02250976011801f1c0e0c5c12e8d590f85357e089894d163226ec55ec975167126ee323866b0cc22ca459685f11ade1c044998af713362a3447b8b3d09ce187436986e90d622cd2203c94d1c2225fc5798b49134a0c5c5238486879317e459a4003800627f21aac4e70f61016643388e4800b219c7334003800a000c4e680e9163a037402c841d16320d5459283ad131e0dec590897707922444458839b157a2c544d28ab11abd0d5620e8147072e22c41fb83c916420cf41f74059800603a458e8005139a068c06e805906fe26ec5a8840706aa2c942268abd06f6269458c8ab1073624446af8b149b43368455c440780b225bc20349bb81ba068c002800301d22c744e6805906fe26ec55e89a515622c641cd8b1512221f2440187ff16822ca45a484ff1b6f21dc3df4d5f8f9208a44018b41165213fc3e14abd86fe297c58c839b162a24443e48025003e200c70c49bb937627864bb8b2493770d5402c42e790ee1f2c3e0407d89fe18a202cc0230042007c08f89d313ae27644d2899d133e2bcc5258a09157a2c6445883f700b22d4403e8b25075a1134253837b061208a4711891080b3007c010811f13a6269457989d7133a292c55e8b1905ce))) (q (q (ReplayFast.packedGroup 6 0x7444af876713bf277c4824f1392d235e2552caa715493c4600b816f1d0d3c3e475856d1a420fac3684f0d810a020c4504f0b83a23aa478387669e1325bc05180a1089a0eb42564f0793362a72782c23306bd26964d28ea5010a02043748f038de61d12780c08116b2049405781069dff24bc77ec8b71df72bcc77bcaf5159926964d28ef69df30ecc0a14ef79d4a021404086e90de61d22753c8730f7d3a864ad85d50cd21d8a513c1470d61267e4cf883f15a639ea4d2cea717ae1cb47528bc70be21c043698ef117b6258c33a8913121e269477349a193422a924d2c7c906fe258c3fb87f9179e2edc5d285d517523a845d983ad07722eb45d082330cd6010c51389a513a6280c52f825f0a520d3c27a811b01ba1902750c5d506fe258c4b083171d422b3456989a5133e2a8c3b1866b17420ecc5d68233144d3a864b188c1117e20fc43888731d422f4a513ca2715620d6c3e08ef5883a21c44a24eed8142027c1bf838d074a2eb45d080fd0cee050a753c0a5014625947768ea69de72f6c778c8f317513bbe07e8d5e9ddb21845e58e7712ca3a9433a890f0fe23b9a775cebd11d93ba655b899f145a0d6a773ce3917953a9e4728ba91d4e1fc447b8bca9dcb1a0c5d04ee3905e0fd2770c0a50146238c48c88de933b2ad44ce8af9125d3b7e45188349dbb19fc48a4edb8cc23b660e887669daf2e9476ac2330f813b4e32e8ed18baa1d8a767c9570856394c4fe4ecd95f228ae5728a2a9d972be4764cae515693b1e4788bba9aff35fc5e54ec590ee2f3a761c0fd0285268673d89a115ad3b060318b0f03f6088275fca87154e28ba75ec015002e1e5a75dc8e510c22f3c3e68bca9d7323bc5e549df93be2b8a75bc21506a13ad618b82609d6713d42a24eb191f22eea757c3ad17653ab64cd8ade9d5702f40b94ea981d218aa753c8f317b53a965dd8ea391f22ea2750c0850106018c4a289431246248475083db055208141038e2110693a860428065107220dc35d84cb0add3a7e18b88b89d3b21c43df4e9b90ea24ba74cc60102e128264ac8a089d2f1ba43644e9587c205c2749c3b106f13a461fb89269d1f21cc5e74e8d8f923a045e74e8b8dca2492744c1d100b53a1e2b886d09bff10946ff4e8592ca248a741c965124139ae3438e6a94a32bfc24189a393462942740c4ff1cff22043df4e7d8baa22da73dc9610baa230273cc8810f8139de4778bda89a7134c27b85269ceb1c043644e7381d239c620f835c9cdf1b4c26786229cdb08cc3e14e6b91ea2eea734ca2715ea274a733c963124139960e580c902312636577898c9cc7073c694cd2900fd398616082bb09113976074835e9cb713fc2ea8e558f82393e00185209c8713fc2ea8e3f916e2b3468ccaf51a3128364408a0c9c7b072421484869c7323dc5d44e3783a21daa719c3f9090538c611487c0935b26b402f498b8e021c1c4c54e25888e12aa4c5c6c9178526264c589889c4701f45e74e2191da13246fd86bf1241387e14682910d621ab40a881590aaa154468f4a6b95da29aa70ec4bd0b1213c270cc5f30d9538464bd8e0f14fa219c4ca4e0f924a248c37e80049c1302dc0834a7d883229f2703ce071c071bdc7014e079556248449186f914f937ee6ab856e9bef250c4a384511ac937ce2ca84ea9bd316542784d859b0a37a460487e3191537a63f687e11825373665687cb195d37266e48c1918121f5460a4dc99b921fb43ee8cde9b9332443eb8c8c9b7f00ec01f864516f936f664a87e719b536166c28cd69b4b3684435886d1b4936be5eb895517bd36b659587dd1685369e6d0886910ce369669a80731b4710644924da19242248c20b8d349b1f0e6c021811e9b1b32dc33a8ca69b0b32443f38c189af735ec64687e7182935ee3e787d1181134d63778d349af311344a34d7791ce18826afc6771c1134c60c885991ccd2ce6121837894cb2b545324b3589ce1892584c4351b05299e16b8072941b10ac4984999969a26645338a0c960336843df4a0d86fe00045888a0d12252af6114837894f3269453f862894cf26645a68a67163223dc59e87f912ee2c541ca8b2494cf0dfc0008b11122a28363478da293332d340008b111632283447c88f7165a2cf43478999122529766ac87c093330004588868f01ba0ecc1dd8b1d162a299c598890f0f921fdc4cc8b291682280c27f8a5c94cf17c448786410f92266427a8b41140629761198a23934a2ac43e14a1f911e358a4ccc023003e1f244cc4a0d969a2c640008b11129a23e447b8b2d167a1a3c4b9896312ea25dc5a48b5116722c9450f8b310e1a28345118914947b1ec448c861c94471fdc3fc8b29162a2d0432884ff132618a44cd8a02941b25341d983bb163a2c545068a08943f2c940008b110d1e03745858b03003a35bc50f89150fee1fe40288143028206340d881ea943f03746b7870100022c441d983bb163a2c544fe8a0d95e6269450189931681282638689fd885624ca4f0c70d1b06273e6c38628939b2b94541499b95ea29fa4cccd7b04bd264e011801f0fae22a618b82628a4708a43e245098fa611c627f87be87931e344764001800227f211fc07f1332270a000c00106fe142458c839b162a22a4488405b8baa1daa001cab115ea297a000c01f0042016c06e800101d22c7400180e7079208fc2388b25075a) (ReplayFast.packedGroup 6 0x250c6df8d51112e024c22f81b91e9912364b5853111ee3e340088013160e2e243f888611222243c4908e850cea19ec0cb8df3091a104c37f8f970b22088413688e49f1b3e647c2896b04aa3e644b585311f0a35447c6848d0cea3e4c74249ff807a27fa7cdc89708b225127ccc73f1a993e56194889711c53e364b58531091a3a144308f851f123dce2f88e0f1c1700a401686208a6319fc72f448d891a225c44a888f1f0a25ac3138f730a621cdc2fc86ed128e36fc04981b503721b4432284c30ae114c67b9891f032e25ac7c2848d112a225c7c6807100d20b5c29880131c162e243f88f97121e18546f9453181261d044a381af037214c46b786fe9c1700ec01f8e0a9f1b3dcc0cb848d112e22547c2841b1f2a1d040498b071c223e327cbc7f10f713e564b58f85112a225c4a3848b08a2244c48880930cea1fc45bc88f517113dce7c2848d11fa3a0c4308f729f2721847c44f8f924223940cb8f8b85a6106a246cf8512d6250c4a2872d0e7e1d042468f8b1222243c33a86830cfe3e3c1d8846105ee3e4646e88e310ce179a7c7c3bd08ba024c7c6c8f916f13e2e4b58f85128a250c39f8741091a1cb43f887fd11a23e2c22e8093007600fc5c48e0b91ea382c5bc4f8b88c20bdc470891f1ef23e1c7c4c8f911ee32727c3c5f10cea187a468c8d10bce1644490448d889e105c20c848d01262c1c0028073124216444704f859e6a3b9a7c1c45f0e82251a7c0cb9901253d367a6864489931b2c36684c90ae13dfe0c486ce93732bb44dc4f7d897a15c27bdccc30d16321a7bcc029032600127b9c96510e23a0c49288c310ce3de447c88f719b22cfc6698f73193a243c488800514fa1a3c34586870c8e0dfc20a818918ee2fd46458cc718c213fc7bd86291e4a2a1c3ee8aa7182628bc1d88e7318913dee38087031c3232ea7bccc37185e23d47ba8c271d06230c4928871121e191c3458687163630c46178c25185a001427f87cf03123c9438087031c3230aa7bace83124a309c61485f11eea00147bbc029005a188a7bac5f10326187c33a8c369ee732b466c89651d06230c48786751ee330bc47c8c9c9edf115c1be4f6d9ea218a27b5c96312853da64b5890e9ecf0c5c4604f4f979e1f243ea8f4f176d2a0e3458a8294f72b9453d4f65867a23b2557cae5155d275e57289d69e473c8c57d4f6393861ba47524f6192de244a531cae514c528c65298a309ebf005c05a8e869ebb20cc1fa4f5b817605c27acc8571e1d371e5878b591b8d3d5e0218ba49eab0ed42524f53816a0fba7a8cd4515093d3e052809f16b202142a5854d09b2146a7a6c515002e00647a5c4c71e930d1c4764f479e7a29327a2ce1f1035270e4e18ee69e871f2c6db8ecb12653b463288ed09daf39344824eaf883a0dd2756c66f12092a0e3fb8a829c431e8c4764da99d5a24124e1c9c31de52ade77e8e9a9507029404f8da89387270c55b8bc3134a02940508f3517ae38845e98a830f921fdc3fc8bb7179e2e944398f37178e17547a1891312862f5c3fb8bb70baa1fe45d28bcf0f922f7c6d78707125e2be457d8ae515aa2ad45698ed7117e2eb418b8eae9e8725344b1897717be2ecc383892f062e3d0657d8f3f917e3cf656a8ad29e6f25d43c44a83938638845e98f3517ae2adc5e189a500c20194369890f129a258c48c897517be2f1c37f8707150618442738b59010a2f3c431863d1d363cdc5df4a83921e25d45e389631e6a029404f8b59010a1ec42a688e70f1e2edc28a863d177e19445414f3b8faa11c276bc7c90ff23b5a79bcaf9099e139c5728bb714c63cce3ea8f0d8ca23b8627f85d50a4138860318b0f010a019442b878d106a15bc00c84bd1a6d270e55b89a5010602144e18f2f1de22f6c7708f0d1146018c030808512c6248c48989470916106c1ed83d91c4220ea770c083010a3b82797c083010a3cba4e1c871156e2f0c4d280a50142018403286d310c23ccc407888f0f1a2f7c5e78f3517b63cdc5e386ff138619a45db8f398fe60d5279bc9790f113cd643080a5014625cc571c7f111c9270e3838b550146027c04a8951125e2be457b8af315ca2bc457a8ab515c62a3454e87630ece3cd4482837f0f821efc35686b10452168425b8579033a15645388a45138601fc1188ba50fea0a0a79ac7c90fb21ec42738bb69e67218405280a301060214452896511ca1fc47794f318be218f2797c78d114135fe2128930956f35fc5ed8ab70d0e3a92796c87709fe3cae4e7892e9e5303a41c58ea908563c8675f835c9dc3215c4504d7f9afe2ada75dcebb0fa62f5a746c35d1a960d6a4dec9bd00fd388e1cf8ba89aff23c43798bba956f2f0c03080650dfe2f1c32389a50da63bc45ed868b0cea2edc5df87031afe2a0c4b98bdf0c8e02940518bcf09fe18a45428a8715aa2a9c55b8afd1c463b8447088511d1a2f4a711c97317be029405180a10106021443888a5125e24e44288959083a23945d9890d09592a0e3818bd71b5e17543b18aa115ca2a0c7114d7f8cea2efc3458bb70c8e258c4a188711afe2f5c7908bcf1e4f13fc792c629150a3c8e56a8ab70f7d3c863458bb71e3f1f545e74d7f90e202940518bcf09fe18a45428ad5156e1efc3e487cf1afd3c764308e849d77029405187c91d753c6e4e887669e3310d44998ecd06b93c5e550876c9e2b)) (q (ReplayFast.packedGroup 6 0x1fa529ca9b14dd26ce56589b2932f2b2c4cb4a3b959629624c8cadd132127de56e89f693572b744d54a3595de29b2507caef141d27e657689f893972bb44e544b995ca12e2056cae50159060e5788182942b2bc454649ed95e228d24dbcaf5136d27ae57a8a8a858f294c16341a994a606a24e0ca53138126fe52989be93d3294c51d49dd94a627724e3caa7138d279e5538a9293932a9c54345b195aa16c247dcadb11f516c653985b0938f29d42d844b994aa12e2163ca15058d06a64f681a8938b27ac0d4418393ce060a4e0c9e9030502b64e380ac937f272405649b7938a02b203fc9c100fd26ce4df807e80bf26dc02f49b19362017a4cbc9b300bd001e4cb8006932326440034d6b8f2a35aa6a5c0331a95344601a8d109a63028469840bd817602f27afc6011ebd3c463008f109bef00fc6fb4da792f6369a67fc8fd19fd405e3c690169ccb0e5c7324a0d92a62832284c8730a113fde1dd8ff69fc30eec7f0431d81360c7218dc09b06350c7e04d831e83a702640e941d58132075218cc09b0631085e011821681e700cc07940f1806603c211ec035047908ee01a823a808f007c0234045803e01122ebc09d0bad012600f80489dbb1fdc76e4fed85963fb27fcc9771ff1409e0519026891b02942464863807e218a6f9c02d1be537a60168de89c1300ec70445ed814a17b228dc03f0a35144e01f85128a2f00fc28b4519807e146228ac03f0a2913be01684ee80a300e402845ef814a17ba2f3c0a50bcd17ae05285ea8bd302942f440d58052035206bc02901ad036601480d8866b028c19a433381460cca19cc0a306710cee051833a83cf02840f341ed814207b2026c039009907be05081ee809f00e402741e9814207a26b2c03f1ac9041e01d8106821300ec084410b8076042a126c03d0499043601d810c89d700b427540db8052036a19bc0a3066d089e015822683d702840f5424b807a092a127c03d049d092601e824889e300b427844ed805a13b2279c02d09e508960158224844700ac1114221805608827e5c0a11f953fbe0148fee9efb16247be4e1d805a3872814c7f91229409e1648336a04b07441cb8482a047012c0a14ffd8ad61b227f5cefb12611de67fe877906623fac5dd8b2f1fff104469884ae9ff715ac41a4ff383be12ba7dec5c50b6e238a579c8dd0b7223923bccfeb1ffe111c6538bbb165e328c579894f12aa329464d83b70ef12bce64f8ca31f7a3fac1db8af31fe6320a579cfeb076e3f1c64e8fff17762cbc5798c9b0ef310447fc8913124a3dd43bc82d5095d2bce7fd87cb088e329c43b85d5116e2b3457a8af3088e329c20e8930a0430e1469d501f93a21daa561cad5158540760258144a0370edc7e34a2195ca288255fcaf1157d40660c284a8a02f216441a85890f6140560db83eea027178c3c34d31924634c4492485390a621540395011907e22e2807c29f07d926e64dc807ea01b0b3c155500b8b921daa26bc5290a5612cc26b50098e2624ca7ffcfff1f7926d602f8a9b1369401e38b8628a00b23ac1f750038ed62b4e5698ad515454006074838506be3afc3174fff876e25dc5978bbb0822248c49284a709520b542cc819100e53ff61db8fbc931b263400349af8632017c4d78a1888df11bc1f64ffb907e3fe620889229fef200c7fac697122d3fce40189109fe321046504fef8162061c06c4fed83f208927f5c9771f793fa627a854a9fcf08040ff83ec9fcb0aac1f64fe39df622e27f0c04b0d2e050a7efc6d30ecd3f760748bec9fb7361c7544fd9846e1f027ebc881125d3f5615383ec9fa70c247e8c22905053d4e1a28f529f9f1cdc4a54fcd8bf223b27e5c1ab030a07a27decfbd19493f263ff89109f8f1fe44884fc59f12309a77bc8b715633bdc5584fc390063b7255acaf910ee1f2c55a4fc1900624527dfc56909993ef64798c269f7713943d84fb987ea0fb40c48d2e9f6f01fc4dc89a69dd7215c41b411390ca044a05ec0bd1dd53ed643b8c9e956b2b9455a87c09f671f8c74f4fb1886a0f4a7d7cd1312623eb62128c3c9f5701bc036886e9f5317cc37489251c323c8636482db0312355c0394e4581d23c847d14465837206f46b7446388ca02342314a7f8716074475484831c8a29fa7d3c72112653e9677e8d129f4703a432c862c9f433c8c4984f9f956a2b947cccaf912613e4e08d811903a230440218c889d570cf447683ed07e611547554f918dfa1bec0394f758dee1be4039426f84e209bc2a64f73894212441ba4f4d80de01c420d4d51837a119a684c02d0f6912362c985e684ab12345b2825491a30e2420f835a84ab3e647c2896b04aa25ac7c285311f321234684889705ee250c3968f911aa2342417b889712d63e144a1872d1f3214c47c888d111c2123447e862711ea3dd448f8f73165e3d327b9c6751ee53d3600281971c1e309a6a8c7f1185d34267c28f99083a12344b5853101261d04228845f0372250c4388d510bf6145432186831f2634247cf87c90fe231dc6248cd317ea3d346094f9f92d6123468483bd1221342647387ff163630bc68488611f3b086c3d94f939f323e1404981b90e8235bc2468f8d91ea309a7a6c3a1046635226a8c96b0e8206e422f8f851f3235442988f4c9dd323d464f4dbf84663ba43df448d9f3225ac2988f850c4e123439b85f9128e) (ReplayFast.packedGroup 6 0x2f8a89fc4f50a4144f61198c1ea1e743cc1ad513b8e1a18aa89ccccd10ea332a079c0ab01e544de3c687b2a26b07fc1544dfd94522bdc1ae893301ba37f2899d1251a2e3682898c697224d44be640841f18a544b634190a0a25731f443b8c78a2532cfc42b8861168e21d45a551278fee243a892c6ef1b4543fe1dc90fea24719fc2a651218fe2244288fc795053a20da88ec3f90392120a88dc013001e00f288cc81b0afa208288bc78d10b61eda88ac0430a55444e42385d3116d442e20c8a7d1aae165c367910b0c45444602f8a990dc13c8649289211e421b2a7d4cd1712453dfe374892512420b6c2f98f771f523dfc42b886b00e606240c986cf0c46443e2de8f7ca21b44041e94f7f8dd2249449082db0be63ddc7d48f7f032601cc6ab86cf221702c48254f7f85b617cc3748f770c3e188c345859709da01cc25e8f7ea2131f6c61851079246441616b8220a20721d4689510193d22bfa87fc683122543f66648877199943ee36f86dd1a4d43e643b8d12a1c31b7487050f78baa19ac3b150f58e0203746b750f3846630c2878c5d510ea22da877c675121d43b65e68b8b1a5143ae2f8867721d303f431f50e7846208b468750e58cee1872871c6d721c3173c3b150df8f6a1ec416c8220a1bb218446d50db862e120286cc0fd06ed435e18b8b64a1a3215c8688f91124143561198e78a1a733942ea8c8ea1a321b43c6892305ae0b343db8837107613842df8dfaa19f1fc485a85d519bd43365528762a19728dc54790c99c3e0f42863c78d10ae248449187b10b2a43160cb86fea1873c1c76850c1a182326c3258c88a18319243288c82a17f361c49750bd9b06409485dc9a315fd42e621a8d38a16f0c5c1ca8480a16b1fdc64650b38772245a858c43506b942be6478b2b176e425a856c5f509c21332855ccd51102334a21bc439086e34a2854c8e906ed429e4408ce0a14b24bc4408caea1471a3c850c3b31225427e4408c30a13b056468f508d8d1e423284dc5d50a51426604e80990ed5425e84486fd0df6345c84aca7d1245424e6638cad0e0632ea5e1cbc30026003c0088a6ca1230c5c5ae508f800e296a846c3b912253d164f58d671e893836706815aa1170ecc48850899242249420c8d16a10f355c26685970b2a2482842c1d3132e27ca841cc2b0e0630a2706ce0d1a19420684083a307323002840cc07073a308a83fd07f07220e7460f507f98020e1c601507ba0f641f465c8717195541f6383870d195141ee6688cb70e06331283cc299107141de39f8741002541d62db85c10a9541ce82e84c70c813ee61538fb8a0e3174c2e68d28a0df03a4317506da0da300c1d38be4a0db0e4c1c88be0a0d706dc0b95069836207a2833c11300e613a43db506585fe0c0c1045063854e214c41b5061812216f45b4c83d16d20aa282fc08701161d1282ec03f0076190282dc5b70bd9416632c8ea8a0af07443b4505597f63d9c5f050538b82146a823cfad208d4146212843518793eb649990451f59413e8228c4f1d363132826c8731031412e0db8170a0930214040874aa08f31544fe8c3a9a1300ac6845045886a24ca821c5d5008614a2736cc1d19c639b462950418b8a1d2481fc08d114540f62e288a30e8f02343a547438e8e023c3a1503b8116021c3a550399196233c41a50378bea1e4c476503583760422819d033206a19a43378bf2a06b32243368beaa067333c5fe866b1925376627185449b6f37646db503183760432692cd251995014604f8050a05f40b4601838b17c140b61d0838917c940ae004800b068d409e5f880e9188937666ec8cab0cb62fca7ffc019040a15bc41e4fed8f261e5400d4e2d8c42065430e4e0782060dda6ecc6530cda2fba6dbcccf196a19545fe4b9d985a30a43298c3697330d1c01d803d06f52e56037817097231edc5b0c1f916c12e365f183b3183d2e263e58c14970b31241d98bf4970317cc2b685650d7613b430e4b7d883e0e242404b79987e0cfc1a08a9296eb15b42664b718d162db63fb891496d320d4167883c96cb07441d0848896c30b2c1104b5d883e0e24119835b1c8e12025acc3890466098402386551d512d5e4bd8ffe966f25f47034b078fa63762581c7cb1b6d006e5a5801a95db2ccc5764ae5965e2b9256ecb2715b92b6e58f8ada95ab2cec56a4acb969e2b2a553cb53154d2a6e5a38a9a95272cac5494a8d96362a32545cb1315152a1e5a18a8694eb2cfc53a4a73962e29ca537cb2314dd29b659b8a6c95eb11047164093961e024a52ccb0f14b129565868a548073009c01c402f960a00ba522c01d14892bc60158fec95df0bcc8134051804e0142026c0270099013e013804e808f025c0234045812e0112024c0970091011e0188046808b00c4022404980620122049cb070125004e009809280230044049400f801e024a00dcb9500352bb65be801a95cb2de400d4add96e2006a56dcb6900352b565c2801a95972e6400d4aa7973a006a54dcb9100352a4e5ba801a951b2d9400d4a8b96ba006a543cb8d003529d65c4801a94e72d8400d4a6f96da006a536cb81003529665ac801a94ab2d5c00d40898112006a043c087003500fe01f801a807b00f400d40398072006a017c02f00352916581801a8117022c00d403b8076006a02fca4500bd001e522800694272914509407f9536)))) (q (q (q (ReplayFast.packedGroup 6 0x29cc6d68f24960b2ccc006800900163ddc23c8963003a25142e287450dd24a3c597401d96663ddc004800b001a11e459d929b037a4a64543801d01261174815401d964e250420e8b230da623ac4748b0d160a019c006800b003a01ac004873b20c229b437f8b471c161a2c546864716560fe403e89cd219511e694e8b2312c6251c94c8b271ed60c1420e8b3b25361b4c4758b0d160a019c006800b003a01ac0048a8719e229b437f8e0b0d16191c3478b2b151613fc03e81d1139a2a8494087671696223c44a8b470126432c22f84791c8a2c7a94ec963128e4a645938f6b060a107443888e900d200b4006800b00d60024015833d08b60f645468b1f0126248c1c0889511322a1c43787b50fee1fe43e48b2b14e613fc6df529b91d6003400580090e021c343818b5314da258c7b58947060a33c422d83e72536024a678cf6b12c6251c18288eb161e01a4033806b2056117c0498cf1253716fc3685299888e11348155297836a1b4294ac8eb03d606ac94286caa2531f24006800b001244a47938a86a52716f43674f7791d63ddc948cb2f001a002c004928f91f22a32946c8eb0cea382a945c0e906ba28bc4e48ea8a3cf479c24152898a2a1912943c1af128d4a160d881eaa50723d459f528192c23b42904c6712411216e42d885900e549fe316927d9ea21f0a93dc4ff0fba010c3e19279800614a293bc23301d213fc3ee80431f462a145448de513ba28c4130811d08e60d82262c4c50b6a146a93ac5050a0e343a939c8f9194d299e49189210f66065c5335271882610547c880730b2e2482937cf7f0dd224944908413082a165c039526d91ee23e466d84e7194d49ae0b386cea4d317942a552678976146a932c3ef059a0fd2931c2e903ea0a4a930c3170fd622fa916c35d24ae10a44dc449f8de6248449282db245a01cc2c987810f16127c92fc1b103cd48b60c781932459497622b83eca4b72f1c008800f15a949660d98106a4af0d74176835e89ef13dc31651639302458a6f8c61f0c42065c6f852558ff6494e0258548a4a31eac3d6859a96d323a45b4524f89c6477a926c6f30f01492e00880130075492627391530c4a23ac09a812306ed491e3ee8ce0a48b19042e08862a48719bc32c8cb4a483170c431523f8d0e36c291ec09d012e14ac5da523b8de61bdc37289c3165e29f463752398e2e32b291bc0af01a948d64bc89249e5721f427d8f2aa467260c846523193ba2a22917c9831b6148b64ba86f30c4a1e2c3c285b70b1e243c29d85e8a45710946ee522985b6106a913c52d097613b2912c4711655488e37c8924a4431e143c585b70bd1480e1ca9202a43f3b24238521d925e3a6c43b8cdca437260c903c691224d422684486f9240d48662e48788a42f00c401a8b87042a097a90ac09d013622fa909c0a1014a3d8c3c3521190fe24c2555c86b155548363c68857005600b43db5205a41a4812907c029005a2cbc3798624a41b028405289a50f15482e37992098be2187a903d0891f52105c7ba5205814202943c45203884a3774900d0bb126547fe1ce839518fd37761fc90da8cf319e46ee51fd8be2454a8fdc6850dc617cc8a95191867e46428fcc3a103a2121a8fbc435160d47d611687c0a3e712f48f8c58909d947be8c78622a3db451c4975173884a45ca6bbc68b0fee139c6bb87b4a3d713fc29051e9935626c28f3c9a3155147368e68520a3cb051c36851e38ba6160c45b51e189ce477e2f886730c39477633b861ea3b70b9413051d98be61ba430f49b38be61ba48a941d5936607528ebc69716d947562c486cea3a71ecc3db87f709d5455e8ab8c989e4717c42f9907a8eb3222c27e8f230eb147462738620a39f27343185071813a41c28e6c99b14bd43b65a090eca39705040a1818d03d5472634189149df303f43418ef8a38f0d0419f8adca38b27ac54e51c3884a42de1fc90b6a383109449951bf8b6a17aa8dec5d5222946ee82586cea3731a2c8a951b79f0e463c70c49f393e61b228dac84f0f6146ce3db91b196c220ea8d7c601235b0d04476443988720f4a8d5c4f51ddd466e36c919aa35310948d3c3f92049469632891a38baa3b440c0876a8ba3174442188b6a3430cfc8cfc79511d946761198cc8a337054435851998d6215ec35b5197942a1ada8cac0430a4d464e8c786ce93e706dc36741d383a626ce4d989f28aff1dac2bf8766a323091c1ba518f830e02c406a518d830e188a8c5c3d3231327b4524518790ee32f284dc0370062426c5b9518590ae249a87dd0fb1a19460e26185bb0a29460642b87b6a2ff094c3e2517d808a14a28bdc5cb09f614a28bcc1b10e9545de3469152a2eb161c2f3517383a2120a5d4cba9001e004c0088a8ca2e317c4310516f89fe338a8b6c1a7034204728b5c7dd19c545a60088a72a2cf0044565515d98a245745fe516593da0f4a8afc67722bd458e3f88dbaa14f429c67349f193e234340e991618b961daa8afc0fd06ee357c1bd833f0682187425d803ca2bb1c0438690eb1969456e33a868f17dd4566010801f0002046a8abcc4117da453c64b515589ce1ee28a9c4e70c39347e1068d1ea2a302ac315514f8bf21a0c874514d8e3e273c3ac510b8dd2248449285f322163c828a5cc3310ea30d28a4c0cb023d451e61a914590ee30c28a1c925124621b469a514183a2) (ReplayFast.packedGroup 6 0x2b9296dc2a507e947a68f48044a54319dc95049f793ee085a96cc3ef14dd4b5e1828468a5ab0a9422c83f4a5930aac1f94d1f870210a4077835c8423084468f4b3f9c92120a23ccb3f08f138ce1c0841f1c654b1643a8930967f01a45898605167d483e380894280d30034005800900d24aca8b0c70b22c101a6006800b001201a49625129a57a11e2678c9db149d01a60498b27162e2cec0e88b1f070200740348067001a002c00486270caa03a447c8ae5259229b43818f290c562d4c54489cd12c628c4550835d083a107c4a3894514de1714835874507ea0234155888f104a006c49089611fbd2c8e489890f0ff20ef2049c00d001600249618b4f151a2c5c59180090016003420892c3169e25dc49286d3151a024c5a98b1f005a00a459d912919e22a2c23c86210be22ccc32a920ea2532cec0058009001a2a348948aed0cea11e2894c647082225dc49286d3001600240068a8d241e2c4c1dc868f0d2e2cbc8948b2aa41f1c3400e800d001600241c280e911f22b949648a6d0c562a045448a3106ba285490752d3823639a41af52d18466400627f9000a59f26043fe8916a59b221c4dc52cb85f60aaa21dc43b01ca0d72964c02d00524b1e37492c18be6188a94dc7071266483e358841d028e0fba51fc997147d2c8e006800b00122c8c9604b3f801200340058ae50d12483a591c009001600340498b53163e2a3459f8b3b25360e1459192c595da23e457292bd8cea4a862f88e0aa5370024005800d151a25dc5898cf125171a3c23c51299246244438688f522512c8e59184350e1a4a2a678c029004e00241dc90ff028a05040ec810c967f002c004800d151a2c5e47c8b0f801a002c0048ae50d0e483a24bca3106bd024e5878969128a4a6c0048b0f19e240c458f809325422d3c005800d151a0e145898b3f257a2c5c1bf80270056113c127849704f5024e58f8b0f253633c40049031001a002c04992c1a5862b2a049ccf1166625a4380806700d6251420e844f08a2024c39d873116764a2c589908d167e1bfc2478924a51719549454cf192d233c294dcb0f001a002c0048a8d1ed64aca91dc3b91ae1489603e8a869e0703bc3154b0f961e2c6a5a1cd1d06bd2c3e58f800d001600245878b432565352627f8fa296871144006800b001225bc4a387010e661d040dd81b116762ccc59f8a8b0caa3aa45428a891a8a28c40748871004e0034005800900562a341c2835f04522d0c58b83b705022a1c3e4880324492cfe0148027077204ea587cb1f1a92024417f844f167e0034004800b003a2c3c016802912d24a6c473894724761e7c9608a8d11e623e45a78ae521de188c7bf8f02a4770034004800b08da007458792c3169e4b044918921151a23e4572923b1c163dfc33a8744a5870034005800925454a6e006800900162a1c4b48871003a00b4006800b001200ac47687b5151a1f244798b4f203629cc11992bd0f8223e455d8ae5146217c4846835f166603a45454d49963e024c44a85c50b8616e459f800d0016002400d8a87253625a46a48a8ca53700b4013800d001600243e487d525353526006800900162a1c4a38871001a002c004841d1a922c5c80d92b29a9308cc95e8d48a583111c95fc41107d94af61c18b1a967f2cfc47b8b1aa23b108c88e52bb8e063b4295cc48702fe120295bc96712854ad641f8e90a56723cc56552b1876a41a2957c3df05514ab64b489229e571c7c79552ab8e4e251a954c70325014a9e122844906f50076004800d00160074952cacb254723cc54652a1870e2c6a94fc8f115954a7656d8425067a29ba94dc54715252d0e1198b42a53306f40db83f0a5231cc46a65287a50a4a1c0f5401d803a2c6a946c069004e00ac140828505ea0cda7bbc6831c8b0eec4894d09862e096a00ec01d251a11e2678c9450e821cfc2278092960b0c5c5be452389fe3a9a00ecf77003a1bcc948401d91d623a4016802900563ddc582801d1226188448c8e45165d0076599801d16a6342459d8b2f0c8e4a6c474852319e14a0e03e8f071da534263238b05003a2d4c5998b3b0012002c006929b1eee1b4c374868b14da2cac54384ff00fa2a0454289cd142a35145508af90d5a153c9418955169634244a689109a1323a4006800b00121f247928e7f10e23422941c8e9001a002c0048ed1125e2d2c43888811a132a6c4288834960b2ccc00e8b530012002c0068f7711d623a45828e0b121a34248dfcb3f205723dc5464b0591d200b40158b2f160a2464722c7b7250536b6016802700d62c362a491bf0a992c1659788e9160a24345864cf191d22c366849282960b2cec5978649253623a44878523a5060034035802b0f32474c3fb912916550076004800b001a2a3423c852306fe2ccc00e833d163e0024005800d12c62cec94d88eb11d2382c345868f0c8e24345958a8b1a1203a47548b3f151228c41ae841d128a21c454384ff0f9e3c92291cb33003a0cf458f800900160034546896316764a6c48889130f92191c54392910d161a3c5958a8b09fe01f41c280e9151228c41ae841d128a21c4792447991f22cba00ec009001600344b1801d128a21c45998f7708f22cec94d88eb00ce01ac5438b050e7a06ec37f8e0b0d1640ac3238b2b00fa2a146a284ff161a24441bd87c90a452c3659584ff0c8e003400580090762)) (q (ReplayFast.packedGroup 6 0x44826aac00906ca1bf404386f314b21bec76881eb15ba2b54045802f0bd61ba453686d3003600ec01f80390e06355454992d90d16152c4018a73062e04f454581d10caa0e843b38aa9134612248fc83f71f1e248c4b18aa69da300244bb90949aab0d943748a6d0de62b5438186d3005e006c3288ed1154227349124365801200bc00d88eb007600fc4908927129a0d9456e8d5514da4a944b18975154e4a7456a802d1f1e1914383893515da2be44e692e51526194491252e591d646e4815d02b14e94b8e2c4856ea55f0b3495752e185a60cda6aac9211aaa25d49524d558012021c4938d5512420d94017929d12c64a9294ec00911d6021c04589870e96448633a905c86cb002424884a108222e62017c02f06ca24826aac8eb0d963554864c18902e13e3e215929c805f002452c802f1c1e0d964b992a4805f002404586fb0dd215bc5368a591f221b4c96f8ad51c222b7447588e9010e00ec01f802f14aa29141fb8413059a29bc41d8a9b06ca2a9c3a489590e0e10943228aed1b062bdc4f68a1521910d96004808b0df61ba452c8f9108260d1c546891d0da64b7c56a8e1115ba23ac01d803f06ca0954322905d1abe360456587010c8e2a2c2f383991e2a1f247c743658012417c593836511e623dc565912114e94b7e37992dd92f2248296cc1950dfe186c30b8544a5870b2c154529fa53e2b9295ecae511ea29d20f4c19103d14ace0c58172a54323c4572528d8baa3e92945c70d0c923ca291fc8ef14e942260049088a41b1c343b151bf92ce2482844c97d211146062728546a2530ea41bd503181d204627c9c7fd1e6f1a44487406b80d60dda705c7ff122d37764c1923e9b5b25944a24d8f836604225a9c7171d352d3e4638786803b1c0c314400d81ce1c64315400b8622084c12d400980120034005801d237d2d2e082837c968f0b7c1244abd81ba2af259dc7170c552cce0e88118965f07246944b2b8e2e24ca593c965128d2c5e381862a961f25bc4884a0b8d9212b62e2883480cf0bdc19b402d90ee2a1a015c94b1196251a013c3ab01fa263a00ec00d001600249528067004e00340058009151a00ac00d801d075a00b200ec00d00160024015801b241a2a34033801d005b2c9c4b08a0a803b003400580090036009c4a6801d162e2cec4aa8b531e2611344a2837506061714450402b805a00ac2564067805a00ac9618b4f00ce2d2c256c8611f2d019e006800900164b0c5a78a87241a2d1c016802b114e21cc03387b9107e2c3c4888977164e4a342568a72961f00ac01680670f7220fc9068b47001a002400592c3169e2a1c439802707620eb45398b27095b1f5c18b84ad1171019e9618b4f241a2d1c006800900162a1c4398a8d004e1f243fc87f714e62cac03383ad164e0c5c25688bf0baa282e58b8b3a80cf002c9618b4f00ce1fe403587f7165600340048a730f9248345a38a8710e6009c00e837903722c3c59d85d5141625dc5938317095a22fa505c0dd1226191c5058683166613fc7538b1f9ea218b2505c1b9001a002c0048a0b15192c3e4ba89130cf61a5408444ad801600240068a8d072a019c20e920d168e2a1c4398027159a2b646ea89a31bba29bc22b893116a501ae180824880cf019c59388a7241a2d1c9618b4f004e00b4006800b001200ac543887300d61ee43da883f11ce12b458783b125192c3e114800d0012002c543887314e6092418b87d7060622e45688ec91cf2346c5a944ad914e002c004800d151a009c00e837506fa0dfc1d983b101ba2a2c53983170fae22e456889d7095a243c7058975165e2cec6d68661019a3e4a256c00d0016002432384ad00862a4c348868b16762cbc0e880cd023112b608d811d019a07445878b3a80d748345a3800d0012002c5438067114e4b0c5a78a8d004e007403587c90ff21fdc5398b2b095a09241ba837d121a0ecc5458043163e023c0dd8105035a17a479b8b331676195427f85d524f23a9a58fc009141512b6593800b001200345468b2b0f92009c00e808d095a0dd41be83b3141744a408444ad801600240068a8d072a0c5c01382290606282c25683b31516010c1308a031ae639e44a28b52895b009c00e84ad06ed282e439897512c62cec5a985d51cf22ac445f44ad81ba244c32384ad166613fc93f44ad8c8e002c004800d151a0e54013912d257a19ec5458b2f1676010c06681d104c204a66c789db1415019e01392c3169e0074033800b00120eb44bb837506ee3f1c4898249011a0bd42568129021219ec0f442ed85da0b8c2404b1b8f1a4602013c02716352c4e68e8d3888f33afc316409391661222034c64f1d51009e0498b27163e11e459d903116a62564215806916264a2c57f89a3004d4a2e58f92a11666024c593903116a611e45048b3a96274a845998479167640c45a98093164e2c7c5158af9141101a60348b1325164aca943c3170053175445f4027963e11e40348b1301262c9c1c080670052009c1ae80dd250e04f2959c00d001600249595287838207ac0d781ab25b140c60348b13001a002c00488f915ca40c434792b2a0630024006800b25664a8423c80691626024c0338029004e00244b19287027a043481881b9128d4b660498b27163e0e0400e800d001600242418e3307ee4b628b8c67722e14a860348b13001a002c00488f92542) (ReplayFast.packedGroup 6 0x39ac5e5536b89fe3cd442b8bd717a61f547535369938624829b3c8a3106d4d9600b80d493871b944e1536391e224145dd87e90d0a2eda049c0930ed54d862638514a6bf02d43655355898e146a9a6c2bf09014d064b389249317262c77950498dd2270a3b0d261062e1d842444f8582de0fca797c62301621b2a772c8e907520dda751c6571e4d262e052809f010a3d8c7518e3917961e3c4c58bb70cfe1a443fb851b0a8e1e947728e6720913b967728e3917962f3c3c68bd313162edc3fb80a5013e1e3c0428ea30cfe146c2a387a526aa2f5c4398f2f0f4e3d8c3488bc70d2e2e849a680a31ed624844938bdf121625dc1fb892f050a2ecc57f8ba51346435a772cea313162edc3488bc70cfe2efc03280851c722f2c3c6878f0ae23d8c473808301021c04381933c931738e45e58f851e5e262c5ef8ee50e023daa772c98b17be3e145eb9341178e175471c8bcb179e1e345e988730faa3cbc75186471ec64d344b18921128a249441f879f116e24445688ad709163b245528bb30a461dac5df81d11dc9262e7c28bd726822f1c2ea8e3917962f3c3c68bd310e61f5403280850f1e15c475186471ec64d345aa80951616262c497875915f22bec57e8ec91e7a2a942918e790ba222dc45f87630ed62efc41f884505c60604341892112ee349c5d08bb3038a34329a0ce3917962f3c3c68bd31f0a2f5c43987d500ca02143c785711d46191c7b188e70106020433d8bbf268213fc792877312da1b249a58bdea6ab02940518083010a237c472896b11494d063238f63014a028433d8787177e1c047934ee787ee0d42751cee726aa2f5c4738f631d462eec30e84c10c3e0294050808301020214032878d0f2246e45e7851517a615c452c8bb70faa21cc05880cf015e1b3c5d0864117862efc98e87010e064d029aac97326a94d760e88f1aa6b7130427853598faa39f24c5c8e713154d5e0b786cea6ab3d8c4878ee70f3e24829a9c4c109d9389605180a11c494d369a6878d1dcd4d364a68ef117b63d8c49080a50142018c0328bd3269a2f5c437879f179e243c43993531b5e2f1c33d86910d2a1e1c5df8bb717421c049a8535397a64d345eb806300ca25347788bdb1ec624844378bcf10e61e7c48789111e5e24944a189450e02122c5d98961178e1a4434a9213176e2e849a8c7d526394d3e2608364a69b3bc47c28bdaa6971c5c5e1534991ee2ea29a3c8f31751484e5df872d24254d1605c80b711d94d0e0a28143015e04329a0c783178d4cfe4cd807ca67b1b245e1533b8a96499c2a6533980fe280411d533790b2137c41a85c309994cd619888dca6671ffc998c3b112214cbe4208818a3e3342c8f8532d987631ac86a8c6480d701ac1bc4b7d883e2df4995d18907a14ca6153883aa64f0d0c1a28adaa4230b94908532582ce0662991c69b009a151a990c8f9183d4c7e4f38afca63b196479353198be24c6298dc7910f6d4c6633a861ca62f18042ff8adaa62b16640cb8072a6274c3c37c8f75000a4c4620989229c1b1adc35681a502fa3832987c92512421054002530d9086154440c530b8bca1a143c0530988a2251a983c44f12894c165d68011001e004c56d53038f1e1e4456d530192f60cc447252ff93d22b1297ec6e32411009601280230f394a4e2f992931c314bee5d080110026003c54552f987020d6a97bc5d30dba483297ac1cf0dbe1d9a979c8eb06ea0de40dc8108898b15342628548a5e3064c06a52ef984a30d461487d509fe3c94976c87318654bae6598c5b195631c44b090b69f233d8c7c852e9a5ce0d6c1ae823301d22fda5aecc011862307c61a8c23184230b418b896116b94b9e69c8caea4e309fc486827aa4df0c546944009801249ba925c00924e14896004924a95570024555485b8012216a7d4c0091f51425e004909694cf00245334df1801237c224fc009093d3c860048f20a28700248a1515f8012457a899c009226536860048da0a237002488d510b8012442a833c00920cd434600490d0a0c700248314fb980123ee2044c009011140ee004903a810f0024043403b801200ea5ccc0091731022e004808a807b002401e505d8012417201fc009007d41ce00490729a6300246984b5780122d5a7c8c0091f21044e00481129eeb00247ba48538012214a707c0091c1d001600480049c2300247084da58012369259bc009166d29f60048a7c9b4f00246d34d35801234d26b0c0091ac135b60048d6c9a6f002469b4073801201ca697c0091a5d345e0048d169a67002469949a591d61b3c4d286d0a0bf065c0c583f086cb165c276402fa05600241b2802f11d6022c52c886110ae2aac435801b153615c49518acb1f1e46e45768a930bd2489430f905f01a606343648783151629b456a8655150e1c0c3ea92e590e63c9a912c00906ca23ac9518acb23722a4c7c78aed005e215c54d886100362964555886d007a022401c86470d0e2b542ea92250c46133c54387d509fe4a767278ea6a44b23a430c8193124a25dc4858907066e0a0c86f505f8012022c017885710d615c452c8aab06ca23ac043905d0c3e061c0c986cf124a417c4b3874ca2431c5c49750958b1a15c2768c61d0c46355634680d486cb00240178a591f2221b4815402fa54a0d943798ad50df600bc00d8a591da22b747c789611aaa2bb27c7c00911d6))) (q (q (ReplayFast.packedGroup 6 0x2845ef89c3178e2f5c2ea8095099e2f3c3ea887700c217c45df809f8ca2018a030cbd701422f7c5e788770faa021428e809510c6270c0528e391796027c03290491242261c49384e1178e175426789a500c62efc33a80611f0d018e27f85211a32297a030c98b00c6018432088ed015e16bc20d49a59c722f2c04a84e1014a270c5e3898b00c60184323866b0c3e2e840678a59083614261a188ec80cb0254032851d09d612f425f801713862f1c5dd865d01422f7c04f80a517662f5c4b085d51316020c04080851d8a27c45e1850911da02040308e95134927c638386d514661d8a050c09f1de202845ed45099ec6249a186c1c91cc5028e3f480a281433d8c733409f814a2ecc5eb93ab17a6027c5ed87e901420c347768e8f13e10c3604a87e913862f1c33485d5099e2efc5e780a38a1213fc72740a19d8e2f6a04fd3ab17a6019441f89c3178e2f5c2ea80950a3a3d8c6d78963061a4eac6d7896317a620fc4e18bc717ae175404a809f0be2183c5df8f4f0141027e6d7896317be2f5c71c8bcb012a13849d58bd30f521ebc41f89c3178e02945d989611316028c04f8083010202144768dc717522eb4780838113fa3b3c57d82291e7a09fc8788ba49b5f3d8c0318e39179602543d480a51316018448789251d4a138430788ed272a106a186c4eb097e0c32052c0950a3a38e45e589c3178e01947798dcf014a13ac6d7883f27464eac3d48bd717a617544bb90ef177e3c7c0504daf9de63d8c585c97712412b8e4e8920c814b029404a84bf1b9e3d8c4e18bc7107e4e8c9d58bd717a61754186cbcf0faa0c32052cef312ee373c7798095010602140528ae31146342a571c9c3178e3bcc0528bd70baa38e45e5809509c22eec32e84cf179e2b8c3ea85210a5613fc5df90ff20363d5c5d04ae39b9e2f7c4e18bc71b5e2f5c52f8dd51615029671c8bcb014a028c5714dcf9de602544c58dcf002e006425f88ed1e1238941a34dcf9de638e45e5896f20362e947848bad1ec6025428e806509d628fc5d08e9d1d82373c4e18bc70cd60254032851d09d638e45e5898b21de1ecc5df93a317ae2f3c2ea823324f53a7604a80650a3a13ac779896f13163a744878efd8c1e23b274ec0951c722f2c7b18dcf8f5236e25aac5f111d92c2e4e18bc717a64e6c9d68bbe93e3270c5e38669107e4e8c5eb85d512b622dc2c1cdcf1209025677980951ec64e7c5df430d97ae21cc4e18bc7010602040428bdf1b5e22dc5678acd157e375440c8e9b0a9e1c04383933c8343010c1d08262812b02545e740a197ae270c5e38bdf1b5e21d477e93ac812b025471c8bcb13862f1c4c58083010a1ec441f93a327562f5c5e988a10baa1f5443985231d922b4445b894d12b625846d78bdb17663d8c48889450916249204acef117b61f249d08bbf1c722f2c3f88bd70ff22e945e7809517be13fc4e18bc70ca2262c041808501421edc9d58bd3114221cc7b5813b8e023c92050c7c91c722f2c3f88bd70ff22f3c27f898b0f562d840508d730a462f4c74e88368143270c5e386511c722f2c5e784ff0f921fc45eb87f9174a021404180811d821eac7b1938500c6088400a8b610baa262c050809f00c2297c29480431742068455c89c90c5218b438180dd178623b42f980d90276243409e41a193862f1c32884ff0baa297c2948acd1316148c5e9883710e245fc45f409589fe270c5e385d50ca22d5404a8b0b12aa1c3443b8d19153a2b3452f91a30ed622fc45b85290a420c3418b83130b06010c1298d270f8a27c46a281a115f624da9d6c70d1d354eae71c885717954ea619e845706e94e9e328807ca74b005406a53a39c7221845e553a19ec63bc45ed939fa6323a929cec8f917514e6e7b18db917be270c5e3808301020184042806517a63a6c3838701178617e436586c9124e15c4208801702e138964b484111c4943c63f690f0a73314342a2539789c2188a9cac3450b5d4e4e7c380af1add3c067b189c3178e1c043868bbf1f0e19d448a8f011add0b0621592f8857b0b0415e825aa723125c55d4a3f92de4232204ca3f08114e3e7db8044a71b1a3430f538b854e20da23ec5f908f94e261218374a70f0e8c4825385929a24829c1c969124921f643e88be9caf0d7c72b825ea7033b2c49b479b8fce010c1d081d1062e17543b58aa11546101c5318f3d04c644543cd8e7aa6ff0afc1628488a6fb16142c0876ca6f7089c10453798e0e24ba9bbc5f91ec944ee324913aa6eb21244d6537387121f4411987c126e32aec5188d2a9fd721d47f58fb2a6df0a1414181f704494db64ac870713f94dae2fe88eca6d32144490536383a238a454e876aa4df487c57c52138e2e01f2902c30f24dd29e627f8a7914bd3ae62ff88ec8e43039c390862a9a7b180469e48a98fda010c1d088a88b5f0d0c52c45a38b4616bc45b4e7790ea35fa4e1c9c312ea3bca735c42b1a75388e2b686c8938748147358bdb1386388c5d086891d8d270e7358bdb1d7239ac5ed8e7717be4da405280a113861e1c38092050c8e218442b8bd717a6253c74d8af91c9a4d8a75dc317091139de9b49213138639ac5ed80a501421e1c3809205179e3aec73b8bcb10c2215c5eb8bd310e63a8c5db86851d8d39de73b8e6ba6d2029405089c30f0e1c0490286470cf61a445df8bb7179e01f45428d4526d6) (ReplayFast.packedGroup 6 0xdfc2f8860d18e224ac2f99413196a32cca0f8c4307620ecc606849f245641ec900541f8be2504c65a890f0c1a31c4a0f94238ff2508647b8caca83f32cc1fc8c0d212232ba306c5f1282632d43068cab0d0e260c919941f1c22127a306c5f10be632a4383893315f63cf457c8a2b2846504c65a89771c22425c6598cb110ea18341d683b725cf310c9738c0c8c1b17c47088cb3282632d44bb8dd312261f24306868b2841508e49585f10be6504c65a837f283e32ac83d89331baa2b344bb8e111ba6425c4898cb30f9232c4306868b10ea50864908c85107e39f2a0fc687283b260c489541b809a1512151c2a30021506637991bea82f0a1c104541584862032a09c5f1282323cc61450a58e024292207c8a112951036207840d00e5503e47387b709d21844a06c92728171054a04c41300e5501e4928921082a2aaa775c8e71dd550162a88d28a807023c81f540192ca4ff470793ff88263e429fec965261d4fee6598873195d4c4e4bc9312a69b0b149a653f995ee27b47d853f782e601cc0da93f588260a6c1f6538d91de30ba98ac0cf271901860309314a6470184991531380c24c4a987c061261d4226030908880130184004524b80c2492a555c0611555216e030885a9f5301847d4509780c2425a533c06114cd37c60308df0893f018424f4f2180c23c828a1c06122853dfe0308f7ea26701848994da180c23682885c0612215419e0309066a1a30184868506380c2418a7dcc0611f7100460308010801f0184007401380c2004a83bc06120ed2d5e0308b56822701840894f7580c23dd2429c06110a53de60308f789c1f0184707400580c20012708c0611c2136960308da4966f018459b4df780c237da53ec06114f9369e0308da69a6b018469a4d6180c235826b6c0611ad90136030804c809f01840274d6580c23592039c06100e534be0308d2e9a2f018468b4d3380c234ca959c3f307da06d49594ec3875e3b0a9f9c85110714fc603086eb0dce01ca9f7c70300f94fb61d2865b12094fae4d8814b13794fa616b8224a7cf0ebc86c53e58f1e1e44565516780c2004c8b34f8180c21cec39e8f80a7c301849f087410e7e003a9f1c701128d4f8603087410e7e004483b8acaa7bf2514758837ca7bb33b42158c7ca33b467462353db88560d727d0c8770faa3e829ecc7850f1216442f453d79d4e351c1ae53d591d2239c6a7878f14e54f4e0308d17106d2d3e03085ff00e634d42b086c8918b23145a7516980c2004c8b453d1874a24129e7c5bf279b17e4368847d0d924f2e0c59134a79302bc0835015837a40529e3c4fd0b9614a2378c0610de21bd403953c5926e4f0e76587c0a70321dc9c082e6a783255c9dfc42b126d4ef63868f28a77720ec41a82ff05514ee60308011001e004c53753b7906a4edc41c4e8d883e0e3474653b78f2a0bf415453b598aa254c63453b380c225dc89953b180c221847dd8a66a75f018427391530f621ed4716859905b201ca9d6c3b71bd94eae55c89c90ca21c3403e53a384661f743e14e0b876e260470553a189fe19645df939f9ea218ba4dfc7b10f7215343c8804b0441053e2dd84c30add031e693898d018e053c4df539b868a0d0c5465135836644d29cac18d03cd4d3e0de81b50d954cf66c98c30a66f143c31e4ec190023b02994c393183d4bb636a8c2693eb27e44fa52c388be11745d452af984a195c61452a7912a250a192c32511c149ee0de8786a4ef018413a804ca4eb0eec80e52618b6645d21b1c43506c549762f48780a4b310946115249839241c2912c2871035482e33f9182a35319ec31e51a39872427e84f8c32a2ff162c2b8517b8c921c0c3b15173870239c28b0c8f718c1457e1c08395180544d605a81709d8f01844a38ec71285446e3e787cb1921439e030800f2449438617e883ca15b327c839c8f91861418661a92ed186141263df87d10f9630627ffc5b30b0e17aa7f4c1c11fc13d8e1228374966703341cb8b329eaf07ac0f6818d009605027a7cfe1009607ac0c681409e6b11747844f1f8e7e3c5644c89429e13226c4a244d58c921f2c27f84d50baa473403e4f01860a2282779c3810c9203a406681d11a7639a408c4ef18a92152c2c784f09ddb0bdc1414ec783723592762c04b05093b0602582829d630c0c25f4ea5820a18fa25fc061097d3a7632c8e9c8ab71e4c2ad4e6b871639aa6d7c66d1b5d3a8e4aa93ac9c0f0d04703489f80c2061c039489d913a024444f409392c2024a53fc65514fd3a761c492769d2b00dc93a4e8f806a439a051c6570145398e3ec8ea29c7321cc9a8455b8ab64cda712c68d2491373e4ac917283a702640e94dc791d23ffa6d7c3a51e29363e328916097bf25749304bdb8be2457a5ebc95923512f4e32e90e0979f19448bd4bcb8b8a41825e3c8e720e52efe3ea852297771e549944bb787524a9a5d9c67124152eb619e925c81e7068c0794ba58f1e42b25d0c2fb22692a0e3d2934e94b3081495749ff83f24b0a4f8c0b524b1270e0308011001e004c54349a580c20044007801315b9262e05a8d8e8b5f01844ff44bf8022446a042c2210f6d020e7f4862881030ecc8eb4061810a020c0408ba91c722f2c0308bb71de22f6c5418eb0814b104449240a189ce188a04ac10300d5019625f85f109d5018671c8bcb00c23cd4779406180ca)) (q (ReplayFast.packedGroup 6 0x249aa61c24d0122023c70e8015003213c403781711c5e119ca5dc92709222482717c73b0d990936a68824c99e733546568cd31d02322a126d4c9003209343fe87f109dd0936a648343003210743e4824d0f221fcc3d687f509d616245dd8cf329861c0439a872519ea369c493892107b625341048229297638bca7e94d5133a339aa6ad081120952ee67794b791e2329a679c7f30e762254a6a94ba849b532400c87c909e2387427780710b1e2eec40094db11ce52dca6182270b8a0244493870106860f6c1048229049a110419988e1129a53fc6798ce7133a3382a5bc73b112a52daa7fccef11de336aa7ecce129f723c464f54f999de53de4798c38a9935344a6454e384662672a70ccad19a62efc64554cba99632b2a6bccc90e1a32baa67cced19661c3466654c9a99e53241a18019002a10743e494e10f221fdc3d687f909d6535c028806f0b121c0439a872517763fe44938921250a03641ed894d120e24240a28209298e08a4a7694f329c621dc49b8af91d9239e43e28c8f29eb13fc65854e3a9c632daa79cce318f233246578c1519ba2fdc75194f1a17648aaa77d3ab177d53b66598ced19be3394a7394eb91023c92a74cced19be267467254e799be13fc64854e3992a33b46748ce31c722ffaa70d4cf29920d0c00c841d0f9213c470e84ef00e2163c5dd852d1006536438094db11ce249c490822707b62534104822929be5384a7194e599aa267466954e3a70242b2a70ccdf19ca22049e254df99b6537647b8c38a9b752fc36754cfa992533ca6154d9977622742e354d7a9aa532400c84eb297616245dd889ca9ab1eb43c88343012200642fc8f650d921b2c2ae83e909d608243fd824ca9a732d43868ccea9a352fc94954cf8e4a533649389210822261aa65c70d198d532639d94c2a98f531ca648bed0caa326aa64c6490c9e2fcaa63ccab192e19845f754c599ae23d465154c3a9821574a0654c18d9a52fe1ee8926a97b23c461354bb803213ac2c4858f0a2e171a9c6cf89271952e68108cb4a71b4e3461b54b78d9217cc27884ef0b1e14b42e354b591e64e32a59c41500e552c639481af0f0552be29c858f09d552b6a099152a95734441ad54a991f22b92911c1b903660fd2711c14520520142219c5ff1c4510c621884331a192cde4be9223166d529e47386410c7e17049b054a5846222143e0546b802251aaa51c58f0b2a1e2aa50c5f325263df4367549f8dd217cc8a1892110ae2aac0c4819325261b3c7be8622a93b238446d82f305921fd4199549b811a023c45054998e06194c31451e99ace274a1d1c7e907460c5c2c14a43839e07448f4443d80fe290c21e443f948610fa924d249090d160e4ae86690b0639ea84ec1512139525e4ae83a321b5525607a83c2a92706dc19e83f5202a0b341555491867e021aa47cdb9291b2494a45c419155536b644b8daca913130430e53378ce64cdaa43c24506f9521622e845f0025520e3108e2d01a9520607e90eb075e51fe83b947d848a0deaa3dc7730ede1872a3cc731256d2d2e22f8b4aa8ef0ebc028813ca8eb0f0c1bc5473954a1daaa38c44107dd51be17b88e0a8db23d4653546b801e004c553514983964522a34c1030bfa1912a33cc8112ba33b2a32c8e311b60b5419954638ada4eeaa30d22507d9517e0c781e6a8bb004c007801115d9516e1fe9070a8b3269c024544f8cda1faca27922aa8af0a0c14082d1066d515644c894aa8a701cc274861ca8a31a24378861ea89f3924482544d8e7e1912a25c45712950ade449832911bd085e0f982e9056e085aa24ca330ed1511e10081fb04fd0cd62cc8977066a12ac2538191077201cc16783f107da3f2c0d583450dca05ca19ac59905aa01cc0c5905f07de0bcc1a1833510a20aaaa22c3b7094e12a4195819100e54b3644492cca8872204731544191b2233c16e543f9f0e4c640c9859700e527d64fa86caa87b17cc70c89f58d92059c2b28072842f08f44fa8216a87717fc3008a86a8731c1c32a8f28a86f0ecc1d8804ca86b19d4798500f8826403a9a0c6f3268150ce4b38e34a863200c34583b1122950be65a8bfd198633ac63f8c6918a2333c20f870312c229fa92fc78b24be1e02a16d2f3048600f2a15caab0f52064c31254298d161ff47b45427859a0ab2915c9612455509610d87b48c1b17c42f99413196a17dc2fa8aed11d6239c495860d083a109421a8c71188637741d6837520f608a40ff81f7048630346579425284e2674658883710e24f0e9e1892e933b22044ce8e78a84f1f243e887b3195950962f8860d086a310c20e88eb084a31c4a098cb5075a0dd465782290be624ac6ee907b195632a45de8b7b166220fca128cb1110224bc57c8af71d92285455f8e592336206440d85a50aa20a3421b54258be218342128c71282632d4a11c977212d4bae1e89201850e20da306c5f10c1a31c449585f3282632d4900868722b632ac83d893315fe268c5eb8c28a40348042f8860d125617cc1e29413196a2454489897312ea41ec4998aff134630a497594231819507e4208cb0a4570c5c8fc52018be230a41bf85f10c1a31c449585f3282632d41fc922b283e1a1c8ad8cab20f648046e7522b87f20dfc495897312ea32cc655907b12662bfc4d1922b1b9e30341dd8beea83f17c4a098cb5121e507c3f89420a83f) (q (ReplayFast.packedGroup 6 0x13aa5cad1ad049a2e54a9a91f1124e248498a84912a2f24fc23353158be61b2436591f32376545a8f8c24d235a2e54a9a85f301220c1417e82f7247e342c8f88565011214f4296853b262a187c8dd80af01a238646c080732a4a1d2cab3880304460b74a8d897524bd546e4c1951aaacf52d4aafccd911ee30da5cace1d2a4248fc5ca951f0d922f2c2e2935b00e24eda5cace1d172a004c36784f111ce530603893baa47f0c1483c93b6a35b093491f87ad2abe46b4ab38921124e0f74209841507b21044a5080730b12139426f9357298200f401d8701127e11a41bc89092aed560e1f388ecab03550cabfcecb1b2555f6009800f253d55ee69e95570d91559e04882fd05ee16bc7be93570d9e02241ee816709be559aabcc00f0b7a4d5aabbc7a126ee55b49ab94bba9762b2a9abc60126ad52ee5538aed15362a4ca218a86a35b52ec8d65575a3765282580cce71926338460d8cb517fa220427f8043160155ce322863d0d0627c2996cc63265a3012ab8c5ef0b8d55be9478ae4aacb5594653514ba29630e2ab6c589097a13aaa93c63f2a4e5402ab5cc6310ee319a968cccd1992332c6239543182146b6aaf923f0f420934968846308ce02442d78f7d124e1b3c0c491ad02e155a61e98c68aacf0b740395565992a192c65b556389fe3e82972cce9192a33b465b92e519c555566778ce7192632d46708d9309fe3b2c73f4b11a2b22c42968d23f0f420934aaa85f325a224fca4f5555aa4a5552ab0cc7118da31e45df8c7caabf023c7be9520aabb0fe41e95555849a5554aae85ff0c0216bc0438460aabb1b2c36481b51efa556e0488460aaab48fc3d687a1049a117c96888eb0bfe180401e80390076555c1bc86cd237605c4037818509d6474c29e87fb027a0f0a968c8ed0d961b2405d9556a47f48fc9689554aab3220449c55579efa12f40455555a47e54d449394a1124246ec0c4849123b205c429e80171e9a13b2aa6c6712a99554e62983871871554639a8013001e4172aa6c63f1e62439ca93c1030a2200faa6dcc6111de31a2a64c53b0b1e179a91fc24d1c3a5324a608921127e48fc4ba94daa47f532470e9527049a553491f8411124d48fea608921127e54844c38725247d5536a648e1d2982248449f824d12f2536eaa685ff29b5553e4408f26aa9b3874277853d2a9617e4300903aaa971b3c0b79549a0ba40eaaa3c00f0035551632e8caaa47f004c007923f22cd550e1198d22aa4f532470e824d0b5e536a681cd0318a20e0463f4d0399f2340aa64ce1d2a420934a64952708ce2c2c9c6554192a23332a9fcced19a2256c67755279c3a5484a9d8b952a4d54ee39d86c92a3f17fc300808a972b004c0078b9509e1546e247878aa993387412685af0d9e023405e94d0a97f062489a51bb8162546a2d7c5ff0c020222180c52d097613ba126c24d060254d400891bb0b5e0c04968d4bf294116be12683012a6a004417e83050b5e1e443d688371efa5284a64951e8c6b337c60c8c91189e2fec9688cb28a2718d42895535837a06d470c552b862e31da2d7c5af23771e54a9645af811a0c042f98019002a52840b8951b00de545c2764301849a00648dd85af0f221eb49bd8301002205b40de86cd1efa159415384eb106e1fcc451430186860c04a94c2a104114dee22c845b002116be8dd8343049a00642788e1d09de01c4a6081bd002216bc150938d10064dec47394daaa47304c6698cd51892364c76590d4a96332846208c6f193a328c64f8c0b10ea4dca8ddc019002a52c447387a109e2387403791bb0d9152c612695230a7614f4a9487ad0ff613943fb87f32a563df4a968011296254b400895352a76542c231553da0fe2412a9dc44b2a73261c4905537926624c4a67887729ad54d6a9680112a3a114449383f72a672d74479953191f23292a97c8f918b154b618282fd106d54aea8f952b037a00442d782fd041223aca6486ceaa571b340b080110b5e0bf410488eb0d9154a6126801909e23874a90806f002a05c436695290d9e17e43a58927124225f47a65529802a05c4a93c6cd2a4b24fc4905523803213bc27587910f5a01bc2c4951faa3e54860de81b50d99547e00a80110b5e05c417e86cf11d60822a8ec45f08ba0042a8dc18702e154663c8833f11d933f66188c29185a30e461a8c252756530a156ccfd192632d43288cce849b0ab4126808f002a534494955178a7a187aa87c8f719ad028e2ea80a2a98730c46148c33177e3092156c24d0122023c00c87c929861e443d682ad0aba16ec2b585bd23a613ac29e853f0ff61fcca87950b08cd543ea8091bf2a1d544e60a8c6318f242dc618550f802a107467a8927124236e44a68461067e509c104822906e60da4a8a951319463294a8794d4aa2b05040a1818d01b1544ea84950f29aa544647c8c36aa1f2b9c5758d45134654346918c7b1866305c85b8c64aa1b33246318c791862469c5fb550991f230d28ced19d182154062fc863c855b0934048808f2a02119c58582acaa0b32844ce8c9e855b0934a61808f0122540423584670f5a1e44a8295090b8a20d415684e52a1729f449342ad867e0064275941505595426047801529a21b32a83c53d0a5a18f2156c20900e20ab2a82c08f049a0244a808da708cd540e4788ca0aa03093404780151c5e53460b894c98312) (ReplayFast.packedGroup 6 0x145423e95cb055a31a46498ccf19c232d46758c7f18a2175427f841f0a4229844f69568ab970ab467c890515ce3514ae59411920a50445738a6511e63b82b13ccc908e23222770cc25185a3b846185625809e0f0413d553389ce1feca995623995e3aa45fb562191e630b2b0fc94b2bda1b32b0ecc9117f6313ca738fa2857f22fc15f88b6ac372fb460590d718dd586663c8ebb1829396e1568c93199e338465a8e5b19d5103e39e808d011e103a8f5cc3f188e310c2ea91eaac2f0d041d48b989ba313fc6e8501983124062b0acd452745584e61f807d189547ae61f91eb1895584664f8c9719364e9c641560f993e31047828c0aac1b42645e2560baa5e3082b04cc7d083e313ab00d601188154aea958c12ac0f17cc9c65605847203b474a5603815e00eab00c41f18dd57fe0b882a30b8a1b32afec83505fe20eaafdc387073e2f92afccc611a263122afbd5f510ee313c8228c66abeb318c8228c4aabb7226c83c55d98482082298ac08d1146576281fc6c90ad6187c98a903f2bb557ce44d8299106d57c60b58086a9230d04a4855efa23e01ca180c3012942574430f55ed8b7e3df2af5cc55085630eaaf4d10107a1579e32080af20b957963ca82a3106d578e3ca829d107557660b0816b2bb201caaf0d373260952561be8375292a00eaaefc64111da040c3ca803aabbb1b24ae886ceabb71b2c98a889f0162576688f8086abaf3d3449355d5886a3102ae9d4a123b257460db91baab9f3b2c49c55cd97de195c5f551918e6a1ce43208e0721ce464482e55c7999e2ff43308ca499f333e46818c1eab6b10d462855978a7a14ec3c0558398c2109463b557da3e613b42ca86c8a54331942128c7aa35b003c0b843018d924c540478f7c849b09341809597254217fc25e84c12afa46b4ada87ad1eca560c69a95c71ff211a2ae4d5c910ee21d466e55cb99be32442388cb2ab93337c4408ce4ab8f104cae055b5849a1ba418092a12afa17fc8d684c1097a565c126859509e6200c2ff95832b6a34d2adfc7250b8d56d67b28ff9082611a4ae095b511d9560e2ff95bf2b054a8612685952b2e571c3d087ad2541571e12695c58b2a1ba427855c38fe21ff427655c185fa0bdc16e52c988a60cf4964557d898212f42ff883b2a5a342c1f486d1037a55f2adfc4590e76004aac1d5830da156f614f883aab77171c00955b999621c3466551ad837a46b2adbc4e7101956d61a18222aaef23a43ca9576ab671cdca8055b1aa5a0a7c41b883b0ad6228aad7c1b921cd56066778ce718363384675958118a156ae69a8413228512661f283d905b90c06126859506021e843d684992a5a56ac9509596ab5b30e461a8c31184a558c614500198be30ec6028c6b1842315c6318c5b17ce08cc3868651200156ae00c8ffd179606f400955a98be65632ad3c6bb106a17144515597849a5656374958cab1f17540315517929a3694ad152a18dd2474a7fec5ff1ff946f600892a122cd3ff600b856d2a2d126618087ad0f4209342ca84cf2b2a563c25d84db09c23ff424c91bd0dca06f43a5809108ce53464bb8da4a37b1fe43f881bd0d721c04369841d0e6a1c8c0098d3529a2565c3238683089246f4ad1d5a32b4a33344ab8c74ab4b25544ac8c7cab4733446768961190146f63e495a112662be457e8a63154a46f46418c9b1946542687b8beca37b542447c8c01184a30b48de8be2ab43329cacdc8f9187112667fe83012b1e0064aca81bd049a1eb42ca959b1a6a1b943a5809108ce0ac46d28a7d09320b72acdcffd0602563c27084db2b2a06f412687010f5a1654369841d0e6a1c8c00994c905fa0bdc69a959705ba112448e946f2b3654fcace959f99d62554667559d92a6253c63e559bab1656666528cef192633ac667893313a23b4a7fec3012b1e006400b9595049a1ae43d08ffcab2f118c2358da514fa126417e82dcab2b0934ac780170bfe12f4a8b55939942329c6c98c9eab1f0934374958eaa4b023ca9254c3a98630d2ac8c3051285563e18087ad0f4209342ca91d32b1b5444ac5c8f32979124e24984950f1156264b48da4ab0f333c675896118fd56166518c9b12c231baa88d5111949513e1d2944eaafb17140095577817e021aaa8c0172a6b00641a3546f860a51ba180c24d0dd20c02a92c09108d5546e19f83410115545e5ca86d0a35b023c0da8f7d0da10c0612685951c3a0c046f4935b09e6005c2ff853d172a1b9436881bd235a4e34a68874b0122119c6d9846aa9a31904476836f1c12118c8eac97721fd46b62ff8019002e3ff639d94851e912e560c581b502e109368d68b95049a1e84724d185082610541ed80730b1220ea126cb95049a17cc4938413082a0f748ea8072849b2e548d6824d1c3a54849ab8e491ffa53444a085c5002613bc045929f0ffa228aa68c8351072239c1f486ce9ffb0c1468580889c931b2436688e707d220ea5cad1ad172a1e84a968e492a6a13a4a8b952d1c323ff4a684e49a35a2e543d0952d049a39240de8bcb002647c43fb951aaa2f2484a859516aa3706f4abe54978bf25542724d1ad172a1e84a96824d083a1f2421991f10a7a14b43fd84e50fee1fcca608ffd15ca00ec5398acb0036190c576864d230a2484a8583f7129a2b74a6a8e49292d3ff63008ffd001d53060da80870c021b2a8f8d56d2982)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a74a7694f31d36345457c51eba18207ac711810906ee3a74ae494f31a2a2be46c9892f214a1c04a6c95290452348c55c8d9f23d610acac7c8f918dd53ce66f919129e53a766718c1d192a32dc6298c811d3a2ffaaa7c5f90be643043008a9328762bb400d8a9b15aa21ccac754fd84ce0c1a362c6c52c0d42969ee8c4e8d8b0c042f986c50a7a55b42fc8699295e1eb4852519198f210ac62550a58bf2145cb0f86010be6239c98991bf21491b162f9968109d6163c2fc85172ada1eb430088e706021b1498991bf2c3e4296406903f113a56fc94f8e5b91d6239cb3e46c58be6180494f85f90be633d41808927082224844a686012d0213ac03780d90b1e55b43d684cf0f922eec3628e830fea232c02891910e024a1472d813d01ba429456f94d529fa324c65a8cef2a9e339a852c7011baa266c3158cb1214a32da72dccf51cb5464602885f90be633d430080d90a2e23ac47386cd0b8e05b4b3d81eb021a04f472dd58b16032c0467746c58be655b41808bbb0bf2249c47588e7049a133c3e494cd23220fd410486c50452252c438958b1cb55a0618084e528193aee6728c7b1d76305ab3fc2a707e9548e6248c770856548ab3ec011048254a2b3dc011048e54a2b0fc16d0e521b328c8c3e30542587c7179190aa5354a400851918e7a00428b0cc5118fe10acaaa503f9776022c207c8352bfa228a180c24d081e597498a95c51242249c4a68907121225cc4ba897707ee3d3491384f109da17cc8ec8301100657740c9903f0b7a01cc38091912cd62d748b090512c9e23dc57f8cd71826558c63b5191a32240f43a5911f292206ec035546da8da336a3a3c0910e8d59e643b9372acef543c61a566dac0601aa98ad65d081e1e843f887f90fee0144b3685f30dd2527c49384e911da2c2c4a68907121225d41fb861f2cce064c0598a0b00e64a5401780d5262a050c19f911f0d9603745ae966b10e21c041b18c0518c6319c62a8c3b04664f0421596759d9a4be21b1d0511f5e2be457f8a2b134659cc1b191732ce231e2b39d66f189d59c61199173180d59be60190b7187959b620787f70f5a1e848e98df300de01c4585841b124d34565318ec925a2345473f8e792cda539c659566d9d92298c8f59649046613fc606566b98d6338c6768c1d190242446294635992232cc61a8bfb0cb218d2b34cc011daa307ab33c5f32bba52847be9665811e46eab31c125122559866008c2311a2307ab2fcc7b189a33748488c169dbf57f45058edeacbb103c4b18f7f1242248c2ca8de91a6a0b5c3d091d2acb74584610565999a6595e47b8c30acab32446668cb3186a194431a5649991e550c604561598f2107c625559598c2551647a8c58a18343046429545192d4aae4b692aa881f565420755e98dd2562a8f8d38723e1558e4d190b6a7f323c463752fd91a2585451648d1846623428f8c8f1181511f685d8d7e881f103c23e95671242249cb2483f7129a09343e495e918d2339c6708cef110247c466792fd09d2528453e81472ac631fa97eccef19ce324c3d084cf0f9255b42758ca500de197497e8da72c6e17e436789f3297e3f3297ecce11102324c63483f70f92203467585d500c632d42fc86cf0d9227cc0a391350e021cd4a5f91ad290e3a6c9fc8c50a3e333bc4a6897d2c6e47c47be956d011e4bf2af4c40f08fa559c490892707ee2534ac584e9294229f40a394f711e63084611909f2ac710948868d7ea3e317e439186c888fb559c2078921124e59244a687a12bd21fd48f885f309d2282c53e8515130e11f4b2a8c69192633846778ceb18fe32d42129562acab17cc490892714fa261c505851508fa2534a7b965111e6308cb29c4252b5959464798c20ac9f4704895892eabd32484493964907ee25343d687a10f9220346d388cb207220dcab68287059a17cc833818903261b2c8ec87012c9e31a46778c7f084a57a48e0564f8c8e1c04a6a8adf1baa23ccb26cc392c9730848e08c22ac93139cac656479afe308ab22c383186d590eb1b8ceeab9b0dd4092837ca4875734921865b1909590662b842518d958f6499963d254158fe25f90e706f558f64409634ac5b18fcabac5c10a294bf6aba92fca09f413cb168c64ac773b5c57c55b598d256d4ac05639816a00ea897d12f18d558de6349555084a31fab1acc63084a31e2b17c1bb2c5d58ce2158c54ac63534c677562f83661b32b14c7292c521b32b16ce9b18cd58ae2388cb4ac5306ac3c355ff81a6187a505c56b14150c8e19182dcabe700ec01e9128895b15ac25655cb98be1c3462d55a998720e646405315a62a46ea23ec7230ce211f28f8d56d09d647c441a883b2bfa01bc00a95ff011e228aa5fc1891eb511f62fc86cb297e190a207d5670f4209344938e832b5211f42078a6103123d6c476553399d653d64798c34a8232b9c6a28da991e6530a68accdd191e434ca7a852094c31b2c367873b1ef911f6ad49567124e0fdc490894d237e3a0cac487a1099e1f2468a847d0e021cf439b893b11da579441b8a5901120d04a9982ad14c2337c6488ceb196601f467c8da894c30ab45308c93199e338465a85d509fe47368e693a694c30ab467c941088fb56a468a9567124e0fdc490894d237e3a0cac487a1099e1f2436586c9028e06242c4913500e657cc16691ad27a621c447694912a66) (ReplayFast.packedGroup 6 0x2a144e68a651a8a2a8477095612c4e23e49408c829e7f32cc64b8cab190a30346388ed30baa0c5c79f8aa2a3e311c427f939ea2f3337ca738f248603018c374830120773e246138da191ea30ba6a9c9771b410c0603186e51a6a0c0426087470dd212b419287010f921fdcad384ef2b9224bc57c89cd19fa23e4b084b2f89562424252430180c61af412683012d1249941a2903a895b018c19287f10b2a1ff437484f2865f315c6048c8d187e2344636432580c61b941978737064a25348bc4325895a0cbc39b8063253e0c94372968b0e021b4c9c684db2b16333c6528ceb192633bc76989d12a510cbe19280630dca1bbc69a929f0b2a09341978d53165d45e66d0967e965f25344038b2f199e33ac4b08c7f065645e2597c94d207254fc39d873d00260c84597917994fa12ac95884a6a073253caa04d53929a018c3728cf59b4a2f4eac38b2fac42257c580c95b18f90cbeb45938d064a018c372968b095a4a7c38086d3099e136c67a832f199e329465a8ce119d64a0c649432f91e2328c6508c831936325c0518c9e864b018c3728325065e369cb3f432fad164e342568325049a018c35e8d35253e0cbcb42869905be0acc372968b0e021b4c3e484db1b4e2c045a68b9717b2333c6528cef19c2324c63f963d0cba1d6457e8aa517a64bd459787669603369c3fa929f09b612b412680630d7a34d419796850d321b94b4587010f922c04b1e8af911e239346058c83193631bc334938696030c94b4594b68d33104c6a9432f864a018c37286ef1a6a5a2c256929f0d7a16541268699129a59fc53e832f0956553c8bc432580c61b9469a929f0e761cf44b294c90026225c1924699a71a33d400b8701099e1f2426d87f51b4e1a649428b012aca2b7cb2191f127f12c060289265067a03641df958b028a2c02256d29f0982006403186bb1a4212b4afe80130e7a5a349dd82cd081e40e4491568d853e34d2b45c6e900c54a7e03186bd0d72093418095c51a6a1ba4a799689068a4a7ab44c34305360fd2031c063002e17fc25e84c12d0f249c36789f311da0f8486456858e6a1ce40095561aac231ea191c40d064601caaa4c92f11025522b41cc830cd2326aab2cdd5133658f464a8cb719c6559403e4e5d988239745f6563dac7a24bab40d46719de5676675895718fd519eace9466acff59fc6778c7f12b2333ab3fd67f12a6254463a567f99a2257c640567d994a32d4b3dc4ff0c963c92a04c92709ba5022b17cc33194231ec6658b3317f1581e49995491d364292191c297064556fe628842b18fd198e3318c88a9fb0a5ca7e82dcaa9f16dc2e288e0aa9331ec4fe8c4ca62f49bc65a4a0b8bfe27cc50595fd0025018e9c28062a5cb30b4952c8f7198d298661a89f591f2328a277d56525c9018e0318301124e13bc20992a489df249c1fb89f514c2018c180824d0f921c0488793570d9e27cc0b383e107c63fe4209892112c6241c484897312ea23b4a7992852a92080c44e837509de1cd4008830706120cec401931729bd552e47b8cdaa62f4c5cae4892f15f62bfc79e89a32a9614f445f884119161754663554b986a313c8528c7d0702120298bcce91996434c67295c91e833d0449744ef882601cc3e4954b09de200c98b554b899e476427192f119fa4d0c020954b11ee32b46458cdb19e64eac663554b99be338c6648caf191a46442ea86511c52297c29554ffa75611c2a79c7a111d93e6e4b58f9aa87730e4618899d18653f8e10388ec93eb27d44938a6100c60c04126943b082a104c490807312c6241c4ba85892a9539561f5883a9447288c52f4a61924e09341808a611fc650ec0318e54a8772eec36393389cab50ec72a8f5d91d21b1c7ae4fd586863f52a6cc34507be02249b3543ba7ea1624a0553f58d9e0f8c41d5339868659fa7f1c9f514c34e14a6c8a611fc607c4a1d8063060209343e493f50e02443c36789f329e6094440084ef124e384492583e31196236412080110b3a1cd4a7f94b5172e2f646738c7f19c25554216842f08564ce44ce424184820c1aa79c30100c64fd488786cf02ce50ec40594f3124d4fd61808fe30686018c12693f4a9b3249c1808063049a50ec7f194d9221e1b3c0b394f3100954a6ae4892e94c33a0c180806314c2059c0b68fe3068650ec126880529b21cec00882a107da53ce209807309c64e32a6cc34327eb4fd4952543b8602018c3d085091fc54a9636486cb0b12059c039502b989a10ac63d4fe380c60c04abd910f1cab4d5c95249f580c60c044fa86c58826249a29ece9b10ea3f8a278c29b0411018e18085f30c02018c70e84f1177640aa278c0630be613c436284ef10061ff429f853d00de387430085f911d60c0412687c91caa3fe4490894d121225d4a6c962f2875536606c81eb028a0424a1dc377262f537ca5888f52a4547aea798ce29ccf23dc53a4e559cce1b12031c5f30d8a18042fc88eb11ce0c0412684cf0f921fc43fc87f72ada018c5dd8835207e2b9401e8a93007650ec576801b14e621c4955864b06fa13fc56a93170baa08cc72a406391ce1b142f987ad23a6163c03785f90fee145cab687f90fe218044758301049a133c3e48ff9124225344b18907121225d4860954f23d6323c66e8cb119d2332c86995c900c547ae67e90c101b201448f5816d2c5e1b34a8a83770e02)) (q (ReplayFast.packedGroup 6 0x25f438087250e5231fc8ff899d001e4dc41148c5108a65252331c2590cc61e8ca668d350dd2104c8a1898711e21de23d1c24b00c61b9449088e70f461b0e3c8878f2545198e12c880d0a1657a4a66424b84b2572403187c90f6e198c670824b0ff6086c10f8c931a6a2484a668927082a01cc3618acb0c0234f4a3d87010e4659f2125c66319ce338403187b704b222743e4880d16c234b4a668d3505ae08748a18f85130e092c5654d2d98362d8461b86e51242249c4be841508260cec63f91ff00e608849b885df03ee31442cd855d2d1a235e22a84530021198e03187b704b2198c10d821f1a6a2484a668927082a01cc36192a30c021e8e69e947b2b151b0e2ff96550ac21dd4928466380c61edc12c880d2d06087469a94cd0a1747ecac5424b96c2088416b8f850bfe142c12584450886004a12cd4f90d861e443c788e911ce4c4c6d3967f0fe61fd43e4866327ca339c63f8c1b19c230dc8ff937118a20964380899d0452525420e845508a6555439a800e84b305bc69e82591a6a555420e92648cc71b0c3d187910f1e23a49898da72cfe1fcc3fa80630f92198c3808d2d1dc2248449388d7082a104c039859b0d8e4a8c788901508aa536280ac3f525965252788c8f31862300489e943a9dc334d437486bd0826499480a95c1001e55ba696c08f0122022c39a957902de0ab469a926529aa1074a6b4663a1021e443c788e911ce59fc3318d2d1a7a249c36584f327aa2a6c543803d15ba0f749b8837d260534b69b088e70dda3c446968ee08cc7023c048808b02de34f43688d350dd2460c9328663083a11a4a6a946929ad1b0ea7c93131b4e59fc3f987f50f921b0c6708ce71836324c63f8c37110247fc9b88c5126ee534c65a926f125d4dc6119937121a91b0e3fa80630f6e2d849898da72cfe1fcc3e4968b068608740fb8d351242249c46b88cb11b21054039859b0aba5a3420e83dd2b721b0c6a755b98d9638642fc866329aa535e56f8e299baa38a4a6b8d932b715a361a183f5060e05b4008568b8fea018cb41c7b704420b5caf489269f0b0d147c2424b84420b5c1688b6107da345419e816d049559762ff856d099a20d42e1840eacab1b2c36481670ac201ca768c5f327e23b42125c24b060e004a285c50b0115590e20e84412b0156ee3c385410f0934565b08d150441459e0079166a64f0cf4993558d883a0fc2ac3d1830c894a2600990e725115426371861ca9b3114c0074259a6ee1e3c3c88259297751a46965441a4ca4fc218ec9b9142e0c7298ac567011547c62b380128cc75a0c32f8662a3d7304466590d5188d3b863c7879129762bb43868ad49a5b13cc3224259a306096401f4d1585ae0fc2279c78f0f2200ea191cce11cfe339a180c5ff002605b4368424d992a33440148cec80c75a2c81d8301049a345469680630dca5a2c191931509b60c042ff84bb1a2a1bbc25e86d1226a19142ca84f31aa6005c0b8808f0f421b4c2679505081e33f4ad095c91dc223e464d870d192d46f6828912e941b31946358c6318aa283461d4f17981a32bc76a8c4286470c0412683231a5a345274ec08911413456b45958c8d7f326c2ea8c82864747c43d687a12d160c0403185950da6133c3e483230ff21fdc8e980512ada17fc25d8f650da2062c0b680732b7a1b946a984132a0a07ac8a18907121255cc9a190c119fa47ac19286bf1d3a345447c8c9a9a2b34543868af92c0d1afe8f58cb7195632146388bef1a2a17540e88f16864b533cb2a4323a3e21eb43d0968b0602018c2ca824d1a6a1bbc37284132286261c19186bf0a5a14ec26d92ab113a0c9426d8f1123791afeab684eb0bde56f42ff84bb113a1b442e3816d00250c962e386bf0d820c928ded1bd02da5a24043477b8ef612aa8f8c7ad2d160c0403185950fe655b427585ff09761b440c5816d00e6104c8a188d7119647c4a2054c5981608cc62054779cce2ea2955d5bd053e1b042b5968924ca53641f851f1852e56ea35cc03f0076190a192c6d12d1249941a295568603542439b80630b2a0c94b4584f306020934a8492ab0d72354cac29565298a25848bcc8f918451ae6a84873b0e7a09340318301129a0c944a28eb110e24aac2ca968b09e61af435c87010f921e843d687f723a6430400b80190026226c69a86ef1aa61a64942958501b23d248bc954128ee0374ac3896118e231b48f88c78ab0f32ac64491f1199151de1bd890d28ee55944b08c7118da2fa471c8c78aacb23e461655419996258463d5179a2f232caa84c3250602018c2ca968b09e61b94a82cd532b4513ce3f887fd09e512b6166883a86030c94b458301065f1fdc81d4301ad160c0439c87350e6e1c8c19284ad00c61af435d87010b2a1b4c12687c909e613ac3d087f90026103c0288d350dde354c34c9285065e3be4ad0952915fa2a9453094c911f230b461290f717c5532664d950919050cbe9fc832f296f338c60e8ce91902314c63595431a8e2342197d3f92c0e2be457e8a2b1d922a9419792d11da6302c64f8c41046654129fccc1919be313c11994e8a73f10341f84301895a0c9403187010da609342678301255634d43748d5312c6248c4a28413059a21c4b2e8d211dc240ea9c3ccad256323dc6144f3f91ea335a770c7c90ff21fdc8608f3f1dc2584447c929fa5de30c2770d0c122f2) (ReplayFast.packedGroup 6 0xc8e081850d007d092e631888118c9054ea7c8153129a3694b3f92dd28ce56720a9d3030f46092c0a9878d10ae59743db832319c233ac63488770a161fec10d821f19262b2c9dd8d350c0215948c289212a1601cc4c38c7f031235fc3658af90e021c8c4e68cb527aa01f2285c8570f1a306c2858c3716c223e441d8ca50aca1ba4a85450b98d233ac63f8d7f084a2bfcab18c3686474c0c0a988570f1a1edc3d1965d04960c8c10d821f277634d48c2856500e6064c69a92a30c02188cac54323a606054c42b878d0f6e1e8c406832310ae1e345b0883b0aca57a4a85432390ae27bc16b8d350a1624820a9c24b0f464c0c3e486a32b92054c1a9879f19c233ac6348ce7225211b46d2897d199e47dc12887fb192617545a78af915ee2bec7648abf1e7a0c8c73c85d1117e0afc27c84fd05c60c6450b89f914d608ec2ab829110412d3e1d48da512fa11b46738ceb2b9254a449887012c6210742fc8e0727ca3f348e38b4f107e246445b86c924de2b3a5a7c7b7043e34d45a7806f2a1547de3cf9129186e36944be8ce719c22f645a687a32b924c0c3e4880d183623e465285f30dd226cc8ef86230c8e1a34a698cb5231e2ff4a94899d1e4a38649498af9045a08c43a589cd03365422894c79f19ce092c63487a319d633840a983532b921f2463f84251afe2be457b8afb15fe3b244f68f3d13460c8c73c8c3717b22e5c5a687c92aba0fe485b83d118360ba40fa828d0ff608ec6498dc50ba213f49f54ed19a6a249a3cfc1530f46572412593030f3e47dc7688af7157e562c2f986e90c4657742a788f31866206441f879f0ff61e8c8fb8da512fa092c0a987c92b161ba498185f30c3a23cc67e892709224894380943b045218dc8944ed19b4a4c0c9559529083a1c049128aab12323b429afcabf1e7a2064946cce51996434c45b52259b4a1fec9819225124e106420b8b4f251a099ca0a87b72be6239c9af8ee4a51b44a489a86cb11d63dca912cda50dda34d448e821f06561edc16e87911dca1b0c15880911ebd47de3cf87fb0f464c0c9128af923ed4896764958b11e617cc374949f2986187433889869b533b246d451f78f46572412588f31e5f591c610479f8f46572412593030f9220343cf883f15561bbc7978af7157e562c2f986232bba153c479881918653cbea9487011da3562c2f98623030e38623cfc79f15f23934ac589b30c8e1a3448283a791e60e9c600479faa2e54a438095e9124e106420b958b0be63cbc76841538f46572412587c90f3e33846758c692b6a339c628843504a21fec6898c9315f22bdc57d8a2b1d9227b479e83230f823f642e884f909fa08e46348bd9172e2d3461b916118fe36944be8ccf0baa22fc15f8319142e28644dc89891a4e054c2009568a2c355748b981a301563442802c6bf116d27be49391430dca261a3cfc7a32b92092c98187c90f3e1fec802883f15561bbc4f78da512fa23cc6108c35183e30b49468c24a00b1e8c125879f0ff6572498187c92bd224844f7897d2b1623cc2f9861d184230d46188c1f19fa191c21a8677160e0e4e1c98be293df33e44f78af91c9a2414ac58647141b17cc30e49ef9f5e28323cfc80d20fe562c47989b3184230d46188c1f0c8e47da125c24b155610548a186ef02ce1e8c42b886d0f3e20fc3e492250ff627bc19e8af526ee0fcc1f78987050e0bf420e845525925554008872525261b342a795c9200a2bdc55f881f2a0527be8a195c92a7633ac6498ce713de2cdc66785d5116e2b3c5668abf1baa206c49882872b1927be4c389ef22c154eeae4958b11e640142f98c3315ee49bc36749ef8bf227ba802d2ab200a54a2912c24b155610540b387a310ae5724436886b107e1f24406953b19c2339c912833d07e60fbc143841d1036364cab7cac315f548966708ce7183633ac62895812a86107489e8ab3273e2afc912553ba28654ec57a850b8a16261aa9dd58b11e640546188c01183e1c04119943aa00b1c0420e90050d951e8e96e88610496369c3f987f526061f243d1951719c231a463f8c3719ce333cb1b842511f222042fc8931194a2bfc374861d0cee268c5eb8bfcaa2f4204ac588f30be61ba430e8c211846427c323963b1afd1e8e430878d0f6e1e8c490914305ae34d296ec8610dca4b72a84c62b0b57038c74a40f581ea00ea2d1c5a30b562b447648e7ea9b31914299863e9ba321dc6e851c7867e585c8e3517d935645f2a6bd01527e247baa38cc25070e30faa34cc27070e31029eac6470c9632942f99508a62f17e43c687b711da2d840fd83411a422b2a98ac0c31d1d0e9e1ce83a717c5476e11891daa6071ea403152cb926624bc852887723214aaeae48930a4df153c55f8818a4a30cf4a38513dab7e33ba80ad3f11c313c4698a953a9dc31cec953424b80c6092c3c687b70cc61e8cb2e8d2d1a6a461420a80730aca4d5c81f4d2d8f1a0b5cad892ab23091e8e3c687f511961ca65b088368cc756ac4904259882634d2125d4f904b21f24ae4824b11ce23a43c787910cc633846758ce727ca05bc39487fb19261e8ca8b94cd0da634d4374841324ca3e1420e82871262566457b8701157e1b442a788208f471b944908d3d129a1c0439193171d351ca60b78ce719c21ca4a8b94cd1a6a104c93291432c86261a394cc3718361b944908d3d129a))) (q (q (ReplayFast.packedGroup 6 0x33e4b52802b1ff64c0c158949b2dce5442158ccf918364c5c01596a502a6562463f8ffb18d2339c9818ceb0f92506cb6e82b12d425442a0dcce118a25aec6a39542a62f33e42f995109ff75a949818cf918d200ac6758ce102a61e3442b95891ff61edc63f8c3707f25bb44068c1b16c2424469088371076314444d8565262e459c28d845f2922251c47689670be61804b3e8acb283607dc07c837caddb1e3442b87b72d52086c69a93eb15964eec30085652da957c621995f10d955bae51b955cadaf35cc52356cf883a252ab52ccf92abd56ce45c90159ace2b32710c86d043a1eda67cd6d719f11eae4798c32825f45e4637412d8ff6054c36491830d965a94ad991350d4204bc096818904f61eac4934cf980564054a5a930319f2526c71055e98b7e15c267cc02b296a57a467c96cf10195ba666f8c7d189e234460c56df99ba31ec62688d1182d5b3e36593030f3e562aa9acaab124e1edca93c2d708353d6e7ad951b1f9f01bc2b84cf982a657a401590152dca52d41348cff2b124c0c3e487fb1f9e33e2a6cccb11a762fe2a08cccb03a22fe267cccf9279b50444824fcfadba3886b73958a972300643c78f48856334d443686ef0dda5624b6e96e112865acc19c891d02e20ac4a8d8e2084d3054cac48fcf2dbe09a436586c92d4a4f3489a80b51ebe01bc27985712a6a23b2134c1532dbe3f3cac486ed0dde09a440694d9226a1b449e68f5f17214f367e796e102060dbc8f88d4f007509a64a1891d12321bb469a8fcf2b124c0c3fd821f0f6e5b3cae088e90f224f34a5d82b12a4e09dc134863906f15b9e37496a0adcb259c37292b729365b9c3008e8b128e4324b728f00adcf1b944b38f20adcb16fc3664e9d8c0217fca8f8e9cadc73c044a356d9993a5b6464f56cf9a6a250c7e796df12325b3aaadcfab124d3d7e047955a972353645c886811ebe041ab70c45d12955b7eb558fceadbb117c4a54171811e005c2b381710da15b6e1d28be2adb321cc9975015a02a5b5e2f9958aa02b00ac80a880710ae1e3498187b716c220ec2b295e92dab461436582d72da706240395015a96a4c0c80a958a830b1b94add92b71132226c0c286cd104646fa3cfc79f14195b469908c40a26725a489956cfab821182b66cc7d07f230d2b62c6d12bc657c27fdc8991ff54f3e2e193cead7b02d47af86d10b161b2a9e6c78f26c215c49e6541b8d3a506ab5cc2cb1a4140562f996a927e2405496086c90aca227ab54c21f222d4a5e3c696bc8563445c3db82b105b93a1e0d781b902852e46a6c95b3226a143474348d986561292331c06f0b323a62015d6a90cc65aa43f99297192633840a9802b0e6e32d427f8f81112e1c9c15687010fea306c98188d917223144b6293a297235ae44a248d992e231fc49f88d9119e1fcc6498737196a13fc7c088970e4e0ab43808c690fea306c3e492fd18a22e4411496cb8f865b1655c89c900f92e461838b9111d21e3c3c8949480574a5c63496a90fe6324c3fa8c1b19c2054c4b295892d3a353463f8cb5005613fcb6256bbad763382b64c897089e2522b63c4ff25f900aeb63802b08be459ab63c45d00555b1697e8c508cc7054c43089650cc54a5e0a989652aaa562a8d6d6b30ae24a5a0c2c1ab030a46b2b61c1af08c15b06a62835b18810ac63c882b0ad7f1e34a9696bd906e27fc3db569f92ca5a7ab5dc8d118a15ae622f845d1dc2459aa31cbcd28c62ed2b5bd1f30d915abe008801314e95a7639b969d2d5d510635e9440ad6b005c2b856b18dca5ac2b54d6a92aaa4e32b4ec5f92d3a5364770802b112e56bab59d1ad00263a1ab58c94311863a0ab57c5f90e6e5a74770802b112e5aac94456ad88ba2512b55c737037206d4b5286d0ad5325940a956a783a240c2b52d4d92b0d5a8e22c8fb901115a862f986cb2376188ab4fc88f1285282e3c9856d14155a7639b894296eb17fc5ba569b88b64dec009800f15c95a6607b803aad2f351479e887b0f820b8c45c5695814a442a529ca530aad5a4eaee92c0ad232be45158e6a94a7294c50d4a5194a2364ab47cd170dde5a2e6998924ad07187c506918f2941199e3368667193559f67ff85eb0b7220d2b2ecc2d0cda2f8a1cfcc21073e2f9ab2ac2fb03fe093ab23cecb1605590e346861cac6f10b4838561785ae0b4c13d55f38aca502aadfcc79073230c2adcc5bf114556d62fc942cab57172445f542d8bfe1804a16559d870e0d72accc2a704113de67bc8920a2eb23848ba883889e30d0c278558d86860fcaac0c2fd07dd3a663648e990d99558e14b83ecaaab1ba47079369124200147bc81892a7752849605517850e2082a84c0fd09ea190292dc01324b5540e75e834511d9534e69a86bb0d7a52ce209829f2b7a23a41f95389867e4e22a31c09d012e2ef427f8528a87b076c8dd543b811615c29f5c0190f26518a10cc219053a0b72295c0450a554f961da81e5095d27e62b28bba93df24bc6cb89ee82a727e40a9955e8233032c08c4fb98f2a0d0c7dc53d59116141c3df526f888611148b35225a7e250f28b4c00f22d147de2f0859aa38f3b9c80794b29dcf0fbc1f681671dcd2dd63c98b74a25308c444687c09dcf0a7c0394b4f806e00d43e14a6b839e1db24fcc153296927be37492c1124e030477347a392f224a23cfd2c10d1a463a285c0dd0239) (ReplayFast.packedGroup 6 0x56146f4c8f91aa5369e4b18947083a369c47c8c2d17c6308c600918b245505c67b585bf2a421bbc0b84da79ed6258c4a38f010b7e107464d8c6f1f8a309c5f691a72286350c7178a49123e27b4533955d11ce4792331c02b12c63dac4a383050cc64ecc23081b52e2a1bb43778d351ffa3ea468b82cd2d8a20b4533903a9aa75c3461a4b959882326c64b8c6f184e2fb48d38e472041198e0158963121e2e441348911128e3dacb7296cf1e02526c6d28d53076e0ee46fb848b0b7216fc331804d0d3624942a39709172a57142ff86d097233dac4b18947060a3b845c892c3290a117c6f44b919b4e00ac4b18f6b128e0c1423081b51722239c81d97419a8621845334fdd9fba325a5c8cee12d3e3c843688b910dda5c242b8801909963d22b9acecd2161561eb9a812c84d3250c13489471e3e226cac3573f884a5cf60e88a50ae77250c4a38ee1112e561ab9ad6bd1efa15c42799734ae735ce43ee87d518315ce664887d718115cde62388d118215cd62c687b0ad5f21dc3ea96aea4eb1a5c93a52e7995e32cc60687d725cd5cc634a9730ae67327c0c28c96a36355b48d857318776245ab97d71d07162f8ab96c83f116d5cae20e90b6ae5355b4b93d5fd13fe20eab92c3bb12215c8e64d8c9718de329c6138bed084a5c865eb90bb1b055476a8e8942ae3f41c43b656b38776475a5c8c6cb0da2162c2b896b3172142ce4c18695216539ce1c58e728a8713d42e4854290ab2394471885511495c761c0838517d1561e2fc867f251206d40dc95870da15c6633f89f10c7d5c5e20e83d2ad570eec48a531b91ea3122816c5990b22239274ec7dd182500ae0158e9d0be63dfc37489070c3e386430e818700c6345cb334e9d805640b481d87f11c5e1b9474e4e2f92c6350c8a189471ed63c8449085ff10ae2aacaf48f01031238ba74ec02b20761fdc3f8902d2d5643044b191430ff2562498189471ed621c43e48d35123e0b5c88b931b0f6e3c04b678e9d11d216fc1a9812d00d60ecc53097192e2e5c6e47c8c9eae2f23e48608c831816325c35f8bed09fe5c5ab8ccc31180230a46128c2d171a13fc2ea9717808649e2b8ac9631ed6248441186ccad8b5b14473883aae2733244b08c78ae235c3c4b092a4ae1f23dc63b570d98462584616570b985e21046195709817a5acab83cc2f18023ecc611551d928e117c1828899258652146f4d51d001e52a20b8cde90bfe05c2b59c0170c0257a4368552192c6251c4908fab2a4140b6015903b205a25d43728e8b1a86248442b8aab2cd706240c784c90d9a16cc3c3502d805640eca6887f90fee1fc498187c92b465c1c2fc8cf9121a241c34191431a863c841fb86ef1a6a247c16b911726361edc474878f2d6602545ae966b205a2984ae4970918c540b6ad1966b16ba2984b589709180a30ec62a8c65205a4dc2b84cfaf11f22bfc64d89a32c355c1ea6887f12b461fe43fb87c914c242b4b82d5a110ee5c0462d8c0518ae317c62a84ff0baa0c5c68ccd19159a22fab80d0c12c525c04b81cc2911f2325ab80cf2d09fe1c347d0842518e958a6b7f8c82a24b3a2c372912514fa355c2c996291d315bfe47c8c24a2af31646138c9b18de455c6bf96fda1762f5ab7dc69721415be66538c9b12b231ba7c6c8f71f195bde64f88f519a55486a908e98adeb0c5c420853c9fd721047f556f391ea31ba973cf171a8e4b9ab78c38307362f928b0c41f22c15aae2fc96ab00555bbe0078a74addb17e436586c9230655cab6eccd710ee336ab59c08701160224b5956cf928e250c7af8f00ad6357244398ce88dc717cc37186870c39551e0089546a4f349e43df56af9d9211c464b56ab99f2241c4a3826912865aac78f830525115a9600796aeabab2aec1c7849781d2125aa48cecd06c1506e47b8c20a79f1a5485053cb8c9619645f6531783ee00f24f0c4ff13c133e62fc8cf90c7d46b60e8811ea26713fc3288f249cdb35cc73650ab802e041a7fdd5d518b133e631e918302592c068558cda901732844408ca6830b31bc6418c412d8e302a015c15300562534405969f16021b940c2880519eb215c4904b01ad3e2c046758ccf12c244cc63f4b01ad3e3fec8998b00901700ac4a6815321f633e440596e519ea201a405c02b129a43ec40587f32719202e0a9802b129a5ac487d8cf910164c0c8a188611a863a0c6a686ef1a6a179c16982d711c21edc44b88e70f1e46b459350fb8be61ba47904cf999f21fec9c64ffb92ba257c6664b01960231d267cc02b129a054c67c96e519ea2012134c94304d2251a6a1c86b0dda248267cc7f527190ac64af8c7884d34f3c780412d8d924f2c368402b99f23fec67396a5260600ac67581530f925b94ac48ccf18fe0ac412887fb19261754134949b2dce32946a190fb279e22847808eb105fe0be44a3812d1a6a247448c821f05b943ee32e85d519c221cc5ec8b97169a32d423884ff15723b247928d9f154a2b44387870b0a5222fc2e882bf14860c3c87d876c9a8733846758ce710e6239c2fc8e9d196a086c23887b71d9220fc6a1426999f2054c0158ffb2dca333c67596a505621fec64985d504a2562463f8ce119ce21cc5ec8b4d0f925b3c98b8269196a0ab423884ff15662ae476489ed1b3e2a945688529116e174415f8a43107e1db436986cb124e051c1fb95688563)) (q (ReplayFast.packedGroup 6 0x4b62fc86cd276619fc31f863d122a243c096850d1ffe159467c8e1d224650dc09583bd13e249dc13786cb1a6a247448c821905ba1ae441980b71f9933e63c6885723a63f3405b836703f60d1a366d3b312ea1b9474589211e9a345c0c4818f121e1b343c386910ad617a20b8c12902e200ac264d03b049b1e3442b87b12e521eca0b8d66102e204a49d98ee12b4600ac81d878d10ae1ecc264824d14c22d8441b887101024ef2264c78d10ae1ec4272967d2766568cb0584c92e4623e48a344c990ae1e343d884e514ce1ecc26d93b32e4613248d7931719f223b497994370762242c5b0854b1dd6170c9334cf9867e4a3a264d7231f5e2be4b609702849b0eec34b8914825300ac094824d0bf21a0c31f863d19f214342879587207509367708171099225344bb89750252043c7ad83b3005624543238697049a33f48808c631d32337a880c1291eb60ecc01589150d2e13244ba8ee102e225344bb810f0c8e0934530970118be316c63294ef18ad13be2128d7f22025572126ccb719c62e6c5ee8ce9190233446768c9510e61f5427f8bbf0baa13bc93c8ec90e161c3c568824d062e0c3c9c750ad99c652dc3eb8c1c9eb7582c7ad90ac9fb723e46144f5b899225344bb812902e23b84ad091bd2b923ebc57c8aff134629841b7903b277a23e4b5995ac86df28ac6378c271882457cb5791731c66320c06e8fe8825304a4264897512ee25340b88ee1113a00ac351903b1fb6189c2fc86cb0d9254842a783532416037489a80b5020a01b40c484f3124e3f3441f8367067e0dbc1b88f5b122a3b7415791f10c8e0c1c18492b52b92455c53095c920e656cc4988af915ee275c55f904d2c5d56ce9509641209a1f54ad952b5994e338c5ff8ce9190233446768c39209a47a4599520b8c7e482c3224fdbac163b84264894d12ee25d4b308a6102e25c8c7ed81292d8a5b3ca9b8af715fe268c95a950cad9f10948bc52b5a56a0ec447c8c2d184650b69158c00a56b2afc4f688f9185a308c619922b180250b436586c9028e153c1e992b520995b1647c8be2acc305c4ad04fdb899225d477081712cc23f6c6355661ae0605c477084c912ea25344bb91bd2cc254dc57c8a2b2a265b064e688f92cd730b45f18c1f01d244eab30d4c7196e329c5a88b9b17fe32046688ced18a60744739838b145e28ac4ed89c9154a292c8188ea90906121c30380cb0e1e0fec187971eac47132c3cb55218bf25c64b764fdba98e317c62d8c6717ce30ec632870d1fb63a8aa8ed6231895544e64b8c6f17da39cc62054af8b1a21baa42c8f518ed4c8e47a8cc69e5f23d45fa4663a98e326c64b8c6f17da3284386935d1d4504a626489191a6a1bb44ba8977129a3b840b8802b0cc640ec094914f01024c8c67e95a114c23a6463197392e093a66b80971a825340ec33183530992246469a86d312ea25dc4a68ee102e200ac35194850c4e17e474c820b043a087cad095c91e5e318c62c8c5f18aa30846338be7180a19840e880cd062e1f5c1918c5702520682191c67f0c7e0c8c31e4f2f94c2455c47c8c2d17c6308c7978c01084a53c2a42d4c72b425724a42952f298e5684a4288f92e4552166148c2d17c6308c797870d26b9198e69a84c912321bb44bb894d1dc205c4015866320764c8cad08a612b924ef6b0591bd1f5e2be457f8a2b1346544c8af88f92cc1457e6378c2722be5b02991c3bb043e1ecc3dc878f23ae13aa331c1710992246469a897512ee2534770802b2076198c74c821f077a568476e932318c6315461d8c0518ca5ce48179370a6475684ae48a61237a3ebc57c8aff14563b244d196df2a1a5ce4691966911f2531274cc5f90f661ee43c78df30cfe18fc31e850f2b0d198ea6386632e465c0cad088f9185a2f8c61193bd183d13260b88ee10056426474c8dbb2116244448795a306fe0ec4a4289211e42249447586010bf20fdc16d8f4d08360624ad08a610992023c048846702120df4991822918c6317c62d8c0518ca1c343eb899ca90b568c37686ef1a6a40ec8a18aab07ee0b5c53387b90f1e37cc33f95a12c164c8eb9188f92aca30c45f18c232e7e30ca892c42514a142663728e8b12420b6c8928f4d2cd6106a74cc1711dc200aca4289211e42249447388eb0bf20fdc488890f0c8e3a64a688d431556062426480912a3e509c84c9131077633f447c973318b142660f895a306fe0ef4331821b237a5c8c104970304525594acd95c91f5e1c3457c8af715fa2bfc4eb8a2b139a27b455289a316220d6c89d862907a60f4484c950d17ca313407181a3051e3a5274cc02b1e42243c4888921124a0b6c2ff85f91dc23eac4378d570b2e164c74c808f0a363d341dc83b7264552160b88ee100561bb43778d35207653448a18aab2b460fdc16b8a670f721e3c488890f1be60dfc33f86970cc646f4b9188f92aca30c45f18c2318725cf461951e591ea336a7fed4b1194d3b864b9802b121e40ec717c97322862184ba089210f1e34d416b82d31f2e52bc4724df785a6369e4728af30bcd2e4663889591955198e62c8c5f18b631546358be7251630ea134cc2d1846256461c417192c6198ca8e8963128e3dac331845f1aca00ac48894370762422c789890f172209a4b728f010d3616e42df854702e2450c6a18e2f07ee247c5338a6111ce1b440a3960b1b4e) (q (ReplayFast.packedGroup 6 0x38c460591f52e3e02045f694c70f821efc390862b046216aab8fcc0b072a3104a628d2a9c6340ec47e8265193e5c94b978ca72d5e320c64d870d1d922734637973f17da531c3e0862b1d5208a406e971e953338c4b82466398de326c4b08bb9165a26d402f8ac71532212c370880f0cc55cfe6538ec91456327c6138bb9165a020462093d50f7e1414b80573d91723d1c24457339eca0ec4ada572f92c65ca68a18d439a86502ab92ce2f19455c7eb828c408dbf1b7cb8dc1cd0ecd5c5657c8ad115425c543b5571983921daab8ac93708e622fab84c649166648c43155705867a3a4ab80c42b070252aab77d3c1126e310420e833d0762403c8e38eb906ee4e2469a856526ae00eab72c8f9185d5b3e43985d5177e1f5477b56c9982e0e5475d52d5861e22e293fc037006600d493f42599242096449152b5a56a0d140b792d4ad8311649bd845b00265bbab58c6972d57200cb5543018ada0c0295ac89b054a4ad43c9856d10795a6e22c969aad470ddc1be83b1049158161c08a2b139a347c97c835d2c0a18a2b4bc933125e10744388fb89d731e4c75c55878d221fdc48b55318d2a4d0a9c0d03b29a24e0461054ef871234aa9c0cc2302521c9c61c84250e0240ec372897525ba33d49c0893915f23b2490394c2a70330e48d19369228d099613291b5a9de30da17ac28505020bd41274d9983a20e2c7398e69206135463c691b484cb09945acd4d120750996a778c3129de3084a7795311b3230a40948b592b0e568c3808c3504ca30e46168c2318021094b25970120762bfc0408b9993462e569158be284cb561c5ac8129186a568c3a38d5107624e243808c39185a308c212964b13c2192457c8afd184a27345528b95100644ec3148be301ba13d40e8837b06ee1dac11488e9068217249c08b991ee2136c2a382650f69599e57c89cd22753666a778d9918513ca660394bb18793666a7781292a62561c5ac91bd2b461c0461c8c2d1846451c61a8c1f13c219247948c2517c62e549de4b59ab0e04a46148d530e021cec39e896316b22c645d38c2d184630d45d486491e6a418461992ef1b325bec6008be30fae0c5c79285070a0a40ec8a183f716ca292c4e68ec90c56348c073966181c63a3a5accd5318522d64616562f97ea3edc6244b598c922e9c5b18c23186a2ea460f82df16b230047db8be31fee581c61284d5185d3ede7548ebf1ce5366640193310762245449f963f0d2e09141bd8375068204225acc7d7062e23441c48a2d145e28ac6f28d451392292c6cc8b591c7a3edaac3ce2f20754a5e22e9296aa6353bc613552f8f963ecc5588ed4a9df0614a98547d875e51f267ac6e512ea33d293ac3b71006245a7c4ccdb10ae33a20c2d71b2a5e53bc0c287270e023e244ba86e51242249416d841b031e064cac388f918de325c6538ca3084a21dc49c8af915fe28ac76489a32386302c93a8f3b190549d693a93312a25238e75f9020891b238c24688dc830b5c6c7c481849e13113c7844f89a9a23e22967c3b90d2e4b3aad9c00f002656ca94bc96b112e25120c2d52f2b0e53bc47c8184972b1a5c025880320ea1d2c0dd81b11fc10dbe007801300222a4a0c2c70118de328cac28185194e1094b27972315f22bfcb5789a319060dbc85b869707663f046054185992e31bc3808963172a3e2489886bf190613fc3ea96071816061418b908b260634644388873128a328422e8857252d581e1dd8fc6ab6700445724e3f908238fa5cac96318de0fe464d94c717da2e540e895b31816586c47b87d7149a293c64e8f3d154a1d9c3698921107e215c74f95d390e63282ad9c3b126621a6c489533190064cc25c8cb91196d561e7c48e2f92e61fc4717890eaaf325cc3ff9724aaef2a947ef4b95ac022e52aa6c5930bd554de838876aaa431a4c0ed8784a40321c490054ef825254c202cc5e100b1530649595369c93215c7244175802a05d23cdc66b0f35127e4ba849e812b005404a54938dd2524aa4bc739292d290e04c8a42a89f256ca274e23837a388a19ac3351ff14ec63f993b0a5ef255497b51c392ae470aa59c85f296552fe3e78470a9771f5caa153178f264c5a933c8a72d61434603092669c07527c8684b3792fa2cdc7018a7ca9570d7407780ed29552d669d38b589e93502c7a453f79256581a4f0c65113c105d69fb81748f3725843cd449f8d0e127a941c65d25054536283914c812b0d0404a479f8dd21e7aa5bc7cb2d2d0c7604d831ca6e30e549b85493aba62832a1fc5f12a99290e00f8a428b071fa42c14e23811a524a48fd1d71c450cd648f8334a1e3255487852f78c924bdaa15c3ad264144a63e89128a7df186cb335337837a530298bc8e72aed4bce48f942a96671984599517b8daa45ea863d0d1218d4b8e325807ca56b226cb51528f91ce52ea93bd5791a79499e16d943ea48717c499b520b8ca24fba831c79520c546f61e291bca2af11b4b97513792e25b22710c7911c4128363748a0ca26b23f492145138b82144a1f0c3e1297d440625e92e280c30b6c0304e1d9a4e26b46868e1d13113b161da8ec49eb7215c89b4ee18e1e3a660e487669c3b21ec11ac2350f8133e643d82ed0f811b3643c8d0c89932214137c2390f8105c63868fd6825b107459341299dc204a401586cd02e204b42644219991231b46128bd717d5) (ReplayFast.packedGroup 6 0x1ce4007870111d21fe4814890f06fe0ec41dd8b3326ae425448f4b339a6a247414b8f84923f05bcad18927082a036c05f80dd2b364fdc48f8af8937f307c61e8c4716662f9248fd32114564f6c09744eb8bf218f431f96bd0b761b4206bc55b2b4616ac2fc88ed1eca0d0c1a280d7193e2cb45bb8c9b18de309c6518ca715ca202c620842b070224c47298afb15fa2bfca628f3d154a268c3fc97472e965d3432386830cfe5bb441f8bed0d7e1c04b1b88b681af16ac2fc88ed068a0d0c7b2855b2e92247c341867f01ae13ac39c81ed1a5a5a144df8aab0dde4c924dfc7012b465a1c3698d350d7a1a6420e959b2d5e26fc57e9739154a332466f8ed3191934b61a2834315364e6c993801b14e62a9c56e8a870fae4dc2275c67f0bf25bb43768f492286241c86f955709d61b4425d9572923f5d242d585f91eca23b41a283430ab6568c82e974f0e021cd4b428d2d0da634d435e8699123e10741de8b6d122a1f24acd89bfad5e2be457e8ec9154a4b4499094e32ea63b4cb248c8c923f16acad1855b2e9217e47b288ed06860d14ba787010e6a34b43778aab0dda17ac82e891f0fee136c4df4d2d8bf223b41a2834320ba3d943cc9687107e2aac0b386cf1efa130c86f86410f9203748ce8ce3190233b46298c1d1f1234b481f519dab924674a7195a72ea7337c61a8c1926e23392a71cc79180e538c63d55a7a78210ac57c8afb14563cf41ae8e9f070230028cecc4d187a313cad38c02923f5d2402885ab0bf223b41a2834320ba3d94ba796850e02156cad186d30dda1bbc69a8f490d7a0364942829707e2247c09e841d06fe0374ba98ccd19a23494623919d1ca55d4eba996af19c632046768c53183a3254696973906ba4a1c79e8a2caea72be457e8a2b154a0d746278ed3187d5a1eb4389272ea31584a05574f8bf2417431e863f2e8a12ec26180fb21be1b2436886ed0dde3d247f781eb2286242448f57498b5617e447683451eca1fe4ba386830cfe035cba4974b2dda1ce40f6974d15564c9620a9324ae9b1ec449384df28155d2e3778d351556087c3d9574991f24e6aba3c7f90bf223b41a283431eca40a4487905d0776035cba2873903da041c32084bb0f622aac48d891926495d162fc863d0c7e130c4f886d08ab7156c81d574385ae089ab9fc5f90c7a460c364568f85f20a0a59cc0fd1671534e19e914f01fa0ecc86c873511ae01aa9bbd68f04b100f601d803d06f13c3e2fc8343068a41742b68f0f1a2e24649354f0f9416534c787517d8d0617e48a780fd26ee1cd49b086408ab7156c3c68857281645f4493562389be1ec2729ce53126116ae2d5903aaa3f511419a54d19752216647c95b28b5753442d5455bac461e3442c85650ab6547c207562390b227e275dcc7b28223aea2d7c2ab07c616bc367962311d93ff67fe973391ea5cbe6698cd719b6304c3eb9522ad5f572449b566b89fe4e8aadac8810fba3c9aad3c3170a7940fea5d8ab11d3d156e3c688590aca57f42078edf2b4e156c368816f207d3fd63fb8ff4ab631edc03187b28b5716acb81517d9a6a0a7cade95b10d820fc2014c7d500512a368608081298d16ae2d59073207623f41328d2d1519453625f801321ce4c149938f6e9da329948be89bc9a5b21c4717972f1da233b4ae4878d10ae34b2768d72f1c5e21c43cc887310ee499c7c4878d1a5b34b441a88372ada0a7c1538d36951b16ac54691789a5b215c3c6972f0fee3d6c3d884db09ca34b4a058ed0951b16ac5469564953349941554a8d91fa099481d972f15322be481d88fd04ca56d48a68c390e1a05c449b913b1866107460f878d10ae0cf48d791c71d7227e454655b59c5e568a4dfc9bf0f621ee42a682d7059638843c78f8500714efe213830f090d38c62ea8e30a4ab0cf41ba513b8e1a4efa718d205117d2a664e685ab207623f413296af114e38c48a68c2d18721924386913b274e18a406e8c2509ea1fdc54c87d718024954b35833d07625c14ada973306ee0914121878f08aa5cfc5464a99939a30b438693a7184a2c645d388a71d922a64600974317c60204b3457439d9219244e6870d0c521414283913b01c61c8474787c095332734616870d274e30943fb86490c5213d489d80dd1d92495454c966aa4ab0eec02586971fc249542a58f5709ca023c2f55741992a0204629573fa4ee05bc37780db017d5c9628287bea08713fc8215459a8b20472b77c7f11aa15abe81d914d1c5e30d28a6c8f90b5538c681d88fd2e5e0992331c73d08b6251a2d5d03b11fa099464f97250b56292c5688af92d5e31bc64d972512c238c460587d7062e22fc35f866301023104b978ca70e1a4f02331cc9b18de25846058317117e174c74f8c270f321a8cb0d972f080610143318ca69c63326c718914c8b5723f4132903b193e5c942d596af90ee4536b978ca68b5728ac47e82652076327cb9288a7184e31bc64d972f194e5abc64187f70b561f5c6058e3115fa2bfc55289a3229a191ca6383bb0102012c62083811a564f6c11480dd28ae3f840468f56a29b1c344e68a2b12c22ddc5dc8b2d2c6e18a48a68bed0a0a0204b808c40ac6f25841cb81d10ed622d424484870806101421796369c631c344b08ea32dde32822d5d03b11fa099464f97252e5e329cb578c8319361c3476489cd145631bc6138bb9165a))))) (q (q (q (ReplayFast.packedGroup 6 0x18dc0278e410ff240ea720cd35048a3bb41bd4d35897e515a578c3b115df40a481d450b8b56142c33f80d702521cd481d85f90f1a215c7e691af081e0cfc2b6905c8ab70ec47e0450b8b56035c81d81290e6a1e3442b824d1f9a103c981833f0d761edc69b82d723090cee2158e5284e70ec47e340db8da245fc36540d78ab6568c2d585f901ae540c06d946d04e63ff42d5867f2dee1a0c323833b0e024fdc57e8aa515dd09cead1855b01ae16ac2fc950301b619fca3696f70d06191c44e833d1eca09cc6c28fc50a16521438087350c6e18e47f7899d04520df446b84532d0a1e5a285c5ab0bf25724b7b88f51b0a31dc6638cd718262fd4645804303a20e842ea928724f22b4427a89d70a161912577c6392de61b0447a8c9b19462fb435f81d113a11b06665941121a61daa31ccc77198e335c66a8bf5191607442ea89d0867716ac33f86830c8e17e4a8196ed0da61bb469a8639281613d419d46398d82572413c96f31dd2446c3df8e410c7210ac7a446c1a636310231ccccb2822434c3b64279ab92334c63b8cd71892322c21587d504f10cee341867f009e55cc3228107011a06e41f8968915e22bbc127927084e717e47b283b11ec60cec13987350e7218dc25f9704867719fc31c9361098e5c14121808a84e70ec47b185f91eca0cf4341867f009e191408290e704e61574265940b0116090c103945707e6241c3608f2084e71b242e386ed0bdd036e2ad80d70b5617e406d827306761c0439c81070c8213d42d74f4fab924fdc57c8afb1d923cf48248c791b43368466e45afab4651b49fb8af915fa2bfc7648aa5134616bc64f8c9d1606328a2d7d5c911ea334c59e8b8718ee331c66b8c2f17ea1efc3309636867717e431f974513e2041c36886cb011e45fa139c0db01ae156c44e95a30b5617e419e8f651e9e3e647c284531f6618eca368fc50b563e1439a8701009a17e47b28273067616bc48482592a9a15142cb935a9f672f1c101837c8b5f15242608ef08677114c19e891524aa1f2411482fb07da0fdca72833b06db31e44ce8c7a86770cec4ce96568677572466e8c3328221f04b6b96c884e757242d58f8508a61cd438085f91eca0cf4404948526c2243c48a864104e60db47d98fef125e2bdc55f9005124e104c19d8307040e16ba802c83f123651827f7cccb19ca323c5fc879b182d3ece6c28cc719ae33546458c131d363bec9434f998bf23d9419e9501098e417410182071f32143c46b968d07da0b4c19d4f998bf218fc19e88092e7e243c48a891d06d60fb27a7c5ab0bf23d9406b855b2b460ec448a87c91ec63e14a8084f5098e41749c4841d1e9e327c6538f4919413d3ead18f4f23c93e1639a87390022525a7b1c33d08a63d8a7a7d5c90bf2540427a84c720ba4e2420e88f504f13d26abf8e7e84f3334c66a8f9f1cfd036e06b855b2b4616ac06d8c9f18de32746518ca71942202c42087cb04f23104a58842b0776564c8e48afb10063cf48024279a9a6453c07e917d07661ce47a740db8ab6035c2d580db29a609e26d0ccdf182a34b64208fb2966733749b98c16954f0e041c48c0089d723dc60f4279ab465cca0a2ca2b1f31036ead1855b01ae16ac1dd91c910064794a42917d1c8a22742fc80db028a00642638bc70c7a037438093f715f228ac98d842b154d09ce69a86bd123a0a5c1f94241924e166ca05414591d2568c8f294850f9222742fc879703fa081c13987010e6a1ce49fb801126c22be43208a2b01ba13ac0a28d350d7a247448c95c124c90516a4286cf1fde059c0f5814504f2090420e931b154f247c6d044eb8e024fdc57c8a2b0a9e1b1c27583f509322a2c20e891e95175c2c61a491f87020d7224ccc49189a210462742738bf218f431f973f0a2a03ec48e809108d20fb206dd5c90b560eec8e4880322fa1f2472285f911da0d0c82e80db0e021ce4b4293f715ee2bec55f8f3d04e620fc7d5891909d64a3406c92950a9e206c0a286cf050e09e413583e7060d09ce1dd96870dde34d435e80d903d61a64190849904e60512275d5c927ee2bdc9af8afa81b717e41a1905d0c7a18fcb9f84c30a2203ec87386ed1a6a3d2448c86d106420f9ca7e40d78ab6568c2d585f901ae23a43c7879101b6417481f891f02de327c64d8c6f184e329c40584eb0e021cd439c892f2b662be457f8a2b13462a2c696971e951705bc27587350e7256cc6138bed0ff22a9c4878c41166610ac9ab90250ae20fdc435892681b7035c3c8878f11d2156c2d585f90c8e1a0c33f8a8b01b61bb43778d351be6502c55591431f0a241c16587b881b705bc2fc8d3d26ae1cd431b8571017e01bc06d4add843e1ee2553c16f0bf20ec40818e07017e114c22a80db0dde49da545d5a315362b5400d8aa715ba2a1c0458089010e2a2c549928903a2175438089d18ed627447eb491f81ae1e443c788e90ab6568c2d585f920ba05bc27587010e6a1ce4007891f1a5a40fc1de8b6d122a529c3e480dd212a30e46718c8119a2314c60e8c9517fe0e04119865d008603349695095a7ee2be44eb8a2b137e538c215902f06b940fe3c785f90f2241740b784eb0e6a1ce400788e901ee529c05f8edd0fee44c409a8b3326ae3df47ff91229a5b05bc2fc94d30206114c05f83ef0326036a48fc5ab0ab6035c3c785f90f2241740b784eb0e6a) (ReplayFast.packedGroup 6 0x4aac0ccdf1b923d9c60a557f8d1e198aab9cab1229d55be567914eaa9307ac0c681910c3d54c661288f7191554065f194fd91ee2fd2a71c78d275d534e00b8019068e40da69acd351d625a3aa4bc5f3292d0c8614c8321060d52c60678620a92f577430f54859e0e1daa98dd31b28db4ddc7bf546189fe175468c53bda3e64ef441c4e1b84661f745d492f91c3628b2a16d29525f54ef68f98a8310794c6e98d873b21f54e6e3478e44a6b72ac4943531ba636555445089430e7a4d6c0079322a70323dcb52537398f22fa46388c6d180e4a5461e4fcf8be6188caee80d509963f3a9afca8300c54c6e98d894508b23dfa98dd31b26b71a3c993c00914194c6e17f830526364c8a992d2f107e14c8e2f986e9124a00249788622a63709747bf52f58d16200c4874d758fee35d277bcef708e14b4e9a496a4a08719543eb9042a52b13fc9d182332ba942664ba9098a513326cb0d8ca2a4e328ac48f51eb88d22a628f2cd5726ad46be0468087068a2a6654c83f48ee31dc43ba890ea33f30bc6568c4920422fd28ceccb71872314c8108bfe9cbb397464b517f90ea457a14dc29b07e545f664090db1839457e40c956f126144ee6428c8919223a8c647513992ee02927b1d1570675350e89c8cd0939f1c344e7913a8b5725fc3ff973084b30ec47b1418580960eeca8a41298b5606143918259025106162d588fd1a8606128acc1af0f11453e3eb8e9e9a87350c81d5143987a255c6274d439a8616aa892c78f0f22022212ec34504b9350e3728d42a24708cc43b8e529d3b4beca2e836f13862ea4982916901d2193c0668385008608cc9694d7b9af6322c74e8cd2a2372ea48b489a50026270c982937115354256009800f002251741b789c322d256d454d4185830a4e02824c3b903ca54c281fc78d053e216c41d501f8d2a3914797c809121d350e4ba8d4312493a2e16c87b10b1a01ca5acc7d51e910b663da82d90f610c06046808f0601198e1dd902884b325d43728e8b04b2029420a940b0b26355c3c387812c3e1a540f345ab8b562d6439b866312d65a74b9d890e97a3111c4a346638b562d6439b81290e6e258c7b59377128e198c22b8f011aca16fc7974b45968a2e3c5e88d28a00b2cf45c38bc91a512d665ac80d69f930edc4c08fc89ffb25dc19a80a49ff7119cb1f4fd398be5cdc63a45098f2214227d6d58107e53e662c88f8591ca236c17c83329ee3332460887dd23d53cfe3c7879115c9035e06b903a8a1737542854f2f8bf255cc3684eed8686467a4dfc9732665142eaa49191126504be0978c830cc22faa097c65d0cd62fb206bce2f2b42142c09780d702521c04ad18af115f228ac4df4dcf8a9615242c785ea937f568c53089bf20e621dc9de4b6badd2319a4dfcc9f1ff6457a285c12f01ae04a438095a30b5617e4285867f10061b7c53095a115e22be457f89d714563b244d18fb316d63dc44df837f12292dae06b812f0b56142c36f95a102521ce439a87011dba0dfc5b549bf9b9e41cc58184f50c8203744df8ebd86ba42c4b194b6b9f66568c5788aff13462bf45528af914c22dac6e7cffb18de2fb461391a718b12dae5b586612d892dae51589d7162223e45b18c2118462f8c5d48c1f16d64bd40e882df08760feca9b4af1abee2bc25b5cc211643373c5f14af19f5a57ac49b46df900616be1dd91c88a1704bc06b81290e022bc42d786470dbe142c06b81290e0204bc57885af0c8e1b7ca3695a3164223d464f8ffb18de328c5f686bf10ee24dc0e8901e9643334cb6e8cd716d62fd236fc7f916423ecc12886df1dda566c12886df1dda568c8278ebd15fa2a943604eed98de2fb41c58c409d7b568c8278afb1e7a5724027825114c21b7c83996ff06fe1f540148fd3133916be578812f0b56035c09487390e0217e47768f2f0b5e13d432081071c123af47e64f2f84a240a41bf8fb30dbf2984ad195a1209e2bfc4d186df18de2fb46208c2718b2074471946dfa09e2bf45528afb1e7a2be44eb95c920e65b1433091590dbe583436096ff0faa17542e88029133a274415f82e303a226ba360c6c118f53bb606b8b210a16035c5908af1025204bc38095a328da3bb46378ca317da310435f8c8318b20744822866b203d3bb67768c792bea337c6468bf703a22bf432e85d528e53bb679f88771e5e198447a8b6b98ee322cafc81d10baa407a590c7f904992bc62d5868315df0eec577450ba646326a097c0d702521c042d5850b15e23e6433f8f8505be3bb4ad08fb3025e0dfc5b6903a825f568c0978a611642327c6508bed184e31640e883f922492c86ae495a320e654a457d8afd15fe3cf455289a31642109447c942d17c52c865908b6b180a2f9c3eb83171d3e48ac0e886610dbe22fc9bf8fef885e41c2776c67f0bf203f41d991c91dda14dc3204f9995e2142c2d580d702521c047f786831f313fbe57880510a16035c09487010b563bb47cccdc92b463e646718ca7190233446768c1d17fe325461c92670086074433080cd250e2b644ee8395023d3e660978f991f67559464d4f99ab4629847cc8c9f19422fb435f8c8303a219ac4e84f99ab923724ad1952915f62bfc79e89a31e42086447c928718013c8662b928718093bb607e83b31c830254a8a4af18b562bc433f855a95e30ec42d580d702521ce439a8af10d06)) (q (ReplayFast.packedGroup 6 0x9b43da42f3a35a527c49f80a309ce4b042f991530d1a463c39e873b0a120bccac9800f2d3a2a62179d4f50f56028c8d6949f127e139c12e82f305f60a1c39b85f32582454c346918f0d9e2e04ac48fff0a9e030467f931b2c424a8c1a280af06fa33ec1e090c915c22b9c574879f157e35144ed804d0a8e1f246aa85191041432667d90c912091e7e27392c1018217cc8a9868d19fe1e7a951c5f3235a1cdc67f80a322a61a3427392c1231e1b3c2a7949f127e0974143962105e60becac480c126364bc4493847b107e0f048648cfb120a2b845738ae9157e35144ed879f1aaa207c28cd3fb10e614626aacbf717ca550c5f0479f95d2276c67d87fb050601043cf88f318522f8c074811a84bb09746aa51c7838e41c28d6d31b2acd442e35e93f12d125a1a6aac5f30c3a4b04346918f264905ae3748921124a05ac16d886e9703130c8294aeda216575a403c807009a151a565c06f09c617cc30e8d5525811e7e6238be5235a30f228ccc4b2d4e31e20b5c5f309c616343cf86ce81474c6c57691c70a3200ac05185f317024a8c37484330d921b2c2b2816102d601cc42d86c315954a8e98d8aed2abd2e0628c91c700562e040514aed8a325ba4576527798ae3184a5f8c5a95db028c28c969f15da471e28c80a30d8b1b1491241398be604e4365511f995652fc6634aed8a3200ac05185f30dd21b2c57686c9170215940b095f102d601cc68b8795124e1b0c1fb82d305ae47cc47691a12582187410080d5026e23cc13f8b5c8d8b1ba442f86c4970317cc37496e7086655f427496d51eb51466051851916eb25a484b45198e4e028c98d8519129a1ba49b48bd28a335b2498d87370e4e0ab439d85190e02028c5c08c931f02333c6708cb519d64ad444d84ff0faa175453c8521099e1ba42f992c7141a2dd4aee869f0aca033c06980891a2e57ba5c0c0a30be61ba45c0949f1242249468b818903261b3c8f992c69703028c49d86e90e4e1cdc98d91c70aca447c34f8a0d23b22e043c691852606064c745511f81464c6c38087370e761cf4393893b238e15942b682ad0be643ec88f91f30f1a215c47695e5005e0d0467d91f10fb224144798adf267e30a28f8c8f31849447e96380cf01a6345c039911f2545471ea5a878d10ae20d287dc8f318613c4649d893f0dd21cf42f992b524ee3bb4ac9802f11da471c7ae885d10721b3c1f189268273463c96040a38272028c4a690fa9c9f1f4c3ec8c9095ab2b5466e4d8f8fb211c2051c1392dd2028c09c931b0be61ba487d89650d962bb43648c7f2306363cb9f86450cee27c40d980b51c9e5b9c8f995192aad393e2f986e90d921b2ca2595ed231e4b1a6c7cc9319c233ac3ea8ce710e6333c2ea8bd9172e0ab465a96f709fe2efc422884324f22ae47648d9f154a2b442908029250e133c1878a43258e1dac6c7918f0e1e043c9c74ad59962323ca5f8cd481471ba405146c38f2208743d940a3ad922b542f981390d92460c36580a32e7e191433b80b50366439c4f88f1123e216fca8d944b1a9e47ccb7340a3a63604e4727802b2dfe1b0c26788f32c4230946148c33186a028c6185229a79a43264798d049d172aac039892705ae1eca727c13915aa17cc36586c91a7a059c0b691f12d3a358472783dd124e2aaca5a4e4f87da502c2ae93469ac30f8c6b0892695db25a487d4ad5ad9202442f685f302721b247be808d0d964c6c96396a1030e02c4a5a968f1556449404487b70f62086c4064a9383924812361c5f325821874aee869f01a6033c3618e8a82735b2409c4a8786860044150937b07d904e637481388d8f1174a3e41398d8e04e498d87370e4e0ab4a4995890d3e2a1c2678a93192632d46738ccf19d6338427f87d50baa393c5df4a93a6361cdc39382ad0e0223cc94f4a878be64b04aee80d3019e54d4555878f0f22249c7a6943a8d8f04e4393905b0e6e4c6c2f9949f127e142436384cf221e13849ab8a9b00362b545768acb1526028c54346c78be64b0430e869f01a6033c555968f04825a7404486c7153104e637481390e7a52bc05e94a0a09724844928fab245102f605e90c92ab6412aa57c1390e4e1cdc98d85f3258e5774b7f894d1242249416d94aea21725a488541398dd24c6cb60950311d25c2c09c84c10f2e0a841f687370e4e5c7c9254139a6365b0439387370e7a1cec2f992c10c3a1a7c09c8137100a0ab4b8f8945014a24844388d35107e2f4cafb571f929a5bfea5a96feae171cf439d959300221e5ab7fcce719d6336442096f6aa074c6cb6096ff1276540cb83d24b1249540e98d95032d831cec22c96c111de3e02b7fc9452a0652840b3910f26ae253498d87370e4e17cc476969d281220fca5a96f7992632d46738ccf19d65b3c67055038e6e1cec28c8727263617cc47692c7141a540c34f969d01a6564c26686c70ac21a6403956f38fd2322ab76c7e119b157de6c295332bee5354aaf55f795ce3cf4afb56e992ce43eab64c9652aa95af67a38b04ad5f31b461f8b0518115a1e22c968701115a761a1802ead1f2aac493975104813d560ec8f54ad1b073c2415687868a5102b42cc7518ee31b4b1fc7e11cf958ce0e88bf4ac3f405499755f9aa924d0aafbcd852beb22e4b8395d591ee54aa98dc963263556d619e9440ab4f0e545f054d78be6535aac9c73b0e7a) (ReplayFast.packedGroup 6 0x1d0405b803b21ce226c6e35111913214526d2d341237e064c5554a1392f24c2a3bac6e90de631743838c5e8e4b5ae49f543938246190a034c09300d20e4c6778ceb12aa255c6678c7f166e284a1c9c09300d22534a338da51426060681c953e80d301a43ba839318a254440498cef19d61c046738e9b15f2273459b8ccf2222191c0c0872519d646d6649917f8faa33820c0c6470c0a024c6778e9b15fa2a9457d8f3d15f2273443a8bd9169a1a8c0c085d519261c96339868d0e4a32d2888c6e9012628348ec9493294253340c38aaa830306043b14393a9ea1dd40348b370726562a529d26719c50e4e3ba911111e6341460f86050e021a8cae4952915f22bec57e8e4d1e7a2a945298c251366191c34683931209294e90a8c33163230b433485d51d42060645b876b0302294a888c09329ed294e421884522211dd603494b50eea284e2ab938c8eeb339c0498cef0e02314423686a3199e33ac43a8cd91d362bdc55f8d69265e2bec79e8af91d92210467b8ce10a7a444c45b94b7160652ec15a83190b9a12dc52947259d522ff22abc97d0dca5a52034c7010126054c2ab8a1319ce33bc6288ceb19c24fdc57c89cd1d9252ec60d92630faa324c8bf87230e4a47ec65a8ca500d22ff4349804b26761dd4b9491b4a4c7024c3808cef27ee2be47648a2b19ce338463f913d18a22f645a68f4922fe1c8c65a93d50a0a5c0461b517f8126261ca4f95109427155c3808093142633b49fb8af91d92024c47888f31946498c4c3949e9427155c50987d30fd232348bf91fb29f545fe0498987293e53ea509c70114261c8c47888f322fe57249fb8af915f628ac7648f3d242a498c5968c6f1882327c64b842b071a5c949ea94aaa4c71c8c8fd94c2a2ff024c6718cb7194e499c73191fb1929284e0498987293e562a2abc70101261a8c67b94b5169a2e5c5ec8ce719de3144675913d18fe3364670887310824fdc7a493c50a7a45fc57b8afb04720c542d284b713da2afc79e8d69116e15e42ab8a71142608fc02f926302960ff47d853258026551a0eac19d02f2075298dc457128d2a6e009800f00222a6a95ac45d128d4a8eac88e34a4a7225cb5652499e8e48aa23ccc9718b231047ee84792a2547a64f6955ca35b4d6c76a40db82da036a892c86511bd442e63c8c8d250e305287dc4cf0c15199e3338bed0cbe2fca864d601204540d6b0a950c9fa73f4c664503190c61ec2137c87b04dd408e64d8c6f184e469c5f64fcf84660982762cec51f0307dc1274f11989e0e1c61a4f0399462c9c6a6845f2b65393e95c92489c2f0b2c1554d99862a211445c4d5582ce2aaa680c3f908420a3c99590b699ff41c445f4b81806e00cc3168b7a8627211418988b895db1fa43f58c088fcb07445f547df8fbe33ac66b87e519211f7e3ef96ed19252b2e62f8c47083e31d23efc7df2de520b66b6821f00e51c3e3878f02904f0e34680481f9a8e52ea40ec5d11c611eae66487d91911024e04981290f55201e5f08fb718051eae04995110126562a3cfc6bf19451cf67278c8d0fd2337a291cc971946320c2918c9e8e770a8c41e473783d212aa299c68d24a50b6622e8247067e0df2049d6c90a66024a051ccd7198e2fd4609952b16ca31da049d31b0146024c273956681271ba404982d901451c9e6818cfb186d1b9e3fd942486431174a43416babf64ca45f140938e7a1cec39b809301464c6c2f986e9141a4b1c323868d02d657742b68b7506421e34a9a819323090c865c08fff01822dd44038321296a333c6348c7f18a232d46cc8bfc86432dd48d086bb11da20b441389271242064c978841b127e003c12283208d7702cc017416b9e224dda049c0a301262534a4f816a8127024c299c7272dd114662ed85bb0f0604c42a2409381464c6c04984e72abe028c04984e72969024e04980a30dd20b621dfc21f04f90bce1da902285b317ccb21813884ef1164ab14093a6360bcc0498ccf235a1ba405184e70e7617cc96095dd04ee005c28c857084ef17cc05184e7258257742a7931b22a61a345fe80c10c8e339c6348737196a33ac7c0873b1f9e4bc4ac4949f124e31fc49f893b107e36644768ce118a209dc439904d048a2afcab78c1a84bb07441c5903081274c6c1798f8108b2028c8d684e70be6024c9f886e70d7a1e7ca208297068a4e7c16c83bf2905024e98d82f3186e3e0422c8ccf19d6339c05191ad09ce17cc8a992c104ba191c34680c1231e0a1c17d8bfd0d9e153c2998345015e3eb467083f710e64c6c39b8cb50e02562463f839703a20df4628903113aa275c55f8a4b1542024c40f45338be6028c8a9868d09ce4b048c786cf0a9e4c6c5fe8f8108b2097414380c10c8e30dc39b8cb5199e33ac67392f108f63144670838510e656244938c7f107e074440e91e920610bce37482f285b31aec9f880a309ce1164892910b05b214cc5d2479f88ae56d21dfc0a309ce17cc3468621019e1aec39e873726361164892910b275e2e943fd8537077e57e2179c5f3235a028c27392c122a61a348c786cf0e6e33fc39d931b2b12527c49f893b05e614642b8801700321e3c476834721f653d43d5959304ee09143e988730452420470b89048a3321ac57642778be6139c96091530d1a463c36788e9016654d4565903500da15c400c8347055e0dec18383c304ee))) (q (q (ReplayFast.packedGroup 6 0x3b9e9228863011e4f22578c6f32e0d27c64fe842b0eeb49c457c4463988e1c1c6224101948e37545258a2b208e43d475e40af8cea089448a83b106fe16bca5b897512ee258ca4980af08c6139c270924502023e1c3a8d4b1279104064f880dd129a17c47c8891d1232087c36187b31eb6417447481010ea23eb48f547518ea232046688bff1872314c63581d10a5f38cc723917288c70894a5b93191f22246456e40af8cea089448a83b10b5e52dc4ba897712c62534a4985f108c64c643108a0d29061bec7c8918f002a005c05780b32bce35bc47684f5029e1c043cb94b30eea537a231c2250b5e19d448a83b104d652dc4b1897512ee2534a4984d909c6118c6c08d6f09ea143c380852f0e9211940db8af11cc3502c6ce83ee8a5f1c0413584e312ea25dc4b1894d0cea17c48ec91930e72463c887852f15e31dd49368c388eeb2bc457c8aff1d92268c73091bd206a1dd46178f43186939866338c611606318a3bad51315e22bfc4d191bd206a4a9463b8f4318f911ce2398c468a5f3c3ca058ee71f5a11a2231c675044a24541d885af08c6476437491b703764f22231c2250b5e19d448a83b104d613641bf94b712ee524c2f88e61286a14bc231806d0dfa3e1c9c992f12c064f240468337288e1dd23a8d5c90ea23d2e7d795eb12611dd637e892711da1e547d5446384d6138c7309435029e13d492189f109b225dc4b180730eea4e4c08080b7001e3d4c48e8fad08c51dd64f880dd04d6258c4ba8977129a19d42f8905d01aa187c48e89192bc60a6c1b895c91e9628ac57c877527ed3d4ea1a84f5248603744b1897512ee25342f880152726040405b800f1232499447683710f2e41e44388f4b14562be496587759f5e1dd27a5d2671d7a312c6248c3d0f96550a730c0dd12c625d44bb894d0cea17c438081bb2792041c3a4861f012224742348f5306e22bc43a8caf915fe28ac4d18499aa363af4239cc1f17ca30f45eb8c3a86e333b46408cd11872314c635912f22e6391c730426b8cea51fca559244844b52dc4ba897712c6524c33a85f10ff2200c484822504f203f4875930b248a17047168a0d250a1d2477c846504d60dea13cc7c912ea25dc4b1894d0cea17c413c8f9126323e1c267924501a6033c06e80730b2e1374031905d08e60dc4a6f44739dda575a1b8c47306e2499a239d5c9145a28ac6a28af927ee1c04a1a84f50f7e46444984371ab9241aca8d84990baa2b445668a631baa4fdc23987010ea244fca1a427992c61f244ba8977129a19d42f882790c8218f406e80f701f61c041b894df2b924fdc57c8afb14563cf483592672a36126624c8c77185e3d2c624551b985a31d47a58c46a4cf429463e8c35123e313a24cc4991cf941ae6128c6d187e3d2e215891e89332a2c42084992056247c63d437180da345c1b88e3f80c628321b8c06d1a2e41ac3a485bd2966546a13cc07112c61f244ba8977129a19d42f884f52306489ca1d9319141a1b4c48c83711e9609e46768cd119b632546718ce90baa499c71f4f4babc656f4263905c84f3572413c8f4b08e724bc498847318ea1c1c6394f4b95f22bec7648f3d0f7e337c6648c8d19ba175442088b688e710ac852902b188a30fc24c8c470e0e175429e847328910a6e1a1829a86e301c49139319123219d48c184f512c61f244bb894d0be2537ca8d95c91e96006428a85c11ade0374aa18c5518f60dc463c5543aa862be45158ec90f7e4644618891f1895550e4978d7f0ee93d2e7a5905caa3717c4a6995e320b908964018675044a51faa89cbff17ee2fd45fd8be7237a3d0a1b8d1bd1e91089640192450ff252ac0818225286a489c03786fb01aa3e1a112c5f10cea1fe440191f323264914a558105296e24244ba897712c62534a49870120821d2404882250c3e1b4c37d891909da4d4c6858f6529be54441b89500aa2331dca81c8f718450dc6b1e8afd15fe2a944d1837104324a9461a90f718594a965eb92a486e3317c62b90f718cd0896081804f01aa01bc03684ed26a60cdc00c822504f60dc447654fba176469a8c9d1d90dd2464a922c6750be24912a5bc6750be24bd4877891327361fe41d8947f295649169228d6ea95719d42f894ab2963023c0dd94af90c650d2a55d3c9020e187c00b86fb09d9524e3ff897321dd51fe2f88621290602bc00b947d9ade55d4320546781d2195458b543b8d1e17dca585375908e4dd26a4c9cd1a913c166298f0519c5509652f899b24154fae3438de0a2fb218479c4e6199020fe48d3917d2d622ffa6cec3452d390c561058350819b100c40183970912398418a835119da03346ce8ca6a79b13e427e8d0e9cbf260472f53c58db25c6a9cfc12f191219945f9538f927e51fa9c6c53700a14dde4ba935b924624842098f749cd3408432a8e6904b94d5e0dd8744a67f0a0c140832b04493eee0398aab1f75133647488eb09993b161da804b1d8a0a0a3a2c74501261d2a995c5990dfd40760ef901ca33b33ac6708d2319cd054e04981529ab724842c9878a940316e42e2878893f70e241198d5b1da91c2e6538cb71b1a4c6498189148a03314c6358c390c4e0fe420f88f9233a329c4a68f7e847b08f44fd8a01131a01fc38585010c51467661c919d17fe28ac5259024a653460c41a530b8cee341a931c09318b9371e31e86410e7e) (ReplayFast.packedGroup 6 0x2b8c1b78011001e004c5d48e6717521d3c09680110026003c01f80390fee373c34594a895c70614a2e8011001e004c096801b13861f54571946b10ee53fa571c011001e004c096801b13861f542ea81850e9e1d14a2e803d01262f0c381920b150a273479e8aa10ec61b4c4b18f6b124221c4b964a75875a0d86226837a830b004c007801122364e72096c0130022003c096911b264904b60098011001e04b470d836f0ffa00e401f868b0a92139ca3b412d830a4c14a2e80110026003c01f80391c360dbc53a874524d2269496791690712496c5728ae30d2e4bec074928b28d6024c5e189c328ce08cc5448a31025a0d82571c0110026003c572803f0072386c1b78a7524b61ff493489a5030a4c1401e854b0b9204a47b48bc328d61b544ac8ae326d94c9670d836f0ffa0044009800f007e00e453a90e70cfe04a43218f690e914b3e0088013001e4e740088013001e00fc01c8e1b06de29d492d87fd24d226940c29305007a1a2ca14911b0a9651aca2e85c908562564386951326c64bea70dc0130022003ca6893492d4a4c9497d8e1b2afe29ca70dd4d1001e0044009911b28ba270c27f8185260a49a44d292cf28d610ac70d53258022004c00794d122365174967946b29a249a44d28185260a00f40098011001e03a44b9955517861c5c59d8fb7139a29bc57c931326da496a967d4d10a3a49a40c280130022003c5d48e6712d61fc44308f6912222484343868f1f221bec1de832d1b4d4af634a925aa4d349a45d44df98ffe37e2934ce1110b1397e3458e5e830b004c008800f175206148b18e66830b2ea40088013001e53440c2897f0d0e243c3f88e66830b003c008801329a2446ca2e818525f6496c3a29269012625aca148bc313864ccc1b7870322d21f7498e88711ed549a60c292fb134a496c0e8800f0022004ca68911b28ba439c25f803d28d625644b9870d005e0df420e84671b064c3cabb8afca23719d4acb4a758d2249a20c2c0130022003c1d98ffb12d6244485187f1257900f68738013002212fc007934729a229d499295b525f6061485183b3007a0dec4b58981067a119a0c2ca75264a003c00880130c8e4d1c88d818528d63da43f89476a23756d497d8a75264a003c00880130c8e4d1ca68959728ba00e4967904906de194492d4185801e00440098647268e5344acb945d14ea4c9401f80391752061492d865106de1ff42a484e71ccd06169a395bb2b6a4bec1dd800f0022534453a9325030a25fc88d95d78de64da2addd5b525f629d4992934729a2061432380130022003c01c90e7028605040c681eb12f21bcc2d59369223556d653a9325001e00440098647268e5344acb945d007e00e432c865506de49a492d4a75801e00440098647268e5344acb945d14ea0dbcada865112ea496a7fdc0130022003c01e833d1ff556d653a836f29a2191c0098011001e00e4873959728ba194432c925b25f656245d486f3124256ce5558e66ab2f17c482e4a75914e4d1c32380110026003c01f80392b6629d44848de11b9d29d6ad988a7268e534432380110026003c01f803921ce565c53a8ef12682459c24f940b14fa562420d4a75ab2e4d1ca6889c3002600440078d7514ea4bd48b490e7007e3604a2e818524b61d1432a8f6b25f621c484696fb134a4c145d48317042a27eaacbc64729a24d1c99389c3114e56cc97a9169002600440078d7514ea243c873803f1b025174a35874d10ee565c92d865525f64234b7d95e11349565e37995bb2b2e1894099849eab67004c008800f268e53445b89476a73b4e7457255938e2e3b3a934c7fd24d1562606981e10279459e9a086f305b646fa778c5df1bb11ae6379861e830b191c0088013001e00fc01c87c9138606148b387cd0fb21f4cac4418593861f2432380110026003c01f803921ce3bc400d87cb0faa1f5cb52836f14e6373c2a4854b09ce2b940c292fb0c9e51743b886b89de31f2432380110026003c01f803921ce564c1b795b31de23604ac9836f0c8e0044009800f007e00e43e495b31de2270c53a87d114e6152c2f2925b28ba544c32a92faab67564c1b786470022004c007803f0f9200e42a585e524b6152487384e71ed204a457287490c92190ca2e55939386004c008800f0fba1f3c53996a50c8e4e4c705866316464bec4bf866b24b5562699296a506de15242a584e70bca2b9432f925aaafb21847414ddb8d0a376aab7d1fb14d9555e6eb8170a68f4d1c8b3554789fe4eac58155438c4216547c355138d1e5aaa7c0cf81050951963448ddea27f123489f9464a96f3eac99554ab809a153299dc64f1f6d41d699d808f20ea1e043c494478322079aa08d4130c3d4e4e1d89028a617154c4418818a54b260c3489274895b01840cb87930f6e165425e84ad00e549c65e0809317b949b6386870318a6024c62251998f7e1f0427e84f91d1e34340ac91991a4d43368668afca4cf312c629895510ee4de28f5ca7d124546f6a129042a36f0c5c3ea85d5008607443b68aa11546101c5318f3d1d6a14a43de8028a3231c5c7965173a6061b8a89fc5e700e20cca897d46717e943d614783d0a0f3504463d506b98ea311c5f98e7318bd2826b488a08a06b277408e5027995a23d464b4f1b8daa3c6a7d7d12f237a57aa7a9d02719513d0e622842b18e53c3e4bf867b121d)) (q (ReplayFast.packedGroup 6 0x2cea09dd0d51a8e04ea806cc81012631ca761c04b21d203f476181b11ead3fee3a0873f00213fc69f896929fcb00cc01a835f16cd3db6379892485e324bc17889329c4f0ed47134f158ca61d9a587c7f9161d3bd63fd83549ccf00443988f149c37111c7fe4d2f8e2e59ea5e8cbc328661cb49518b371ebe5b0c9ec4bc3a6b62aac37c841512492ea638b94ea95cb25b44874ae38f1a215c49087b10b2a299a56dcc1707623132539c45f002129b649286f91f51215647b8cba8dcb25d442893690dee1be437289231eea0b4c1668a6f1122224c53686f314e6215454dc7f1207529ce4ba88cd0eee243a537c8391a5e238426585dd0add29b64ba93691eea214449182cd0dca223c94889c5a37e20dc41c86f70f2615ba4e1d5d3194526966568c772c5e318242ccf5f128a17144a34603a15a33b22abc5970c3913560488468892f195478543919932328c6208fdd10ee3a721b7cbf719be33247448c8c86c3187430f8597113d0d1e3748128866f2a7c54e8a151baa4a6a10ac8f517d9075e62b8c8517d6320c99d8c3e830b0744335876c828b3fc464e413b872242e2096c873229d00fe42b878d236500f616a833680732aac4368857082a3f92016c2c904fd006e68b89268027256c02d4011a68e003e01e80130022003c096801b030a517401689c3007e51ac4aa895710ee496c4d28039254a0dbc3ea8471157227249098a6d0aae04a201cc0110026003c096801b005a00fca35895524b6255c4d29089129a0614a2e803d22d200e456d8ddd1b6204a4348934b212900e6008800f002604b400d89c30fae00b401f946b12aa496c4ab89a521122a6c5d4818528ba00e41a990d504660e0c8248abb092e4bea01fc02d129a00440078013025a006c87384bf007e2ea409d8adb14ea26944b0925b1bc21a541b0891082770d4c01f802d129a4e0448789110276051401f8093005a25340c2812d166e1d1486388a11ed505160168011001e004c096801b134a0ef44b092bc827700b44a6803f121e004c008800f025a006c80d89a512c2216492d403f8022003c0098ba9007e0dbc3fb8e66807f270c0c2945d09fe1f24016894d0022003c009812d003600f401f8a9b114221cc09d8942807f12fc873803f14ea024c5e189c3005a25340c2945d0022003c009812d0036422484b925b0e8a2b94301870309aa2f44b528347079100fe0098011001e2ea4049802d129a04b400d89a512c2496c6fd803f06a64f3c8a692fb028a0dbc0eb82151012271442cc68710b1085642b878d1c0646fcb9393bb1be6445a0ebc18528ba270c016894d0022003c009812d00362a6c450920f1c710516009800f002200b4096801b134a258492d8ba9129a481c733403f8022004c007802d025a006c4d2896124b62ea40498145007e00bca544145934a4c141c080110026003c016812d0036258492d818528ba270c4a6803d14de11844a387011f6e4bec34a8e4522d20c5c10a88d0807f00b44a68011001e004c9bb803f082a56ca01fc92525663dd414f900c805b2ea401f925b12ea075c016803f24b600440078013025a051456d8ffb15b60ecc1b04145828a00b44d29169072a075ca35802d134a10ac8b48011001e004c096801b2246270a52ac2331ca505160eb946b030a5174008800f002604b400d803d0072439c52a93051386386c43b814525f63fdc1dd836f2a2a46449938a6c828b075ca35802d134a10ac0c2945d028a408252ac1d7005a0ec47fd41d7807e496c0098011001e075c343939c948b1fe442b93770499075e01f925b12da00b40098011001e075c5398ba9138b004c008800f0072439c4e292fb07764e6ca8a49c5934a0614a2e803d1226243c1d887c910064c141b789c301d213fc3168a851512351451884711dea247a0ebc03f24b625b4008800f002604b40eb8adb1752244c9e7836191f2127c57242e782ae0714211871901ce47a44e241d78022003c009812d0036270c3eb818528ba00b44d28317007e496c4b6803d14aa29141c4823303ae03b40778ba9042a4be420e8427128a251c438870105ce3a5410689fa85cf3db43e24215830a51741198011001e004c096801b0fae25b45168de51a8a096c10a96a5240e59ac1b741d7938608cc01689a5071200440078013025a006c3eb818528ba0c5c01f925b12da00f40eb89c90c561c041af8a2d14563cf45258947128610744388487117e070490c41d784660e24517835e805b00fc92d8361005a075c0c2945d13864b4c3fb87f9245e48ec1b79169285a4c12016c361007e496c4c1818528ba00440078013025a006c01e946b005a42cc48b92fb06fe0edc1d69169260a2ea407489c3252a08cc1b7835f145a28bc6a289c911f20b9c59d8ae52ade5a92016c18528ba51ac1b0803f24b600440078013025a006c016941d06fe0edc1d683b922d24c1497d80e915c53a7659d8717217d2b8e3e489c3121b08cc9c887c086c33a74571890d030a51740088013001e00fc92d869106de1a5497d812d0036439c25f8361260a270c27f8fa3150a35145df908915352b8e0088013001e00fc92d868715ca1a4434a898321ce12fc74e8a7515c53a76a358e1b830a51740088013001e00fc92d86870d220dbc096801b007a270c094919117852b8e0c280130022003c01c84bf1d3a406c1db933e807f) (q (ReplayFast.packedGroup 6 0x29de64d81291932032c4b18ca712e6328c3bc8c6f066e24744a686d314ee2fb41cb8c9b03a21c1c5968bb916ee532482b867f0ba617342ad8c4108564db44f88aff01ca268c8128de7090d29de0948c9918de2a7c54e8a151baa4db462085d1867a4a6a19bc129019624744b1894d0ef21b4c83d85d1298e568435788f918de326c64c8c9717da3c2c0e8833718811abea638c2717c630b46158c2318524a2c0e88c1f066f1d9c19e83368ba304a4065896320f625cc4a687790da617446138c35185a30ac6118c29187219243578765a28e4482357caf915fa2734552862b25021d9c06e8fe9184911a61f983ed036a11a22e8c1290196258c83d89730ef21b4cb5888f90ba1175e43b91208ba331bc6519331193d032e35795650d5e04a436987790196174499287ff137e094499d932122f23f6c0949157298e229c36988f917c630ac94580e928ce074461c8a81151227347b48a1513ba2a8434d811d0eca147499f8049186626ac53b86ad0af2154c2eb533f90a2223c49188db0bc2502a99dd5790ba13f769718c308d5f04a436987790196174499287ff137e09441e28c2718de32646209579192e0e0464d8bb916ee531c5f68fdd1d5207445408a89139a243c50a89dd14622a8434d825d023a399468f92570eca14740618049134e392c4dc815b0b3e1aba992c7ff137e3ddc12a890f0c8e4c946378c9b193231045f696f9194e4d749b653258ffe243c32382551eee26fcab2917926424c9447c8268a64b56844fe8afd154a1d9c0e896c48ba317441ac932507624c82992cfc720753816648896118d937d64e48b1686b3174406587790da60d647fb8f772aca23e46188c351aa630949418c2886b317443bc86d31bea24d4702956502335b1447c8b6316322e9c6188c351aa6308c612851f22ae07442ea87d511ea2a845518aa92dca275c7648f3d13461fe45719061186622dc3e08ea7107e13f449183f7090610a41ac8119103937d62e880cb0ef21b4ca6395652d8a3f6c6f4cde911f23c2c611463388b6116400845d18252032c3bc8c6f2b0a37d43cf8c831946326c3698c9f0ba218cc62093252663320c64c8c9b192e43049548f0700f94c9609480cb0ef231bc6fa8c9919361b4c7bb94c9153a37549b68ca71e3e5a6c4a38945260b226c7fd4633825232641d889130c8e1d8c5508a9d139a37549058c970c66107422b8933194d18ce19e938906ee381c31980870f263d922e8cc9f0ef2561406586d30ba24c1462045d18252032c3bc8c6f2b0a327c2e8841d1386328c6fa8c830faa326c5968bb9184e2ddc369842b0852329c4a389450b8a526c450874505fe3ddc82f8bed025e532437f8aa1154615dc4eb8ec91e7a1f043df802906b213f473292049beb326c3698ff7266224d45f694c718823c2c64b45d1938632846518c9919361b4c9828c410ba2154c2e6932519063fdc49a8df517d94c963ea84fd138e2ae43df53059386328c64d9331076209cc641879f1226051432387d5116e2b4c3b145d1984e17445f696072075174664d86d3021e174449a8df5992e531c78545d1821e326c5968bb916ee320ca6487d515422a8c5548a2b1e7a268c48f80290ba240940728de7880a4812065c77902521b4c38080cb16ee309c5dc8b2d18de326c64c87050e0e1c243818ca7192e250c4a3969b126a3ddc12a8f1f10e210746418bed1946561464f8ca10faa41cc5518aa91e7a268c40e84052049032e380877902521b4c6fa89432636251c438830508b600442ce8d4d1132032cab288f92105032e49a8e051eee032c6f38a9f11f2147a839c96120e5147e61a8be3185a354c61190731849032eb6888f916c62c645d38c31186a2f8c6168c2b1aa6308c6128c330faa17543849157030a2a8455189d71d923cf4753881d2292032c28f860a9beb37d4acd50738baa06126fac1291bea1c1cab24e05926a191c722939e926b200c702477982521de449a8df591f230aa49ac7792aca1de44bb8ff90b321044a228447126a1c1cacd49358ef237d409486d312ee3fe42cc8411288a10742238441076e1bfc0c884af066241cc49a8af92b363e3499f49358cc2273447c96d11d5230e461a9147275a30a44aa89350cfe2bf46128aa521ed37d63bc96c50ef204a44bb8ff90b321044a22841d088e0edc37f8191095e0cc48398ff721fe430483d930515f24c9499d8a851a8a37d447a933f1f122efc676533f92725b7450895c89beb32546fa8c90a67718a490594e71bea3252992ccb71bea32ca982c9cd11f24b8e61292e318514bee20689772a3d4b4e30f8ddf01a303440434433886634f404352cf99c632046298c1d11a231aa95ec4e10f694ace153958ca547123ca2f4d35a8ae023469a527b8bee17d404388e724d3139c3735135a26a32d45fe86591925496e3789452835b06b43c1521997fe21d45fc46678cce571a8f4cbff17e23a745f751b395a622f2012c025167945a63cf8762888b1114008460199de32d474e8cc28bff18042ff8086811725f40ee927b0951022643a8cea810f021c04580890021453631286230be21a7a0b0c1610d9d3e060f2869305e52f1e3ff868f2666013c7c0828289e71e442798bc6a24725f453e84a8a237318c63c8c4b1ce62fda88bc96f1b75439e00b9482a17f511c3c050958d121ae2824cb2b1b0e) (ReplayFast.packedGroup 6 0x310494a93a317da2ae434a934a926b027c65081291932191c64b80cb1816327c37f8c830fba13fc5d48ca7126a1a6c54d908a926b229c948925300221ccc78146ff8c8e229c06581291932327c04f8ca10d221a5c33f87fd1936013464b8703101636ec81d8861126a329c74192971e063a149d881970f1e1bfc82985e1230124d664d8bed18de074481d8861125625644e897230b9231649888f8490172fb472e8c0a8197032c81d45d3a0e60744352876a8723320c04f8c9f1386328c0948c9919424d1c64b867b19361e7c3838ab686b33bec74d40cb8252326464f80cb04e64e4c1ac8ca308f225dc1c844798c8e2534348896d0cf6320c6539191192d0e46637809f193e0d644e18ca301964e4c3238273129a0ec40948c991942326c4b18ed3194e3a6c57c8afd15fe273455289a3072226741148479192e584474e902301ba5c1462c447999361fe40948c99193e3b742d7879f17da07447874391984e2cb45bb87d52c6e58a40408bec86b3032c4b9827281970e447e48359072225cc7fb853110c231043fc8129193231bc06586910bca561c472827520e9032e5f68c9712e6326ca63870328723edc6538c5901963a0a1c8c3592d62309c1ac8ca3072231bc2e984792b0a326c6208381013e327c4e18129193232845968bb916ee2fb4a6381d1126a258c76995a120464f044f8842b18b22bdc57f80e514a2174455f89a307ee10149868487124e481441f930a8ba71fe476d447986b20e446378c27188204a464c958508f20eec7fa86df0a36258c76980dd13e2329a23cc3590722561464d8c41184e31bc1c08ca30252326464f809f19422cb45dc8b7717da074423c8c97126a258c76995a11d9e27c421589d10472039452885cd0ba6374a23cc70328723c2c7db8ca70da629dc62c43919946327c09483b712ee486c5878fc31fea326ca638ca7192e25541c843598ff2327c04f8ca11906273c23c8c971016270c6f18c9b025e0d647b1c97720350d666378c83193e328c3ea8bed0252326464d879f2b0a07447878ca712c62fb46378c9b03a256146518c41184e0e145968bb916ee0d64839876b0da61b6436b87090e0a24844929205107e0fdcb9e4359ab0a328c6208aa315523cf44d188b7219220fc62c835912413c3e38389d09017327c64189cf1882309c5f6838508f2325c3fc81291932027c6508b2d17722ddc4b98f0f1f9209545918c9b2df231bc653880b0c8e1c1c0e88f63085627c44e8823914a203942e585cf1ba7100c2028d2888f32fb46418c41013e328431384ff27963e8c5428d45177e328c43089731f922c8c23c93770d35273e62087f9193e0eec8e48c9709fe1fe41dd91c9192e027c8148fc71ba655e43238695129a258c63789c31936273c6534fb5ad2224c272ed4c518820e3c6208bed192e397426dcebf28cd027e04f84db20762a4e3c68857142224840cb807305ae12b48e944db92c625cc6538ca31f6a136c42b903a89b725d44b98ca3152625dc4b18ca7129a027c81d878d0fee3d6c3d884db26ba408c62c535d9f761e34094940b0ade46142df85d10e51408e6138c6f084a35fc57f89a32386408cb598c0a9f771e3441d972716c2502c2e891849bcf502c8c24aefa50e3bec6bf4a9392e625d46418c9b12ee31bc6518963194e25340948c9f193221dc3ea8ed30ef224bc3ac8c0b15f62bf479e8aa500522a4c3238aef025d2a4e3cf8c831936328c5968bb916ee379c3b590e30db22a4a04fcfbb0252326464f903b013e302c7a089630ef2329a7a0c85d124229166ab8595007d1de664187dd129a25cc4bb89751da6328c3cf8c6f062e21dc7a0409f8f1a320c42e8a450ff2326c3d887b315c6405c12684cf09be086c4b98871010e328c3cf87790faa027c64b51e7a3ce41ca7ddcfbb0f1a40ea7ddc07100de40ec3fb8fbaa6b71ccc008534b9392482c64d5349a63e24ba9a3c4711d96448299fc41d06fe36fa51cc3d30d6e279e4f38a38a6770d1404353318d16538a992c78d0f621eccb938b61112744042df8836912322444498010a64325d49e752db92ea248226ac08f09a94a6e6a38ed4a517239c92bc8370b7e20ea8bcc8e70bf617e48b4c837107a16342b750c38bfa17ec0435057837a00427f4c45325b53f6e06981970c3d3d5ea0589730df64c3a79bc3b91bd93b7e453874f1902568c9434e69811e02442334b519dbe162474591f286e3430c90540cd9006566c653868b122a30e4acd8ca72862314c401868b121e25dc640838112e633b44a680af196e3b6c66883bb17fe03a41b880cd141a476427184d90182463c734841d1cc1033666881d1196e03a432a838117362d44662907b28ce3c2c5408a89139a1b643dd8a3113462a8492b8d1f019a54da28dc6970096200ca8a8fe1002e3d5c047851b1b9d3b6e4ba8f369da725d44b18c9b0e0e329a6f3d16919352c7e66b8c8b19a62fd466a8c4909fe2efc0748b1e94ef258ca034779868a4daa2e8c1290da61de4065894d12e6258c48e8a77184e30d46168c2b184630e43838de7153e2a7450a8dd513fa174460f4de79da63094b588edb17c529de47c83370252032c4b18973129a1de43698b7717722cb46378c9b1932328c653870714ee0eec36f86832392320c3cf90290f92327464f88770eb2512449781c9039e2bec79e91131c61))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x21844b98921032e1fc47a6841b14ce0b5c3c78df31f2d135e6a38d38879f0e840219149294a135c747919902b20fec14683ce89af07140ab811f0c0e1ac225ac291279912ceac5809488172114146881a880326b44da843713722904147840b07a10e463808dae865f3dd48df431d862e27ea172c7071d350686491892510da3dd20a2c73126b503ce353907281971fb4943409f9d463bec8784095994a027c0948c9f1932032c15d81450342326c04a80f3194e055433f8697101611342a5415592de0cbc48740f38342326c64f80cb18160aec65187d70252326404f8ca112aa1c1c4ce94c5075a03cc76e903a81e7027c64f82bb138632840658c0b1946068464d89550fae04a464c87071d362bec79e8313133a531464b8977013e32844aa87071d362be476493d52e4a2bdc55f930d15fa2a944e68b2d17722ddc6d896fb0c8e2fb474e93c50e42038c70e4095994a05144bb8ca5193e04a464c80cb0576328c04f89c3028a068464d86bf05ca320c60587d719422cb45dc8b771222244c40486470f3203cc7538d23294a47d429184f509fa13e411494c521fe02545f68f3f184e010c1cd815514ae0c741a780dd14ea0de465388eb067e25540438391210e20fc8f5434f8736047408d81c726290c764ea89d9157e299498684d682ab26e44c481c701be030c0aa811d136e274a079cca50576032c64f81291932328c04f89c3028a068464d86bf05ca244440487991226191c6418c0b0fae32845968bb916ee2acc55c8abb13da2afc4ed8d9f1392045c518930d2416325c87f8bed0086445493c93c709ae12cc52b8a5b1476272c47d839b063a12d4079811b023a030c1a781c71d1e097a079c353165a2ee406e80f3131e31641e9840107fe017a25ad1db22da08fa18ecc0b193e2ee45bb8c412c1e34e407291db13710b966418c0b0fae027c6508b2d16ee0dfc1dc83ad17da04bc7c68c27188253140219279297613e45598ab915762afc6cf811714624c3412f835f09ae0834070908e83432cdc81d4145994a0aec65180cb1816327c04f8ca118de068462094c529760e2455d8ec914622b44172835b11a2329c20e8c59028a25b45e1903a828b31bc64f958512c605142a541a1994a0aec63781a1063a561464d8c9f0196302c65187d7013e32844b184b5225a2fb4026814515a22b5c56c8ec9154a268c753961b245613d41fb841d124a4f8c4a3903b0da6532439f867f0fee373a0a2cca3062e1f5c4e18ca1025a22fc0a2879f0dff19fc89344b592c60c7415d809f096a31642a5841d0252326464d8c970e06327c0658c0b0576328c3eb809f138632845968bb92076309c54683f91a0242dc7928a4b1492273476489ed0c5647d41e981a301563a522a5c96308f311e44a344b588ae4c6c23cc945293617143a2431d92da4f3c18e836b207611e464b80cb18162fb41d08c9f0576328c3eb809f138604a464c8ca1165a2ee481d8c27240e320c021852309fe38e49e582e70e2a2acc55c8abb24f22afc6cf89c9022e149c3168eb501c622bc82684b51d1d0dae4b68e350cf61cb422f8913256e0dac6b28642863b25b464f80cb18160aec65187d7013e328418e812d15a22b6476489a30a96243c81d8c270fee2f0c2918c592e5638d218ec96d279e2fb464f80cb18160aec65187d7013e270c41f81451786248c62c8c27240e320c18e87010e5a4c7464b431d92da327c65187d719424adc4a392b52936228420e92a3140242dcb6b854a8343032c60582bb194631bc64f809f138604a464c8ca1194e255c0d08ad115f204b474d8d7f107e1c1c37f41a18576328c6378ca712ae032c6058317193e1f5c04f89c3025232646508b2d16ee101c76494a5063a0684323854b19361c1c74d853d15f62bf457f88451e7a2a944d18779250e2fb4b7d8c828ef31c1c4ab81d113a24f147f7922a8a971a4433d852283430aec6518c6f12ae032c6058317193e1f5c04f89c31942243c850903b184e1fdc5f68c8303420d342a58a4d148e3cf46ea812d250e35fc41f86ff99364ddc62c454b994631bc4ab8c0b2512470c23ccbc318b10c760658c0b0576328c6378317194e255c64f87d7013e32847648ea709ea0c7415d903b193e032c6058ca30fae027c4e18129193232843bc8ed316da1fdc74d943715f6152c79e95aa863b327c0658c0b0576328c3eb809f19423b24a5289cd18de329c4ab8317138604a464c8b2d16ee191c23c8c9b0e0e1de474d853d0d2e19fc57d8afd108a2fb464b8f3d154a4f143908cfe857725cc15d42e598163104a6294ee85770aec54d890e857704a464c8c9f126a19ec64d82bb04aa329c38382e51a8a2bec18e42e5926a19ec64d812919320aec12a8ca70e0e032c60586ff19061a0c5f68043193e1f74323809f19422cb45dc8e7f1cf213f427c831d15f22bf457f89d7154a268c1728c6f2df20e840e8811d023e1d9c05486d31d1e4c3c613911d18b10c7604f8ca719423f5cb7c82e5a2c640ea15dc9350196302c64f86ff19061f7404f8ca118820aec86a8255194d0aee0658c0b126a1a0c5f68c41071e327ca6286ff1906010c33d8c9b0fba191c4538b7715722aec6cf811714624f1c130825f1a720d7c17282bb083a069c18e841f1a5631646538f9b1ff6251a49ac6ff1906032c60581291932327c64b84ff126a) (ReplayFast.packedGroup 6 0x44413a8a31005625344ab8955184630b480d8bc30cf6300461089131b6230c41bf90b9183d00ae0cf84b311f230e408d802b185a1c1c115402b8e02044425988f916322e9c5b18275114e25d45e18de30cf630843e487f70ff200ac61891472c5230044ea8c2b18661c7438d80c7066e344c6118db1183d031e13a84b315f22bdc7648abf23ea3a9ca52840b261a13d427c8d0d0c860374063419f822212cc47c86610cca30b4b1487f71bc5046e25988f90456277425988f91872044458c8ba716c609d445383350c0e1b5436d8c2d12ea2f0c6f1867b18421f243fb87f9122630c48a39629180227541bf892f008630cc57c8af7023e046c4ce8ec9142a2afc0cf82310816466219ac9e9146212cc47c8c3904ea229c1e7846d12ee406c60089d51866452c74d8af7142a2afc35686b10aa6051c2008c21014a0cd457a841d183e0e3c879440184ea4c3425988f916322e9c5b1840b02ae054420043cf93d2277425988f91872044458c8ba716c609d44538c2309a225d45e18de31842592c3e487f70ff2109457c8af71862451cb148c0113aa3e847648a150f8213f427c83cf1865134625988f9184630e413a88a7185a07443b38a9d1baa47b2088c275096623e4614851b17c6193c2988c0109a230b4316811113aa25344bb8963184630e418b81d10a46268c094922b16ca30ac21283f70daa1abc610452395521d9c36a822b825230aa088c4b311f21344616862d1852146c5f1864f04ea229c51d81110126258c61589110daa08ac5548a8928ce50ac6118d531db108ae08884b311f21344616862d1476258c488837f012630ac36a8c330a623004614851b17c6193c58c8ba716c609d44538a310e32354c1d68e1b183e30840748ea91a760d7c540841d0456285455f89450d5a1ac443885550aa2148a38cc9a31462044425988f909a230b43168a3b12c624441bf809318561b546198531180230a428d8be30c9e2c645d38b630e322a044e68a1515421ab435887670aaa154c0e88c231c3650ac61080e91a760d7c21881590456263238cc4b311f213446168111012630ac3168a3b0a623004614851b17c609d44539467183e445c611922b083a152a088c4b311f21344616862d147630cc28d8531009a30a45f1864f04ea30e44aa8ea313b22be457e8a7b139a2a9431484f5025230ac36a917b21ee1d9c2e49629022243ec2a3462d9852420c38680931871134625988f90a623004614851b17c6193c58c8ba704ea229c4ba89d513a2024c6158b3718460e8452087190e2a18b43e487f71862530cb1484ff15722aec02184d08c5b12cc47c8c0117c6308c1d089751852193c58c8ba704ea229c48786912c5237240218c31298613fc55c8abb09a3367c4e481170a4e18b475a84d12cc1290625988f90a6225d44ea8c290a362f8c3278275114e28ec4878691253d28ee25988f91852146c5f1864f04ea229c52049d18a6225d44ea8bc3096623e46148c3914ae12cc47c8c290a362f8c3278531180225d45e18c211872274460f8275114e28ec520c7f7253d28ee25988f9187225d45e18c2104ea229c6dd890f18461a444ab965293a303a41c78ea91d7e42c2298c4b311f230a428d8be30c9e09d445387f913a209cc5718c1f14762f0c6108a411872452c21a853114af1c0438b90991855290625988f913a228ec5e18c2104e6307c3fc8ae31852146c5f1864f04ea229c80d8c2310b23edc38096e31ed528ee25988f91852146c5f189d104e6307c07487f915c630cc3278275114e30b44ec8c39012630ac841901b0daa37a24ecd6671d45274625988f91852146c5f1864f04ea229c4a6897712ea258c6118c2d187207443868129228e30ac78d892e8a3712cc47c89d118021fe43248c2d2c0e258c28d8c388c9325d4b98451b896623e4614812918561c5c13a88a7228e30c41dd874f0c92255474e8f2d01ba58a428d89771fed274625988f9185209d44e88c1f2642020461690c12c52276461c89550e1a3cb461849d9896623e44e88c1f01024c848608c2d04a209d4453809312c6420c61892ef13ab3d0454949d1896623e4614827513a258a43f689d5187230c447c80931856258c61484ff27462ae44e492e324161c046168f6b128e35c4438933e93ab09d425988f918522744b1487ed114e30c409491471a5e30aa4e8c4b311f21fdc4e98c3904a209d425988f918621f5c4e849d392c644c24e8c4b311f204a46158c3106a609d445391470e2e59a46a28afb125e4f044aa8c23216630b24e7c703250526de3f68aee926b3f4c6a392d091f71efc885480ba63e1ab23f2c7e518d91de63e0910a8a633654754452388164272272c9611e150cde4ab8d7e84eb12cc47c8c35207612cc47888f9186e09d42918973226109d625988f111f230dc71787f112e621843bc853110160cdc272879f2b0e179447d827511c90cde4b985310fe221847cb821f121e3f2449089230d220cdc0cb841a9017218425988f111f230dc4b987790a621fc402688fb10163e5c3d88791220d23ee3f8897324361794348907490171de427284b311f223c461b89731c5e21843cfc921218a248a3bcc4b311f223c461b85238fe225cc43089211246148c53e84170b2a16447cb87b126021afe3c882208a4721844b9892312421fc429193130826502c2e88f988a47)) (q (ReplayFast.packedGroup 6 0x34e2372c0d703ae095440387ff0f9228b45158d4515f223dc61c8c2b183e308cb34936d213e1b9461641d781ae1ff4136953100561f9c06b87ff04da075c6098c61195a312463b96c719a5075e958826d2cb213ac4b9826d01ae1ffc3fe8051100e075c015868f0fce276427f93a313c723dc600485590aa30aa4eccd4515f62aec5188ab9139213fc9d386311fa60374379958926d200147418faf29be23dc84f8938918b23dc612480792e6555409441d781ae1ffc1de897303ae244a10ace0f0de63de435c41d781ae1ff43ff826d0c8e231434d9313042a075c6364215934a13ac9c382152cb24a549b9880718092316323826d0d0e1f9c4d284eb134a596c47b88c48fcf25cc7ab8e0e89a33ebc62d8cab17de2e446148c71188653ec4fe4269a0f623dc6008ba716c62c646158c29185a3084611826917c63094b2584d100861f9c57c8af715fa0c2c1888a63139a28545528bcf0e42466c8718d2893a330ac472c8f919311c6621a8d3a81af035c01546e3811e02344524155a5221e8c9298a7281af25cc487891102aa035c00286e3124a10641fb930f04da555433a86870d1e1c6447295832a061094a0d49a198e6109462e471982aa25cc371891101ae00144928419121e1a3c1de83530d0e1a2c33a955510d209b44d09093195a336c5c28c8b24a60ccc38c913f10e235ec98e8cd2934355544d08be1181e304460e8c09181a1c0c92983330e3244fc4388d7b263a30524d0d55511ee30e46148c2d21062f8c61292530fce0ccc38c913f10e24c7461848e591ca268447b8997998e32b44cb8c76934324ac6158c2904d22caa4cbc9591b0523961de835306fe2bfc4d188e511ee331c6308b8517ae31da472cc2d18422c846114771982e30247408c0c817f02fc043415592e6243c3278155005511ce2398c5282ab035c00289730dc6249420c930f2666055448786472af209b4aaa94930a7241ec47b89a482ab25cc48786472af21b8c987933301ae0014492818f083209b404982550ee21274b2d88c511ee0552462cc29185a420c6118fb717c51dc63b888c51ac51dc60a287711f291e8e6d68145164d1e76355955c8eef25140de89428e3700443a288971ac51c667de8d4c81ff06f44a2403b81fe00ea371c0d710d23e4401546db886a5562357c6f30055199691c8cba8cc330042e8c8f71825127660f829391ee312206bc9731242248c0cb890f052601cc53e82d311ca1ddc6d3868b0f3e024c06b429392e624440cb8071205a1bdc37d8591093a3e142e8841a84db25cc3f88861052624444908923032e0b4c24e80730b2a16447cb826d1f09193e343802a8a7330e45f18c23185630846148c1f0e2e3eda149c8610fe225cc472890f1242248c3bb902d032e369c039853905ae3e5a109c9571fd5083e3f188411d3e2b3c55f8d69050e4cbc2a788ef15b2268c5668dd511ee1e6461b8c210c9e10742158c1f041e30ac09486610be63d942608e9b2b8a39d2107c8f70c9e10b42178b63174e1f8c4208e9f15a223bc61b8acf157e35a49978aaf0f32154c6868a0f041e5bd43ce87070056133c97286f30e2e4c64614420f8426083c1494661983e0cf418b81290dc60fb497283f71d462d946148be3171a4362327c7e310823a7c47b8acd1baa4cf2304c42f2009181e9ec806f03224972298c8f31801148e6768c67198232cc38b91c08a371bcc3d144b38842108c1fd945a878f0c5c0e88873025a5cf45678ad9157e268c40d83c7245500ae25988f911e200ac61b44d1884a37fc85d91f88803268483943cf83a20e2c8f3436b8e06139219acd67148d0a2e9548ad3019509d6673822b90e633820e6c767238e1d8a0cfc97d125100ae015903a82bb2494995892282ab424c4d2411987a60f448a8815d13c627944c8828b132d044686691c0818f3c7c79a8f83002100ae13a88a7096623e4088802b0126258c61580c717c6067c08d8c2d0232406c70d8c0113aa30840aa9629039a307c6bc8db1075a11343a0873f0c6e0dec758894482ab12cc47c8275114e0444015811b185a046433f8154839b010c13a87ed0baa0e3c25988f918662c645d38b63114e30c483094bb24f22acc55c8abb09fa2afc4ed8d9f14624c3420591151a721824218811f039a349a08dc9631bc619ec1b587f717a1046625988f9184609d44b0802b012630ac36a80c717c6067c4b18111186204641398c01074246dc37f9628823312cc47c8c31184609d44b0802b012630ac36a874f018e2f8c0cf89630222229c60f8b2322ae19fcb1491b702323002063c02b12c6044413a88a7096623e434191d513a644b4b038bd1184658a460089d5185a354c61890611b92032c55896688057044425988f9018e28c40158be30d06198c60091d51846046c616897517864c846108c1f11a230c208dc275096623e461c895502362bec79e83350222031c0158be30d06198c6008a31019658a404091d7183e0dfc21590f2823712cc47c8c3902360cd425988f9018e00ac5f18c39022209d44ba8bc321fe08aa19ac4b311f230e48a28274818f12cc47c8c3915fe031c08dc11b185908ae61083371845046e13a8955114e12cc47c8129228e4de461540c795fe2aec0888275114e12cc47c89751786378c33d8c210f921fe44898c31228e59a419b83ad184500ae25988f91872) (ReplayFast.packedGroup 6 0xd146388ea315f23b240918a0d0d165582091c6e92272035461194a102ce048a1a2c6e922720354611867526323e1c1a280d302472a34b8740d58dd217cc06a8c3302461a3c30e91d901a62a3413cc8f719a9048e1a3897501aa332c049894d01520d1432386750d162a4a06ac0d5015259dc37485f302461a3c30e91d901a62a32091c0a9186a0d1c4ba85f301262fec1a2867504f2048a1a2c6e90be65a0a091cced129a19d465994cf0a12021c3c78f65189e043607489f081ab0d1c4ba86e90be602a4049810d0cea1a3c09192c70272463c3a392930e964d3c13c80d525e2083c03683f10a120aaa13cc6e9002a0d12107c0d525e2556a091c347021a1a2c34786750c8e2a6c4ba894d0dd244e42f980a9012652840b38a8d23e61b24380952915fa2a9467e836f11ee18e2086ca9b068e25d44a686e922720f142f980a9012618748ec94a102ce05bc0b6918f03d62a340868123041e09e40578fe123e61b24380952915f23b2447b94e084f323dcb97420f87663d9448a81430a7e4d7a091c093078a0d1c4a6897515361ba42f9861d294205bc0b691d9231e44e40b381eb151a043405481250246083c128831711ee334cb9787d71df22454a658063107e14f2107d1d90dd217cc30e94a1231e048c09280dd01260f141a3894d12ea2a6c0b7816d2272059c0f58a8d021a083c7b2891526be200c2e8420f929a02a49a180af239209e460195070e0227c2086c875015230bc1078c01015e043467e4a9b8dd217cc0498c3915361874a508167151a552a54dc093068e25d466886050c8e1a3c3458d8d17fe32540e88ce301260d1c4ba8cd10baa253437496cf177e20fc4208ab9124e336c552940b08261dac274870129ad2a4e6728ce91962337464790d32b921c343ea921f2e2904367f0855b02192a362748aab28190d162f9809302de0d1469e92930e8e1d2c9a78a98868f0d1c0949327124a1a3ca0591e5264529de6588bf909b65362537c76b1e0e3aa2052c963014a3fe4223859925f528061f98fad055527f6a038f9110da4c4205ac33d08ae4c6c4a285c5293622849ef82ff175a0fd420a80b502e527668988bf0932f25d45e1497392c246b2461c0a9199a4c846274807921e2754404433b90ee0cea3f3cc23180230e48a387c3885629520eec08f03ba1cbc9ec42139866308c61a8213185d1e8e50085b9217d079e0f381af27b1181e3038be92b4e2f8a303c60707360e5c603460798460e8460041e7a7b2181c0f346bba34e42dc5f045fda96e412a2e7c73f254d0a8e86182a322f113ae44c889b002109b61368ca089bf17c4015410799821c1c9fc4065862202a43c6885708fe041c09489d512c625dc483897509a6127c86185fb0bfa0194ab68b1b16c24a2c41b856f114601bc2c5808d060a05cc99c953480cb17ec8618857007e2eec0328df31e9a4612269c8570f1a460c01f92411069127e31e8641037641043a485bd1069041e42b80a90cea17c470183c912c651fc3c684e1248a02dc7c7833f040a041c41d8837011a56e223fc8570622378c7ad847f093e19d42f883c903f61aec6ce91d92649127e3c688570f6246c47ad447f8f1a215c3d88f5b09c2137c25e8fba86cf455cb8e8c22862302bc015430b8e0e3f5a136c8f9186509ae33a802a83af154ca0240d781521a1c24f891281532314275897303ae02a48968a5701ae1ff41368fc50cea17c4489947f248a0d9c4fe426997ce19ac62f40a989d609b4b2d802b100e09b442a826d2cb209b406b87ff04d64e1c4b981d721461ff43e484ff04d2494c70783f70f461f9c38d859d112a35344a28701083a230c03e8a81150a2a2450a8a651a8a27744d194632a0202a46178c1318ee331c021839b05ce07448cd852908fe173c1858311200902a627f87c311ee300458c8c23185a010c1d081d109a6047c08e80a913b1230e32c95008fcf494c3d184ff0eee117c4388b270e023c9498e865117e51e8e9488a730f4509a613680d70ffe09ac9c3897303ae428c40387fd0f92537c38b82690de64da4a80931d160223dc8d146e591ee2f8a134c2690ca219645f94269a426273457c82692b06265a15dc4ff2d9509ae06b87fd04da54c20ebc0d70ffa09b4a9888c50576035c3ff826d04d61f9c37281d7182631846248c772d8e32b20ebc8c5057609b413581d70e021b944039387118652fc4388f6b29be1c5c42a4a5b981e1c5c60e48c384da201c55d8a3110aa231415d80d70ffe09b40eb87010fce25cc38b870329be3f4c6b186f31186248215dca5705752316708802a8dcb09b4b2c426b84d617c437244eb8fce00aa135ca5b2cae00ac52d84eb01ae296c3ff89e301ae1ff452d88c501ae1ff4136826b14de2f8c94a8c2894df23dc52dca5701ae1ff43ff826d1826322c6698c9d18922fd413592951959295e302802a94831bdc53e4a3b9a6212ba3cfc9231e9a1e7a4fece0f11da3d349a949e5995e267465849d981ce3a3a372c68f01ae09b44b9891303ae1c046b78f31024a187c31086fb244d09566048c0d00fa30520ebc80701ae1ffc3e4826d12e6075c12a86e5185e304c6248c771976334c66d823326e210ac97c8cd514564da44288af912464db449c8197198e21c47ba86f7059a0b4c53746e5acae075c12a86e511ee035c3ff8c391802307c611842b154e))) (q (q (ReplayFast.packedGroup 6 0x330465e8cb9190e21dc9ac4d638cb246426a3c7f924f64cc269ec92f2c9e55aa698c00917f50a061408c1e825f04bc9cf8c9a99ff32bc3eb8c0c994b41dc31e4c9792de3c246418f1f0e82003a641c96f1e12250c4a3889908a2003a62cc96f1b61310673e8e9f18d9042e9a2810a86d719541b54c0baa3a584c315807d01d22faa5e8cf3508be399a5e7d02f17d2301c1c78c3c9723317c6238c7517e63edc6554b8d92da251c4a2889b02892dae7af945496a31c5c596cc43085631c2590c6591f6d2ade43b8ed484d309a462b4ab19c0e4e24043416582ca021a549c21b2bb12a361e4891786864cea36fc9270f720c561fb83148ba31c1ca9445af8c4e1d3c38186df299d16b64748379040601aa291c6fd15550896aa888ec824721ac27486fb0b350026004802a81ef03f41d980511c81002661a8ab10012330407b93032a1d03de3478009198217cc3758093156217448ec802f0dd2345c0678fed16a1002661a8225189e002463e838115621a3c2e880f70a4633345728ced024632cc38b85ad1526192460c45ad8d1e25344874123a1de2534091452381ee30d41128c4f001231f41c0868f0ba2324466f8523241632cc2d790ef156e3062291c9cd15f24db467684b592c6243a07bcc35122e12d42918ced0f921a8c0048c7d156230d41128c4f0d1e17446488cdf1832202427484e10f521e845468ccd0b5a33945908a2f1392482c65985f101ee41745aa8dc7040a444441b4b2199be08cc1c08c9106be03749228cb30ca21c0c15d4a8d92da2bba2d6c96319be313c60c823318fa0e046488bd517262d2454689fd124628a45168a2b18ce0fdc4f68d451496582488e92fd2aba0f443e084c909f216b40ac82911a1d12d63e4800918fa2ac41128c4f186a337c34785d119222f545c98b49129a4e6c60c88090f522a344fe8e03124628a45168c6719ca0fdc4f68d452c1255741e893a30992055c0ac84b496031e143c587310bd12bbe37989208a47002463e8ab1186a0894627868f0ba22bbc4a685230f92337c60c880926e2380c6724aef98fa313c4958c350702048c65987171526306448bc7f92a1d048e49585f1248a037409187010e0e18f466688630b6a25d492646eb81a61bac30f4009947e33b41dc8ab1186a1a3c2e88c9119be25dc8ea90970012245c6598ce519821f2427f8ba90ca223dc6668b3719ad2ac63478f370d1e28346608c35044a313c2918c1907062ac44898ab7929a25d44b18ccd19da1c1c5494ab18a46306461a8225189e1a3c2e88c9119be2a345168d45274613d4a738cb30be245c40928640951b31f46278c1919be08cc5b592f927ba258c4fe8f2e8dbf024c6604523877630d434790292a1d0896291868f151a32cc2f88e2d21461b7c87483b3122a174454d92851df208940284a9b8d1e0ecc6f64a8d8d1e0ecc6f688c30ba2148ca1d868f076624543e490a3264231f46768cdf0c4e25346488ccd299e19445068cc124162784a7689cd084a3fb457c8c671eca5a5c2fa80869187258c85145238d1e0ecc48a9677260633043d087ad0f52337c2e88a3d1966428c4a68353192225dc461896318fa482c4e68af90a460cf4a0788ec947b03f492249f5a39e2be236fc5f128f643a207bc0f7248a50ea2e8c4f3077230d42e8897709e517467fa950e89e730d42e88cb30d2e27d44a6896319da1b7c6338a610c1a23dc66b87f709ce28f4a1d84f28dbf27d44ba8ccd12c633b45468cc10e0e25342e88cb30dbe306463e839515260204a874a9399da337c62790a525963b3469c458d8be203f41d9833d1a0e16349c691c8951b1a5c0948a0d0a7e138ca0549f5a26259da2e8cc350c4e1744a87474b8c72104c6998f91124118e649286fd1f51174663e869719be1fdc89886630102274c6f0894d1832313c8528ced299e08ccb3a89328b1b0ddc0a181411d0e034c0f5453f8d1e00bc37491d901a6006a280c68f1225043667683bb076e0ec45fd95a518fa313c08680af13e90436676874f299e0434659448d8ffe0edc705898106621a2c5e3809109190d9e0e7876a868b0d9c5f28c1f072e30f2140cc23085630e2107cc4724da310a0f4c4af094e06bc0f4412399da313c4f88c34805f00bc09440d58a023202017c0a9012618142f986e901aa3dfc4a6897712ea00bc50692c70c8e1a3c34595dd0a9e0a04493883f024621b4a6b8701041e33a46768cd11b1a3254b678ce2841f5724a948af715fa2afc55288190d81048e37485f301aa00bc96395dd0502249c2c68a0d0d1e02a48c78123041d0a060178a0d0d1e03549638f7f120e25dc054891b017a1ee437485f32bba463c1078f4d02474a4cb5a40bd8326549a017c12301aa3dfc4ba8977129a1ba4054809327de52848ec8f87028e1a3c483890b0d16262c02780bd09d200bc48d818919fa106c74582d705a61b0c474828500d60d12017c0930dd25284270804f028e17cc4938a8315561ebc4768165005e33f4a8c820105020d1630190012b9213ba05ec0d527de476434586e9294217cc05491f313e602f4364412381aa3dfc4ba89770dd202a40498c7d18f6320463a834527de47647c38122868b03547bf89770152024c640897518ea31ec63e86e9141a4c64091c68b18e23a8c57c8ec92ac1035637480a901260d1c89c897501aa31f463d8c8118ea) (ReplayFast.packedGroup 6 0x77462b47c38fee0d52125c24b12ea046c12590a30f863e5463548d397a22e323e1c24b2cb6046c34385ab0d7e399c62a46bf8fe235f2125cc550496046cb2d80a90d7e17c433a87c312c6428ca8c88c3a8fe1384191481f83823be23e1cc550b5602a408d87c32cb51afe633824b18ae317c08d85ab180a596c6318c5b0d7e1f0e7338c6a8d7f024c62e91bd11862f9a191c1032489092e62f8ef7023616acb2d80810d1635d427387f717ce01342a6854903a217242da826928525bbc4698c6b04960d54473879126aa46e419186d30e025122134c4e72a9a17ac1aa87b900e21afa0eecc5b1e8246f4931411b98c616ac60280a918ce30ecb2d8c21023631ac3248c5503ba25dc6ba41dd83ba317c63185ab180a30ec0548c671842046c635864918aa1f0c5f383830fae08cc62b8f4104d2175433a947f099e491488a80dd1686297a0eecc630b56301461d80a918ce308408d8c6b0c9231543e18be72cb61a1c4c18d7518ae4a5462d947f03ba49149e48bb28f87596c7bb923318bd192643b89570f85046e4b185ab180a30ec610838318c602a463387d72cb635d462b811b18b613fc7018c6510e636fc20e8c610a95046e324868f147e596c6ba8c57015230ec2d585f10236215c78f94d30a2a18f43208f210e825a6444d95e4823731546318c0518ce1f5cb2d8c6510e625cc08d8c5e8c93596c6ba8c570b56301461d8c21070602a46338c6304662f9c94a8c5b0cea51fc5919245192e0374632881f06bd16ae2d580af18b516ae46a85ab07762f9c1db8c5518c630ecb2d87f90152319c3248c5f0d0e2b946358faf12ae21dc7da46499dee28240e88c6b012631743818a6f0baa315c4b18d748b572354b2d87f918c62dc462b8abd129a384c62d85ab12d626044bf8c6b1f5e278462f45abacb61fe47098c5b157a25345b88c5718c6235461d8c670c92317c4b689830b5631ac5f388771e96352457c4649957a596c5b888d51876258c3138c6718c631ac7a08c550c9228245f34abd9f8e596a46ad65b0ff2318c9c983b1286209ccabf86870cea315c4a6804f18be316c27f8f9b18d61c3455e88e901b213843d8883f10ae31947eb96cf15f2319c76488d51fa2396255ec68718be19d462d8c6b0e1a318c62b84ff0c8e596c55e8c6510ae1e3477e87b0957b3f5c57c89cd1d9218bc55e8e589f37596c4b182729f333c1c9054f979d8e50d27cac96d01ad3bde4b08ef69f1f133ca3f4f378d2e3cda7c2c96d203d3dde054960b18ce0ee46318a3f16e247547a0cc6b12aa315c62d865123220d0462e4f038d1e2452324c3bb0c92258c2808fc72b2935c6abf802a8c9331546358f030b56317c7c28c5d18c602a47a08af9139a0c4462d920b2d62315a2d5cc5518c616ac6338d7118d63c0c43b932112ea19247a58f771fee1fe457c8ec924ed35c61dd8d709f1b1f549a34f8582520d047c1c68f0dd60eec017853f0dd228348ec94971a2e02f420d806305a63d6c142804b23e5399e7ab8e6718be25d47bcd3cf01ad399e62e8c6318ce30143eb831710ee3c0c2368f4115f63cf445f8e670b921fdc040868b09ce52aa7abc02f10ae1ba42f98a0b01b20f223e1c3950f853d063838d3c98c33d0459b94db166e31844b3923b1ead3d067a0965118d13d064b38c650152319c7bc8c610236316c9038c571e8246fc4928aab10d6063c580869517ce318c71c87011ed6251c3c385b91e013de6054879912ce3d66357904a9eaf035caa24f418de6582a79fc9670d5e24824e2ca6d01260cbc166947913893cbe374950b2a713c8639f874127713c6e2178fa69e1721fc21689309d870ebc3408ec29e13259c5e88f35028a251a781c46d276a255c77bc0a918cd3b763f183171c7a4ae472789b926ea3d9a769cc3718a227c463f4431932226344de843121e93a6635c86f301a633d4555925b0d86033a74ac3591cf93a1e2f485b50e563cc233ec67d21d13a060b188ec9cff433c6644e1d969e387240ec961103929e63288a789c63258471848078152201a080c3530201393e4b08e4e89a324ac2684e7592b25c5205ac0930169371e0498dc689330d1424c4e6792c23c8272ec92b2595390e06c94949817189c6054a6f8caa29ba19dc95706751aee4b086ba8223256408843cf92c20f3a272c65509c9152e054854a851725841454dbb92c236ea720c7d51c8538be3ea8ef69c370364aef4ca58be63fc22fdc5fb194904ee3ed813a823702a408d4e0b8be6464a6ffc9591bfd004e334801284bb195412e4b39867e2ce2703c169235d032e4b080ca9bd3430caf34de38bfe55ea6efcf59122d1bae2f986ea94271bcc5094da58de63692137c7cb04dd0c8e86183229ba7024ca824dcf867a3fa267ac5f51bbd060647e81808bef33d40174341a76600ba0b1c5f50681036619f80d8810f058c043416982d2021a081c103010d033e067808682df05bc04340bb8176021a059c0b3010d02de05b8086868317dc04340b18162021a06cc341010d02e605c8086814f029c0434017802e03620b9c01702e5005600a8172821300540844d09874234226ddc3a1236d36b642b928a9b3b259c3d192b69b2b2fec5f48be1216e2f9a13dc21b04f609f43fd804e8547190c32087410e7e0a8a6bdc6d51d312cd677d8e7c8deb034c37a8b349af3266c7d14d65998a)) (q (ReplayFast.packedGroup 6 0x10740f38cdf19ba5c4c73f8c4b182a418418b83f9216e2df452688131e7a23527aecc7d18f621cc63c4f599a4a21cc4b0965e9387270c64f4f419a4a25841b788730d81315e62b8c909e4334c46608ccd196630d477ecc4f11c7238ca334efb9866305c65f8c4d070629da77bcc2b17c6307c16ad4671d7e34ea0f4cf9100c20b540f44e6790e22d0c4b18d1b1ed65ab42268ffb1cce5bec00490a31dd321c47b5870103ce00bc62b8d250baa077466e8cbd18f25c4c6578c9f1dd245ec36a8cd3153e2a8c3fc8a151e7a1ab4408958083bb21cc4e18cbf2a8207746584e6792c6399c1398d3f9a7e3672733c8711a36115c08d8f6b12c65ab47fd844d083a1c040f3802f0f9234fc6f790611cce2e4c5a48bd51a6233946488cdf183233046668c7d19665b34a7380430cb2482c3afca851512273453289a3219614a43af91a69ccf315c6928e3510e6305c65f8cb1237a2fe271ac5d518f25c4c6578bf70d7607443289473149d37be3fb8d9d99a633544398cd69a7f23dc8304c838cd636ea62bcc8d10e6323a5a1ca5319d92b9619e8eb915c92c86069862495cb17cc7b291a1086605bc6e786cf2526004499b8f5c956b311c6688d431a2529b65368fad0d961b3c2de801094db05b469f49c591d618724bfc6750fee51fa4b6cc790ff23ca24a4c8f31845234e381870d2019233e55a85d6919b139c3fb868b0a9a15242da8268900f0dfc9048cf519f62ce406747fd8cae253c79647e789fe1964837478989c21eda394cc03187e032c61e408580e221ac042466d9286251422c8ffa80c730040318c3718621f6c6118c1f005652d43368c390e523b5455d8d4514622b9c4688c2113fa25344b3965d29a91ca66008c3718621f6c5f18c2310e21ca4830896510c23a0ca0c86d3185a483c6d7472990ae380c3c68965106e2d8458d95b71eb519b601587291856018c61b8be3183e308c5538c010f1219b48a3909f18ae30b2394c063186e307c6118aa71802024c0a98c390f12451c84f887110a252d47ad878d0e5119b66118953180219b49b68af91c9a1e8e88494d480c700ac6008c1f18620ef46118aa70f46018c3458c2f122a244c3fe8c352cf2258c61c4063983e30046118aa7077a1e8c618823317c6309494a8c290cea51fc92289151226037440488cf12fe25ac0318c2d18720a04615949126d91e8e618823317c62dc461287dd00864a54614867528fe384c92287f101ba30d475a8b4314051e2649582811846307c4a98a55186104ce611892b186a255c09946cda6ca4e946f446af8a7619ec98c9209272a1e2ca518e868c9f4f2485584ed0c4114ee00b8975203d124e0c983f0802f25d400b4133984630c460f8aa70fcd049e6118c311802307c55382330675005e33d866300a2137c48981270c7e1904a53872b10c6145400c8493002e04cc8b8802a827b28ac69c4017827a1e2c0ca86f3002d124e2f4859300e234da093c67b1226137c09384930e024f643c485b52351124e33d8913024a03749e790ff0cc600244cb81e70cf6244c1bf811b1f5e2ecc40390ad2b9224e457c8aff1456268c8588c1f228659ba0f3c1e70c9e2b94015941925e64d02230ccb127f64b9a228c87b0d99079e228864f12da2b942498947060a079c44a88cd22b200420f3c96d0c9e244c572846108a23e1440483b703ce023c3d1449388c211440a288971f0a14ea230c45112da11840a2889b112e124c4e28f588bb71bcc8254493a47614ea230c4510c9e25b42308c8312263e4c4a384930bb63c02230c45112920c14327896d12263e4c6f789c514da234c23083bd0d5e5482536c64f12da3c04a4d8f5f279e36724e2ce67005525264b68946921b0c14ad7453b9f2a00aa228c53b12da193c4898ae508a20edc054880888a311440548c230a76309471a8c1f12da243408d864f203e2f8c4a487010e5a2c84614445191ee11424a4c9491ebe079a29dc96d0c9e2b9448687fd1a3651e43bb8011089e3d644b6864f122637bc71a8d1b0eee51e4008844f077a2b9453689c51a2e01840f081930f1614ec312802a9c6b25b42ee490d928a250c22c81448bbb51e43bb96ad002111462288d1b10e2114477b864f12da2b94489923b18b21f241bf83b717ea31246098e35195a334c074890c88a33bdc2ee844f028a1144008864f12da2b9448983b70926176c40445dd889e114400881450c9e17742498f609def02a4327896d15ca00ac7ca8f6d0de6459c733841b03c2034c80f878b0a761892733c6f312da3db47ca864f12262bc4715d40b0c4a04cc6ad4e27ac3a32ca1c7d6f117c60e3c60f4def8d22200c5724ddd9d3e286677d9120941f283c50c4dab81ba36aa6dfc42f201135f63978ea49aef19d41d9947e95e70bdc00848a591ba2bcc4524d499d9a2c22632c68f0055112e2c885e688931124225801098bb31740d9801498bb58e40d98172861b1d8c3b385810619315e4bc95d698ab308408d88f318d1222e44583ca8e3b1c742178932980b07944c28e2697cf1a546f04bd1a4f64eba5c6c97501ad2af61058d76939f06e408449838d1e4d9246ac7ed1ecd1c7e38997188b571f842ea92051c62230443f89b926e9092e38f8e2a8237046c01540f78d0603da0eec6d5139d046eb2d8c630b56301408d824b1bba0eb48b18c5f16e2319c7bb8be71bde) (ReplayFast.packedGroup 6 0x30e4015834b0152180a1a5cc1d15362ffc1cd8c95008633fc668847f196e1944aa580a9284633b464095a30a4e074453489dd022e268c08f88a90696435a293ca9b17fe33fc6688c9508fe32dc60e8d9d183a325454d8bff008633fc668847f196e19448b796ef099e45ac2934d9d99da410c6714a9b815233fc54d8c53187230741c1847f19a2325465b865119da180c3f685d5194e338c11984ff11ee336c3c688571b3a1edcad884cf20f647326dac4e11519367660e8c81062e1fb41058b6104b620dc203887115a23b7a69fc5f50c3e18740698d199a2e5022653c603284600aa54dc02b015233fc54d8c8103ba1f24851894d19a2325423f8cb70ca2307467686030baa0c5c671880910ae13fc7ab878d198a482c68c8a8510e2299441b852116c2133c58d4a5f929a43fc24fc0a92b4511fe52f8a57194e30e43418cff0152180c40788f719b63e2423f8e3f093d34960929244893f1e3442b80a909a6137c24f4a5f8056307464a8bff008633fc668866b0cea17c452f8d250c8250d406e87011b6a32040e883a113ae2a84054805b99a233b4ad1805a9a4b297c33a8c1d192a2ffc0218cff19a219ac27a8d3f099e338c92287dd01ba149c53489dd074236cc64043a183a20e8408e4a5f8cea51fc52f84e909c219d469280650c053496ae1890f122a26041de4a5f8be219d452f8d25286a19040dd93c92a85349652f8d250df64c6269fc67528fd34962ca8ee71f0d297e52f864f8be219d4a1a86410376193a52fcc1d1b7a2ffc64a804319fe334433584f5015233b42ea85291cda297a67fcc65015233b2632c8a70c0653745e78cda98af033c30f4bcf92ea380c4ea4b49859a20e25a1c1b500292b6e41b883b0b7e15ba50cca19117d2af6b6e8cd294a74c9c09449fb9aea00aa471c3ed08aa114c008469799fe3c5a301d4df14ae329c34b89751ef2295c65386970d0e25d448787f9183a265c6718d75192a33a46768c530c0648cc5ff929511c525fe02688cc8d2f295c6688ca719da03940178ce30d2e25fc60e80cd015e325465b907b13871f54899497f99c600bc6688ced01ca1f5c4e18cb720f625fc8998c9492ff03944bf89771aea537a4bfc51d19da1f5c640897f062e537466d8b712e8204d455e89fa938733b48ea89c312fe537c51ec7f709ce384c09a917092ff09444bf49c3990217c467187d704a21a3c6688c9500a225cc6298a3d21d63be471692848d2f33a4671802f19a2329c67680e517fe270c60e8a53196e17c456d8c9511c61a5a56dcca719c60394676802f17fe270c026897e94a70394676802f17fe270c0268c1d198a33448de8c9512ff25fc61c49c3819a02bc64a8cb720f64d424bfc8cd2a95238e5ff8c39073625dc6718ca7196e36348778db318a652ec55d88f71462336c7828d7512fe0374922475f81ce038c687469799021fb476f826d84da2b5a26dc6471ef62fc463989611d1109b61d080430fda074433585d513b6367c552811f222a41cc0608e6e83bb0ecc78140e58ebe57240728a5312c6136c43981dd21de09b20eec1dd0ebe136c43995c914a621c468d841d01ca258c48881e71a4a024c65886971b860edc77d46978ebe572452980e512c6243c34b868b138623e483046978ebe572452981e709b621ccaa081dd20f2024c65f8bf910e23dac38080e512c624446928c5721a646f45378ada83bb136cae4875f14a603944b1890f1222079c692809307721a0c347869703ba315a26dd5c90ebe294c0728963121e31945fb95c90ebe294c0498cbd10e2346c20e896303ce349483084db016a19b462588e3195d136e83095c90ebe294c0f3887101ca34944b1891109b65c4c7ae890f0c8e346c20e8f6b0e02543447c8a4f193e2a943458f4089b72fdc0498cbd06fe346c20e8f6b1b86113c1db8c4b1ff6305465784db25d11d7e0728ce52b9233b4438875e94ef1c0c24b4a6181ba051c05f475f92c6243c3238d1b083a3dac380891103ce33340498cc11a622f545a48b93186a29dc659820d089a115c1d88c7d023630641fc8cdf14c21a2c64894e71b92482c021875e94ef258c8778a6091ab5bf46ff47219e36361c39048138d0e25d448986f315e23db471580d681cb572473388711686346c0f389630eee3dac072874510263d7c830802b13fa23dc6ce481381ca204c6578e6718962d0c0f38cc910e2258c68d841d20c229dc5448a312042235253bc02f197a519c46ac8d517ed204e0728e6710e22d0c68d841d1ed61c040f3802f10263d74830820d14ee34944398a2f196231344e4802f197e4e9ca338c8f1e6e2fe253bcb4310263d747338873189a0394658887112c6346c20e902117f22356846802a90272d0c0f3887112c603947338d1b083a00bc2369061041a34944398cbf189a0e0453b88131a72305c401939b1dd1204e4388b431a36399c0f38f6b01ca4184017841d041a21cc6588d250e0228bc4e493a7191e23dc6f7420d9a6233046668efd1965039673388711686346c7b5896303ce1f243368ffb02360b7c2278f5d1a7e0c443fb8c57102623545c98b4917aa00246988c19199a313c5e780430cd6074446892fd046628b45178de513b6097c08e80e501c24f341068c3491ab21cc7ac83f91865204e69f87f718ae0c445a188711a363dac7fd844f1eba258c336811b1cce)))) (q (q (q (ReplayFast.packedGroup 6 0x22a41a08bb124e202a45ea867b00ea01dc02a807900a6015c876809717461954504960d17562a8c0d894310faa2ed204dc02b168a2ef433d807500ee015403c805300ae43b40828bd9012e2e8c04e8b9f01362f740f38963178a4bd432a8bb51f32297204dc09d173e00ac0828bd901522f545a28bbd0cf601d403b805500f2014c02b90ed012e2e8c6b1871701362ed43e5868b28622f245d58e7f01d22ec44f88ba6813b00ac0828bd901522f5404b8ba307761a3c04e8bdd01361f2448a409d820a2f64015868f012e2e8c4b18e4481372d145de867b00ea01dc02a807900a6015c876809b013a338a5a2c10517b2025c1888ba28cf704145ec8097174602a45ea8bc717620edc64a8bdd12aa2f145a28bbd0cf637b25a2c07500ee015403c805300ae43b40828bd901522f545e38bb1192a2f744aa8bc521122d1404b8ba3254a2ed43ea887706822f044a687171a5e38e45dc939b173d32565d38097174604145ec80a917aa2f1c5d883b700ea01dc02a807900a6015c5878c9499b70c0c7624cd18ce6139c93d8e2c979b1a2474c4bafa4f6454a534c331076a3b0252ecbc50e0658324d9c5c1089122a6381870d24e106c679e81b124291abe875802a836321dc5e64161a0a63bc2092c0d909b2271204bc09717b204164798ba6812f00ac03a807700aa01e4029805721da02a45ea87d7012e2f140f3868717ba21dc082922f17562e9c1198a5d19a1041604b8bc512ea1a1c5298bc100ea01dc02a807900a6015c87680a917aa079c5ee88770de622a43eb809b013a2ec45e38a191a322ef45e4853b26321abc59181052489025e4548bb501522f5403a807700aa01e4029805721da025c5e09271068200bc2f986e910ee255468c8bb1136e2f245d791850f1a0584a054097974e025c5cf839b1365025e3a78251115201445da807500ee015403c805300ae43b40548bd50fae025c3288bbd23aa2ec404c8bab0c9223dc6688bdd1792280c4b18d1d13fa23445d740998be21a3c8758ef90362552204bc8a9176a01d403b805500f2014c02b90ed01522f543eb8097177a5094a3140978d1e22a45da807500ee015403c805300ae43b40548bd50fae025c04e85f123aa2ec45e38099247a14a426784f522e2190477781251756244c324896317b9026604c809d14d2299408b8aa319a21dac5d58ca78e0243aa4d9c8a9176a01d403b805500f2014c02b90ed01522f543eb809701322e7c33591bd177a19d4a3f8cdb248a29a406e9034915322a45ee8963174e00ac6ba8ca6915335ac5e2807500ee015403c805300ae43b40548bd50fae21dc4aa9215159a375468c8bc900561a2c4d988a90ba22f026b5ca9b00ea01dc02a807900a6015c8028d1991ee2e9a671c8771431336e91e8f8f28c5334603a807700aa01e4029805721da026c04b83831f9d331626c861c994f01e403b807500ae014c02a8c9591ee40125e3c95712c2399a4dfd01918b926061ca84888d8b255402d46bfa4220c62301c78d10ae054c1aa434b865601ca02dc02b00b625d402d86870696243c3fc94de891b336c24688570c05123602d86870d7d016e01580a90c0612341a5805b19b61fe442b878d0f661ec410d821f09c213a40b1807301a203367c8861e80b71b14671802b0152180c676848d069609443cc87cb019a508c64a805b1bc617cc50691f30d921b3ca4b903d02ce35ac68c816e80b732dc27f8ced19a217543288c8117362f74662907b00b6482c79281c903a22a1443d88791da11b1601580af06951236015868b0d1e013c1a586c5076e26fc4c083311bf212341818bc6937f329c362c34b00561a3c5ff8c390d8a26fc32386750c0a36343458c9519c6334464081d100b63d5caa541398e025adc09c405b99a2331483d920b1e0e016a362cce317fe314c3238cd10c0a19d43458d8d192a35e454e8a471dce320424f81d11c6631ac054860300b61c04362907a9dd315b448b4ee7a4e602a4a1186029af313fc6bc472f8e5e004276fc1531985343e5cb8b4d1a1d3b6e3fa93349d5f03443114eab850e07fc75783d09cff0edc8144e6f871e300c1c28be09cdb0e1478c4e6797ba079c5e24e2b92fa425a6f9c4d926ca18826f7c91707e5378e374802a9ba717fc6f1910f0d9d36f69e280e31c3935ee3848d7a895b215c5088ae31636248425687fb1be52176b45892082c3159442e86ed27e902fe2ff8197032605842b680be9a6b00aca5a86890de633d2689c92f2242344c3808c290cfa307a49bc0cf0c411f0e00c879515b51d1e37489268e4b0b5c0c980728e1702f449340d58f1a56c439280d50be623b40fd80b323b111ce06c88ec81ab19d47bf878d0f861a3c0278dd32b625c9c2b2856b0e4a17cc30280931216241c37496d511da3a2c49387010e8e03640fd8a5900da20dc11088711a6a08a4239870b01aa3342239c3451f5e24dc57f8e53134611ca6cec16501a254ea67fc5ff02de1b3caf98a6c96a324bc5a88930911b44a4446842d1f3d2fee5fd8c7d189e39cc6594b5196a23d0a52acc07187a31e48958a54983b1f5c57c8afb1d923cf4a5283131a51224e3c68f5b10ae2d843d8889310752a6e3fb8eda86970d2ca6f80a90c0600ac454c78d0fee215c1aa45278dfa3e44209833d053e40dc4718eab07e64a2c3ca80b10c4111fe48b88ec8697) (ReplayFast.packedGroup 6 0x1ca155c019011a17cc9f882ab13e65d4494c4c958dd238625d1c37906ee08a45d146c781fa1b1c9f04c6590f64b5202bccef186e31445fe95c9086a015a0fed729192a246c61b802b03fa31924f7c5ff02de1b3a0fec153082231fcb94891b123a502c105894d012633bc27492c70f623544670878f03fa339c440816f019e38645fe8701072e27ba64ad729123a246cad8878d0f1e1e440a9816f1ba61ee2632c093005630742f986e92e52533420a940b0826496c27487730d12535a60ec74700552f766678cb52c621c0c0498cc282ff0f541eb817f086d2f6665a8b4d17fa36dc3af860097ab41fc60d964518a129b62f98a6c979331dc5048cc6946721dc51990f680eb12dc2d2805f00e92f1e65e807d190d2f1688d8cae939f273c6424bc1a74e30925dec4052d19275686387f913a92ee65dc86fb1f2229f44368922977352344904ba3883a2e8a31ac2511b9218d25dac98913592ec60548cd6975726e44d64a5b99a631dc6098649185d1f9e6068a5b18022f8460490211d7e1f9a5d3cc8d195e32f45fb80e90cb23a725d1d5cf0f8118d65d188770c692e8e11993c280a7014c6874b9f80a636f25cdc053210900c6018805318391d7e01880530ebd0c36018805306191146018805308a110c601880530861075e029803103ad16ae01880530b552e5e02980311db912ce01884b2869f014c1a741cd8062073208cc03100a60462108c053006208425c9c03100a64f3211ec03100a608f20eac03100a607525c7c0311c9d2076018805310392e2e0299604970f00c40298e309707014c70e49af80a626ba5c0c0532e012dfe018963696f700c4029920496ef014c0188e8c96e7014c8b0443d80a600c421e4b6f8062014c84e4b6d8062014c966440980a610225b3c03100a638325b1c03100a63d125afc053006248b221bc053006210da0e9c03103a52d6e0189070800f00c4003498d806226325a7c0530062432a4c8c031132126260188988968b00c40298d0c937b00c402989bc9373014c01889b8847f00c4029823e80ff00c4029807e936b014c4da405f80a6017a4d8c05313612ce60298d26935b014c4d64af380a63a3a52ec03100a6387a529c0531a95288e0298d10940f28245f148d398ea234c6384a03a51a33743ea8c8e939f31b45048bea8f9f1f74238445f86f2117c1ba47cd86f2273c1ba47cb8de24822397c0a92e26337a33ece051911117e22f81088cf7311c61e89610152313a158ccc90562338232dc91112261a2c404464d9baa347482392ce8b9f076407d813e806f25c42e780368a7f317432041b18e561cba01bd137002100d63f48e7c80671a244b391670de64d0430e8fdb2496106a018cb8b0a7e00dc0d88b7b006a00c4019802b21de38543e4837f169e2aec08b8a3106be2d9c1d683b116de2d8c5af8eb5242e1fc45c9453f8a7e2e5a325c72b0cf918c61d78b38806f2d8c01b88f3172d180e2e0938f0a2900de01b8963173500de5b1860316be00d40188037015225dc5c98b6f10ee1f5c1ca87c51ab23ad2301c1b106222dea0d8c67b173619344b1864d0cf62e6c0d88603170e1f2c3e78a028c07180c5bf8033006e193432d8631151228c433d8b9b0362192c3e68b5f0fae1f74501cb9316e650a45bb88f916c51f36488837f04e63f92326cb9703621f345c387db16be1f645b987d3172619ec5cd864b0c4e00d401b896510c224844fc8b770c9a2e045428d450f8e21c44a190dd128a23743bb85b715e527e68aa89f5843e3e4233dc1b10c062dfc01a8033006e1c5c3188a851a8a39645c7867b172e1f4c3ec87cd17262dcc5c3878d109e3ce4015467b8c062dfc01980370e2e27e431841b18c062dfc01a8033006e06c45cb865b24fa18c232dc7170e06016c0f38b82891b27d42eb41b191e22ddc93f86570cb62dcc5ad848d0c8e192c3cc84e7036218be12f93ae8c0719ec5cb8a031706194c93f867b172e280c5c1865301262e6c01b80330e1a18bc4778b87006a2a146a28e59171e1f645b986030055280e33d8b971406281c5b9865724fd281e33d8b9711e22ddc8fd848c94071f4c3e68b9325ba2e1a33dc67b02521a1c4ba8a528cf7024c5cd867b13f32a146a289f901522e4a4fcc035006e281a33dc09317362e0c3868033006e18c2325c64b0cf62d8a454c955125d192e29f8b970f9200d401b87f10fee2e4c3258b83144622a2325c53f172e1fdc5b987f117261fe43e48035006600dc0f38c6510ee1f1455c89c90c962ddc8b98b7f0e2e18c2454cb730ca2426a325c6270c962e0233dc8f7170d14fe4798b62891b23bc5c3425f8f221e3c49b41b191ce189c3238b87098a1ec43da81b102c600aa0d8c20b0c8e2e1c01a8031006600dc10d8b6316be01340d88b9716da215c040837f171e2d9c7f28a2d1cae35143eb802b1cb200247b4848c8363191c01a8031006e1934329839d0fb62ddc5c1825f0dea280c089885b1ae62e4c7538b8e820b18b4616409d8f921ec467b409b811a023c4718468812f25ec84b802a80f3200499a4077998202a4661407594e2156202bc3851ca5015663a8fc91999007e029801f006234a2029c10517b2025c5d1802b01362f041a0802f0dd251b40298b9f0a7e1a3c7c1940b1236476469f89f9019d014e5a28bbd020a2f6404d8bc1005600bca368975178a)) (q (ReplayFast.packedGroup 6 0x16dc6d7841d084a1c044a38c3887231b4c30b9603019e18fc1c88be2886f02f43db41c1932a00aa024d4b500d21c0c02489cd0c5212dc2d2862b1c9a3b2447981c1118a30e44a885e1186a10dc3d188f3163203740158c311a0a451c48287c106fe08a45298c1f06f6249c2488bb88f4723cc2f08c35296a01a43818049139a39340e088c51872254458c854f005618a427a8ba5096e16943158ec90da63e441598c311a0a4e9c2eb8c2515ee2bf42738a15154a388435887670ec6029c0d181790af22e0a2f0c02b1c2223cca5a80690e0601244e68e4d0382231461c89510a9e00ac31484f5174a17844938c31274e30943f989f90f4630022f0c8f3187225440348703296a153c0158b7719ee13a42cd85e1178230c267bc3f711e6308c61c8b19296a01a4351940b184259342128af713da28541e983d10d520a1c52e8c330f1a2b6a5bbc3f7184630e458c802b0da61bec48e940b1c063084b268c33084a2bdc51bc9ed142a277e52e83d0918b23cc0158761086e30d47428e831f220b5c61893a7184a227e3f991548ec300ac4b48db9124614ce37d8a7c890f1fa4612443791e6308c4ad88a70c5213d40158c311a0a4e9ca6a93ed090e30920e0c54f005652d403487030092273431484f5174a18ac06e84b70b4a39347648a2b11e62aac435885710c230d44ad843714fa10546118c2120c2070221bc8f3296a218461a895b10ae30cc0158aab0dfa05dc436886b107e2c642a780690e0601244e6862909ea2e9425b85a50c563934764874f11fa14cc61c914b16a62bdc57d89ed142a2afc79e881b006a0a1c61284e7086e3084a03891707da261c1f98441113e307c31280e90d1a2f8a21bc5510816297435484368a6723cc01586fd0c4e24944b48c231a0a530ca6a93ed090f139c3fd853317c5070658c8c311a0a2ddc3e08905183e08a41bf80d906f101260348703296a23cc0158af9009225240e08aab10ae218437e8419186630d44ad8e9b270630e20e0c54f296a01a43818af9005601244a48aa1146e23cc0e083f7082229f461084e90df6166c6dc85c918722544906892f0d5221c41ea8287102e20e461941c180d22be4024894911e6231461a895b1862175c9568c388093012403481c10db215ec369895f15f21c0ca5a88f30a9e121c3b08e83187224bc438887b23451d860e086d30af601a436c8049090e1c0ca5a88f30a9e00ac61a89df184a3414671906111e600ac61884e707ee1b4c4af846d15423c9427a876101421fec8aa8533017a2f8c12081d120151d864af846d15a2292c60090810ec1338e273878d1dea00fa2d4c5a90b4a3c924efc0690e0652d447988b50b52269e7318c30916b2a8400981c90fd22c64568854f08ee2e1c4388811186621ee3c68834890f23cc58c895f15a201a438194b5107e2aac42b8861032630cc61a855310f611dc612404980d2070436c857b0da6257c5688aa10e0652d4479802b230a249c41f8aab10c22c646198c350aa611dc612887b01a62f8c0e880490ed511de5688aa10fd2004c64a8e7a809346144af8af915a2292c51b870311e600ac41f8aab10c22c646198c350baa2d4c6128c3910f6061c0698be3074a012460f847b1842338c45a84b31392121c574847690f700ac47980a1180204b461841c192be2a840348703296a23cc2a787670ec607442bc859f03822f8a178c4e910d6166a0e0c95f15421c0c3b185c90ece073c54786b1028e3b8456088f316320704178887b107e2aac42b8861082a30cc6108a5d20c2206a43dc02b1f2211b457c8aa110f630e4b25940b09d2090243dc02b1f2211b47418c3525023094273868d048218940c9841a85e30fdc58c82b305b6104c1668b3918422d142108b4f18661e3441d41c191e62a844af876703822c643b185c9039e3b8457c802b134e0acc4368b39168a0bc461c8e85186a4a0461284e70d1a38846188d0502c621ec49b8f2509ea2e924d3cf9103322aac03984e90b3506660698198839b2b7c5748dd5154a0bc49e281cc871b256c750866913bd095e57d8f3d006901260e8838d01d2519c5378a89139217544ee8a3115d204745af835f27da269c12b8048957b24ac55e4ce3951e292c0e8919b090612242118b7a916b00341d281d116f6121c259848888ef22d45bd89050846055c23b83d2992b07245bd4b3f851e0a443af4437935a10dc1eb828f052226e4075898890d30f443548a5c8b6f07441d28b3f1d5901a6479854f00d221a4a5a802b0be61ba436781470d921c044f98921192a13a42cd92c7141a51ec2db918f0cee1d1264ac093187200ac3748921129a1d1c1fb950b2816308cb258c21084a4432034c8f3185623cc47e854f0056024c2f986e90d921b3ca5a8aab10da215c430949f030e0d8403492c10ee6139c3d284e101b23f3467e486991e630aa2d1c8770b4624bc57c8af71d922afc3df85a520990226072808886031fec4fc80a1a4f60282155c33d192a004205fc301017e00640b685f30dd200bc4f98e190ac2388c03482ab281621a44934301817e17cc180856d0f2627cc9f8829f2b7a0b6c94c4c9588aa2a620ddd65504f9036e6738c33070e313205fc16d192a036c48b85f3037a06eca2080bf13e5036e2f98917011e036c0de816d07ea3f8c70340898112339a05fc16d07de49942b29339017e) (ReplayFast.packedGroup 6 0x4e1c02d8a091845167e01a8cb517fa03a463f838b199e2f745e98db703a2519c5378a890b3e27745188b5f28b11c8637d886709c647da08cc03517fa31fc212892b196a2d34667967f17ba36dc0e88d830e422be457b8afd139a27b4552862907a61d9c25b86a902fa046238ecccf0e021c1c74b8cc28cdf19bc3f18b888cdf30643e88cde8ca728d45a246178fae334a2f0c7d519a5169e5508a9f139a28543158a610d61166e9238c1a88bb11746444583990a1f746574477826a013222ec7dd19910e469b68ecd1a55073622e8a728007000c8ca41c182a2075a0bfc4e909c201cc0538177176901a63c697270f6d00d603488f311fa153c01594b5006a05fc2738c2d0de6376c34288e70bea504c93d862522fa2cdc600803f1b4a30d48a58c232d02442418b8c39224228646ee8af70b9220fc4f682f10722249a0bfc03511e600ac61686f30382249c47994b5005600d461686f3038246146199341187207345f18c25163205fc555886102ee30d48a587e908ee2cdc4a44477929e01a41d2890515ce2b7c79e8dd51b323c2c38e81d6838323cc0e68be3006a30b4612817f296a00ac0e08aab10ae218420c8193186a308c5d987e912ba0e944828ae71a8a530a0e0c8f3005600d4616941918722f8c37994b500d223f42a78b3725be24846118c352d020e943f4890515c22b7c4f68dd500e2502c61081c12c9501c601584e90b361df401584e900e201bc92d84018c4a4e940b1439191e600ac01a8c2d283230e4034940b19ee30840e0c6ab0381073601588f3006a30b43798c2502fe52d403488fd0d1234d40e688e702c6504c59b83910802506496f8c350fd25a0403488f3005600d4616941918721c5c61186f3296a153c67b84e90b363d343db85c91776086c8d18a19062e3002200caab10d6218448d81e124410e4601586f3184a24949a09235129a30e461a9191186107364798035185a00ac34486f3296a2f3430e87a9124e00ac4798035185a1bcca5a86890c3a2f343d484e9212a369461c839101a601cc3d08d3502fe01a42a78a7d28160b3467b86ab107607321c8c94d12a624a453e8948839b5944479802b179a42546d291a318721bcc344861d09d21ea43e48d1315f22bdc7648e4d13da24140e0892912fa5354403851b298507061fb8a7d24b20f4a0bfd4b50056191c4798c250cae504c01a8c2d0de618743378be3179a1e84614890311fe23b4479802b006a30b4a5a86f30c3e369461c861d179a1ea42748cf500d2245c06c8927166e594460f83f719ee0a0435591651bf900d6a5a88f30a9e1d3c01a86530cd23094024c02b2826191c47984e722a618847c88e212cba30a40e080ce806b52d403488f311fa153c0158049282630a401a817f09ce19cc8f086211f2224646188e2119c630cc0e080cf0166580c0e68c3512f61fcc4fc8063078601aa0e6c8f30056033c5f1960301663e4415986d3129a2c643e98391129225a461c8707039a2674482822906fe0de40b541c18a1a2e920bfc035129a23cc024854f00d252d46148b190056504c612840102fe169c35287070e1230e43b08965184630d43f485d5071a30cc2a8847715d2160c55288110eda073c0e04477929a241423b94d48b0717545738ae91e7a2a94535881c871b00ac3c695fd106a20ec1e4889914b208148c28f9105962c6c27088630c2a02dc320417f91e6153c03494b5009230942008035129a30a40bf8c330f1a57f441a883b10e20e3461a896512f6185c61c8c31125e1f64b1d438d91e630cc3c68c25129a2c64477802b0fd2095c4978c390ec22d5452c91850da617841c642578baa1fa457d8afd1e7a2a9445b82bf1d42438c42586d900be2b220bfc8f300d201246128401006a25346148b190e9e23f440785530aa2160c61c87a312f630d412b8e9b108a205457b8afd13da2a9475080130da61aa4a66817f18411e8e4798c39184a2534a5a88fd130e185c61887d92c763f5a30bc8f3184623f401583a50e4e42045f180fd1dde1fd433b90eb294e1704818458391e601a4a5a8049184a100401a894d185200ac3b08965184630d42c185e188ee42022c1c7e90aa2154c482838d1c9a1b6445a4477984623f41bf83a50e4e2f8c07e8eef0c0643aa200c035129a23cc0248069296a30a458c88fd005620fc555885710c224640bb8c33186a154c2a887e90382095c4b48c2308ee3934482837f074a1c9c5f18eef17b64b0c2e090ea83831fa458c88fd0e021a943838709187225a46118b7b0802160c5f190eb0e4d00d6479804900d252d4614802b1c0630cc2a98551038220fc55588610dfa30d4a03895b1842478461285e10e021aac3838c391286251c4928871083a0fdc01a83d31b822b322f0c8f3186a1fa44ad802b0dfa05dc6148b19124a064c20c9411184619dc23b8be31c9a4f4212bcc3512b630cc61c914b04ae3a6a0e0c92311e60124a5a8c290056504c3a781c109d229f4611895f124223cc015924b184252d42748a7d09c2139c1fb8e03186623f43698f910c2a0b5c16985e114ce1f2423988f318462c640348c1f19f6107c4828ae11c9a27b45a786ab07a517863c887a1294e369cb4c8103009e2d741e082f483830fdc479802b038229f4a058c231842257c49086d31f220b5c71087b90f6e1f243c783910c4245c43398be3184a))) (q (q (ReplayFast.packedGroup 6 0x215c673883f103600ac555810d00fa25344308ceb0dfa153c1e2840b01be15ec2a8857919861d8c3239496821b339c37e84b10aaa367466140df8f46015c5558177006a00b45a689b110ae339c148828f078a00ac0b186fd10da153c0868991194a188c66180c101a6075c5b780ad01be2ff203ec7a300ae00ac01a802d10c233ac03e84e7236905fe63f8ceb19ce2d346779681011235fc2778af716de2afc205407d8f4600ac02b8aab0dfa01f40c989248233376c8da407d8f46015c555802b0dfa01c43e487b5006a00b442b8ce7293e330c2a8940718d22184675886b0c4a188c47581630be2249410d81f707ee29f460d87ed19261a143468119285e0f0c22f8cee80e300ac473878f0f221e947574057805a1e8c3e480350056015c0388e0f12424b7c37d8f9105ae0b4c8aa8da680e333ac3e4802b1242248c6708f910faa0b5c8aa8c9280af00b43d187c9006a00ac02b8ce100e233ac3ea87d7192627e460d4071806a00b43d1817f0f1a339c0388c690056015c3798ccf0dd2330c48e807d186d05fe01a802d00e231a401580570de6333c3748cc3123a3e4461b87a30f92153c1aa87b319265c9c10f8ce718361fb4675807d9c223a1463f8cef07f201f2038c02b0f921e8c02b8f91006a00b448e86fd129a153c81f8ce700e20d543d98c93043e166a038c02b0de6333c3e48f910d861ba466186d30f1e338403891550f72324c30a87d519d638447428cef0e0e0c2c57c89cd274e32d4a5380dd02063b4a038cce10f1e23a40158163199e1e9c10f82cb18360fcc3ee87d70162324c67586210ce61a347088647196a2f745fe8c7f0b4e3b6202bc94d006a00b461b87a30f92153c0158057124e0fdca05841103fa13a41788c7f19861ec43dc85c911ce1e3c3c8820b0c46187406080cf0c8e1df45fe8ccf072e07441a88a25154a1dac352876c80af1e8c3e4854f00ae1e34b938f5a80af00d40168c69129a30dc3d1854f0056339c493817f11ce338402b8cc301261b3caee8cef028e4b0444084e909de29f463f4057806a00b43d1817f19c21e3c3c880a711ce00ac673892718d225345a687c90a9e15542a982190c461ee430e80cf2c061c9405e82d70c8e2ff4178807112d225ec24882210b92333c6778ee51e1e314402b81c71445086601a802d0f4633840158ce7124e0fdc27384e9192629f43ea8c7f19d63a0c4bc8cef00fa333a0bfc02b006a00b4673892707ee31a44a68c37169a1e8c3e483550f661ec464984e91d1629f4392818918fe5284661817f199e50645d9897919de32d46758089084a1c5c5a984ef15ee1aa451b417f806a00b463f807d19de25948bf8cea821b0a34148817e80fb00d40168c69169a10946ff870715ee27b450a88692ad100b63d187c90056218c016868b1aea49ec8a9891913f100b6016811b00561f249f587a310c63d8c4ad849f00b62314abf80af0152153c1f0907b23822be457b8afd15fe28ac4e689ed154a268c10c807d09a22774328849880fb00acabf93930c8e0dbc3ea807d196500b629c802b0f924fac3d188631ec6256c24f805b118a55fc02780af0152153c1f0907b13e60394016892f04b20ec419e939315f22bf4a2b8647144227347648aa52986090c1b781631d021e3c01c8951124e502c274862301821b7c1cb8bf317d6456c9058bf080730cf4555886d123600e404392c8805b02a42a787c90f4627cc072895b00564fac43180af07c241ec3a185391ec6127c02d88c52afe013c1a28a53122a2be457b8afb14562afc79e89dd140e043401688e711d6058c2fa821b0a2e22743da87b309d220fc48d85ef1406171c40d8e5b050e026a016c02b0a1200b4555891925a500b6284802b147a00b430e89f50f7100b647484e90f4e502c4938f9114c2093c016846894c35704ab14a3d80561ec447684e1122d27ce015878d10ae1ec45dd84e102c611fa1f0c02b0be61ba401789f30d9e0f241f09184868b00ac3e493eb0f46218c7b1895b093e016cabf80af20f6294c57c8345145627721a2c7c90f46218c4ad805b00564fac7b1849f015e41ec5298aff13462bf45528af92afe0d144628a3d140d294e7b180a91cb928f601587a32afe191c4eb8b11139a02a43e493eb015e3d8c4ca907b00b62dfc605915a940f307c5038c2893bb2fcc6558c4701d2546a4cad0a5041914e601587c927d61e8c4318f6312b6127c02d88c52afe02bc054890f293e380c139864720f64fdc57c8af715fa2bfc51589ed154a268c4fe8499a0f6127c02d811b1f5e134429c8b910932240c10c955d1ea61aa495d495b8f46218c7b1802b015e1f249f580a912c6380c13989fd10b2254c04688a10eed254e3a280112b22251a4a8cf910c2a2b72481cc352c12083247fd1b30ed523167b180a918fa31b43ea8c7890c700ac3e493eb01521e8c431804d119a372245ac11b084a2f5c6ca486380561f249f580a90f463c0c6e4881180561a3c05484e7119a04d4403c6250c423e4471081628fa328f446647a3806a557c3d18bb10bc2185e30b8c128bc300ac3e487a3176202bc9c387d10bc2322a3e9ccc718ee2f244b081d100b629bc04990928fa300ac9f5868b0ab65ac497a84b518922fd44bb8bc900b51e8e01587c927d602a447b8c35185a1f843f18c2518021a2c2ad96b1015e12d49d68c1f17c6) (ReplayFast.packedGroup 6 0x4dc4a8c8c50806300d40738c1b19de557c3728cc319c22d34016854f0056139c01f8ce70aaa154c2a88881025604dc49391e1107e2aac4308cb502ee33ac38b85d710c600c44ce8c7f00f608b459b8bd90d1a2c8209bc8810aa2154c2aa8035169a00b42a7802b0da63e4437982b31c42333c383830b133a2be457b822d1d9228543df86b109ea2e940538af3131205344d6412b81ce00d46778c372abe1b94661802d005604dc095917d0fe61e448829154825700d401686e51986557c61b8cef026e33842a780e70056139c01f8ce71102306c67585af0df60bc48f089210bb2177c5ee898704d226742a08229046627147b98c5081cf00d46778c372abe1b946618ce1169a00b42a7802b02fe04dc15a812b09ce49ec3fd89f512b60c04671861d1bb61c748aa8cb519ce191c3468ccf125e1c942aa85530aa218045fe8af915f62bf4178872101ce3b2479e8aa50b9233ac15f8b9e826f2d3441f8aab10ae21840bb84150832339cae48ceb18d231fc2a9855109de055c5bd86ab0a7904ae01a8c9302fe33bc61b955f0dca330c6708b4d005a153c01582b5268e32d42f8812b166e4b7c5d9867118fe33ac0c9925b0566104c6348425066e13bc0ab815902a23e8457c8afb0b4a12dc7648f3d170615f42bc88b68257153c01a8ce12abe33bc15a817f07ee1b946618b4d0056333c383892f15ee27b450a812b0da61bec48e8a7d2816380c63f8c6919ce10944ef412b8a9e00d4670955f19de0ad401686e51986333c383892f15f23b243e08afb1e7a324c0bf8251169a248409587f519d6261c0ce85d5005211b42bd86d9057e0b8c4d7412b805a00d467086e519861c1c4978af91d921f04114802b19264d1c65a85f12abe04ac63f8a7d0942128c27482830c3a188c09b804e856b21c4440887b19cd04ae01a86e519861c1c6498c372abe3384016854f00564d1c4978cb515f22bf42f88ec9154a1efc3e084f5045204ac15a84e905e218742e486470cee1dac0e88bfc856b00ac2f8940b00e631a40c988d51be209fe33b8bfc825700ac16b82d3077e09fc027812b1abd0a8637d8f91123a37da0bfc03519de557c3728cc319c200b401582b5192605fc36986fd1f221bcc555821f199e248c383819d0fea0cb46b689511eb6339c440899d268e08a465a827d04fe529c095804e833b00b401a8cef199e1c1c3ac8ceb130e21dc2ea8a3308da24bca248af915ee2bec7648a151e7a1f043588029033a05e417181d282ff00d415a8c9319de30dcaaf86e519863384016802b124e461441f8aab10c2339cae4807119d615542a89347196a17c45008ccf166e2ecc33880d3231e33d4716804f01a21ea40f8817f18d2245c7b283f305420f040ff945694032cd418542b584a200d4677955f0dca330c6708b4d005a153c015927b1bb61c744ad8927230a249441f8aab10c2339cae49529130e05dc6758551133a14f457b846d05c62afc4d782b51035256e3fd86fd12b527d63fd91e119a2256e55589f887fb0ff40a8918b090521a60b186228ba717542e9486390ee37723e9c73f24851ece11983908f4717c48ee47478f1e03d42d646e5806a557c2a7802b0be61ba436487010d9e00d40498cef02a63384016949f129a1d1c30f86230ee6139c2748ccf19261b9463487a3107e215c430952901122cd467547a38056527c4a68c37028e1ba40498cef183a542c0c48c7f1d1613bc3c6888119cd1b9637485f324d61b923a3c5f30dd21b3caee81870dcb07f455587468b5f29f4a058c7f18d211f6212847d216d169ea36802e8b3723dc18b802d157a286229ccf47019509e613c8c328a674d4c37d861e893300ac4918533124111a666385d50fa5117e61a88f717610f1642a849d00fa519c3724345a70e4b9424e896312ee016c02b88f717922fd2163d0ef015e384c4bb83bc84572464aff8d168433249c16e8f90823316bc659410d97de31c47448c848107370c5d8952b00560774026938727d64b945fa865518ee2584054802d0a9e12d4705805b20f632ec55e8a19125e17242ea8af91916273404140df92aa3e9203eccbb225e312202bca07184500b601a802b0f4600b402b8aab10c21bf4675807100fa338401587d50fae324c9348c1a80fb015c03e891b0f462aac01586fd00e200d4016886119d6215c43687c902c60464049896712d2330c06f8c69068a280423d891718a2138486f862304a2034c67087d5192647842cf40df806a00b402b87a310c233ac42b8ce7045600d40168c3700fa04644b48c7f07f21e8c02b885719ce024c66185510aa600ac0b18aab0dfa01c44308ceb02ee20fc5a687c901be107c211842118a22dec0eb840b051a23b456282c701b2082c95e40df806a00b461b807d023225a463f83f90f46015c42b8ce7107e037c40d92ff07a1037e01a802d0f46015c42b8ce70232024c661855100fa25a463f802b1556043461b8b4d051a0a4406f8b6f2dd504660158035005a058c6778219006a00b43d1805710c233ac015807d0232261a10cc0350f46015c42b8861011200ac0b1807d123625340168ceb19ce2aac37e883f186e153c4be8ccf0e3a3a6c57c8af715fa28ac55f8aa510360a1c10c8c69068a49441f883f318a2107424d926f122e06645d28bfd0a2252e21a2c02b02c6061c9cb8086843300d401687a300ae)) (q (ReplayFast.packedGroup 6 0x29c6738ce1006227f44b28ceb0a9e00b475384f5174a245c0388b55196a2efc64984e7015a4674114887312d223b493d8c1b1daa31449d4845707861a340a6d5cd0c4901c6056854f005600d4aaf8ce1006227f44b28ceb005a029c6738ea709ea2e9448b919d045221cc4b489670dca330c4738791029a09440388927281613a417886232c06033c13b91df0a3a167c7b78c5084ef33ac6498bbf196a416c322407180e22aaa056c54f005600d4aaf8ce1006227f44b28ceb005a029c6738ea709ea2e9448b919d045221cc4b486e50dfa3e4448e8277015a239c3c8814d12b6087c6498bbf196a4f84322852318ba0b241f9414d98363b5462884571c8502b601580352abe27f448c891d0a9e3384018896519d600b40538ce71d4e13d45d2891710e62d5465a8bbf1926139c4ad87b718362d8476a8bad18a1029e01a955f0a9e00ac3c688572b7a3e4413f4003806200d461b955f0dca330c670802d0a9e00ac634800312ce25a44b28c7f19d6029c3698919015a01a6673878d00d2338c41a8611192621c41c6962a815b00d4667802d005602b475386b109ea1c045ee814d0be2324c339863c814f00d4018800312ca33ac4b48c7f12ce333c6348c372abe1b946618ce1005a00ac053827f19ce02b475386b109ea2f740a691e1192509fe01a955f10ae122c8c2414d806a2d34016802b0aa615440568873177e1ac465a87010e1217c431e86450c8e19dc06e8bfd20e62a8455189d71e7a39945c340a7806a30dc6348031000625a463f83f912ca33ac4b38ccf0256557c3728cc319c22d34016854f00561b640538927230a20fc5558ce700e221cc75384f5174a0efc01a8c7f186e557c016802b09ce0ad406880d30dce2ff430383c71835029e01a86e5198600c44b38ccf0db215ec4b28ceb12d231a40958c372abe33845a6802d0a9e00ac48d848b19ce15544398ea704fe13d420d8ba505660b5c16682d3135a053464984e722aa38843fd80a7183647d44c4414d8a9e00ac01a955f19c200c44b28ceb005a246c2458ce71d4e13d45d2919d045221cc4b4851d177e32d40a68523127e4f8449d83068a4700ac2f8863d0c8a19dcb1295190205122e01a955f19c200b42a7802b0f1a57f467188351076324c4388a5908e211d65aa8cb484ff064c36c803518fe2d34016802b0aa621cc753827f1926139c8f080a1056a189465a8c1b108a1a34a528bfd05ce075a13fc19300da1b642bd8b4d09fe32d42f88df10c8e19dc5fe85d3072e2a8c5548f3d134644745c34003806a31a40958031186e557c3728cc319c22d34016802b1c06339c1348c7f07f202b4141827f0d621b4c490883f155621b44308177031e064c67588730006333c15a83bf992639f456789ed01ce0a441ea42b5806a31fc016802b09ce02843128c1b0d1a47fc1e38bfc800700d40158e0319ce000c9048c1b196a02845df8c9284ff00d4aaf803104d20a0c7a6802b1c06339c670870104fe1bcc8b394191b4a01cc4309209031e33ac65a8785177e1a14649427f8e0200d461b8c692abe00c41348c7f07f204ac670802d0056333c5ee93e30be2250c20e88712ad21efc4f684f5149218f4812827e850700ac4918523124909a601582358ec22aac37e8da2815b2a544f48a8f0aa6155401a8b4d005a153c01583f92aba0f5420e8423083e1084148828d102e31440eb80530f7e1f0406280ad09ea08a406e8ba5033b03641be412b806200d461b955f0dca330c6708b4d005625344fe8e0318d2339c2aa85530256248c3b0892107ee31fc3698f910566067455981c1046a1ac454a89e907aa0f4c148828f084611d402981d7018a270211ac19d156600ac018812b28321d845e98035129a3384016870117ba4f8c6a685f1128624344388d890c8907062a88555005a055c5b7815103ae221411a419d8056253401a955f025624847c882b30da600c43b08c7f12460fdc3728cc31c06339c2a8855513fa31a45a689ed02ff04dc1e883d5084610840e04137942a27b41488a5d16de5c5c9f1412b806a00acaaf894d1c06339c4fe8c6900621b946618ce1169a20fc555886d10c205dc37e8ceb124a21cc1fb818f0326106463f8bd3241232d40018c1b0142324c5df8ab3157e039c148881a800700d40159209196a31fc1fb8e0319ce21cc5a6802d062e000c0b181f101ce2acc56787cf1176324c2e48dca81cf21cc2a8855513da2afc205881b16de0a3c1e9842303ad000e01a802b241232d40168ddb0c4637c40198c93099e191c5fe84ff00062efa018c0352abe00ac018894d01ce2aac43588610dfa5a0453e892481cf2534015892109321bccb3f4031806a33bc61b955f0dca330c670802d0a9e00ac0738c1b0062324c09582b5268e32d42f88137029a351457d892f0e3a1bcc96f867119d6187427485ae829b00ac2f880351836557c670802d0a9e3b543df87c118a213d41148ba51dde546406c810300d60df424583c2826f00ac01a8ce10062324c677802d0dca330c2a7955f01ce306c09582b5268e32d42f88c371246249c36986f3199e06743838e11125e31fc8ff8af90f663b2462887bf0f8213d41149519174a3bbc08180d928e904ae01a8c372abe1b946618ce1005a00ac41f8aab10ae218437e8ce719d657245009347199e32d459b86710be2482463f8cf501a2) (q (ReplayFast.packedGroup 6 0x3ecb4c87911a9e0d0c102811b0306069479887010b8a34f4326883d15f22b34072893514563b2488580e72dbe3ca455393da834b02a409984d301ca0d8a0c1c749295d05fe0a686750be251fc16394f3248a52c4704414d815e02a454d88cd0fa20132053c02b015e02a40538b71153650dc46640a7805617c4a8c86751b6602bc0288117122625d404c88c2808f153c00183e1015200b401581e712c601ec6ba89fd1c06011c6168cb91912029c0578e15126a045e08b84e11aed029e00181e7199231d405480e50236258c016802b0a9604dc655841d10b211c48518ab317e627b43ce931c808f000c4b1828307ee02a40158e0301ca27f408d8d7500f6079c2a783e1014e20fc868854b083a04dc42c82732146181c0a68119008e32f43818cae829b181c00180e5005a05340238d3119664c746484047805a011c33e8c6d191e30241e38bea808f175402395411c5e32c2023c02d008e31c45f78c0d12c20f1a0a6cc8d186238d466f413783ce152c4b180a912a63c043bb40a78006258c14183f7015200ac70180e513fa046c6ba807b03ce153c1f0802d12421b4c7c882b30062029c63c8b41197a32346188cdf026e152c657841d05161c0c5a78c15145655fc139911a826f000c0548cdf03ce5c4c5a08c7912c600b401580af1c2a02b460a910b06fe1c046808acf15b228544d1919b223a075a053c02d0006153c1f081e712c601ec0158d751c0627f408d828307ee248436980311f220b5c15980a901ca029c0578675026e4914a5387b6826f00ac00180ad0e0238541bf867521de046c6ba81e70a9e037431d8ba5022e2d7459180092d3207c409b814d145a35144b6896102550536b38835e826f039c6228b1d159e15542a889ed026e2dbc1ea412ba122107c6078b1500d1045e2f88d772a320c8a073c729189d02b67cb8d6e814f029c01680030a9e0f840f3896300f600ac6ba8e0313fa046c14183f70da600c47c882b3015230a4638854b166232a4659841d00d21c043558f6b2aba3c044f68859149209cc85186ba814f00b4001854f07c2079c4b1807b005635d470189fd02360a0c1fb86d300623e4415980a901ca189c2a5841d008e321c6128b2918da1c0c034cb4f1d92070435889e72ab9011e313802d08e213fc3288ab31e4a27b408c88d307a217544b088151c5d00c605480e5197e323c6728cdd2a8200c46588703226500c663d8cdd0152339401580af0cea597c60b90a119062fe2001c0350a9e00ac67086e51986557c018800315722724023806919ce1e3442b95fd19c6461441d941919262964667920b08e901a601a955f006201ec63f80472afa33ac0018ab3157e1b946618ce1169a00ac4398069199e4d044b3941907ee27f441f8aab18d2206c0bb829101cd01a601a8ce12abe00c4023957d19d621cc095802d00063b24568807b18fe36643728cc30aa62aec5188ab9154a272455989ed186e2d3401580691926482c2ea8e7d00e2029c65a883f102a1aa435285f1124e1dac1fb864707aa187463484e9281501ee4b4826880d300d401580472abe478465a8ce1006255f467588730dca330c2a8855300063b245688ab9139204ac5a6802d00d220fc555812d117205dc60d8b7b24f602848a980d30c8e00345fe40698e9e00d401580472abe47845ee8cb509ce000c55d8a3115722a9455989ed025600c461b86e51986153c49383f700d21aa436c807b0336347c0e48c51015a31a42119568815b00ac493874f2816090422b833d0b9217643b580110e8a191c6db96e10606053203dc047124e0fdc01a8ce12abe00c4abe8ceb10e604ac01680031d922b446cc86e5198615442a98ab313da2d342a781d716f6319445f88150b920f541208c6880d300ac023892707ee00d4670955f006255f46758873025600b40018ec915a236643a791e117ba139c55c8aa5156628543728cc3169a153c358806918d209042e488bf0ed20c3c0e781c903ad01a60ab8151015a2d3a023c0031d922b4455d89a31462045c55c8aa513922acc50a812b006200d461b955f0dca330c6708b4d005a00ac36986fd1f221bcc55582b3199e1d8463f806919ce05fc6758873014e324c4ad8c1b23fe0c5c45f8183008e01ec3848b8f034a1ac2053c0352416029c65a41838de6333c0e7840500521224649839512b6306a023c8730aa2154c01a8c7f00561bcc6678f9105662d3401689b1103a2dec0eb89ab1926256c60d91ff0462098412d8047069a435a0bfc0350dca330c0348ce70aa21554018955f00561bf4555876118fe3e4415986d300062acc4f68b4d12ca383c4fe83f702fe31a2056c42103ad029e01585f10aa6155401a8c7f169a00b443985d520e600a45fe830f0cee01c43b487010d561c24875863f03ae314468180dd080a060c1af80c5144501c60e781c9103901a601a80312abe00ac37e8aab0ec231fc3798ccf1f221b4c0018ab9154a1b94661854f1c06338caf189651926058c67592a9071a32d2001c031006a557c3728cc319c22d34016854f005601c46348003014e1bf47c88aab0566070403440a7806a01c463486e51986000c0ac81570d521aac0958031125630dcaaf8ce1169a00b413f8ce70aaa154c0e0828d07fe55f4675919d10e621142058a2316c62b1456689e91b3222e41e882e3087901c601a955f0056) (ReplayFast.packedGroup 6 0xc04792e50152117c0c1970d12c25c3a0c1c031000602a402389630176412c369811b005e215413c845f005602b438080af01ca00b41348183108231da05dc02b12c602b43a0873f1ff600bc054866d08b20bfc13f90d11f562a1c1f883ed02e602ea13fc02b12464ffc4904269800602a4018845f005602bc3308317005e215413c85510aa6023c972804712c602b47fd82df0e023854072802d0236412c3698f910566060c5458841102a0fe459e8cd316fa01a45c2842316ca401452481eb942a466a0c1d5f515a22b34557802516c5039e5b18acc808f000c0158031011e011c33a80af00b600bc05480e5005a117c13c885525ca19844aa85530aa21c1ca948af915f63b2479e80e7030636cc24e8ed52cb1060e972895504f21984a948afb1e7a0c4c57f89a32bea2a2c4208cd318ee53945fa80a3046248ac202860881cf09e4054845f005619d42f880af01ca4754afa884119a6548ca8487be811f02a401586f312ea204c7b692db01ae0b6c7d592330835011e001805b005e02a4018907b008e023cad18003015254a457f89a315f63cf457c89cd0062023c015868b005e0394016845f04f221549c392e501ce043cb5586612bea0c4c5458841167a296c6698c772a465394a958b850462470c2cd83950452046c1718b8e81cf00c49728003005e215413c80a908be0394016802b078a50c433095f506262a2c4208b3d19a631dca728bf5014608c49158405085e075a047c02b0d1600bc0548f371b66117c13c938725ca0f144aa8d871d35011e001802f20f6016c05480e5006200b40238977093220fc22f827925ca54c44aa8e94808f000c017907b00b602a4018802d2b4654a457c8ec919e623dca61403590822b52018c003015200b42a7802b07c2011c02d818304d241ec0188283129a25dc04780e5006a54a457c8afb14563b2479e80e7107e24640e08cfd2ac20b246b2928d025615542a98e7d188232145948c8d18122e049c98c3e8383139c5b891b90fee1314312927b08ed039e001804700b600c4141894d0152060c2a783e1005609a483d808f2a522bfc4d18afb1e7a2be4764840712ee00d449386d30df63e4415980e7122a1b0c0e0895b119a204402641c18006016c83d952915fa2a9457d8f3d15ee285457c8ec9145622740728743005a153c0158cfd2ac20b242f7812b03d632146438b29191a323c9ea8ea72e4a1ac45c084f5028e070461f8ba50b8e046c06c82779f5a0aaa0f5c5d5250251246578cb11662222c038412b9a62324433594ec81cf000c072894d00b600b43fb87f9121233f416480e7183232cc64887cf19bd039eab0800301ca00b42a7802b22161efc3e0877109ea08a41198395062e032c4c98231174a039c45f8b7906ea10745c7408f850625dc4a683e1005609a483d805b01521e3442b8ce3230a103c41a883b056a1bf47c8808f10e2170c14e829f0ff2241c48481eb125e2e940b1811b00a22be457f847320a228ac4d18133132a4d0c73789dd0d762952018c183008e153c00183e1005609a483d80a9005a00c40958255006a215c15a4035ab4600ac001868b0d1e191c83d805b005a00d407294ed2a522be457d8afd139a3b2479e8aa52ac20b2426d836f021a1b042aa85530aa22cec9098d9913322fac0068b9e84ab25dc12a412b80561a2c323826900b602a43fc890713fa380c08d8cfd29da04ac12ad48b093104aead18d3d15f22bfc4e68ec9134609548e1956080630fdc0c180470a9e000c1f0802b04d241ec02d827704fe1fe4018878d1c06508cafe803f106a20ec4a6890909d221c41438a59125e502c7408af7023627b47558faf07a100c6001827f0ff21fdc1fb8183008e153c1f0802b04d241ec02d80a9005a039467e828b0da61bec7c8891d14fa502c15995a3023634f457c8afb15fe3b2479e89a32ac20b2445a803121460024073812b22150a2e05487f7005609a467e80e50ff209dc1fb805b16162484ad189092a522be457d8aff1d923cf44d1956105920a2c004910b0f821dc41148233072a470c18b80e702361204171c41d24a90a2e054802b116a502c20a84e90802187213fc00304ee0fdc0c180470a9e0f84015826920f6016c054802d121e25344bb891d056a0394145952919fa09fc57c8aff2726077476489a32ac20b2445a940b09d2187447387b08593589c655428ba372239c1aa427f8006243c4bb894d008e016c05481830a9e0f84015826920f6397457d8f3d15f23b24515891506fe00b413f828b13b90ad63c695fd10763d6c4f989fe85172be44e68e271d92000c072956105162e9c625428b8516310c61f8c451ac62f92145c02d15f23b243df85a515f63cf4515803508564f6ca6c89cf14a22664038427f921e25dc4a6802b04d202a43318009112603949688f170e52442c238964884ef00ac979891b121d09a6379868712ea4fac0d092f325b5060e00180a90056029c0a6817f0a76000c054802b0a9e029c0bf800923aa053433a85f1015e011c02d83e1005a297c0c1803f2632188471680e51f222aac71080cf0f1e2e9428888ed0f6e13d4aa88b6105ae06946b780dd01f631740088699083a4aac57c8afb14563b2479e88fb2a35069694c87488307011c001802b0a9e029c0bf8a5f015200248ea814d0cea17c4057805b07c200b4270924501ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xff61398c0f04aa31cc6608317197a1f5c0f38cb912c20f840728ca928c2321c6ba89d087c3079c1c643d5a636023e50f808e84ab23f412a42838a22103a12accc304aa0a0a1e3c1e7015211347898db11a3611e47fd8637060629d21e2c5d5077d023e79a8943011e251a1dfd485274d0e3670189d486c7133448b408d812202343a24181aa7e0604acf42b18e5e0ac211dc9bd1b8a08ea1a6ca7d23090cfe43b8f8c85f303041a842e3a33647149e2419f94fa067a146c28f051a075a154c0a900561a2c6d989771bda4bd424e845f04f20dfc330843505c50a2e1db8b0e847f25dc846406180c2302c3288bea838f10d415a41a983523e1a0e1cf3d1a8a1de20d4c7512489060e7cc92ba811f023c44c81cc82930cfc3e6410989c2439a075c6751185020e06c810300d5017627385490a9a16d49aa84c5275d00c62ca92270c9d0096466802a800f002407289728007000c01580a900620094a11805d0012060c00381e712ea4f3c016c1b700b5001e0188003004a01740c186610056508ca8880a900124b944b0800712c61d2c31c90a302360fdc24e8b5d2122035a003c00301520174004803100560094a11951112c2060c3308317101e00b402d8083036e001c59e8c2f19a65b741ca810915f22bec57f8ec91e7a268c3e088bf1d3e08c49a68b8e800f2584016802b11ee2c646189147111a042457c8afb15fe3b2479e87bf23ea444c74f84f50b4a12dc2ac88491dde29c49c3862d000e017c11f80eb038605240d441b7893a04cc47b8a5a8307000c018805d01520024015868f015e5aac72293872a6225344b1897500b64b9404195ad13c2035e47b8cd280bb000c01880a908be00ac0018b8d004a508c4078031005a017420e92e52a22020c4b0805b12c6346c4a3874b0c7221c444d870102360fdc7fd842108464e1c06b88f717c630c40e88655263a16a47929531168a12dc97a8a350cc2181c2ac8317108e5cf206bc003006200940158b8d00ba4b94041805b083a258c4a38d1b11363fec9c394232a221d2c08d8423084218e41fb870110e22584407802d185e334c5fa931d072e074432a95310b523c9497a8b45096e54ac51a973d0afa1562041c031000600ac01294232a22107440780a9005a24ac4aa80750e9610bc216842b093a0cf481b900f1f222b9442a870701ae334cb6e892f15f23b243e087bf045213d41ba890912160ec404185f11c35035e4aa802d11ee30c48a3892f15f22bec7648f3d0f7e444c2d284b70ca6156203ac11b2b061094a8140698cd60432030c655181501760158003171a00c4b2c800300c2035c01580252846203c01880a9005a153c97280750b4e1d2c31c885502360fdc7a6805d0212016c68d894727c6226c44c8ffb002217ac9ab9387038e06dc41f8069124223dc3698f9118462f8c6a98497059a4c7424e883b2a6242a49aa9317286e4b62084c955126101760168af915ee3b244f687c10f7e0f441e985a5096e0ba40fa815902ae2d1451a898d00ba156206bc87110ee346c02d407580624b94001802b129a258c02d8075015e4e1c1a289e1286254c203ac00312c6016c43b894d12622bfc4d18afb1e7a00ac0129423006200b433095f505f223dc0344061800600ac0129423006200b403a8061129a258c4ba805b25ca21dc4988afb1e7a57d473e80af2a6250c41a2406180ea000c0158025284600c4054802d0b4e035c030805b2b4621dc49881c715f602bc79e95f480c300c4015800301ae4b9401286390e96169ca1180a9005a153c0c187770516434468b885f00c2254c0c980911ebe042441e88e70f26187c311868b06c904261fb811b050e29645d082a907a204244f68e931492198417c88f70d7631da17ccb9518450a2e5a493b6830700ac4388941015a071a03ac00300560094a1180310152153c41f806911ee308c5f1807501ae1d2c31c892125ca48fc3698f91059a20e4047889912820734056849d270e18b4272408fa806119a03acbe3015200ac4a6896312ea016c972887712622bfc4d1922b0cc202bc1a294312b5901a62be800300560094a11880f006202a40168b3d185e31dc5fa839700d225344b1897500b65b74972893115f22bfc76489a30f7e2ef49a6807480d330bc015942318ee2fd41cb8b3d107e203c2d380d70e96248442a92e502363e444b081d107fa0acc023c9b5158e212a012c031000602a4017808f008e258c0c1854b083a0094178828b107e248c490827f08be09e442a938725ca2a2c1fb86d3023621044228703167a334c0348c7685e300ac9cd80090a02428c13c866106fe1274171d659056b135ca5d428b804a000c02381830062023c2a5841d12c600bc05480e5005a071a134c68b0c8e32ac654915b18e232144b08e7d15a6174a0e3c02b08be21549c392e50e0609a447b8cd318ee2fd44b0931d038e322a134d2e50056354c6118be318624c74a9881c7a5ea198492495f4804b000c0238183026e1674018808f0a96107401780a901ca00b40158761147e0294226883f0236117c13c8855270e4b9424e85550aa21c0c1e28a8115122ab450a8abf146200948cd840b1036467c4d6828f052223dc4dc8b6f17c603bc0e381a88307000c02389630062023c054802b015e43bc05688091ff6060c79b8761089e43447d58d1b20d20be459741838062) (ReplayFast.packedGroup 6 0x8bc72945339a9242c2291c68b1f8113968748d070e0213d4b23892e89b717c4273862e83831a2c0e044d78ade20e2269ce331c8e39c2262c1f7049104b609684b7959e2afc001904c8743010c1d0449b9c2a43bc1db8808892f1e3c25e87b082330464666449583123172245ccc9034a32ba227cc11034a30321c9c42504af000c8af40d590ae03520ddcccb19620696386870300b6024c003415399923334608957325a1053e6208e7d18110506644911f199104fe2f986e90036059c9358ee914d904c60a78141212e2534a1181311c5638444078153034a06ec61a88ef027d06ee4078e112846425c71581310282053c0a988f3034b25345a68ccf19d6324c61b8ce117fa330c38385d510ee28cc49786d90dae2bec79e8e7d057e26d456388f71095054ea118e1102a60b2cab3414f96ea508ca7c414196ea508c708953329f2384403b8e2b2846050461b8c2d184a30c4614862d0ff9050670880770282508c47b814f034a23cc64941a5a12e2534a118e1111e632d466c91911dbe0b2a0a7d42311e633820a0ce2b284638448198077055904fe4798b19185a309461591470cd21c1c12b892e8263508c70887c905961f7a090c14f0a2a170c41a40778be2425c5ba8e2b0cee08ac098814102423e4437d86e9123a04fc03b81ba827f0a7cade8adb029e15a40d28f308263425c2f8867704562dd47159423026253342088f910df61ba423b829f0726245c067969907da126c24a813e872719dc2f884d90a1a1e4c16891712cfa06941c98544826319dc09841bba846559c40682ca8243425c2f8822b2846249c30e8a7d09d2559a03bc3b50be2050484b942300ee249c30e861f094629f426e84e90b12033c41d972703fe201413e4077876a17c40a0848b16ea38ac84b94231f221bec23b891d065606ec30d80cf05a201dc00887492a5a57f446c814f0242190a03bc0fb1eaa06f403b864285a314447df41bb86560ed42f891710b9e0b4427084bb097a341c41d9727100a06ea168d69915b60a640088bcb0c7d05063c687930f2a033c29989368263122c7158131076a012c2278d17092e11dc1688793019e5a640a044978036493c53e42d18df611dcb3e82d122e2050426c969885a3033c28692d88263508c5ba85f1212e38acab391e10f1a215c67184e70dfa3e4423b891d0f6e3ffc403893700ee0b445b085690a8a4f4c09a8131114654b4252444f81a6113a245c6e90dd6525c00d856514f90b2e5ba8e2b28461e3442b8f5b0f6213a42708a7d1e5e2b6c8c282cb1f21058648d86f303260b6c0398d5b0b26165c30e85f502c64e943c0819300e604c40b0429b8dfa00120bac6fb1f221ba4a058175053511f62738f3904bf239c12f44778df63e44374829d0f8511d64a68e0e889b23f4226446791ce187a227c3b5203906aea05847a828706ac0d98142889b23cc5ce415d92463eac0ae443d875a263c22089bf24a1103e6df90bb1c79102e2ea865109fe1dac53c8529039201144d589bc835306a498c440187763c0a003c00710a90a0e438894280ef130c1414007800e01dc4bb8c7281ef0204341939300a2026407b43e1a86e017203bc00700ee258c02d412f8f221d1a03bc00712ea32e447e8077185604bc1888c0f07c20ff464384df01962b644d191c30236142465e8649188a3d943c780830206242ca5343fd829a00aa1f0c8fd230e01da097ccbd000e25d46548c2b197202a447e8077129a21dc0978c0f062e19243eb9461188a321c015808112fd04be47e807710ee32a4495800712ea41ec65c812f188a4e4c1f08af911510f8612a8f7b11c909567648f3a825f23f403b88771256001c4ba907b195232e450493c117e22be433196b3139a191c5e3400791fa0954639800700b604bc1a9842b07fa32f403b83e112ae21dc18889311ea61dd461543fd997a581c12a800700b604bc1f0cc73181e0d4c47e807701521924099412f800e016c12a8c7311fa311403b895713f6321c1fe8ca907c204bc990907b1e5a32f2097ccbd000e016c1fe8ca9188a09cc60788fd00ee27ec64387ed04aa31cc4ab84ff10ee04bc08d89a1136e3d2465c8bcf197d0ff66158cbd01523114139800713f644b403280e500b6095463988fd00ee255c607812f08fa046a097cbf1188a09cc4fd8c8711fa01dc607825518e6265c4fe9407197204bc3698dba87c3191c32c90a117e1001e05483e101ca33041fe81e7197209546398947083a32f40038bf108161bfc2008c87188a09cc60785392455102e0f38cb904aa31cc0038bf107fa250c4a3830507c2228420e8ca90816311442c8c2b1de627f464c438b871648ac5898a46881732f40038bf107fa251c20e8cc103ce32e412a8c7304e6303c026922b1496298c8218025190d001e1f08cbf197a039466081e71972095463996072262303c6e48c870196001c5688c451d9244b45df8ca887fb1c041fe80a9188a0f8465e81e7197209546398cc101ca100423c841d0816303c1c487d7162625cc5238c8724562762205cc45080232a466083e1197e079c65c825518e623f43fc9607121e2fc47a98c2b2e124e847bd8c9888030f840728cc103ce32e412a8c730dfe321c3ea89730622303a1fec701015209cc60783e103ce32e412a8c73198203944b083fd0dfe44b46438bf10baa032c0e8866b2005)) (q (ReplayFast.packedGroup 6 0x4c6c4928283107e107404f83f72816165c354931918de309c6518ca12db20e0419a84828d5332cc469810516622dec6e683812e7910ce380802d012604a40178f231dda10ca0fec7010e9e501c35485550e0e001c0fe8129005e3c8c6ef83c883fb1c045ee81fd0bf2249c6aa86ca8d5318244b18c7e84eb2dec3558a4d1e7a23cc8f085f10d3227f44b18c930d5209d2355cb7b070212249df840317551aa64fe896322fd09d646088bf107e21c4493894b07b20f2413a4699823631a234ac41f1c664624aae455580b633ba2a8c5550aa22ed2348cf91078916fe2df94108c530cb416e45a18ec618a42d0830c8cfb213c3c688371e7220d4930949c8cf71e549c5466d8ce64742331d6991abd098e3f582628ca7143c008464d907e1b4c493463b8f1e1e2231bc08d2dc118b63a589190c5918be493862d88de184614f8f908b9f223c4b285cf128908d64b482348c1325a4a4745f78d1a0f1201bc971006e3fec44b9306806f25c4984803682eb1bf40ba43c582c633141e245498ff615222f5c0cf078516fe69f80ce8957000c71d4007800e30aa0f1c8c711922614433800514fa1be40f184ab0f0e142e18281bd0b8a004224ec9852026067a1a5c97d14fa448c25381e3069511162218444892b1fec3c68bd085ff0cf417f83031b9e0fb424a837c88c7259c78480b4800f001c4798cc288c30d0cacc443fa31e1c941f94423907620dca0185bf1d6110863c89268878b058c30e861f09c60344039413f8e961ba409f891719fd01fe03f843e840b2d544a5883707ca17c441b88352d7e08148c184e1016e19121aac09f18a223cc60f422b90b204da04fc09f0939075e50a817f80061ab204fc02b1896027c0eb804d18062f94054802d189e311c1498c3f0456024c62291bd02fe310a149c02d01522332115c02d188e027c5f28c3f0cd602a46278c5312aa00ac625822b0352310c1078f2c845700b462380a9189e314c4aa802b1896027c5f286d30dd2118c519413f8dd204fc48d8a0a83af075c0168c4683af1d3c0eb8421041e0d520ebc1d72da2108c1158c1f0da60704149422b813e2f942118c430caa1d3c1078c3d03a208ac6258c3f01520f146274423815e5b42210d6d10cea4eb20ebd6d1015e1d3c10781d706ab5b440578c430152313c04f83b712ee425c291846083af307c04f8be52da202bc62186550e9e083c0548c3d045607443b38aa1153a27346ea8c0b25ea258c62993f71a8e0a4a04fc02b183e0d5461e81d7013e24243478dec86ab075c04f890900560d543fc87ff0a4631246278c3f189600b46238963015e314caa38c4286ab11b40eb809f121200ac347829316e21fc46278c4b005a311c4b18c5310ee1ca45668dd524ce001c9818a0c813f00ac347809f1229075e0eb8c3f226212720ebc02d188e00ac846868f183e4e6c489837f121e4c9c6228c03187a02a462783170a3a08ac58e8c4b1012380c62680e50e522b445678acd15b2273450a8abf1baa268c9059267188627f40568c3b0e0259cc1fc8421084612240e781d726321ea449041d78da63e4415981d710420f34359422b805a19ea04fc68f121e2f9c115809f093908ae374822a813f1a3c25a8c530152313c62383bb18060d5441f885710da2aac7c8857b189a034c2738f87187e027c62143558d1e0d5434784b518a6118c0548c4f077219ec62383bb11fa224c04487290a162b322ecccf50c3e187406780d309d21e44745422b8d1e17cc30f83b9015200bc1158a0b019e3bb406a849c86ab00ac1aa84e704bd11f6346847c88eb25345e9967f005611d414d957d2acd0a6e2ec8c690126330c7a68ccf0da60a6c7c882d305ae17dc9f18ce10c0217ac9298b2727c232d4ab380030d5a2a3c4e693a7113e324a2f5c5eb18fd17de7c882d705a60a6c2ec8f4d0bee0734300d54f1a9917de14d8c6918fe3d7c2f5d567113e33846288da70bce1f243fa88e1183621c494d96ba8bb34ffc9fe45cf88b61164008889510a235342de883907b6248a11cc239084e0d6a0f9c9b103e627da2dac02b18f2337c0f38cc90b6a2fdc4b189fd1c0635d40728c8d0b9e41cc5508aa314563cf40658c15062209cc5e245cf83ce33244b18d75191a19ac2ea89fd18c6380c0e88093197a2d0436986d70db22484492883f21a2122c6578137186223fc173859d16f516d6abf8c15186231e466f81e71992274c4b189fd1c0637248518c6301ca312c1fc96bd221516be00188188b531c0c78a45a580fe286a2cfc62301821b7a2cdc7f309ce1a142f285790a9a087c026457b9556034c40345798fe6139c34285e50de22ebca5543b5876a3fca2accec30c62430a2a9c6732959152610f91548a830dfc1c19029180d048627484e109ce17c404988570f1a23b40908dc68a77361c80345399f0e43ac91b8d6e887b2d0c1f940ff92d6216407f871a80fb01f46564347810231b219fc347082210f2016c02d067d11866268be5187e38e462541c7985232c46598c43181a32bc73781c6867f15042a489750d2a244c1dc837f2642079c054853b1c8a002402d8bc30bee2f3c08d8faf08c2001c09985390e2e255c9018c09067e30522a4c9750152407a016c97501521a446f089130fee200c2a083b92642002405481e7005915065c6802a8a7331ec63e8c3d18f20ad4603422f90fe) (ReplayFast.packedGroup 6 0xe4075833d1d02058c0ad800700b640dc09a82030c3e033c0a742038df624649a98526829f00ac19e9037076224543e48259015e03ac0b182790152187c30e80d12c06006cb51970507ee10741ed822929824ef457c8afd10e23b2455281410f82147c63c8caf217a2fda04dc02d006a00e4075802b02c6056c13c80a9000e016c19e822310120774303814f206e026c19f8f910e86187c30e81350182463c06896031b9e006cb5183f7083a0f6ca6093bd15f22bf457f887114423b2455289a30282147c0518eb7180e303485e8be0829f00ac19e8e8102c61e5c260947f05561872075c02b067a3a040b18279015250c434582230d2201b404d8797066a37cc2c682aa8137104c42f829f05ba298419c4039805600e40a68b710d161fdc1f0403981520cf4015803502c60f240728e810f1e27f40ad8279005a016c075907b0e8633f404d952907620964abf90290ff22be457e8039009e191c4a88a211d922a9449394570d825584a05822906de13a473c87c70b3e1aa41cb87d517d503ae07b80ea813700ac19e80351d0202a46e4816307922274072878f13fa056c13c802d000e016c83d87430a2e54a457c8af715f63b2450a8f3d059216e4114809b0da6247437d86b10ae617bc0a385c704ed00d60ad8279015200b4015833d02ea080c01a8d4f1e4617c40e0814f01360a9c6d682ff1dd5026e054802d01ca026c67e414f876255fc0a4409b8152016ca948af91d92558457f89a315f63cf46e486a5059216e4885809b0ee20ecc0658395062e08c41ba8c8f165222fc20e8313171d026e885814f0ee220fc0658317124e2fac1fb8b64806b080c015833d02ea056c054802d000e016c04d80af28620ec483d874306ea052410388d703ba002457c8af70f923b2450a803523420a9c09a8a270a0100d6054805b0056039429c803519e5026e016805b000e4b9438382792a22080c0ad805b0152081c113821301361982113cafb1e7a2bdc55f802b067a05d4493836910be1e54113846084270cf420a83dd18ba0df2103d6972a51026e101809b0f2a4accba184608137056c13c80a9005a016c19e952925ca2bdc57d8aff157e3cf44d1836907ee105404d83f5083a084c812839521b634c204dc02b067a081c5aa809a86d300ac19e817504f202a44938fab098d080e0ad8279015200b4003805b00560cf4114820303fe090c4768f230be2156c2f0836d2d2e108c57b8d33142a3f54959837306d2051c35b854f107a21c45d1965886db1784054805b01ca54a41b694e529d2279457d88cf1e7a36822f0c0a90cde185c5d845b99b921de4a74455b805a00ac19e820311da17c43a181ff03ee05d400c80a9280e156c0e0940f113a145c48d886b11c617bc2b985c68ab700ac19e88570f1a3a041538422874319ac1d04453800e47a474e8cab18e232b46068c850f3632ca17fc8a308a60bfa29dc53b165514069458d3307e513ce20992e126dd132e72487b0867f137c7b28eed0f26040cb168e1a84f325dc19f415b805a253419f849e804700bc0038627157e285423680a901ca00b400188f725ca09e440c90931086208442286b70d5a05f44d68e4b138654c40ad80230caa1d745fa96b12a562604609415b8fae178433040239e4a141c802828f05d2056c6918f5122a10086010802306a1026e04d894d12ee00bc01680b520f602a447e85552a522bdc55f8afb1e7a0aac19e83350866131c1fb8aff1346039414381ff07b60dd41bf83b10766028c75d8d690d85131e05480e5005e0cf40168927107e10f4143881b18f6339466e914f140650c460b443d887a0fb219ac0190bea3a0426083238c3a260c31142ab805e00b405a907b015223f42aa809b129a54a457d8f3d15ee28544bb8743113a039419e86d3123a1bf437d817502c63a043cb84c709960c8c7d682ab0b8e17242f7868b0ab637cc0ee84f30f9222dc45f95d515150c8e5138006813702d4017833d067e0c8c7c886fd02ea104c74089230f2e0b3c1f9809b02e50c8e017802d016a41ec05488fd0aaa0cfcad19529066a428c072833d12425c1c41f8fab0cb61b0c2cb85b9083a140205ac0a912c602d209ac6d311fa04d42aa80a9005a44e4ad186a3064641ec36186df2a6259644978af904aa4e1a36fc87701ae451a361c0a92ced0c8e19e90370be24c6477683228d5313d4a739435196514e6054845f015244e401686a9124e105436f85390d851b7e05480e511fa155401691392b462be42cb8ec9015e1b7a354c0a911fa155401691390d521b0c57c8ec90dbf33cc47b8cfc8d871a8c83d88fd0aaa568ca9446a98be24c647b2935309ba0d92280c3b10a024e2443446a58256333232dc68b0a0218922dccafb1e7a0394ad188fd0aaa095c946459795f63cf40a792e4866b1f24488890f07621a2c6c242b1ab4610acb4293dc826b02a43699139005a23f44b18f6b280e2174490931b124a251c78085b91f56027c1fb940b07b210742e18597005602b49728335026a4bd49cd85010c4a191c158865b163e32b2158c2b118f22fdc53f8cae8cb7191c47b92ee8a034e949b284338f2e3a0209ac963015204d41de865a826b258c05485010d1e189425a81351bb2202219ac0a90da644e401687010eaa1d4c0d28433000e1b6436b86d50e0e1c2435287050aaa258c42e892127c6))) (q (q (ReplayFast.packedGroup 6 0x50c2328d14817f00d40078009024e006404f81732396345406e841d25562be4515835d123e150205ac675010e17c408440b183ae2bda04dc6750be251f2043c5f10a1217c404396030cea1884b4c8917006a53cc16340878cea17c46b786410b82053428a407d8cca32b482c8bf480df19d42f880b50c4213b425d864e80771d8c3b385d50fc900e601a8344801f00ac01a803b013621c4037800f0be6001c0b18fd5267206240a388130e96508c09a8d17129a016c7918bbb16a2153c8cb8af6801f026c01d807d122e11fc41783ed27fe3bb403e8039001e02c423f84670d16013c037816f013605a4275868720f6188c267805b0076245c41783ed006a22445468871013e4fa43a59423129a242c4838b51174e0bd457c86352e720c945318c11181a3c34604407d801e00ec81b879307d601f441d84bd010e417c8c64087801e40dc1f5879300fa20ec25e854f1dda02fc0a388130646001c037809b10e21b4c3a58135129a016c83d93490d6501f6007903707d600ec03e905f1a2d01f6007807d0c4618740c3898280fb40dc26c84e11a2e026c411883f001e0fac0378871007600d404f926b01d6057c343868f09d6224402d907b0e96508c4a6892f15f22bec51589cd1e7a2774158807d139e58fc790400f813600ec00788251a660fc2007c03b013607bc81b800f019a042c31180870e95042e26e819900e5033601d809b03de003c9b2868f019902fe05f8d20819b1d2c69f8087923a3e4414f83f0801f003c0c98195124d003e01d809b03de003c25e883120be188a007c13500de00d401d809b03de1e4c043868f02161a1c776883b017e40dc1ef95fd0e86249c30a819106c606fc2e1800e810f01b4066406f813600ec01a85f11dda053c0c6806f010e07ba037c5f10cea38b4036806f0f26136427084bd0976193cafe86410c7a1bac06994510bf603ec2e28748831b053c2f88eed013600ec0c68073016a06bc0f681ef922e3b8c23f41ed831a01cc26e8f91263106be05890370f26158c72a419991d2245c25e95bc831b00ec2f88675029e104c14f83ed07e223a448b95bd1a42130c29f414f8be219d404d803b104a43441f88d1701d701b482f8360813700ec01a8fb902c6026c14f80eb11d2245c0a7867502b606340398e2d09b2138425d864f01a63e443d1418d8b32155a0adc8351a16158c7168072829f026c075891711d200ec7dc829f029e342c69b8198829f026c07583eb07be245c474803b1f7202fc1528163006a053c00781af0976204c68d862d1a2e1d0c311815b031a042c0df41af813620ac0758917174a066604d80eb07be245c01d803510261d2c316834502b71a3c69f414f813620ac075891700763ee405f829f02c6053c0cc84cd09b213740ad419989763e44311415b805a02a468d87432ae1053e01a88130e96215c68b80d3068903ae01d8fb91d0200d40a790370072026c14f815b078a06a428b81630c3e580c06883c90c3a4d4c2c780eb106602fc15288131a36508c3a181ef0b8e06fc007415b80763ee481b814f007200d40b183c90cea1a1c1a2874a829f184404d40eb81360a7c7c8803b1f723a0404d83e31052249a05fc2a5053e02fc91293f1002216f494989ef07d63ae204dc03b1f72026c075903701620fd2075c0eb013600ec7dc816311d2245c41e84bd0c3a1a3c9b2918f092503ae01d905f029e345ca05846e813703ac04d814f8b32162c41c409b807603ac82f809a81d700ec7dc81630c3e188c3458db52779026e9e9803b00e623a4807403b806a00ec1f383e9036a40dc075816302de02c474080870792508c04d814f026a345c37d84d509ad053e23386230d164ef2075d42300760fa477685f307ce40dc3ca81b5006a026c8b4813509a900ee01d8eed0f2a0a9c075867b2a5a4a2c9bd80a9114504fe6118c2501963002075c03b1a664aca01dc03b006a058ca1180eb206e1e4c1f2814f0cea119404d883d097a130c2b493191c5a1884a1a86410d9a04fc3a4876f2cc5053e075903707ca0f643c9942302c600d405488130e9604d426a814f02b62464a96936682b7204c01a874b003646140cc8344829f06bcaa4868f03d904fe22d8459001d03ae0b1891708fe03ac41983f3027e058c546803510261d2c48e8039068904fe48b816308fe03ac41983f30e96502c48e8589263103ae075813592c61d2a075c0eb02c611fc48b9423006a1354a598f91026a00440dc931701a2345c00d83db107104d617e8fad1a6620e2075d423006a026c22d80a9280502d633a9542813713ac96b403b8be63bb409f4035805600d401d86e915c900ee0178035806a00ac4b1874b016900e60b1868f18ad00d601c803502b602a4016800700b600ac19e809b0cea41ec09a874b00761b4c48e8f91053e403c1f9841d028e530457b8a150d6100ee015833d006a00e404d8675026a40dc01680eb1d02058c01d801b124e03445418622807700ac04d8675005a00d401c80eb067a04d481b85170e96241c485868f009e1d0c83d864702c6056c13c80a900b6502c0a7806b01ba262c01d960308a6373c008862310e2157c2c785c6829f09e4054825909e504d6015833d1d0202a43cb82ab066a1054aad409b807200ac19e80351d02058c04d80af026a1e5c1559488826b00ac04d83b1122602bc0168743006a) (ReplayFast.packedGroup 6 0x3fe0498e39199603ae4b1838c819b00b4066848b182a32345fb80eb0152337a075c8a712c21e6c2da8cd2819b003c08d80cd181a30a46428bef0b060fe40548cb312c20c5c64190d712c61b4c526899f1241033601680cd01d6024c003920b150a351405489631b9230d447b8bb1071a039423840eb81523242066c8a71b92024c003800f023600b44b180cd18122ca45f59531071a039409b8c8f0b3a3094070c1d10caa258438183f921ae0b9c5258a4d149e27347648f3d154a5c946cc8b170afe2e7a066c961114e1c0c328920b0baa0dc454283bf0da63cf40e88921107e415205ac093000e00b463a8c0718f231b4638920b150a02a44b18a6518fa428c8218be880cb189c01c8017013e258c03240a5805a003c3cf40658152019204dc0a912c600ac032ce1521de045c40440398152014466f803900ca30c40169713182a332463c800f02360fe41ca90d72c32207c5fb4065807200b40548cdf2e2633246e48a4d1e7a442c072965901ee019201cc02d0152337cb8988fd00721554043c5b52cb100e660a8c79013e0e24007811b0152337c01697131992008c8e18c308047003c52381011baa04a49b68006802f008ca11801706a6008c01c8c0d0126003c043878d10ae1fe47ad87b12e4e44042de8b6a810f0d4c01193870073325c05780388047005c0118087015e3022043c0a9010e25bc11a849a810f02a4072867503ce003c08d835312c602bc25a8e15180e305c6088b151b923064404837f083e258404386fd1f222aac600892305ae18ec04d80dd27ae0d7426984fd145a3cf403840878cea17c430f93191a4a06a2011c01706a6008c01ac00f12c608aa011cc0d05164e1a00bc25103ce0d4c007811b002e008c01a8039195631c4659896121220fdc4b186388073003c2f8867500721e3442b812116aa18843db81fb29a602ca01cc675006a202425a403583ce003c50f896b111e03fc78f867d128a17c433a8ffb05fa0bdc9de91751c5a214a011d423002f09440f38353001e02a407280170a9604dc20e8f5f25ce28fc1c7401781520394054825112c619d408a85f11b9208cc00783530f822aec518835f01ba026ca538224801f008c043802d002e003c054802f227202947fe80e5000e1b4c02d907b083a02c449c4023810e00b401a809f0072008c00b800f18e231ec63c8c75180e0e0c0548c7d1e520ad46a2841d15f6152c751805a810f00ac043868b0d1e00b40118017001e02a405a83b712ee44e40f48ff8816b31c44698c7b18f231f45f48e3918d9021e0168023002e003c05493ad18e2234c63d8c7918fa02d41dd8be91c7231b40439510816b008c9d690292a2100e601680a90046308c01c800f01ca005c01a809f016a016c0178007185230b467e91211e6e2be45f189cd28cd02fe0fc8e16816b005c007896f088e11e201cc039014a30b43628c348073308c011c46d004600b401c80a91aa500e6054802308da00b424f8093129a005c007803508f21074106896111f256144fe92e4804700ac054881300461e6400b938700461e6497280230f32003c05f802f01c2033407280b51c8203ac01c96b12a6100e600b803925ea2faa075c00f01ca39043cc8017021e00e497a953081c3005c0078035013e23f46598ccd1a6228242aa854b083a3c82066c0230f32003c06640bf801e008c3cc802d017e033647b8a8a817f008c337800f01ca02d401a8017013e054c05f8cb30232306469893f91daa19540748093000e37d455c40bf804602d401a809f2a5e278a05ad657004711b447e80230aaa02d466980a90b6902d6054802b11fa008c05a855481771a2c3fb805c816b079c049846d002e003c01a809f0a96258c20e89fd1e4233546568c2f07020ad460992f52736322c2348bf4804700ac00b800f005a00d404f842b0152530457f89a315f23b24515802f1e4224ac83d800701ca11b447e80b525f2247c4cc8381004632bc6568cb119561a5c11c8237177a55fc5f790250876074407083f7080615445ad915f0c9a5122011c035013e11b401680b50702005c007842b0152530457d8f3d15ee285457c8a2b005e3c84495907b000e40840bf86d30046003c072801719a62fdc66481c12afe37248854023806a027c007802f000e005c016842b0152530457b8a15125641ec790817f0da62bec79e80e50046095c66a81c1140502d600780a91256005c01a8cfd026630bc043c95b0381008e00780a9125611b400b8035107e008c5458cfd026607043fb89f8804720fc007802f000e005c01a809f085602a4a608aff13462bdc50a8af91d9228ac790892b20f6039447e92f9123e347c0bf823713321b4c5c5892707ee12042418023115a1d740e082c8802f02a41888017006a021c01580b5129a385440983bd1aa65c4400440b5810e02d4a8180b5005a005c00780e50622021c972802f000e17840158035013e02ec02d8707020e04cc599936d1e9e27c44208dab0b2d02ee00b800f017502d600b800f0622021c01a80bb2e5d021e1358311002e003c01791d5082225dc89c8ffd1ff200b40ae8f9108ca3eac2f8849b059e021c6f9843d0865021e2f88035122e3824320850d097651fa00bc02b001e17c433a808700321e3c2708e2d016a55fc86f87f70fe2014400b802f13fa2aac7fc894d12c624243db805b017e)) (q (ReplayFast.packedGroup 6 0x1d40408093076202a4016800f04e6029408385fc81030ec407e86831a0e43a4301891280eb014400584df01520094016800f0236016c24f80af1946309c637812910ee001c46a8bed01ee1a0c2728c9c80a3002c032851d09be02a4012802d001e046c028807500b6127c0158675013251fc92280dd010221dc04d80a72a21026e21281211afe42ec35d408181520094007811b18fa34c461a8c1917ae33c41d0407580ca147404d800a80cb01940154069801600b40ee80990a6e3bba032c00b0152003c08d80af00d205340328c2518da3244604810100b501a600580af0be219d40548075096a01a44044075801602a4012802d001e046c02d849f08be5444330807510ee04044988c2f15fe13945cc4069801602bc33a80a9005a003c049800712c6428c06380ad20961c046f586d30d8601a4b888d5280d302a4072800f023600b43308069010223dc63b83f9014502060eb8a4880d3308c6178c331516039c696400b805602a4012802d001650c40408069184630a461a8105184a19443ea85d50212016c8a382551ce9042601280a9186a17546148651005a04146a98c23077e07444b1939b17c501a6005802500d2253413986c312c25442034c00b01520094007811b11fa01a463e8d312d9a32cc06b855512c609cc22f40d7884a42f2034c00f0236020400594310152009403484012afe1f2406b805b1f06001c83e964f15f22bec4e68ec91e7a362c084920b2a61042643b8c71190a32b4277888b2226055c0a885aa81af002c0348963273501a6040800b2862009408c806912c609cc06b93872a6217541df88f70211035e00583b112221f241398913012650c40548025005a1c040d2909307aa507c08b40698102002ca1880a9004a00b4007805b01ae001c01786e90be60354093813900d1049e007811b004a2fac6368c852c825c8206bc00f0236016c05480250e0e01a45f588d518d90206054802d19be30c4b89800b286202a447e8043010215542da80d68103003c08d802518f232bc5fb96352e41010e0548025005a003c08d939b2afe31e45a0848b195e323466985d50ca2258c02d84252c9e04447c18afb15fa001c79e8aa50a761b5c36c871f09f616aa005c00b2146258c00590a300862534054800903ba1a3c012802d001e046c02d842529822bfc4d18127010256b485b8c151812303422788771385049e007811b015200b421294c115f63cf457b8a1515f23b2400187c9004a4e1c3309659034a0c5c901887711722c6461791132e4a47d441f8849016a38fc00340b596de1ada021c0a9001200940168c7918e2234c4b1805b10ee270c1a395108017013409b800b008602d405d9510808702a463e8c79004a0694026805b026a21dc05d89c318d9002e02680a9005a003c08d81271aa6002c02d8135084a02ecad6400b826e00940938be30caa07440548c35180230c43eb802d1aa62c640d28607009a003c08d8093000e010c17180bb185e05045258a4f080e27347648aa51b22003400e862b0afe14140718b8315e6002a0a0c317004a00b49158b65083a0fdc4b186390a95049e0128137034a01340a08043024e02ec330414181520094016800f0236016c24f964f217622d2093c1370c0e01340548093000e010c05d94fd2a1e00944b0800f02360fe40d281d10caa049c17388b105c6292c5278407139a2a94b2c8d91003a17842bf85050c56038c1088af31a1104de02680a9001e046c47e8caf185231c46068cb30202155402180bb284104d69c3800f0236016c016849f015200940d2866100ea117ca889203126653c45f14119821604645f7410b8ca2042a093c96121ad04866008c2517c630d4136813e823319ac642411781ca00940168c85195a32c465982692c3e39f208ac093000d042e32a8bea821358cc63b41079226031c34d406990ee34f457c8afd04aa2a940348bee819b073c64a408f90360a3440c4025805a02a466680cd182231d4007811b185a04240168c75019a023c054810b25ca041c08783bd009a0094021410b820e0334047810f077a00b40548ccd18ea304447e800f023630b466481010aaa026c4b186ff25c9041e01680cd1822041c02d8c75001e046c66480a9199a040461641078056041c4b18e14820f00b4655802b019a3044047810f18ea33240838b7119124a54021809e820f00b497240cd862202a401680cd020e258c13992e4820f003c08d805b005a31d4212849f29822be476490fd019a23f4083800704ca00bc06a94310281041e02d802d093e03346668cc91956023c6b18c8928623eca066c02d1956023c087800f159641ac5158af9019a016c24f94c0819b024c01689630199023e016810b19562fcc08396b1191202a46988c75001e046c664808f0faa13fc02d849f084a43f4a608f4915f2332c76481410ff255fc126410b8622041e083802a8213016c0808cc8820f00b45f98c11015234c463a800f023623f46168cc9020215544b1808f2146189c04f88f7002e35d46634101a38621dc85d8336811f00b40478bf281ff4e6c015408f92c600b4049808f019b00d41c692e4811f258c851802a8087003c08d802d019a32ac6648c11191230b45f9845d008613fc32c88f7198e02a466680ff0e02258c4a3808f050610740dd82c915662aec93c8003157e268c82688af216d) (q (ReplayFast.packedGroup 6 0x2cc21940218016002464286750042316404f80171919008602d800912ee003c08d800b190a19d40048db121de385404f837f076e10d460480a9215e324415a90b52a61002e0058021005a3222010c68b0012189c01083b70772013405d802303ce4b92011c0091cbe1a2c01083ad013e0edc1bf802d001e046c02d8435001233346648c11056a508c66540219bda0022005c00b004200243458db28043002400581a50e9e189c007811b165202a41a0942312ee08fc8578dc301ca3244003810b17d61f2464683c71e4a016c283850512aa44ec74e8af7167e12aa005c009047e027c3a786270012003c08d88fd00460134010868b0682508c1498ded06fe009420e843500150096003809f1dee0b54a7e40218042027a011c009076e148c010cbeb184a00243a7802128ce0d040034021870a189c004800f023623f45448a3120421c64a11841d0017152c2aa4009801e046c47e802d0016027c01180090042308c63888d3005e2fa4074802518da23e463792f5129a39b44b18554804b0084611958f004600846388025005e2fa432a800b013e03a401688d3001e00d44a6849f0b4e001c58b8859150a254c6a2877710e231e401c94bf134900d6054802118fa009428e802318e200bc5f486550016027c074802d11a6308c004800f023623f473685550126001c4b18b17150a273442c8f3d1542254c01d87770da621c4490883f1cfa1f844628c76805f008c0108c71015231f40048025005a003c034805b093e5ac46368651005e31bc7c180432322001a017c00b013e0094011802118e2003c08d802d00d2127c02d8b0915fa2a940548c7d0012308c57b96b118da175446986510ed646944f68af9139a3ebc0878b2525ee1c3c7958b9b03a60ffc14483d0804323f401a85550042019401080250152008c007811b001600b447e80350aaa024c4818961000e00bc1fc809f083e00245f79703204a07445278695154a258c97a8119190a03cc08640218016027c0178381001e046c1fc8081144200844e68a2b004a23f401a8555083e00240d2902106b601d45fb8061046e200c5c586470969020647e80350aaa003c012802f0236024c0548023001600b44818961013e107c52591a7007253f403ac8fd006a1554034c96301fe0022032c0230012258c9cd9607204d00d601788f7006a002c04f8025015256940178381001e046c1fc841f00120944011802d195a335ca658b3d17922c242998ecf17ea2be457b8aff01de03b44e689ed13460f4417681f52d62322c328823d00a321dc12a4035806a008c495802d20f601a409440358016003c01a8009004600b46b884d0806b002c04f8025015256940178381001e046c1fc841f00120944011802d11fa069406b8b090a6634c457c8af715fe266407780ed1d9e27b44d182ed07a207d46b8803500a2191c085805792b62eba028c9cd00a100d65848aff13460e041fc82ed15f2273429980ed01de107ca638050805f0024011800b013e02a4012802d001e046c6148c35020a015c1bf9157006a5ac46178c250ff23f1cabf85d50ca2309c4b1824d00b600bc08886d5000d015e005809f004600b408280a91aa6003c08d841f001200940328c2f00ea016cb26805715f255fcb5889cd1fba309a03ac02318520024005802501263bdc4b19606806b002c04f8023185202a461a8009004a455cb588c2500ea00d402d407580125ac4612802300e901960118c290016027c007811b083e002401288fd00ca15540498ef72d62309403ac8f5184e042461840658016008c61480a9186a002401280572d62309401ad54718610026011800f0016027c0548025005a046c01a805b093e3ebc0328135270e1984a888009034a2c241c48317045e480c57d8aff081e2c646178f3d13461f8c58292b907f62d6c43e8b9680cb003c01a805b00163ebc016849f013e02a40328c23180e0e0c52a4065806a016c00580a9026600ac011800b015200b4007811b00d2001c032890280d302a4016800f01aa00ba032c00f02360fe4005809f154e00d4001805b00463ebc016849f004a23f43838dff072227c49018a3915f22bdc57f8999015630340ab89cd13da28544d183d10d5a38cc17681f50eba01465c5823c806b00d40548023001e046c005802d01260194481403580a2002c04f800f0236024c0548023005a240c0158963007200d431c83f72a22424433040518016003c08d80930152008c0168903004a2584a8880398126008c005802d01d600d2011c02b004631e4028802318da02a463e86270016027c012802d001e046c3ea801700b6127c89590f9015e2bec60382330385008e057800f0236002c04f803900a2189c00b805b005a127c20f85f10cea02a40128aa70266008c6fe83f9116a1eec4f68009004243e419d96af15f23e8451584fd09f22dca01cc051015e00e2028c02b015e014433f84b500a200ac3e980930016027c054800f02361fdca888963083e385405683bd1ff60bc444d94d30c72346c6fd90d1247d014600580a900b60c4402887f7036e117a028c00b00b60c4401580a91c260ef41fe81b70011002e52b80510016327a032d713010d002e028800b015200b403281dd01ee01a4057880880cb02a401680af009a00e4466965880a3014403280af0015019603a89630016019428e84df00a2) (ReplayFast.packedGroup 6 0x8be4aa822e82c30584a0c422b92c208aa113c7d7044d088e2de8222854f01b481f42a58d461d3200ac6a300290a6e351856e85271a8c2ba40078d9e001a146c6c9000d0a2e365800682df05bc003416582ca001a144c567000d0a0e377800684f31af4003416782ce001a0b6c16d000d09de374800684e7158400342718dda001a136c739000d09ae391800684d315ac00342678e6a001a132c55d000d09662b6800684ab1594003424d8bfe001a122c5f9000d08fe2f98006847b21cc2ea84b7116d056e2fa815a845f21cc5004195832a0b220b0c161268108ae33585d2844f255c431422591d6371a111c6930a3108564b2860084270e243d9421192ae480a106c95f0b6d080e2fa8df283df03cc55a41ed9d0e17ba0f4c9790429079e37b8d5a83bb1fd441641d782c624da000c0010ebd074e4ac8dbe838f06c4a1f41c38c4e154a0e0d31308c506f63c982d083771a3437a41b78f222a4a0d7c5f528c906a63c886e6834b17c4336419d8df6493a0bac34302e906664b385dc82ab25940aa41958f5602b20c8c39f0d310636b2e8068830351c40404173a8d202520b4d5530aa9053e6828068812714c4057402391e6420461183a517c6008c02b8c248047053c6148169020a113461183a5185a257c8408251005652d448080231872024c00395bf05763c9c9d382ef1502273450a8aa102fe1b4cabe8c3510f2102a011cc23074a2f8c4af9081026a0dfc4d395bf228e427c4f087f5083a35447ad837b09c2008a0a7cc23074a2f8c6169081026a156461295bf0fb2053c114818d10e205cc0c88d450f8a13d40c0418da10204d40a7824518460e945f1818d27ce03640ca8c3920ee252a0cac1352102308c1d28be3184a18c4adf814f031a06446a293e7067a091411487d91cf20604619918316d106469f380d9067a308c4af8afb0056520487587012c9906368408135048a308c1d28be303021abc0de85c1097d06060c68134829f0dfc09a908118460e945f180fd12be053c1bd817303020636777802a8303107409a80d9067a23a4612908118460e945f186312b7e1f6427a851123060734ad48f49186643845b44173826a308c1d28be30a161aba0b4c627020a113411495bf02d230943ec82ba82d3420461183a517c6015e01594b50d1a015a0afc6d1000d0576613847d1849054e23e84e70d1a49ec7168112829f03f41d78378829b021c056805b005202020a1c78f0f22040a004c009214d05060048474827300242f5413780120a6a06dc00901b504d60048726825700245ea41298012559a093c00917b90486004871c823700248a6411980121b1a029c00900a5045e0049680813b002404e410d801244d2085c0090ccd042600496ba820f002489e40ff801259fa07bc0092ad103ce004818081df0024b1240ed8012390a075c0090559039e00494cc81cb0024a0a40d7801247fa06ac00922b9031e0049032817700246db40af8012306a056c009199d02a60048b4c814f002463f40a58012261a051c0090d39027e0048ce6813700241e0409980123142043c00919d502060048c9280fb002434f4075801232d2037c0090d4101a60048c3680cb00245fe40618012203202dc00919c101560048cd88087143c28681cd033900ee30f86230ce60d9201cc88f0b9e259442893691d0a00ec20b803914f900ee4b2936910a2173c4478093032e106c16982cd0c024f4c3c98dfb27e500e64a2858b276d00d66a0867b054a00448618ffb0ad216ecb4c8644806300241e1402f84ce09c49d4402d80122d346348ce702b205442a840258012252463f4023843603d2010c68d00b9005e47996db1845003ea7b85548017405440c400980120d0401580210e9e002c28e800911fa008c007855512de28fc08c80a92846152c1e380e5083a027c7908025002e1f540d28f26804b23f40078555001208d4b2c400f801e046c012809f086a008c00380210e0e24ac3a7800b0a3a00240549423047e3c8407281190baa25544548ba70c6a2be48c887d50fce273465880df1ec6210403e4025800e0084383892b0046002c28e80090152508c6e187c9004a255409540258012508c0548023000e0084383952915f63cf457b8a151b861f2407289771256002c28e800302561ab473e86d3107e2482011c0090cea36cc004823f0042008c02d809f000e1c1c33a800b0a3a51fc92280dd001e046c21a80090152508c6f680e506fe5cd449c40238cea002c28e800912de28fc62c90ef28fe06a411a80308043295c005851d001223f40108627005a326c66486750046155400b8c59013d008e33a8009004a36cc0114025847e0022011c00f0236027c21a8675185a002c28e800917e651fc0d48385248a186c06e806f06ba39fc5168d4528463dc2010c02d000e008c0108a570016002447e8c9b199232ac665908d09fe2fcc32c80251752155411a92e4804b3324005851d001211b422e87d500aa3042011c977001100860168a570012508c64d400b8056002c0108023004a002402d800f0236508c0a682a8804b008c02d868b0012397c00780090236508c11f8db3275a071a011c00912de35d49c3868b001225bc93a8d750cc21a2c0048c59013e397c51f896f1aea3d841bf8c972cb203942f8890f0f923b541198abb14620d7c06e8d810a1a14b47168621274a))))) (q (q (q (ReplayFast.packedGroup 6 0x45422b80f511da058ca07817503ee07e4493837d07ea105407c801481eb1e3c3c880f506ee0df41d78249060618da0d0c1711b0e4e9a0cbc28728160fb20adc845108626b202fc05f15922132085c6470216031c8fe80ba827f08fc8c7862309c205bc3c88f64824309b41338010823f248c490827114f9047614695d1000d046e8878f7d2cca0a2a089c68d1ca1033613b823f013e044c0ce805b019a3f5a089c0ad013e01d40b8805a811b2a64046828a81c7294402d40cd8e0204841458589231e046a05cc1cf03922eaa05bc7990251028e5768c190fde3242042c09f010e210402a4043a84e0822020c14901720de201cc6d7008500d608a87d3033a19cc0e686911296217c7fd95db05320a6c3c98836801b04a4618800d006a010401c407f91060f2a037c21f0c51012602481bb022611f2024c59b0af2219444f404180562184a0c4039984200e46198115056a308c0348b19004630b44af802b000625944308f1d2afa05747a686d3032e3e447c582d7042a227c61282a10bce1f643fa88e1120a3004438889715c22b9c0088a151a8a066c35a94a50f7e47d40ac8b92806b0034a00802a801b00346168069056a308c61a895d029e30c44b381a1006a30cc020883f1556064c0158bb31852000c8268ac11d923934a6193ed03762f8a020cf3f185900d64b381a107ee2f0c6108069056a308c4ae88571e12380c1978c1f05ae42442568c00803f1ec43db87fb16c1003603482b5184630d44ae814f18622c6408a874f0046003461286690baa24145738adf15d23cf4532899b154a482c6148041003e21c48308857006a1c04750876b0daa0744613867717c500d63c68837106a08144a5806f2ada00d4b5f401f8baa19a44ae8bdf116e22fc187801f09fa012438489bd1356013406681d123c614aa026c76d26fa010e36c8b7a803f17544ae88bf061e0afc5ef86690a5214848f18a43003d01060a78069056a308c61a895d0e9e008c0068c250cd224145748aa515ce299479e85d5022a010c128804d0a52148402082bf117e478c521830f003f004c3b687090e0a1b6400f4041856a01a46118c3512ba1d3c0a78023001a3094334890515ce3514618804d1d4e30cc42b878d10e24ca4020404d822a00346128c31029e01a415a8c23186a25743a780230cd2241456f899b241630a45748aa515ce3cf427a84fd009a418442b8040809b1754034866912ba2c6445f80490e023cc4a5e40498baa1dac87180cc8083010c08a800d184a30c40a78069056a308c61a895d0e9e008c334890515be266c9058c2915d22a9443890610f1a0a8c02087b72d52086c861863d11da1c0405b8ea102b64bb2021c115001a3094618814f00d20ad46118c3512ba1d3c0118669120a2b7c4cd920b18522b9c5328f3d0baa3004167813f0746133c4389061107e14843c684f50083342c41a956d0b12504c11288ec801b0ad4034874f0046308c61a895d029e30c458c811500920104006807f18020c5c0218c29089a04144828ae715be2ba45758f3d1bca266c55289a304c2098ca4c8b1704621ef45ef8e9f058616845c786d9034e2d6a021c049029e01a415a8c23186a2574006807f009a3004020811505761d3c0118c3100863ad45028de5080e28545738ad1120a0b3c001875b0eae1ab2021c2290466307c07e80430c82190c86182d91ff501fe020811505760ad4034874f0046308c02587fb17c606340e8890515be2ba44cd89db154a047408f80dd018202140d28c270daa36bc380807f0c7d02163a7806918520414a4c85430ed500360248041022a053c03482b5184630d44ae82bb0e9e008c3238535001a24140258ae917c6276c55281d1023a047c06e80c1010a30a405185a90da60282042c2b5184601a408a8673184e1b546d787010c8a01fe0d490c2809304540a78069056a308c61a895d05761d3c01180490c8e241400687fb00fe19cca5e407f95d22a9456f899b0c8e1d3c0348c29020a526447884f5184e151c34685c91c6e2f8a006c14f00d20ad46118c3512ba1d3c0118647120a2bac4d18ae9154a2b7c4cd8ae71bca30c458c811518020c5c03f8c29020a526458b8d910a0a02143468be303a2513c5b2800d278a038c3b5857f09662bcc15e8408810b52f4034407f856a308c61a8c01062e053c034895d0e9e008c323890515d6268c5748aa515ce3cf408a82bb163224ac3408673059e018c5f18031184e17341a9944f16ca35ec20e84b307ee308403f93a91fce2d1a024c115029e01a415a8c23186a257415d874f00460b1c1648627010a241401580490fa606747ff93990535021661a814f18622b9c79e8de51a8a0b3c2e4854509ea143c2868ea71866215c15a8c23186a300418b806900461e346008115163600fc1058b610536096c41b8085045208cc27581fb1696307a167cc0100d20ad46118c3512ba053c7b38bdf107e21c4830878d106e2d8458d42c9822a053c03482b5184630d44ae82bb058e30043a78c29089a53545738adf15d23cf44cd8aa5293213d42a285c91ffe3d9c5ef917b107e41846718c26858f1d3c3fd8b0d0a9a16445d7802a857701a427394bc82bb30b4034818d0cbe19a40ae42b580f604a2158c82701320e2405742ad9172160445f41e98d1208fc0f442ab96063b2c2eb42a98d7e0c7a0adc79302b5) (ReplayFast.packedGroup 6 0x2dc02a806f0aaa027c4228843005601145688ec91d4e13d405480ad046a029c04c84c900fe02e44398ed5015e04544e6920b00ea2b5c55285d50a3a050401c84e103521dac384804c808b147411a8141014e027c02d808710e602b4065814d015e050c0648045007300e433b80cd04be3e4410f87b6807301a404c8087015a175402d87d50a3a08d40a080a7022a027c0548065018e074401c8ea715722aec55289a30eda1dac71986d30db21c04384870504e900e618485f1046a026c0e680a7015a01940e88069013214740a0808700b6045405484f509fa00e434c8071043e3e444938623281610549b29237289a0352038c63b01de5954127821901220354a054045813217c411a80a7061e02b443980cb015e1f540a081150152133c270804509ea13f4038810300d21474027806509c202641848235014e0454054809b00721a6448b88ed29e61e9c142403987f2107c2978695079e068c01c41cd9a9e080413d41038be2198c0818d5e835317c432380c70c82198c081c0dd00d214242978698808b026405685d50faa050405380a91d4e2ae455d8d9f154a268c29085250cd6290c02289a9135601a409a8b390db22ef43b484290e0a26f2064c09f00b6021c43981430be208d405380ad019602bc2ea87d50a3a04640649519018e133c270810309ea4a720a1c0ad00ea049c4e140c9846a029c056809f00b6021c43980cb015e17543ea851d028204542f881190342546403280c70f1e050ca5381d1020613d428993611d4e06a42e18ab315721a644a589ed154a032420e81850ed61a9c1e9410381b2040c1908ffb0c8906862f887b71eca087c7c88197924e05f605e8622823304648754175805605d405b806f0aaa08d402a417580de155405b805501da00aa09bc6ad238a1d9a088ceef2aea43aa076c9652afa04dc78e40e383a2469c1e78695149e1a9ca3940d58bda0a4c091406f80de00aa061c2451256030c05287f50162035438081211fae0ca457b8abf01c603b41418271123a01cc10f82970c5103b649380072816153c24b85871042245c46f8287060a0fd2071c27902de249c3c79623281503563fa80b101aa059c0b7878f092e1ec40ee8595051903563fa828b02be0a0c13884970ae257a403985b3065a4492064c3f900d102ce057892b0132041c11980b28187501c4918271281502ce04c80a702820ac472940b18f223e72055c78f09c21ec2037c06f016e0154056883f015610444fe8927129a25ec36982770e0e02c4a9440ab80b6027c055869900de02dc02a80ad015220fc05980c3270a017a061c0ad047e047c4a6892714fa13a408980cd010202d603a8127034102ce04f888101561a6403780b700aa24ac05680a9107e01949c2805f047e047c4bd8927113a105c53e841909221284251806909d2188c8c79365246e4e94059828b055e1c047eb8af9145602d404c90a911d902d621a83851ca634ec1148075060e048202fc05f15ee0c2a02fc7070006220450a8abf02fe1adc8cd88210b0a055c14782b905220f3402f8b3916b602d449c8b4515fa140c4e340ab80de027c4958f91082e016c055894d1c1e03ca055c0ad04ee1c1c36980b11fad01be05b809f0186016c00480ad014e05040fd8aff13462bf45528af7157e28544f68af9139a28ac0328055125620fc037835301aa02ac34c89fd014a11f404080c9124e502c27480cd034201d2066c5f121c90326040827702ea482c0b180750cee3d9407e94a6815702ac369817f04ed02ae05384250282015449580ad015220fc493892107ee02941e983d1114e11f414782b9010202ac323865101d633d430687a301b2353c06740ab815616042e5805f02fa0c32055c3670222161402f406f8282029c02a892b015a02a441f8099020e01bc34c88d100d204d427792f9123e2ef41fc8239269a4474055823709020f4440a80c912420294453847d00be0c6c0408581142e2e4c4dc8711138d032636982770e0e05fa037c92b020e02640a080a700aa02b4054883f13fa01a409a80a5177a4d3469c88a700be02bc2bb911928160a1c493806f1f21030e03480c3014e02b40e8810f0282027c49580b700aa02a441f839701da038c34c81cd26fe073c812841d020e033419e8af715fe002455f819700be03244e081470006545c1fa41978aee065c88c41cf81c61a6404f80b700aa03b405380ad03a2050405481cf03f107360718699021e20fc5238dd5019b0504056809f00b60c2c13b80cd2819038e04f80a7072e02b40e8814101c503b60538397015a07440a0892b114e02944fe869901c710941fc80e2818724ac41f86d30186029449040c3814e02dc04f8069072e161405681d10282181402a80a9107e229c0fc80ed00be0ae49bf81cd1492291c0618a15157e375400181d3104222244438b6d152e1b843838dff16ce24ca076c0a700d20e5c36980ad03a2043c0a0809f125605dc0be86d9047e249c102940b09d2188c02d918f26ca48dc9d280b314a2107408383f515320beca4380ec840b01a434c8bd7084a29244f680f683f7364c7eb842b01a907e6201840500bd073e41f85770b0216142be940b124e09dc3838769238a1ab20e6c2c3058a4dfc1ab835083934dfc02f41a98be23d94a2589f5251e170c9b041a782c6503c00c804183ee086c018804081eb)) (q (ReplayFast.packedGroup 6 0x24c457d8f3d1cfa1f5402d40f595561064435883f08da107421a80f509521a641848919117a07f41ac4137907e00ac0018257103221b421a8ac31f221a6457d81fd1d35046643081110e9e03cc41f8355070e3c4402b81810fd2175442b80db229622dc005c0030015015e0b58057025504461aa813502220e1c59b8c2c822302b459b813482071c5c27f848c81ef10641da40f5883a10d4252840d0d3103be8c2828d04aa29f2070d25b01a61f2a06ac7130e2224b445f82bf2422169415440d1930a29f420c8411000a29042f1952528de415c24e405d8d1a136c02e40cb94d220041988cda819325f47ba878a8143059c003400191e60002049c39d0125000602280a9013e00b402d808700ca01d4057855510e61f5c59b80bb01e602b409385a302e2267429e8af9045a08c412989d71d925c94000834e808b139c93d87fb13ea00846ed895b0176028406080451dea1ed441f8aab10d6463c105872502ee0324065809f00b6021c034806500ea049c43980d10c1203cc2aa80bf2a51034605680a9014e034408a80d50d3211ec1aa8ea92462097206ac3f905ce0d440478d67143903460528924819703244fa802124f6376c05d88f3001a02160798084819327d44ad80451dea20fc93d8ddb0196008c30480f311e6468c6188c33187230a40648c2c819727d4010895b008a3bd441f927b1bb6027c02d808700d2019403a80ad10e60e5c053860901e61554064c171017f2bdc55f85ae808b256c050927b1bb627d4010842111d21e3c0689603155624844938045017e01a40328397070a029c04c84911dc902fe1bf816b004612441bb404592b61084050878f01a22aac490894d24f627d40108ddb01760114479800d010b053c6188c33187230a46169557120901164ad842101421e3c0688aab1242253493d89f50042376c3fd84e7013e021c034806500ea02b4093859f143a37544cd8e9b0aaa0454022946706a900863fd804b00410136479817f0e0e30b201cc1b10a2a17a400881ad0c8500b641f8039005a01bc0428a57012a1bcca0c8555166e249c08b804d017e17c433c8671176635f4a8c8cf5038e37a40488514817f016c59b80a70112027c379808700ea02fc6ed80810faa11c427f8d4516b22bec212952922421a64380833d28161054146828b04ca09cc0b68d6102de06dc00840bfa4f608fc7c68080809b20fc01c802d00de021452b8095013e021c02d86f3124e0fdca0c8b37022e029c2aa8089015e1f5c18b804d00ea02fc4758163047e006403491211432040457c85c90d323b24a0581a7177e13a40918689010218941118292817f021c057831700b61f5c41f94190aaa02a46ed808100c211c427f8bcd157635145ac806513462bec216842f017e122412589b90396056a026cb370de617c43388bb32a3233d402640bf873601a205ec0610f6102e60b7828a816f179447088db05a62004199406f94ae025441f92df007100b6016802a80d70e14032404984d6051c145402d907e00e496f8129107e01ac01c86f3013e50642aa8087020e045c9628af9144202640538a2b00de020c2748aff13462bdc4f68afb0112210c42287990092020403481350582247c01686b90182249c03480a907ee502c241848101ee0d4418b817903e500b604f883f007250642aa86f3108a1d3c11f81630be2249c0f8807507ee502c07487170906120417680f71166075401684fb0b61020e312861d0182239c3db892700d204d418a406f8ce21a2403a8065204201a2035c129166e00e2024c0990092015447b8068809300e404f883f0092016c04388730de6376c49088e712fa01c40534039813e20fc05b805500de155408a805b02ea021c4228873005608d40538141007202042738045013201c43c7806b0d1a097a038c4e7010e016c77a87b7013a02bc105831c80d702b4032806b0da61bec4ad836b015e01d41c581a5083a107c34c918f1cc101ae05681d10152249c8f083f700ea049c53b8a6f14fe1b64214842716b501162738235013e01143fd85490842256c1808ef501561ee449385f7231e23a4b0180bd0642115c05f83f4808b139c11a80af008a049c035868d04be201c03487b70182034c06b820b00e2036407a88ed0c2654d2038c235014e045400c8cf502c61b4c476833d0d320fe41a8817f13d62872035c11500ea049c02d80af0fae08d40a080a710e602b403280bb03a23c9427a850700d6006431d8ba504420b5c2a789270da604da035c06500ea016c05787d7046a029c43981150152036403581a700d2038434c406b81b2019403a805b015e1f5c11a80a710e604540549519009a188c03480310df603840358699131606aa026c0d9027259b2022c4e70be219cca8c8e2d008a00c41018082808b19cc777850d03ad00e60ba80b700aa01bc2aa802b046a0504053809f00b6021c4398843108a0454056883f0a3a01145688acf15ae2b644e68abf154a268c905807500720134088811900c202aa026c0ad0baa14744218845015220fc03280c703a20614115876b0da61b6441087090e0a249c4d6804d07ee26e41758484807300ac02d806f0aaa02b441f80b700aa05d404f8087108a210c0228ad115b2268c76487d5046a050405380a90132132403f80b9007201a409a84891c7a1014355403980b605d404387d5107e) (ReplayFast.packedGroup 6 0x23cc56f8c391baa4aaa01cc6f3007a04a40378bb3231e00e405c892682a7002c4798c251d5a2f8a05ccfaf107e026c95594f681372bdc55f808f800623cc619914b103100e637985f10ce218742748cf51cc2245c26a8fad007101be005810d02f62b7c6ea814d001d00f600586f3047e05fc086817b15be375468e803d00de46143c68857030205cc8238f4b0e0221c4145883703120b3420d406f801605fc086817b15be34746ea823f0de601bc0c08173208e1c04145828d231e023a037c03d001605fc086817b15be34746ea823f0de6249400d806f02e6411c380828b01720a32037c23f0142059c8f9947b051500f6005817f021a05ec57089ed15be1bcc094803d07ee06047d7809b155624840c2814702a601ba0bdc8f3120a121c61a41539f5e375468e817302a64b140bd409b847e064c0c481510c4500f6094823f009e026c3798925124e03d44368185231e0d84311877309c21ea43d7828d0ae2024401e828500c723cc0314185847e0a2c0a8947a830308fc379940b01ea355c92591ef000d05fe11f86f3176609ac8c7828a82f730cc5fc8c4d19d203a4815959c82f333b42128c6681ef120407b848282ef2fbc5958bfe81ef071407b417599da2cac659417399022ffc0b98c52823708fc08d861e82e731ac7398cb682df4484497870719550546003910f0515047e492811f124d05360a8814d18e1047601d800e823708fc08e811b0c3905ae50a854f0d5905a62c781ec82bf057c63d8c7116a631f20afc15f196232cc73b8c5a82bf1c5c59591c125422d4c633415397f6319a0a8c71727ed05366588c43196610ac9624143886e188a09cc3930d3104de76494bb00b504d631f8ec70c7904ae04f802d0112095a08fc005014903ee004825681ef072c5bd40f5847e03d48c7800705161624a3d40f5847e187c31187730b120a3206dc8f3005903460398f910c3e064c49340cb8faa08ba064d0eb17b626cc777406f87a6316a01dd0391c0208fc13b806f007629f449989310e020a3412a95c8807740e44998e010e0200ea05cc277047e006c8c28187011f47cc311403b84ee249c11f828b051a40e4047801b230a09640c3803b2981023e81c92aa80df09dc11f9039125602944dd8921124a0b6c146828b1aae5b4a035c277047e107481c892b00d624cc380828d051606d48dd86230b1247cc53e9185255501ae13b823f01ce1114221806b00fa187c8c7828b0b7a001a035c277047e0484146828b0512059c05c8aab274a00ea02bc2551075011e0b3805720c605ba005c135056a04d402380970015015e12c87931069002e06580f5008e002c035812b026a015c0f280c901a2301202bc047026a015c4bd869902560cc4005806b06fe01bc25784a703b203da037c057015a011c09a897b01b6016c0b4800900de0d54054800b07ee047c38386db15ee27b455f81eb1f62055c04740f792f6123ca92846b1252112ca3740f5808e04d4095833106fe2d5a065c12b026a011c005806b019625ec03c40df83b203ea025c4950089011e094812b00d6012c07a816900ae021c09a80f7129a25f405680470d32104401580570102016c3ea800b026a04c449380db005a08bc13b404780ae02042ea805b10ee1f541aa8069015204ac128813508da10d487c80df15f22bdc57d802d14f63b244f68f3d101e04c47ec8029057e04e40b983d707a219740bd8349008e1b748f1860a808f26bc137804681ef015c02d80f502d202041aa800b026a04dc1fb8a7d08221a6407b8a41124104e67d288bf057e00b41708319101e283c14a40f78aee021c43b87d5015202b407985d521f22be457b8afb1d9227b479e8fb1057e03dc08f41378016248a07bc7d502ae05440ac8b39136211447ec899109f21efa064c97d27ca24a41958f7480af04a402b812b06aa0e1c0068c3901921fd48a340c980ae0d541c3800d1872451c005812b00ae21c409a833112f6237202bc02b026a384402b40c5819601e202bc355070e002c03581351e22015c03b80db001a30e44a78003018a30b461880c90da609dc383880b0615032609480cd09d2542a02bc05703020d541c38f11001604d461480c5185a04144e18c30818b25f4577400b801604a2045c331000a25ec07b406b86aa05ac035806880bb02a44dc8053018a26b2005c35501160e1c0068c3900160174427914680bb002c1aa808b070e00348d1400b811605ac095813702e6215c005818102a60112005c8610a3a0d540458387001a215c06d813702e630e40b5805d107e04d4788894f0fd20324616800b1cf903260f2868910da21ac2f480c8826f23c4045c8610115044643b805a81170d54034838500ca0174095813506fe2aac4358419026e04444be86f927ca0c9c008808b03723e042f4411190ae03d40b480db026a0d54044808708da044209bc0f502d2215c06d813506aa02244358087025611b41bf834b022303cc09b80ac81f703ec0884119a20624bc0fe869882231a0417940f5856a04d202ec135056a0d54095811900d20e1403280f50102012e02587fb00ba00aa07ac11910c2021c088874f01e605a441f80f510b604e438081270e0e0914134815f03160a3209cc5d500b621dc3ea8efe81eb0444430811906aa01a41c28169026a0dfc06d8089010e1754032874f01e620fc55581df01ea))) (q (q (ReplayFast.packedGroup 6 0x249c1f9883f009e029c2aa808700d2016c05781010d31013e11f94f70136057a01cc0f7002f008400b80a70aaa021c0348075009e239c475823f02c61c5c01c869907f210948e0821115ee02bc4f6824307a20a1c104821b025100e60b1823f11d6239c03a80870102029c01086f300a22be4764805500721a2403380af0fda016c030887709fe040c5df82270f8a037404f883f0452132c1be403980ea020401c805a80ab08fc03a80870102015402d84ff0555014638b91212d2e0222027c0170aaa029c027869900ea021c04080a915f2014402d40a9810e044419b404f80ea021c2aa80810de604a402d80c1007304348c88134802f0084094803911ce23ac11f81632826005c02794f701d22be472680a9075e090c10d837906ea082407c8e6905fa0042027c0170d1200e4a0981290042019c0548adf1baa013ca7b406782c623ac47383af0486086c1ba940f09e2019c2bd87a904f902a6051817529a9013e11f8717040e058a00bc039002e08fa01cc12900421bcc01c8689035e42542ec861d01b2033c06987a90f5a1e84072925b04120b3449340398072005e086801715be375447980a88073043400b8adf1baa00e4a7b4017802e05ea01cc12902761e3437980391c0603d48c28857009e043469e87010516062474580730f9201841668423106e585c438837f126205ecb209635028a31c46e88c7c828b35fc0bc8dd118b504ee086803929ee04ec57c8ec91c9a5584a61839902f504ee08695c9245200946bf8190807304a4379803901831a240314039804204a437981350072215c8c2841328161054274925b0182188a01cc0391b522be201cc8f3007104d64fe86f30302461449381850257059c55540e98e2e34f2060c74b0de61dfc3be8773124e1054a05918f0c3248dc6e782410abe004422a81be815330e43b28c28807330a461c8c3316a630d2010c02112ce012401c86f32afa04a2024c5f10ce21cb409a40398042259c37991bf22ce4d0408a80390d0a1a440b0862508ce006427384e324962164039886f0536063c3c2873309d61cea01cc0210de646fc01c8099002a215c0944015814e4d041fb89670de646fc0248689002a2aac435818f1601012608a809f00ea003404080a912ce043403280e90252501c6308e73083e3edc1738a29145e1c544f689c907a60f4427b8159052210c201cc021006723cc00640158066058c475868912ce1bcc8df9167022a21bc8258fab0b26079c3c081db0e62051400a86331ab9008637980390d12012401089790bca1e2c0f080051241008602486f302e6012401c80c1014e02642aa808700d204a4010805b0c9202ba060d4f7009200e4094802111e604ca05ec7a301a6001496f4049809200f64bc86f30079020e62a8c01186230cc09d8c1e809300e437980bd014e041c2aa80690256020c34c80c100ea18343d180cd01a6006c68b841b1e9a0b340bb81af0f1a20dc92b883b10e20a6c02484ee818302f403480a70072041c2aa800b013204ac041869907f2021c04081290f1a0304475823f02c62cacac9871715ee08a410889ed015e0f4410d941681831bcc8c28f4d10ae1e340d7879907f21a2400590950bb2034406080cf0f920a7441b88711e96394c57c8af715fe288476489ed13460d441e891c308e2085a041c6890de634fc04180750be21e8c77680ce81071a243798129230a215c031940b047e13a45958d97010502f601c86890de602f431385f10f460334069814d0036345c0bf8f4d08360b340bb81af0f1a20ec92b829b0bd209ac3c1943d051505de8f9935310750536a7b80390d121bcc0a6811b1f5e02f406684cf0f46034c2f8800b025206bc0708aab019e0acc0f892ab15f22bdc51589ed157e000c479808f163230cc61a8c1f1842210c75e80dd124e0fdc6af83d309ea12e45b7414d8de600e405e85f10d12018c09440bda9ee1bcc01c8689029a04a405e8faf0016062c11f941302ee2caa0c5c6f3230a3d3442b878d035e1a24005909501a2033c14e88f3106e309461488710cae3d2c0c3cdd702f502f642b878d230a018ca058163281e13a410d80bc82ff1bcc34494131dda16fa0a6c0390d121bcc09494f7001605fc031811b029a2be4726817b11e64aba0bfc00b047e504c0a6817795f239340bd81758cae47c2031c61d0bb213a43d4940c80731bcc01c868500c625e40a9c5e524be1e2c0c7923480c700e43798063014e0264083855502a601d40b9d1e10251054e0328e6b14562be4595823f01ef376c094406380721a14094804b00c501be8c7815080731bcc01c8979007b366c09440398de600e40838555007a17c4338817f0c3a04a467a84e9025646143c6885701ee034201ec0690132021c03280a70de6043403a902101d228a4515904913da2be4962809f025246143c6885707ee060434c83d1240235fa01cc6f3007a00e403785f1176619c430e8129230a1e3442b8cf509d2064c03980f7859a20ec05cd257053501be01c803d0de604a48c294f707ee215c3c6800b021a05ec56f8dd515c227b40378faf1e962cac43892eb18b501be005810d02f62ba44ed8b1115d6268c56f8dd507ee502c2bb806f165a1c5c72e406f82ee2cac0ba88ab01ee31c201cc03d0de604a403785f1176619c430e84e90072064ca0592371f5e529c74587c902a6) (ReplayFast.packedGroup 6 0x44094800f014e001c076800909ce008c42b8e030f1a2c6c00f8ef5106e21c4275889b127a13140388099004a23ac1ba837d01f200c2012c007022a003c0088129014e01a407680090046215c3c684e7003e20dc2758e031dea2c6c44d84c5127a082c43880af01ae066c0388099008e1a641fc803500ea049c043831719c6153c04e805b079254640cb80d904421b4c25882b30d5a2a3c5488a9514423b2479e89a306a21efc8fa8cf9055a141c02e402380b6021c016809f008a04b40574009801e0044094800701da002442b878d005e2d54028812900121e34003802f16aa17c4008800f014e03b40438025022a1a6442b80690132534c011867700661bec23b82252d3258b2019c02f0022003c0538069000e045409480ed010e002401286990132008c33b94d30f1a2d542f88857230a1e8c7a680cf01a208948c195e2805f003c0088129000e03b40438009004a016c3c68857010204540568075024e4e9c0c18a850da629948c28f33099e1ec43db814300c2086c0b140258f1a215c01785f108fe138405581bd00c217b40128241230a158ca05402f80b602040438115015a01a403a8127274e060c5408a850da61eec5328e911e66133c3d887b700c2082c10d802f02c6002c17c86228047107c1fc80ad0102175403280c701c50026003800f013e00b40408011025203b404380ad00b61f5411e400782520044003800910ae380c3c68f39014900260078555014e00b404f80090272003c094800700b6139c2aa8011015a01a405389fd014a21848be87f308fa227c47388e900ca008c1cb81d100ea049c05d817115f22bf45108aa51fbe167a003c00f0aaa00440568069014e04a401988571c061e3405280070d320fe421280551bfe2bdc4f683d1050e20ec41b9257119602ac3d884e9053501560078069014e001c34c83f9002204a40198e03014a1e3442b855504ee08fc8c2805b1e9a050c270805500de11cc057805b014e109408480b3145221c44f692ea80df1e3442b87f503ba3d6c05881652e4e0a2c93082b7024101562aa8699084a020405689e100e9001e00881290066380c052878d10ae003c2aa80ad014e016c00380550be23d9404c8213015e1fd47ad87b1043e13a47c88de680ab004400780ad0aaa00cc00387070252380c052805b0f1a215c040807501d613fc905853b139a10740838af9067a05bc0339697201e21c4a05841520ce08843fa9016800f08fc0034033801e1554053802d013e00cc34c842501f500ce0078555002204a44fe80a5001200b404f805b015a02044308033017e0c2a019c0110252003c02d8009006617c404f8069014e09dc0618927015e502c20a87dd09d24dc431180cd013248dc01885ad1ec900ce04f80b50159003e019800e80a3036427080ab03420182027c86d1f22013a023c33d24460df2012c78d10ae04547c886fb053e0a9cb54925709c20a6a007c02511e6003a011c1a5033a27d45b0843e801f04a400788610022008c61c8c2d186205740238c2100a237fc57c8af71c9a2854482804d0fb21f6c3698c251802227c385830080a3011c0088129001e21840ae8277047e249c1fb805109ce05f444f4051847e30e46108425186230b40118c250fb224141068adf17c63754b268701020a0a2c14686770f4646ec0d991830c85011e0088129001e21840ae8c2d18722c6445380230f3201443838055184a3ce423e878d17c6011c8d18c33125e2bdc57e8aff157e2a944d193c50afe000c0e4881880ab30e43838c310fb2241456f8dd513364db4497920b183e468ca09878d1ec901460088129001e21840ae8c31185a30e40118277047e001c49391a318660fdc0378c251e7211f402a88e9008e014420e8a5080df30e43ec890515ce2b7c6a28dd51b1e1efc498892f185213d41408701251e3d92007c0110252003c052806f1c0627f402288f3004630b461a814f186204cc6198c2118021094a278b071e922f8c8d5844c80df0044094800f014a27f4b28842511e600440118c25185a19a40c3811c806b17c48d08673006a4c1475284ea80ab001c02a4067926624bc20e88710c5d0156339827700aa477c037861e80ab1a34089861f2816034c08f4051800e09dc028940b082a138c0898623231e4e94046405184ee047c0b383ee800f09dc3a580a510a2249c003940a808f4504611400784aa001c023816d1121010e03e918f02a21872020c16702a2188c30e80d300f900868c793651bdd00463798021002205549a081c122ce46fc0cc89671e1201247a6807310de064c0c7804f00321a1427388068033058c00c88eb11ce3d3458086890c1e01043da906501ca010a027c62309c2012e3d28472800b07a434489790de6284c2f2878b03c2076c00282a50a3602442e280b6802300f4008403991e630cc6128c2918621c5ca21401792f21bcc34281528023008437980170be22ecc3388d7d0c3a00e4683864b01fa12ec00880d9019e091cae682fd0252376c07094a7043a082201cc01717661bcc33885f10c3a00846be93950252376c67a81690f061cac28a95191bd1005e01086f3002e1a14092803911ce058c09484e70c4a388402581bb0af654d4039940f0bbe07dc09195cd0446235a025c0170d0a1bcc09484e70c4a012c01c816300420494018918f274a05240c981ff230a)) (q (ReplayFast.packedGroup 6 0x14007897b0662006409488610fea2b8c98080170042007400d4021800a25ec4308da70b22366a00bc00512f61fd45718861002e3b6a00ec0230189006e0028331100225ec02c8a7d00f2229449486e3060a1cda00cc0370009005e002833112f6078c4529301060a178c53e877b033d003e0078005056a005c01580010252002c02d800507521554044809f005a03cc0568087001202043ea80cb1cfa09dc56680c91baa00bc3808fd6802f00ac0008099025215540058089013e00b407980ad010e001423680090102016c3ea80cb1cfa09dc5668dd50231002e01e8129001600ac00285f100ee007ca8c83c9044203640369365034a04c2005c02b000202640058129007a02bc0798555015a004438380170d3210d48228af9027a016a00bc0010aaa02b409480110e0e001403b806510ae03cc043841101ce019c3698f910dfa2bf414f8aa5004243dc0d28080802723e404a4001800a0ad4000400980760112000d4f7005600140008129001208fc13b917700260eac064800f002223cc67e4013801209dc0948011001e0004009811b0c8e03cc0058187002d004e13b823f01ce018c55586770081004613b80050076461453e84e904aa00fa004c02b29ea0004087800f01e60014009835307560044b108707000623cc58c8c332296002457c8af7139a285455f804d0d6e023c36986d9028e056c0648af5139611346148c211d3a45440ab80f0802304a4002800100260eac008812f001e03cc42b80770596007c22687c916c21eb441d883724ae3ffc438844900362be457b89cd1c9a2854482804d01261b4c6168c290262389400e868d1d65004e008800f01e6004c4798c1f1802452c00487eb15f23b2476a8c30802700440008129001e03cc00288570f1a01dc165844d0f9254f456f8dd502de21c441b8b6100310046000810f0252003c079800508da00ec02280112b92006c57b8afd142a2afc55296210e0e009400188f3009a023c35b8b191866309461086d90dae21140ab8b9b0025009601d8045000a009c01c401b925e329c0b74011801604a401d8045001e03cc01288f30012309457c86691c9a05ea000d4f5005600c40088129001e03cc002801b04ee00a41d395c9005e1c044978af91c9a011c27391df000100be13b823f0516463c31184e1009600d2014c00f0252004400d803304ee00c41a980f3000a11b412880452b921cf4b10802f15f22bdc57d8ec91c9a27b455f8f3d008e064400188f3011e2c646198c25186220fc4218845104201fc01487c1124e0ba40fa89af07ee08ec0a58438806709dc002813f15e900be00d800f000a00c4094804500d600441d48277047e03cc08d921d00fa1c04558828b09c247ba00dc0310252003c0798005004a006c1d3802f09ce00048ef85d10da62bdc50a804c805f006c1d38031001e03cc063817b15be3754017401b804a1c1c01881290f32003c07980452b9224bc57c8af715f6393455f8f3d008e006c0c888f3011e2c64619805f1861006e0188129008a0044007800515ea3f2c39e801a806304a400288570f1a00ec00f8b610062015c13b834c806304a442b878d0076007c5b0883710e2001416587c9074e003c07980250e0e24bc4798af9031a3b5a00fc00500332c6c2738130802353d4015801920da04a400780f3000a007c008844d000205ec6eb80308003113400080848063004400f800f089a006483680f302f601f456f899b006208fc13b80430c3d00c6079816f1a8621d490c8c4d28ce32c2008c01f003241b4094800f01e617c4ae4804904ee042c0e180a302f62b9c56f8f3d1a8a37540188e9b0e0200cc99688f30021012600f801920da04a400780f3005e2be457b8e4d142a011c8f086d30099011e063817a805f23cc004401f803204a400780f3000a215c3c682cb0f9200bc226953d15be375409884e7003e20dc438903d02de08fc13b80ee805f04a43c68857000a04c48f084e7034a067467182770dfa007c9b280b8803300ac01e800f005e11340058251025203cc002846d008a05ec5738adf1e7a35146ea913b0fd257247148031032a006474d403d825200ac01dc78d10ae001477a8130805f00bc0154035800a0a34493858914f900ce0028411051604ac493402f805e5724012800b04a204a400780f3000a11b44fa80c70e7a05ec5738adf1e7a375401d80311d3603542ea91f0806330cc06d928c805f04a4015800513ea04c2012c00f2c41008e07e802301be2edc32940238c621a048618d0680370014220841101e60ea446c84a52b923e44184901101cd005e00b82770cee046a00cc5d501a9001e13b80050822006400d8007049900660028411124e006c050825904d220ac48b8445257d005e00780f3209e005c10795cb086a00ea00bc1ef18bd005659b80048023440c60f400f800a003659b8128800b0014015400998660b94616400782ce4aca002c007129a00147018128800b001c0048005001a00440048005000e2534379934122ce1a1402481610c4a139c57885db083617940c7878a800b001c08b80ff002e1bcc05e80048013001c004800d001e00464798140801f001c4a681290012003437980492afa003c1aa88f30029003e0049341000e253409489fd22ce106c0c786f32afa01246d291bf033200640274009800e045c01e80fe800f) (q (ReplayFast.packedGroup 4 0x1c34c904515f2016c7648ab6801704a40008555005602b400480af00060264002846d013e002c04380f30112003c74d81190e0e09da007c13715f1002e7088004800f001c0028411124e019c3698f9115ee05acade400180060024002800112f604a4430800b04fe00ac11a88f3010630e2001c003025200144bd88610931002e002897b001228449b48a4514f9000e0948001000a01a400182350025000e0948001015a021c079855500060224016809f001601d40078707017e3a6a007c0010aaa027c0168089001202bc043802b0b5e09dc55f91e1159e43c4040400b80021554001809f005a02240568087017e3a8a001c0010aaa03cc0348129001202bc043800510ae1e340058075024e003c00a86990056000c165801f00b61f245b088770bae20dc92b8af915ee228c7648a1505be47d4b9293d50d6e05640ab8052802b00040948857000a1044220833d201e249c7c88012801f00440154009800a04a459b800f000a002409488610fea4c044bd8ae30662008402c801514fa3c7400d400f800a002409487f506620ea40074015800a25ec04580c4801f00144bd800f14fa219c8168920801f00144bd8a3a801300140008129001201ec2aa4009805604a4007800100ea00ec004809f0102016c0008087177e4eac00a80ac801f) (ReplayFast.packedGroup 1 0x140068005056a00ac00080ad001202bc0018099000a1554094800b012e215c3c682cb0022021c07987c90e0e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2175833 : (runProg 6 (evenMask 217) (s2175833,get4 s2175833 0) p2175833).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1597 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1600 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1603 := (m.upC 31 0 [29, 15, 63] (by decide))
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
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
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
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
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
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h58 h90 h115 h123 h125 h126
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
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
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2175833 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2692,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z832 65),Z3505,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1487,(R Z4032 u90 90),Z1487,Z1487⟩,(R u121 Z2109 121)⟩,⟨⟨(R u71 Z301 71),Z2817,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1001,Z3718,Z1001,Z1001⟩,⟨Z1609,Z4101,Z1609,Z1609⟩,Z2258⟩,⟨⟨Z513,(R u58 Z3067 58),Z513,Z513⟩,⟨(R u71 Z1153 71),Z3895,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1757,Z2382⟩,⟨⟨(R u6 Z648 6),Z3308,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1376,Z3962,Z1376,Z1376⟩,(R u6 Z1921 6),Z2482⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z2726 u49 49) u61 61),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z892 u90 90),Z3566,(R Z892 u90 90),(R Z892 u90 90)⟩,⟨Z1536,(R Z4049 u90 90),Z1536,Z1536⟩,(R Z2167 u122 122)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z2855 u115 115),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1041,Z3760,Z1041,Z1041⟩,⟨Z1626,Z4118,Z1626,Z1626⟩,Z2275⟩,⟨⟨Z554,(R u126 (R (R Z3205 u122 122) u125 125) 126),Z554,Z554⟩,⟨Z1190,Z3911,Z1190,Z1190⟩,Z1820,Z2401⟩,⟨⟨(R u7 Z694 7),Z3337,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1392,Z3980,Z1392,Z1392⟩,(R u7 Z1965 7),Z2570⟩⟩,⟨⟨⟨Z141,Z2754,Z141,Z141⟩,⟨Z925,Z3603,Z925,Z925⟩,⟨Z1561,Z4066,Z1561,Z1561⟩,(R Z2220 u123 123)⟩,⟨⟨Z421,Z2885,Z421,Z421⟩,⟨(R u6 Z1074 6),Z3805,(R u6 Z1074 6),(R u6 Z1074 6)⟩,⟨(R u65 Z1676 65),Z4136,(R u65 Z1676 65),(R u65 Z1676 65)⟩,Z2311⟩,⟨⟨Z577,Z3257,Z577,Z577⟩,⟨(R u121 Z1258 121),(R Z3927 u115 115),(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1842,Z2427⟩,⟨⟨Z739,Z3388,Z739,Z739⟩,⟨(R Z1424 u90 90),Z3997,(R Z1424 u90 90),(R Z1424 u90 90)⟩,(R u71 Z2002 71),(R (R Z2616 u49 49) u59 59)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u126 Z2790 126),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z976,Z3653,Z976,Z976⟩,⟨Z1581,Z4083,Z1581,Z1581⟩,Z2236⟩,⟨⟨Z477,Z2909,Z477,Z477⟩,⟨(R u7 Z1113 7),Z3859,(R u7 Z1113 7),(R u7 Z1113 7)⟩,⟨Z1727,(R Z4155 u115 115),Z1727,Z1727⟩,(R Z2354 u62 62)⟩,⟨⟨Z610,Z3284,Z610,Z610⟩,⟨(R Z1347 u59 59),Z3946,(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z1883,Z2450⟩,⟨⟨Z778,Z3443,Z778,Z778⟩,⟨Z1460,Z4015,Z1460,Z1460⟩,Z2049,Z2659⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z2696 u115 115),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z840,Z3512,Z840,Z840⟩,⟨(R Z1506 u62 62),Z4036,(R Z1506 u62 62),(R Z1506 u62 62)⟩,(R u58 Z2137 58)⟩,⟨⟨(R u71 Z309 71),Z2821,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1006,Z3724,Z1006,Z1006⟩,⟨Z1613,Z4105,Z1613,Z1613⟩,Z2262⟩,⟨⟨Z522,Z3096,Z522,Z522⟩,⟨Z1163,Z3899,Z1163,Z1163⟩,Z1768,Z2386⟩,⟨⟨(R u70 Z667 70),Z3317,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1380,Z3966,Z1380,Z1380⟩,(R u70 Z1938 70),Z2486⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2733,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z898,Z3574,Z898,Z898⟩,⟨Z1540,(R Z4053 u90 90),Z1540,Z1540⟩,(R (R Z2191 u41 41) u59 59)⟩,⟨⟨(R u1 Z370 1),Z2862,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1051 u69 69),Z3764,(R Z1051 u69 69),(R Z1051 u69 69)⟩,⟨Z1636,Z4123,Z1636,Z1636⟩,Z2285⟩,⟨⟨Z560,(R u126 (R Z3210 u122 122) 126),Z560,Z560⟩,⟨Z1196,Z3915,Z1196,Z1196⟩,Z1824,Z2412⟩,⟨⟨Z709,Z3352,Z709,Z709⟩,⟨Z1406,(R Z3984 u90 90),Z1406,Z1406⟩,(R u7 Z1974 7),Z2579⟩⟩,⟨⟨⟨Z164,Z2766,Z164,Z164⟩,⟨(R Z947 u115 115),Z3615,(R Z947 u115 115),(R Z947 u115 115)⟩,⟨Z1565,Z4070,Z1565,Z1565⟩,Z2224⟩,⟨⟨Z433,Z2889,Z433,Z433⟩,⟨(R u70 Z1086 70),Z3817,(R u70 Z1086 70),(R u70 Z1086 70)⟩,⟨(R u65 Z1684 65),(R Z4141 u115 115),(R u65 Z1684 65),(R u65 Z1684 65)⟩,(R Z2323 u125 125)⟩,⟨⟨Z581,(R Z3261 u125 125),Z581,Z581⟩,⟨Z1281,Z3931,Z1281,Z1281⟩,Z1849,Z2432⟩,⟨⟨Z749,Z3410,Z749,Z749⟩,⟨Z1431,Z4001,Z1431,Z1431⟩,Z2011,Z2647⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u126 Z2794 126),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z984,Z3660,Z984,Z984⟩,⟨Z1585,Z4087,Z1585,Z1585⟩,Z2240⟩,⟨⟨Z484,(R u121 Z2943 121),Z484,Z484⟩,⟨(R u7 Z1122 7),Z3863,(R u7 Z1122 7),(R u7 Z1122 7)⟩,⟨Z1736,Z4161,Z1736,Z1736⟩,(R u126 Z2361 126)⟩,⟨⟨Z618,(R u126 Z3294 126),Z618,Z618⟩,⟨Z1353,Z3950,Z1353,Z1353⟩,Z1890,Z2459⟩,⟨⟨Z787,Z3458,Z787,Z787⟩,⟨Z1468,Z4019,Z1468,Z1468⟩,Z2060,Z2664⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2703,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z856,Z3522,Z856,Z856⟩,⟨(R u126 Z1511 126),Z4040,(R u126 Z1511 126),(R u126 Z1511 126)⟩,Z2148⟩,⟨⟨(R u71 Z313 71),Z2835,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1022,Z3738,Z1022,Z1022⟩,⟨Z1617,Z4109,Z1617,Z1617⟩,Z2266⟩,⟨⟨Z528,(R (R Z3100 u122 122) u123 123),Z528,Z528⟩,⟨Z1174,Z3903,Z1174,Z1174⟩,Z1783,Z2390⟩,⟨⟨(R u70 Z674 70),Z3321,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1384,Z3970,Z1384,Z1384⟩,(R u70 Z1946 70),(R u121 Z2523 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2742,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z905,Z3579,Z905,Z905⟩,⟨Z1545,(R (R Z4057 u90 90) u115 115),Z1545,Z1545⟩,(R (R Z2196 u41 41) u59 59)⟩,⟨⟨(R u65 Z399 65),Z2874,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1056 u69 69),Z3784,(R Z1056 u69 69),(R Z1056 u69 69)⟩,⟨Z1640,Z4127,Z1640,Z1640⟩,(R (R Z2299 u41 41) u61 61)⟩,⟨⟨Z564,(R (R Z3233 u59 59) u61 61),Z564,Z564⟩,⟨Z1207,Z3919,Z1207,Z1207⟩,Z1831,Z2416⟩,⟨⟨(R u71 Z721 71),Z3375,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1410,Z3989,Z1410,Z1410⟩,Z1979,(R Z2588 u122 122)⟩⟩,⟨⟨⟨Z190,(R u126 Z2781 126),Z190,Z190⟩,⟨Z951,Z3619,Z951,Z951⟩,⟨Z1570,Z4074,Z1570,Z1570⟩,Z2228⟩,⟨⟨Z454,Z2897,Z454,Z454⟩,⟨(R u70 Z1095 70),Z3828,(R u70 Z1095 70),(R u70 Z1095 70)⟩,⟨Z1695,Z4146,Z1695,Z1695⟩,(R Z2328 u125 125)⟩,⟨⟨Z590,Z3270,Z590,Z590⟩,⟨(R Z1290 u25 25),Z3937,(R Z1290 u25 25),(R Z1290 u25 25)⟩,Z1860,Z2436⟩,⟨⟨Z758,Z3427,Z758,Z758⟩,⟨(R (R Z1450 u25 25) u61 61),Z4005,(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩,Z2023,Z2651⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2806,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z992,Z3670,Z992,Z992⟩,⟨Z1590,Z4092,Z1590,Z1590⟩,Z2250⟩,⟨⟨Z495,(R u58 (R u57 Z2949 57) 58),Z495,Z495⟩,⟨(R u7 Z1130 7),Z3875,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1744,Z2366⟩,⟨⟨(R Z627 u69 69),Z3299,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1362,Z3954,Z1362,Z1362⟩,(R Z1901 u69 69),Z2466⟩,⟨⟨Z792,Z3470,Z792,Z792⟩,⟨(R Z1478 u125 125),Z4023,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R u121 Z2093 121),Z2684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z2721 u49 49) u61 61),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z872,Z3546,Z872,Z872⟩,⟨(R u126 Z1523 126),Z4044,(R u126 Z1523 126),(R u126 Z1523 126)⟩,Z2158⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z2846,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1034,Z3749,Z1034,Z1034⟩,⟨Z1622,Z4114,Z1622,Z1622⟩,Z2270⟩,⟨⟨Z550,(R u126 Z3198 126),Z550,Z550⟩,⟨Z1184,(R Z3907 u90 90),Z1184,Z1184⟩,(R Z1797 u115 115),Z2395⟩,⟨⟨Z682,Z3328,Z682,Z682⟩,⟨Z1388,Z3974,Z1388,Z1388⟩,(R u70 Z1951 70),Z2541⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z2750 u125 125),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z916,Z3595,Z916,Z916⟩,⟨Z1550,(R Z4062 u90 90),Z1550,Z1550⟩,Z2205⟩,⟨⟨(R u65 Z409 65),Z2881,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u6 Z1067 6),Z3791,(R u6 Z1067 6),(R u6 Z1067 6)⟩,⟨(R (R Z1661 u41 41) u49 49),Z4132,(R (R Z1661 u41 41) u49 49),(R (R Z1661 u41 41) u49 49)⟩,Z2303⟩,⟨⟨Z569,(R (R Z3237 u59 59) u61 61),Z569,Z569⟩,⟨Z1214,Z3923,Z1214,Z1214⟩,Z1836,Z2421⟩,⟨⟨(R u71 Z729 71),Z3382,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1420,Z3993,Z1420,Z1420⟩,(R u71 Z1994 71),(R Z2593 u122 122)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z2785,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z972,Z3637,Z972,Z972⟩,⟨Z1575,Z4079,Z1575,Z1575⟩,Z2232⟩,⟨⟨(R Z472 u90 90),Z2903,(R Z472 u90 90),(R Z472 u90 90)⟩,⟨(R u70 Z1102 70),Z3832,(R u70 Z1102 70),(R u70 Z1102 70)⟩,⟨Z1721,Z4150,Z1721,Z1721⟩,Z2333⟩,⟨⟨Z599,Z3274,Z599,Z599⟩,⟨Z1339,Z3942,Z1339,Z1339⟩,(R Z1875 u5 5),Z2445⟩,⟨⟨Z771,Z3436,Z771,Z771⟩,⟨Z1455,Z4009,Z1455,Z1455⟩,Z2038,Z2655⟩⟩,⟨⟨⟨(R u7 Z287 7),Z2812,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z996,Z3708,Z996,Z996⟩,⟨Z1600,(R Z4096 u115 115),Z1600,Z1600⟩,Z2254⟩,⟨⟨Z506,(R u58 (R u57 Z2956 57) 58),Z506,Z506⟩,⟨(R u71 Z1146 71),Z3883,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1749,(R u126 Z2371 126)⟩,⟨⟨(R u6 Z635 6),(R u126 Z3304 126),(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1372 u123 123),Z3958,(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u6 Z1909 6),Z2474⟩,⟨⟨(R u65 Z824 65),Z3498,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1482,Z4027,Z1482,Z1482⟩,(R u121 Z2102 121),Z2688⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2693,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z834 65),Z3508,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨Z1492,Z4033,Z1492,Z1492⟩,Z2112⟩,⟨⟨(R u71 Z302 71),Z2818,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1002,Z3719,Z1002,Z1002⟩,⟨Z1610,Z4102,Z1610,Z1610⟩,Z2259⟩,⟨⟨Z516,(R u58 Z3068 58),Z516,Z516⟩,⟨(R u71 Z1155 71),Z3896,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1758,Z2383⟩,⟨⟨Z656,Z3309,Z656,Z656⟩,⟨Z1377,Z3963,Z1377,Z1377⟩,(R u6 Z1924 6),Z2483⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2729,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z895 u90 90),Z3568,(R Z895 u90 90),(R Z895 u90 90)⟩,⟨Z1537,(R Z4050 u90 90),Z1537,Z1537⟩,(R Z2168 u122 122)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z2857 u115 115),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1043,Z3761,Z1043,Z1043⟩,⟨Z1628,Z4119,Z1628,Z1628⟩,Z2276⟩,⟨⟨Z555,(R u126 (R (R Z3206 u122 122) u125 125) 126),Z555,Z555⟩,⟨Z1191,Z3912,Z1191,Z1191⟩,Z1821,Z2409⟩,⟨⟨(R u7 Z697 7),Z3339,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1393,Z3981,Z1393,Z1393⟩,(R u7 Z1967 7),Z2571⟩⟩,⟨⟨⟨Z161,Z2756,Z161,Z161⟩,⟨Z926,Z3611,Z926,Z926⟩,⟨Z1562,Z4067,Z1562,Z1562⟩,(R Z2221 u123 123)⟩,⟨⟨Z424,Z2886,Z424,Z424⟩,⟨(R u6 Z1076 6),Z3806,(R u6 Z1076 6),(R u6 Z1076 6)⟩,⟨(R u65 Z1679 65),Z4137,(R u65 Z1679 65),(R u65 Z1679 65)⟩,Z2313⟩,⟨⟨Z578,(R (R Z3258 u123 123) u125 125),Z578,Z578⟩,⟨(R u121 Z1260 121),(R Z3928 u115 115),(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1846,Z2429⟩,⟨⟨Z743,Z3390,Z743,Z743⟩,⟨(R Z1427 u90 90),Z3998,(R Z1427 u90 90),(R Z1427 u90 90)⟩,(R u71 Z2003 71),(R (R Z2618 u49 49) u59 59)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2791,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z977,Z3654,Z977,Z977⟩,⟨Z1582,(R Z4084 u115 115),Z1582,Z1582⟩,Z2237⟩,⟨⟨Z478,Z2910,Z478,Z478⟩,⟨(R u7 Z1116 7),Z3860,(R u7 Z1116 7),(R u7 Z1116 7)⟩,⟨Z1730,(R Z4157 u115 115),Z1730,Z1730⟩,Z2356⟩,⟨⟨Z612,(R u126 Z3291 126),Z612,Z612⟩,⟨(R (R Z1348 u25 25) u59 59),(R Z3947 u90 90),(R (R Z1348 u25 25) u59 59),(R (R Z1348 u25 25) u59 59)⟩,Z1884,Z2456⟩,⟨⟨Z781,Z3445,Z781,Z781⟩,⟨Z1462,(R Z4016 u90 90),Z1462,Z1462⟩,Z2051,Z2660⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z2697 u115 115),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z845,Z3514,Z845,Z845⟩,⟨(R Z1507 u62 62),Z4037,(R Z1507 u62 62),(R Z1507 u62 62)⟩,(R Z2139 u41 41)⟩,⟨⟨(R u71 Z310 71),Z2823,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1009,Z3733,Z1009,Z1009⟩,⟨Z1614,Z4106,Z1614,Z1614⟩,Z2263⟩,⟨⟨Z524,Z3097,Z524,Z524⟩,⟨Z1168,Z3900,Z1168,Z1168⟩,Z1773,Z2387⟩,⟨⟨(R u70 Z668 70),Z3318,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1381,(R Z3967 u115 115),Z1381,Z1381⟩,(R u70 Z1940 70),Z2487⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2736,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z900,Z3575,Z900,Z900⟩,⟨Z1541,(R Z4054 u90 90),Z1541,Z1541⟩,(R (R Z2193 u41 41) u59 59)⟩,⟨⟨(R u1 Z379 1),Z2866,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1053 u69 69),Z3775,(R Z1053 u69 69),(R Z1053 u69 69)⟩,⟨Z1637,Z4124,Z1637,Z1637⟩,Z2291⟩,⟨⟨Z561,Z3211,Z561,Z561⟩,⟨Z1200,Z3916,Z1200,Z1200⟩,Z1825,Z2413⟩,⟨⟨(R u71 Z714 71),Z3353,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1407,Z3985,Z1407,Z1407⟩,(R u7 Z1976 7),Z2580⟩⟩,⟨⟨⟨Z187,(R Z2778 u62 62),Z187,Z187⟩,⟨(R Z948 u115 115),Z3616,(R Z948 u115 115),(R Z948 u115 115)⟩,⟨Z1566,(R Z4071 u115 115),Z1566,Z1566⟩,Z2225⟩,⟨⟨Z434,Z2890,Z434,Z434⟩,⟨(R u70 Z1089 70),Z3823,(R u70 Z1089 70),(R u70 Z1089 70)⟩,⟨(R u65 Z1685 65),Z4142,(R u65 Z1685 65),(R u65 Z1685 65)⟩,(R Z2325 u125 125)⟩,⟨⟨Z583,(R (R Z3263 u123 123) u125 125),Z583,Z583⟩,⟨Z1286,Z3932,Z1286,Z1286⟩,Z1850,Z2433⟩,⟨⟨Z751,Z3422,Z751,Z751⟩,⟨Z1436,Z4002,Z1436,Z1436⟩,Z2016,Z2648⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u126 Z2796 126),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z987,Z3661,Z987,Z987⟩,⟨Z1586,Z4089,Z1586,Z1586⟩,Z2241⟩,⟨⟨Z487,(R u121 Z2944 121),Z487,Z487⟩,⟨(R u7 Z1124 7),Z3864,(R u7 Z1124 7),(R u7 Z1124 7)⟩,⟨Z1741,Z4162,Z1741,Z1741⟩,Z2362⟩,⟨⟨Z619,Z3295,Z619,Z619⟩,⟨Z1354,Z3951,Z1354,Z1354⟩,Z1892,Z2460⟩,⟨⟨Z789,Z3462,Z789,Z789⟩,⟨Z1471,Z4020,Z1471,Z1471⟩,Z2061,Z2665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2704,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z858,Z3525,Z858,Z858⟩,⟨(R u126 Z1516 126),Z4041,(R u126 Z1516 126),(R u126 Z1516 126)⟩,Z2150⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z2836,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1025 u5 5),Z3739,(R Z1025 u5 5),(R Z1025 u5 5)⟩,⟨Z1619,Z4110,Z1619,Z1619⟩,Z2267⟩,⟨⟨Z533,(R (R Z3101 u122 122) u123 123),Z533,Z533⟩,⟨Z1176,Z3904,Z1176,Z1176⟩,Z1794,Z2392⟩,⟨⟨(R u70 Z676 70),Z3322,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1385,Z3971,Z1385,Z1385⟩,(R u70 Z1947 70),(R u121 Z2531 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2745,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z907,Z3589,Z907,Z907⟩,⟨Z1546,(R Z4058 u90 90),Z1546,Z1546⟩,Z2200⟩,⟨⟨(R u65 Z402 65),Z2875,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1057,Z3786,Z1057,Z1057⟩,⟨(R u1 Z1644 1),Z4128,(R u1 Z1644 1),(R u1 Z1644 1)⟩,(R Z2300 u61 61)⟩,⟨⟨Z565,(R (R Z3234 u59 59) u61 61),Z565,Z565⟩,⟨Z1210,Z3920,Z1210,Z1210⟩,Z1833,Z2418⟩,⟨⟨(R u71 Z723 71),Z3376,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1411,Z3990,Z1411,Z1411⟩,(R u71 Z1988 71),(R Z2589 u122 122)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2782,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z957,Z3620,Z957,Z957⟩,⟨Z1571,Z4076,Z1571,Z1571⟩,Z2229⟩,⟨⟨Z460,Z2899,Z460,Z460⟩,⟨(R u70 Z1097 70),Z3829,(R u70 Z1097 70),(R u70 Z1097 70)⟩,⟨Z1696,(R Z4147 u115 115),Z1696,Z1696⟩,Z2329⟩,⟨⟨Z592,Z3271,Z592,Z592⟩,⟨Z1322,Z3938,Z1322,Z1322⟩,Z1866,Z2438⟩,⟨⟨Z760,Z3432,Z760,Z760⟩,⟨(R (R Z1451 u25 25) u61 61),Z4006,(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩,Z2025,Z2652⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2807,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z993,Z3684,Z993,Z993⟩,⟨Z1595,Z4093,Z1595,Z1595⟩,Z2251⟩,⟨⟨Z500,(R u58 (R u57 Z2950 57) 58),Z500,Z500⟩,⟨(R u71 Z1139 71),Z3880,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1745,(R u126 Z2367 126)⟩,⟨⟨(R Z628 u69 69),(R u126 Z3301 126),(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1365,Z3955,Z1365,Z1365⟩,(R Z1903 u69 69),Z2467⟩,⟨⟨(R u1 Z795 1),Z3472,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨(R Z1479 u125 125),Z4024,(R Z1479 u125 125),(R Z1479 u125 125)⟩,(R u121 Z2096 121),Z2685⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z2722 u49 49) u61 61),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z875,Z3550,Z875,Z875⟩,⟨(R Z1528 u90 90),Z4045,(R Z1528 u90 90),(R Z1528 u90 90)⟩,Z2161⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z2847,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1035,Z3756,Z1035,Z1035⟩,⟨Z1623,Z4115,Z1623,Z1623⟩,Z2271⟩,⟨⟨Z551,(R u126 Z3199 126),Z551,Z551⟩,⟨Z1186,(R Z3908 u90 90),Z1186,Z1186⟩,(R Z1798 u115 115),Z2396⟩,⟨⟨Z686,Z3331,Z686,Z686⟩,⟨Z1389,Z3977,Z1389,Z1389⟩,Z1952,Z2560⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z2751 u125 125),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z919,Z3596,Z919,Z919⟩,⟨Z1553,Z4063,Z1553,Z1553⟩,Z2214⟩,⟨⟨(R u65 Z411 65),Z2882,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1069 6),Z3792,(R u6 Z1069 6),(R u6 Z1069 6)⟩,⟨(R u65 Z1670 65),Z4133,(R u65 Z1670 65),(R u65 Z1670 65)⟩,Z2304⟩,⟨⟨Z574,Z3245,Z574,Z574⟩,⟨Z1215,Z3924,Z1215,Z1215⟩,Z1837,Z2422⟩,⟨⟨(R u71 Z730 71),Z3384,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1421,Z3994,Z1421,Z1421⟩,(R u71 Z1997 71),Z2601⟩⟩,⟨⟨⟨(R u6 Z259 6),Z2786,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z973,Z3641,Z973,Z973⟩,⟨Z1576,Z4080,Z1576,Z1576⟩,Z2233⟩,⟨⟨(R Z473 u90 90),Z2906,(R Z473 u90 90),(R Z473 u90 90)⟩,⟨(R u70 Z1103 70),Z3847,(R u70 Z1103 70),(R u70 Z1103 70)⟩,⟨Z1722,Z4152,Z1722,Z1722⟩,Z2336⟩,⟨⟨(R Z601 u5 5),Z3281,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R (R Z1344 u25 25) u59 59),Z3943,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,Z1879,Z2446⟩,⟨⟨Z772,Z3437,Z772,Z772⟩,⟨Z1456,Z4010,Z1456,Z1456⟩,Z2042,Z2656⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2813,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z998,Z3710,Z998,Z998⟩,⟨Z1601,Z4097,Z1601,Z1601⟩,Z2255⟩,⟨⟨Z507,(R (R u58 Z2972 58) u62 62),Z507,Z507⟩,⟨(R u71 Z1148 71),Z3884,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1751,(R u126 Z2372 126)⟩,⟨⟨(R u6 Z641 6),(R u126 Z3305 126),(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1373 u123 123),Z3959,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u6 Z1914 6),Z2476⟩,⟨⟨(R u65 Z826 65),Z3500,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1483,Z4028,Z1483,Z1483⟩,(R u121 Z2104 121),Z2689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z2694 u115 115),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z835 65),Z3509,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1493,Z4034,Z1493,Z1493⟩,Z2117⟩,⟨⟨(R u71 Z303 71),Z2819,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1003,Z3721,Z1003,Z1003⟩,⟨Z1611,Z4103,Z1611,Z1611⟩,Z2260⟩,⟨⟨Z519,(R Z3077 u59 59),Z519,Z519⟩,⟨(R u71 Z1156 71),Z3897,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1760,Z2384⟩,⟨⟨(R u70 Z661 70),Z3310,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1378,Z3964,Z1378,Z1378⟩,(R u6 Z1925 6),Z2484⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2730,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z896 u90 90),Z3569,(R Z896 u90 90),(R Z896 u90 90)⟩,⟨Z1538,(R Z4051 u90 90),Z1538,Z1538⟩,(R Z2169 u122 122)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z2858 u115 115),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1045,Z3762,Z1045,Z1045⟩,⟨Z1634,Z4120,Z1634,Z1634⟩,Z2278⟩,⟨⟨Z556,(R u126 (R (R Z3207 u122 122) u125 125) 126),Z556,Z556⟩,⟨Z1193,Z3913,Z1193,Z1193⟩,Z1822,Z2410⟩,⟨⟨(R u7 Z700 7),Z3341,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1394,Z3982,Z1394,Z1394⟩,(R u7 Z1971 7),Z2573⟩⟩,⟨⟨⟨Z162,Z2757,Z162,Z162⟩,⟨Z929,Z3613,Z929,Z929⟩,⟨Z1563,Z4068,Z1563,Z1563⟩,(R Z2222 u123 123)⟩,⟨⟨Z427,Z2887,Z427,Z427⟩,⟨(R u6 Z1077 6),Z3809,(R u6 Z1077 6),(R u6 Z1077 6)⟩,⟨(R u65 Z1681 65),Z4139,(R u65 Z1681 65),(R u65 Z1681 65)⟩,Z2315⟩,⟨⟨Z579,(R (R Z3259 u123 123) u125 125),Z579,Z579⟩,⟨(R u121 Z1261 121),Z3929,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1847,Z2430⟩,⟨⟨Z745,Z3401,Z745,Z745⟩,⟨Z1428,Z3999,Z1428,Z1428⟩,(R u71 Z2004 71),(R Z2619 u59 59)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2792,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z980,Z3656,Z980,Z980⟩,⟨Z1583,Z4085,Z1583,Z1583⟩,Z2238⟩,⟨⟨Z480,Z2911,Z480,Z480⟩,⟨(R u7 Z1118 7),Z3861,(R u7 Z1118 7),(R u7 Z1118 7)⟩,⟨Z1731,Z4158,Z1731,Z1731⟩,(R u126 Z2358 126)⟩,⟨⟨Z613,(R u126 Z3292 126),Z613,Z613⟩,⟨Z1349,(R Z3948 u90 90),Z1349,Z1349⟩,Z1886,Z2457⟩,⟨⟨Z784,Z3446,Z784,Z784⟩,⟨Z1465,Z4017,Z1465,Z1465⟩,Z2054,Z2661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z2698 u115 115),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z847,Z3515,Z847,Z847⟩,⟨Z1509,Z4038,Z1509,Z1509⟩,Z2144⟩,⟨⟨(R u71 Z311 71),Z2824,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1013,Z3735,Z1013,Z1013⟩,⟨Z1615,(R Z4107 u115 115),Z1615,Z1615⟩,Z2264⟩,⟨⟨Z526,Z3098,Z526,Z526⟩,⟨Z1170,Z3901,Z1170,Z1170⟩,Z1774,Z2388⟩,⟨⟨(R u70 Z670 70),Z3319,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1382,(R Z3968 u115 115),Z1382,Z1382⟩,(R u70 Z1941 70),(R u121 Z2519 121)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2738,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z902,Z3577,Z902,Z902⟩,⟨Z1543,(R Z4055 u90 90),Z1543,Z1543⟩,(R (R Z2194 u41 41) u59 59)⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z2872,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨(R Z1054 u69 69),Z3776,(R Z1054 u69 69),(R Z1054 u69 69)⟩,⟨Z1638,Z4125,Z1638,Z1638⟩,(R (R Z2297 u41 41) u61 61)⟩,⟨⟨Z562,Z3231,Z562,Z562⟩,⟨Z1202,Z3917,Z1202,Z1202⟩,Z1828,Z2414⟩,⟨⟨(R u71 Z717 71),Z3372,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1408,Z3986,Z1408,Z1408⟩,(R u7 Z1977 7),Z2583⟩⟩,⟨⟨⟨Z188,(R Z2779 u62 62),Z188,Z188⟩,⟨(R Z949 u115 115),Z3617,(R Z949 u115 115),(R Z949 u115 115)⟩,⟨Z1567,Z4072,Z1567,Z1567⟩,Z2226⟩,⟨⟨Z437,Z2891,Z437,Z437⟩,⟨(R u70 Z1091 70),Z3826,(R u70 Z1091 70),(R u70 Z1091 70)⟩,⟨Z1687,Z4143,Z1687,Z1687⟩,(R Z2326 u125 125)⟩,⟨⟨Z584,Z3264,Z584,Z584⟩,⟨(R u58 Z1287 58),Z3933,(R u58 Z1287 58),(R u58 Z1287 58)⟩,Z1851,Z2434⟩,⟨⟨Z752,Z3424,Z752,Z752⟩,⟨Z1442,(R Z4003 u115 115),Z1442,Z1442⟩,Z2019,Z2649⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u126 Z2797 126),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z988,Z3663,Z988,Z988⟩,⟨Z1587,Z4090,Z1587,Z1587⟩,Z2242⟩,⟨⟨Z490,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z490,Z490⟩,⟨(R u7 Z1127 7),Z3866,(R u7 Z1127 7),(R u7 Z1127 7)⟩,⟨Z1742,Z4164,Z1742,Z1742⟩,(R u126 Z2363 126)⟩,⟨⟨Z622,Z3296,Z622,Z622⟩,⟨Z1356,Z3952,Z1356,Z1356⟩,Z1895,Z2461⟩,⟨⟨Z790,Z3467,Z790,Z790⟩,⟨(R Z1476 u125 125),Z4021,(R Z1476 u125 125),(R Z1476 u125 125)⟩,Z2062,Z2666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2710,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z860,Z3534,Z860,Z860⟩,⟨(R u126 Z1517 126),(R Z4042 u115 115),(R u126 Z1517 126),(R u126 Z1517 126)⟩,Z2154⟩,⟨⟨Z315,Z2840,Z315,Z315⟩,⟨(R Z1027 u5 5),Z3741,(R Z1027 u5 5),(R Z1027 u5 5)⟩,⟨Z1620,Z4112,Z1620,Z1620⟩,Z2268⟩,⟨⟨Z534,(R (R Z3102 u122 122) u123 123),Z534,Z534⟩,⟨Z1178,Z3905,Z1178,Z1178⟩,(R Z1795 u115 115),Z2393⟩,⟨⟨(R u70 Z677 70),Z3324,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1386,Z3972,Z1386,Z1386⟩,(R u70 Z1949 70),(R u121 Z2532 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z2747 u125 125),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z911,Z3591,Z911,Z911⟩,⟨Z1547,(R Z4059 u90 90),Z1547,Z1547⟩,Z2201⟩,⟨⟨(R u65 Z405 65),Z2878,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1060 6),Z3787,(R u6 Z1060 6),(R u6 Z1060 6)⟩,⟨(R u1 Z1647 1),Z4129,(R u1 Z1647 1),(R u1 Z1647 1)⟩,(R (R Z2301 u41 41) u61 61)⟩,⟨⟨Z567,(R Z3235 u61 61),Z567,Z567⟩,⟨Z1212,Z3921,Z1212,Z1212⟩,Z1834,Z2419⟩,⟨⟨(R u71 Z726 71),Z3378,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1418,Z3991,Z1418,Z1418⟩,(R u71 Z1991 71),(R Z2591 u122 122)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2783,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z958,Z3625,Z958,Z958⟩,⟨Z1572,Z4077,Z1572,Z1572⟩,Z2230⟩,⟨⟨(R Z468 u90 90),Z2900,(R Z468 u90 90),(R Z468 u90 90)⟩,⟨(R u70 Z1099 70),Z3830,(R u70 Z1099 70),(R u70 Z1099 70)⟩,⟨Z1707,Z4148,Z1707,Z1707⟩,Z2330⟩,⟨⟨Z593,Z3272,Z593,Z593⟩,⟨Z1328,Z3940,Z1328,Z1328⟩,Z1869,Z2439⟩,⟨⟨Z761,Z3433,Z761,Z761⟩,⟨(R (R Z1453 u25 25) u61 61),Z4007,(R (R Z1453 u25 25) u61 61),(R (R Z1453 u25 25) u61 61)⟩,Z2028,Z2653⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2808,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z994,Z3686,Z994,Z994⟩,⟨Z1597,Z4094,Z1597,Z1597⟩,Z2252⟩,⟨⟨Z503,(R u58 (R u57 Z2954 57) 58),Z503,Z503⟩,⟨(R u71 Z1142 71),Z3881,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1746,Z2368⟩,⟨⟨(R Z631 u69 69),(R u126 Z3302 126),(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R Z1370 u123 123),Z3956,(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R Z1904 u69 69),Z2469⟩,⟨⟨(R u1 Z804 1),Z3488,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨(R Z1480 u125 125),Z4025,(R Z1480 u125 125),(R Z1480 u125 125)⟩,(R u121 Z2098 121),Z2686⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z2723 u49 49),Z35,Z35⟩,⟨Z878,Z3563,Z878,Z878⟩,⟨Z1534,Z4047,Z1534,Z1534⟩,(R Z2164 u122 122)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z2853 u115 115),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1037,Z3758,Z1037,Z1037⟩,⟨Z1624,Z4116,Z1624,Z1624⟩,Z2272⟩,⟨⟨Z552,(R u126 Z3200 126),Z552,Z552⟩,⟨Z1187,Z3909,Z1187,Z1187⟩,Z1799,Z2398⟩,⟨⟨(R u7 Z688 7),Z3333,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1390,Z3978,Z1390,Z1390⟩,Z1958,(R Z2564 u49 49)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z2752 u125 125),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z921,Z3598,Z921,Z921⟩,⟨Z1559,Z4064,Z1559,Z1559⟩,(R Z2217 u123 123)⟩,⟨⟨(R u65 Z412 65),Z2883,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u6 Z1071 6),Z3801,(R u6 Z1071 6),(R u6 Z1071 6)⟩,⟨(R u65 Z1673 65),(R Z4134 u115 115),(R u65 Z1673 65),(R u65 Z1673 65)⟩,Z2306⟩,⟨⟨Z575,Z3246,Z575,Z575⟩,⟨(R u121 Z1255 121),Z3925,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1839,Z2424⟩,⟨⟨(R u71 Z732 71),Z3385,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R Z1422 u90 90),Z3995,(R Z1422 u90 90),(R Z1422 u90 90)⟩,(R u71 Z1999 71),Z2613⟩⟩,⟨⟨⟨(R u6 Z260 6),(R u126 Z2787 126),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z974,Z3647,Z974,Z974⟩,⟨Z1578,Z4081,Z1578,Z1578⟩,Z2234⟩,⟨⟨Z474,Z2907,Z474,Z474⟩,⟨Z1105,Z3854,Z1105,Z1105⟩,⟨Z1724,(R Z4153 u115 115),Z1724,Z1724⟩,Z2340⟩,⟨⟨(R Z602 u5 5),Z3282,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R (R Z1345 u25 25) u59 59),Z3944,(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,Z1880,Z2448⟩,⟨⟨Z775,Z3439,Z775,Z775⟩,⟨Z1457,Z4013,Z1457,Z1457⟩,Z2045,Z2657⟩⟩,⟨⟨⟨(R u7 Z297 7),Z2814,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z999,Z3713,Z999,Z999⟩,⟨Z1603,Z4098,Z1603,Z1603⟩,Z2256⟩,⟨⟨Z510,Z3052,Z510,Z510⟩,⟨(R u71 Z1150 71),Z3885,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1752,(R u126 Z2374 126)⟩,⟨⟨(R u6 Z642 6),(R u126 Z3306 126),(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1374 u123 123),Z3960,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u6 Z1915 6),Z2478⟩,⟨⟨(R u65 Z828 65),Z3501,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1484,Z4029,Z1484,Z1484⟩,(R u121 Z2106 121),Z2690⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z2695 u115 115),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z837 65),Z3510,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨(R Z1505 u62 62),Z4035,(R Z1505 u62 62),(R Z1505 u62 62)⟩,(R u58 Z2136 58)⟩,⟨⟨(R u71 Z308 71),Z2820,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1004,Z3722,Z1004,Z1004⟩,⟨Z1612,Z4104,Z1612,Z1612⟩,Z2261⟩,⟨⟨Z521,Z3095,Z521,Z521⟩,⟨Z1158,Z3898,Z1158,Z1158⟩,Z1763,Z2385⟩,⟨⟨(R u70 Z664 70),Z3315,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1379,Z3965,Z1379,Z1379⟩,(R u70 Z1935 70),Z2485⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2732,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z897 u90 90),Z3572,(R Z897 u90 90),(R Z897 u90 90)⟩,⟨Z1539,(R Z4052 u90 90),Z1539,Z1539⟩,Z2170⟩,⟨⟨Z368,Z2859,Z368,Z368⟩,⟨Z1048,Z3763,Z1048,Z1048⟩,⟨Z1635,Z4122,Z1635,Z1635⟩,Z2280⟩,⟨⟨Z559,(R u126 (R (R Z3209 u122 122) u125 125) 126),Z559,Z559⟩,⟨Z1194,Z3914,Z1194,Z1194⟩,Z1823,Z2411⟩,⟨⟨(R u7 Z703 7),Z3351,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1395,(R Z3983 u90 90),Z1395,Z1395⟩,(R u7 Z1973 7),Z2577⟩⟩,⟨⟨⟨Z163,Z2765,Z163,Z163⟩,⟨Z935,Z3614,Z935,Z935⟩,⟨Z1564,Z4069,Z1564,Z1564⟩,Z2223⟩,⟨⟨Z428,Z2888,Z428,Z428⟩,⟨Z1079,Z3816,Z1079,Z1079⟩,⟨(R u65 Z1682 65),Z4140,(R u65 Z1682 65),(R u65 Z1682 65)⟩,Z2317⟩,⟨⟨Z580,(R (R Z3260 u123 123) u125 125),Z580,Z580⟩,⟨(R Z1263 u90 90),Z3930,(R Z1263 u90 90),(R Z1263 u90 90)⟩,Z1848,Z2431⟩,⟨⟨Z746,Z3405,Z746,Z746⟩,⟨Z1430,Z4000,Z1430,Z1430⟩,Z2005,(R (R Z2620 u49 49) u59 59)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u126 Z2793 126),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z981,Z3658,Z981,Z981⟩,⟨Z1584,Z4086,Z1584,Z1584⟩,Z2239⟩,⟨⟨Z481,(R u121 Z2942 121),Z481,Z481⟩,⟨(R u7 Z1120 7),Z3862,(R u7 Z1120 7),(R u7 Z1120 7)⟩,⟨Z1733,Z4159,Z1733,Z1733⟩,Z2360⟩,⟨⟨Z616,(R u126 Z3293 126),Z616,Z616⟩,⟨Z1351,Z3949,Z1351,Z1351⟩,Z1889,Z2458⟩,⟨⟨Z786,Z3452,Z786,Z786⟩,⟨Z1466,Z4018,Z1466,Z1466⟩,Z2059,Z2663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2700,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z849,Z3519,Z849,Z849⟩,⟨Z1510,Z4039,Z1510,Z1510⟩,Z2145⟩,⟨⟨(R u71 Z312 71),Z2834,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1019,Z3737,Z1019,Z1019⟩,⟨Z1616,Z4108,Z1616,Z1616⟩,Z2265⟩,⟨⟨Z527,(R (R Z3099 u122 122) u123 123),Z527,Z527⟩,⟨Z1172,Z3902,Z1172,Z1172⟩,Z1777,Z2389⟩,⟨⟨(R u70 Z673 70),Z3320,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1383,Z3969,Z1383,Z1383⟩,(R u70 Z1944 70),(R u121 Z2522 121)⟩⟩,⟨⟨⟨Z88,Z2739,Z88,Z88⟩,⟨Z903,Z3578,Z903,Z903⟩,⟨Z1544,(R Z4056 u90 90),Z1544,Z1544⟩,(R Z2195 u59 59)⟩,⟨⟨(R u65 Z396 65),Z2873,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1055 u69 69),Z3778,(R Z1055 u69 69),(R Z1055 u69 69)⟩,⟨Z1639,(R Z4126 u115 115),Z1639,Z1639⟩,(R Z2298 u41 41)⟩,⟨⟨Z563,(R (R Z3232 u59 59) u61 61),Z563,Z563⟩,⟨Z1204,Z3918,Z1204,Z1204⟩,Z1829,Z2415⟩,⟨⟨(R u71 Z720 71),Z3373,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1409,Z3987,Z1409,Z1409⟩,(R u7 Z1978 7),Z2586⟩⟩,⟨⟨⟨Z189,Z2780,Z189,Z189⟩,⟨(R Z950 u115 115),Z3618,(R Z950 u115 115),(R Z950 u115 115)⟩,⟨Z1569,Z4073,Z1569,Z1569⟩,Z2227⟩,⟨⟨Z451,Z2896,Z451,Z451⟩,⟨(R u70 Z1093 70),Z3827,(R u70 Z1093 70),(R u70 Z1093 70)⟩,⟨Z1693,Z4144,Z1693,Z1693⟩,(R Z2327 u125 125)⟩,⟨⟨Z586,Z3269,Z586,Z586⟩,⟨(R u58 Z1289 58),Z3934,(R u58 Z1289 58),(R u58 Z1289 58)⟩,Z1852,Z2435⟩,⟨⟨Z755,Z3425,Z755,Z755⟩,⟨(R Z1449 u25 25),(R Z4004 u115 115),(R Z1449 u25 25),(R Z1449 u25 25)⟩,Z2022,Z2650⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2802,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z991,Z3668,Z991,Z991⟩,⟨Z1589,Z4091,Z1589,Z1589⟩,Z2243⟩,⟨⟨Z493,(R u58 (R u57 Z2948 57) 58),Z493,Z493⟩,⟨(R u7 Z1129 7),Z3868,(R u7 Z1129 7),(R u7 Z1129 7)⟩,⟨Z1743,Z4166,Z1743,Z1743⟩,(R u126 Z2365 126)⟩,⟨⟨Z625,Z3297,Z625,Z625⟩,⟨Z1360,Z3953,Z1360,Z1360⟩,(R Z1900 u69 69),Z2464⟩,⟨⟨Z791,Z3469,Z791,Z791⟩,⟨(R Z1477 u125 125),Z4022,(R Z1477 u125 125),(R Z1477 u125 125)⟩,Z2063,Z2667⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2716,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z868,Z3545,Z868,Z868⟩,⟨(R u126 Z1522 126),Z4043,(R u126 Z1522 126),(R u126 Z1522 126)⟩,Z2156⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z2841,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1032,Z3742,Z1032,Z1032⟩,⟨Z1621,Z4113,Z1621,Z1621⟩,Z2269⟩,⟨⟨Z537,(R Z3104 u122 122),Z537,Z537⟩,⟨Z1181,Z3906,Z1181,Z1181⟩,(R Z1796 u115 115),Z2394⟩,⟨⟨(R u70 Z679 70),Z3327,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1387,Z3973,Z1387,Z1387⟩,(R u70 Z1950 70),(R Z2537 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z2748 u125 125),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z913,Z3593,Z913,Z913⟩,⟨Z1549,(R Z4060 u90 90),Z1549,Z1549⟩,Z2203⟩,⟨⟨(R u65 Z408 65),Z2880,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u6 Z1063 6),Z3789,(R u6 Z1063 6),(R u6 Z1063 6)⟩,⟨(R u1 Z1653 1),Z4131,(R u1 Z1653 1),(R u1 Z1653 1)⟩,(R (R Z2302 u41 41) u61 61)⟩,⟨⟨Z568,(R Z3236 u59 59),Z568,Z568⟩,⟨Z1213,Z3922,Z1213,Z1213⟩,Z1835,Z2420⟩,⟨⟨(R u71 Z727 71),Z3380,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1419,Z3992,Z1419,Z1419⟩,(R u71 Z1993 71),(R Z2592 u122 122)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u126 Z2784 126),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z961,Z3632,Z961,Z961⟩,⟨Z1573,Z4078,Z1573,Z1573⟩,Z2231⟩,⟨⟨(R Z471 u90 90),Z2902,(R Z471 u90 90),(R Z471 u90 90)⟩,⟨(R u70 Z1100 70),Z3831,(R u70 Z1100 70),(R u70 Z1100 70)⟩,⟨Z1718,Z4149,Z1718,Z1718⟩,Z2331⟩,⟨⟨Z596,Z3273,Z596,Z596⟩,⟨Z1330,Z3941,Z1330,Z1330⟩,(R Z1874 u5 5),Z2440⟩,⟨⟨Z763,Z3434,Z763,Z763⟩,⟨(R (R Z1454 u25 25) u61 61),Z4008,(R (R Z1454 u25 25) u61 61),(R (R Z1454 u25 25) u61 61)⟩,Z2034,Z2654⟩⟩,⟨⟨⟨(R u7 Z286 7),Z2811,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z995,Z3691,Z995,Z995⟩,⟨Z1598,Z4095,Z1598,Z1598⟩,Z2253⟩,⟨⟨Z504,(R u58 (R u57 Z2955 57) 58),Z504,Z504⟩,⟨(R u71 Z1144 71),Z3882,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1748,(R u126 Z2369 126)⟩,⟨⟨Z633,(R u126 Z3303 126),Z633,Z633⟩,⟨(R Z1371 u123 123),Z3957,(R Z1371 u123 123),(R Z1371 u123 123)⟩,Z1905,Z2472⟩,⟨⟨(R u65 Z821 65),Z3491,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1481,(R Z4026 u115 115),Z1481,Z1481⟩,(R u121 Z2100 121),Z2687⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z2724 u61 61),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z884,Z3564,Z884,Z884⟩,⟨Z1535,(R Z4048 u90 90),Z1535,Z1535⟩,(R Z2166 u122 122)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z2854 u115 115),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1039,Z3759,Z1039,Z1039⟩,⟨Z1625,(R Z4117 u115 115),Z1625,Z1625⟩,Z2274⟩,⟨⟨Z553,(R u126 Z3204 126),Z553,Z553⟩,⟨Z1189,Z3910,Z1189,Z1189⟩,Z1803,Z2399⟩,⟨⟨(R u7 Z691 7),Z3335,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1391,Z3979,Z1391,Z1391⟩,(R u7 Z1962 7),Z2568⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2753,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z924,Z3602,Z924,Z924⟩,⟨Z1560,Z4065,Z1560,Z1560⟩,(R Z2219 u123 123)⟩,⟨⟨Z417,Z2884,Z417,Z417⟩,⟨(R u6 Z1073 6),Z3803,(R u6 Z1073 6),(R u6 Z1073 6)⟩,⟨(R u65 Z1675 65),Z4135,(R u65 Z1675 65),(R u65 Z1675 65)⟩,Z2307⟩,⟨⟨Z576,Z3247,Z576,Z576⟩,⟨(R u121 Z1257 121),Z3926,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1841,Z2425⟩,⟨⟨Z735,Z3386,Z735,Z735⟩,⟨(R Z1423 u90 90),Z3996,(R Z1423 u90 90),(R Z1423 u90 90)⟩,(R u71 Z2000 71),(R (R Z2615 u49 49) u59 59)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u126 Z2788 126),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z975,Z3652,Z975,Z975⟩,⟨Z1579,Z4082,Z1579,Z1579⟩,Z2235⟩,⟨⟨Z475,Z2908,Z475,Z475⟩,⟨Z1110,Z3858,Z1110,Z1110⟩,⟨Z1725,(R Z4154 u115 115),Z1725,Z1725⟩,Z2342⟩,⟨⟨Z609,Z3283,Z609,Z609⟩,⟨(R (R Z1346 u25 25) u59 59),Z3945,(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,Z1881,Z2449⟩,⟨⟨Z777,Z3441,Z777,Z777⟩,⟨Z1459,Z4014,Z1459,Z1459⟩,Z2048,Z2658⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z2815,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1000,Z3716,Z1000,Z1000⟩,⟨Z1608,Z4099,Z1608,Z1608⟩,Z2257⟩,⟨⟨Z512,(R u58 Z3064 58),Z512,Z512⟩,⟨(R u71 Z1152 71),Z3886,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1754,Z2377⟩,⟨⟨(R u6 Z647 6),Z3307,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1375,Z3961,Z1375,Z1375⟩,(R u6 Z1920 6),Z2480⟩,⟨⟨(R u65 Z830 65),Z3503,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1486,Z4031,Z1486,Z1486⟩,(R u121 Z2107 121),Z2691⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2175833 ok2175833)
