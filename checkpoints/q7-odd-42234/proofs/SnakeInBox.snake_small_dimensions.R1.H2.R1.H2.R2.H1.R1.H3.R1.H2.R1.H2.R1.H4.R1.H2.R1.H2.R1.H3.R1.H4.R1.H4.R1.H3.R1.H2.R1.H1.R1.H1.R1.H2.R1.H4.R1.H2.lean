import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2158521 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 12214255623) (lf 286725) (lf 286725)) (lf 56628003282983) (lf 112163609419908) (lf 62129453998121)) (node (node (lf 9961593105864873607174) (lf 100065759117336) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7315267629) (lf 981897982156300482) (lf 62129856946257)) (node (node (lf 118209782210711) (lf 128655343566906) (lf 118209782210711) (lf 118209782210711)) (lf 104465954168998) (lf 122610110881991) (lf 3178773)) (node (node (lf 4228112407) (lf 131957099724906) (lf 4228112407) (lf 4228112407)) (lf 34638576148511) (lf 140202699612367) (lf 3178861))) (node (node (node (lf 73733) (lf 819207) (lf 73733) (lf 73733)) (lf 127005875364007) (lf 127007083520195) (lf 15973834922)) (node (node (lf 1187977) (lf 102265856147496) (lf 1187977) (lf 1187977)) (lf 11879702699) (lf 1695823) (lf 876635)) (node (node (lf 119309428007063) (lf 117661166649416) (lf 119309428007063) (lf 119309428007063)) (lf 35737953542169) (lf 123159866572952) (lf 3178789)) (node (lf 35736342749209) (lf 105015911309487) (lf 53332488618016) (lf 1089543))) (node (node (node (lf 1630343) (lf 426001) (lf 1630343) (lf 1630343)) (lf 128104984289445) (lf 360328107062231048) (lf 62129856929839)) (node (node (lf 46731190509587) (lf 13422362676) (lf 46731190509587) (lf 46731190509587)) (lf 62126769446953) (lf 14966972615) (lf 2089153)) (node (node (lf 10404369013426501156891) (lf 983124) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 1531963) (lf 53332555767837) (lf 3244337)) (node (lf 8264866511433774596240) (lf 292768064666533920) (lf 60480119693382) (lf 12885991488))) (node (node (node (lf 1286289) (lf 15033171985) (lf 1286289) (lf 1286289)) (lf 102815948431523) (lf 8560262138234951729288) (lf 132507192090799)) (node (node (lf 47832447000599) (lf 119858981978166) (lf 47832447000599) (lf 47832447000599)) (lf 32989107363876) (lf 132505178579145) (lf 3178761)) (node (node (lf 2214830101) (lf 139652607492186) (lf 2214830101) (lf 2214830101)) (lf 33539064504349) (lf 69825364418639) (lf 3342663)) (node (lf 55528894275619) (lf 13624729795) (lf 66527500755045) (lf 15704563818)))) (node (node (node (node (lf 9518817198302440767492) (lf 12885426183) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 56628540137507) (lf 47834058006599) (lf 128108608430249)) (node (node (lf 1302663) (lf 10201235480) (lf 1302663) (lf 1302663)) (lf 11879686315) (lf 5167996997) (lf 508967238281003088)) (node (node (lf 1253401) (lf 109964048269376) (lf 1253401) (lf 1253401)) (lf 104465886920854) (lf 999917878962077846) (lf 3211543)) (node (node (lf 10805829787) (lf 139654083887216) (lf 10805829787) (lf 10805829787)) (lf 96111964126363120197550110) (lf 8265145767599913156766) (lf 3285391))) (node (node (node (lf 1122437) (lf 15704342535) (lf 1122437) (lf 1122437)) (lf 1384489) (lf 118211393151171) (lf 62129722712165)) (node (node (lf 1204243) (lf 117659019165736) (lf 1204243) (lf 1204243)) (lf 11745452199) (lf 5302214727) (lf 2089087)) (node (node (lf 7969714099905612644488) (lf 126457259802696) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 66524279119897) (lf 122610245001371) (lf 3326245)) (node (lf 53328528777241) (lf 140200551866527) (lf 15101272273) (lf 1187973))) (node (node (node (lf 79791760533807327459983364) (lf 12482723857) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 6789194545579406164104) (lf 128106595147973) (lf 69826572574799)) (node (node (lf 46732801155093) (lf 15033172020) (lf 46732801155093) (lf 46732801155093)) (lf 106114751783081) (lf 1712209) (lf 1974497)) (node (node (lf 102814874558611) (lf 14362116182) (lf 102814874558611) (lf 102814874558611)) (lf 4228341803) (lf 53332690034775) (lf 3211583)) (node (lf 2617548835) (lf 12953575609) (lf 60480052314150) (lf 1089620))) (node (node (node (lf 1417349) (lf 15435874321) (lf 1417349) (lf 1417349)) (lf 129204361715875) (lf 12175256455500821782594) (lf 140203907735727)) (node (node (lf 47832447049751) (lf 128655075131446) (lf 47832447049751) (lf 47832447049751)) (lf 270246767524872212) (lf 8855446076609772716176) (lf 3178765)) (node (node (lf 6241361941) (lf 131956428636256) (lf 6241361941) (lf 6241361941)) (lf 11658617006051033448476) (lf 123710025195735) (lf 3342667)) (node (lf 55528894341157) (lf 46734412128323) (lf 62129454243913) (lf 1089656)))) (node (node (node (node (lf 1204359) (lf 688135) (lf 1204359) (lf 1204359)) (lf 100616656707747) (lf 56630151012419) (lf 128108541313192)) (node (node (lf 1695903) (lf 10201366552) (lf 1695903) (lf 1695903)) (lf 1433647) (lf 6241755205) (lf 16175194345)) (node (node (lf 252219172996694036) (lf 123158187999296) (lf 252219172996694036) (lf 252219172996694036)) (lf 31339772813337) (lf 122060220711062) (lf 3162395)) (node (lf 10671579287) (lf 106115691405487) (lf 53332690051153) (lf 3162491))) (node (node (node (lf 1105927) (lf 983047) (lf 1105927) (lf 1105927)) (lf 26940786647049) (lf 7896134315035445444742) (lf 62129722662989)) (node (node (lf 14295127719955) (lf 126455112319016) (lf 14295127719955) (lf 14295127719955)) (lf 16040452263) (lf 7449862223) (lf 69826438225983)) (node (node (lf 7969822190145161560200) (lf 139651399532616) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 66524279021593) (lf 14698496154) (lf 3309863)) (node (lf 87046200935750735069642768) (lf 9371810785588751483038) (lf 59930162274341) (lf 11275378728))) (node (node (node (lf 7379454313395251101828) (lf 13422362641) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 8560118009301034123400) (lf 114912455614601) (lf 61030076833839)) (node (node (lf 83418980840616371454885892) (lf 16107044916) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 132504104607913) (lf 62128917192781) (lf 139654084690112)) (node (node (lf 120407194820755) (lf 14362280022) (lf 120407194820755) (lf 120407194820755)) (lf 12752216218) (lf 53332690001999) (lf 3178821)) (node (lf 11476967587) (lf 12953460897) (lf 130857454854342) (lf 14630821978))) (node (node (node (lf 1679533) (lf 16107044881) (lf 1679533) (lf 1679533)) (lf 1053937981860438178) (lf 129206509478091) (lf 140203773485263)) (node (node (lf 100615582834835) (lf 105565599039546) (lf 100615582834835) (lf 100615582834835)) (lf 34638307581975) (lf 5704810516) (lf 3293453)) (node (node (lf 10805813397) (lf 15704342628) (lf 10805813397) (lf 10805813397)) (lf 35738356244511) (lf 123710025162959) (lf 3342673)) (node (lf 92370051022980) (lf 55530505183301) (lf 66528037642341) (lf 1105937)))) (node (node (node (node (lf 1597587) (lf 14630469639) (lf 1597587) (lf 1597587)) (lf 127005875314855) (lf 98531217785703672605851654) (lf 7449960491)) (node (node (lf 139273) (lf 10201530392) (lf 139273) (lf 139273)) (lf 7449485359) (lf 14027432139) (lf 1085498367650955440)) (node (node (lf 88520954929289) (lf 131954281152576) (lf 88520954929289) (lf 88520954929289)) (lf 66524816023607) (lf 123709622395033) (lf 3178785)) (node (lf 14966579351) (lf 106115691372703) (lf 53332622934096) (lf 3277179))) (node (node (node (lf 581639) (lf 10200743953) (lf 581639) (lf 581639)) (lf 3837174995301750308872) (lf 1646665) (lf 1957999)) (node (node (lf 84672462880915) (lf 139649252048936) (lf 84672462880915) (lf 84672462880915)) (lf 35737416622121) (lf 16040730831) (lf 17114587327)) (node (node (lf 50029725442067) (lf 819284) (lf 50029725442067) (lf 50029725442067)) (lf 106115288604825) (lf 53332555816989) (lf 3244331)) (node (lf 106113677893785) (lf 35738356260897) (lf 486445941139210276) (lf 12214902838))) (node (node (node (lf 368645) (lf 14362001425) (lf 368645) (lf 368645)) (lf 10994736874783114616866) (lf 128107668971721) (lf 110621361574202983892762670)) (node (node (lf 30238247673875) (lf 105565330604086) (lf 30238247673875) (lf 30238247673875)) (lf 8855301943827497287824) (lf 114912858317001) (lf 3219847)) (node (node (lf 981871590655615122) (lf 126458467762266) (lf 981871590655615122) (lf 981871590655615122)) (lf 35738222026805) (lf 69825498701855) (lf 3162439)) (node (lf 29139809902627) (lf 5033730115) (lf 1071984270166769830) (lf 1089636))) (node (node (node (lf 647185) (lf 17046683665) (lf 647185) (lf 647185)) (lf 3288703019) (lf 120410416439491) (lf 8855513644349823500462)) (node (node (lf 118209782161559) (lf 119859250413626) (lf 118209782161559) (lf 118209782161559)) (lf 105015777091751) (lf 6308945990) (lf 3244303)) (node (node (lf 2214846487) (lf 128658296356966) (lf 2214846487) (lf 2214846487)) (lf 69823350956087) (lf 140202833862815) (lf 3342685)) (node (lf 25841275035683) (lf 97926681079912863791333380) (lf 66527500738601) (lf 11274616839))))) (node (node (node (node (node (lf 286739) (lf 12214919222) (lf 286739) (lf 286739)) (lf 56628540153895) (lf 1630279) (lf 66527500509225)) (node (node (lf 1302673) (lf 102264782405656) (lf 1302673) (lf 1302673)) (lf 4094009381) (lf 1053955576194228418) (lf 62129856946225)) (node (node (lf 6715326495144419672198) (lf 131953878499386) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 104465954168982) (lf 119311441649815) (lf 3227925)) (node (node (lf 6375596055) (lf 15704457322) (lf 6375596055) (lf 6375596055)) (lf 69823216705591) (lf 140202699612319) (lf 3309933))) (node (node (node (lf 172037) (lf 1106020) (lf 172037) (lf 172037)) (lf 6715398561535624495238) (lf 118211393167559) (lf 130857655943338)) (node (node (lf 1319057) (lf 105564391079976) (lf 1319057) (lf 1319057)) (lf 11879702695) (lf 5436465223) (lf 876603)) (node (node (lf 119309428007061) (lf 119860189937736) (lf 119309428007061) (lf 119309428007061)) (lf 66524816023605) (lf 1794139) (lf 3195173)) (node (lf 53328528793625) (lf 105015911309471) (lf 15101321433) (lf 1106053))) (node (node (node (lf 1122313) (lf 1187892) (lf 1122313) (lf 1122313)) (lf 128105521160357) (lf 468414498119122952) (lf 69826572574823)) (node (node (lf 46732801122323) (lf 688180) (lf 46732801122323) (lf 46732801122323)) (lf 91880723694654925561987088) (lf 16040714439) (lf 17114734817)) (node (node (lf 87421711769747) (lf 17046683732) (lf 87421711769747) (lf 87421711769747)) (lf 4228358203) (lf 12839366271999406604316) (lf 3309873)) (node (lf 8265006124671624773776) (lf 292768064666468384) (lf 60480119693350) (lf 13422362629))) (node (node (node (lf 1417361) (lf 15033573472) (lf 1417361) (lf 1417361)) (lf 129204227498147) (lf 8560262142083443769480) (lf 140203907735783)) (node (node (lf 30238650327059) (lf 123157516910646) (lf 30238650327059) (lf 30238650327059)) (lf 32989107363860) (lf 132506252353737) (lf 3211529)) (node (node (lf 4093911069) (lf 15033204832) (lf 4093911069) (lf 4093911069)) (lf 35738221977645) (lf 69825364418591) (lf 3162443)) (node (lf 29140078370853) (lf 111063963566275) (lf 57731273498697) (lf 16107044869)))) (node (node (node (node (lf 1204357) (lf 12886007872) (lf 1204357) (lf 1204357)) (lf 56628540203047) (lf 56630151028807) (lf 132506789159081)) (node (node (lf 1433735) (lf 117657945423896) (lf 1433735) (lf 1433735)) (lf 11611234469) (lf 5436448837) (lf 508967238281003056)) (node (node (lf 18143619768341) (lf 12885590080) (lf 18143619768341) (lf 18143619768341)) (lf 1515577) (lf 122060287959190) (lf 3227927)) (node (node (lf 10805829783) (lf 17046683768) (lf 10805829783) (lf 10805829783)) (lf 96114251527134608856825886) (lf 9371954918371161129118) (lf 3309935))) (node (node (node (lf 1220741) (lf 15704580202) (lf 1220741) (lf 1220741)) (lf 26940786663461) (lf 127007486173379) (lf 62129722712109)) (node (node (lf 1543675923) (lf 119858042454056) (lf 1543675923) (lf 1543675923)) (lf 12819226795) (lf 6375989323) (lf 8523735135)) (node (node (lf 7969822190145161576596) (lf 128656283091016) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 35737953443865) (lf 14899962058) (lf 3162407)) (node (lf 53330676293661) (lf 140200551833775) (lf 15101272225) (lf 10200743941))) (node (node (node (lf 79791760605864921497911300) (lf 12483436602) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 8560118009301034123428) (lf 110514274869385) (lf 69826572574767)) (node (node (lf 46732801187861) (lf 819252) (lf 46732801187861) (lf 46732801187861)) (lf 132503030849705) (lf 53331750412361) (lf 1974465)) (node (node (lf 120407060603027) (lf 126458199326806) (lf 120407060603027) (lf 120407060603027)) (lf 279256166205571098) (lf 53332690034767) (lf 3277119)) (node (lf 2885984291) (lf 12953575601) (lf 131407277777063) (lf 14362001413))) (node (node (node (lf 1679493) (lf 15436226662) (lf 1679493) (lf 1679493)) (lf 129205167055019) (lf 12175328513094859710530) (lf 140203773485287)) (node (node (lf 84022336846697872777953286) (lf 131953610063926) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1499191) (lf 51132995510293) (lf 3195149)) (node (node (lf 6241624093) (lf 15033368672) (lf 6241624093) (lf 6241624093)) (lf 1564735) (lf 123710025195727) (lf 3178833)) (node (lf 88253503491431971867082756) (lf 55530505150531) (lf 62129454243881) (lf 17046683653)))) (node (node (node (node (lf 1335431) (lf 1106004) (lf 1335431) (lf 1335431)) (lf 127004935774371) (lf 56630687883331) (lf 131957033337000)) (node (node (lf 1695919) (lf 126454038577176) (lf 1695919) (lf 1695919)) (lf 3288719403) (lf 7315497029) (lf 16175194289)) (node (node (lf 252215324504653832) (lf 12885721152) (lf 252215324504653832) (lf 252215324504653832)) (lf 66524279136309) (lf 123709622509769) (lf 3195163)) (node (lf 12819095707) (lf 106115691405471) (lf 53332690051105) (lf 3187075))) (node (node (node (lf 73735) (lf 1106040) (lf 73735) (lf 73735)) (lf 3837174995301750325284) (lf 8486430125394151096454) (lf 62129722662957)) (node (node (lf 10134659219) (lf 128654135607336) (lf 10134659219) (lf 10134659219)) (lf 16040583343) (lf 14027448523) (lf 69826371108926)) (node (node (lf 1269787) (lf 14362001492) (lf 1269787) (lf 1269787)) (lf 106115288719529) (lf 122060489179290) (lf 3326247)) (node (lf 106113677910173) (lf 9371810785588483047582) (lf 59380608049220) (lf 425989))) (node (node (node (lf 237585) (lf 13422960712) (lf 237585) (lf 237585)) (lf 8560118009301034107016) (lf 128107668906183) (lf 69826438291535)) (node (node (lf 86321931657363) (lf 983092) (lf 86321931657363) (lf 86321931657363)) (lf 7084346957107568115856) (lf 62128917192777) (lf 3162371)) (node (node (lf 120409073901723) (lf 139652339056726) (lf 120409073901723) (lf 120409073901723)) (lf 104466155389082) (lf 69825498701911) (lf 3195205)) (node (lf 11476983971) (lf 869299194036617376) (lf 130857454854310) (lf 15033171973))) (node (node (node (lf 918828892453732484) (lf 16107315312) (lf 918828892453732484) (lf 918828892453732484)) (lf 1053944579064430763) (lf 120410282221763) (lf 140203773485231)) (node (node (lf 118207768879251) (lf 109963645616186) (lf 118207768879251) (lf 118207768879251)) (lf 34088619008038) (lf 50583239688212) (lf 3326221)) (node (node (lf 87971467575444) (lf 16107044964) (lf 87971467575444) (lf 87971467575444)) (lf 69823350956091) (lf 140202833862871) (lf 3178845)) (node (lf 94569074278532) (lf 55531042054213) (lf 62129454227529) (lf 1187975)))) (node (node (node (node (lf 1597603) (lf 14630838362) (lf 1597603) (lf 1597603)) (lf 100617059360931) (lf 98531217821735768159698950) (lf 495455339819909162)) (node (node (lf 270353) (lf 139648178307096) (lf 270353) (lf 270353)) (lf 4228243495) (lf 13758980293) (lf 1040491)) (node (node (lf 119307817394327) (lf 12885884992) (lf 119307817394327) (lf 119307817394327)) (lf 66524279136297) (lf 123159866687688) (lf 3211553)) (node (lf 14966841503) (lf 140200686117047) (lf 53332622934048) (lf 3309947))) (node (node (node (lf 1122439) (lf 10201735192) (lf 1122439) (lf 1122439)) (lf 128104447402149) (lf 44535120453701) (lf 62129856929895)) (node (node (lf 1220629) (lf 12214255668) (lf 1220629) (lf 1220629)) (lf 62126769446959) (lf 13893198023) (lf 140203706269886)) (node (node (lf 32437673615379) (lf 15435874388) (lf 32437673615379) (lf 32437673615379)) (lf 105565532897448) (lf 51133398294605) (lf 3309867)) (node (lf 123705863938201) (lf 35738356162593) (lf 1892455) (lf 12482723845))) (node (node (node (lf 368669) (lf 14362484822) (lf 368669) (lf 368669)) (lf 10994736881380318609451) (lf 8560262142083443769540) (lf 132507192090855)) (node (node (lf 47830433718291) (lf 109963377180726) (lf 47830433718291) (lf 47830433718291)) (lf 8855301943827363070096) (lf 123709085573321) (lf 3227907)) (node (node (lf 1286173) (lf 128657491050586) (lf 1286173) (lf 1286173)) (lf 35738222026797) (lf 52232909938767) (lf 3211591)) (node (lf 55528088969251) (lf 40686628405315) (lf 130857387475110) (lf 15435874309))) (node (node (node (lf 385055) (lf 17046839422) (lf 385055) (lf 385055)) (lf 3020251173) (lf 129206509461699) (lf 9372026984762365821102)) (node (node (lf 100615985488019) (lf 123157785346106) (lf 100615985488019) (lf 100615985488019)) (lf 105015777091735) (lf 6308945942) (lf 3260687)) (node (node (lf 4228128799) (lf 131956831289446) (lf 4228128799) (lf 4228128799)) (lf 69823350956079) (lf 122610245099727) (lf 3162463)) (node (lf 30239321546787) (lf 112713432342723) (lf 57731139051561) (lf 11275395112))))) (node (node (node (node (node (lf 548883) (lf 12482723847) (lf 548883) (lf 548883)) (lf 30239724199971) (lf 47833655337027) (lf 132506789404873)) (node (node (lf 1433745) (lf 105563317338136) (lf 1433745) (lf 1433745)) (lf 7315234853) (lf 1679437) (lf 62129856716849)) (node (node (lf 7895918115861830975622) (lf 12483231802) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 101167352037526) (lf 122609976533143) (lf 3277077)) (node (node (lf 6375858207) (lf 139653681234026) (lf 6375858207) (lf 6375858207)) (lf 69823216672815) (lf 140202699579599) (lf 3342701))) (node (node (node (lf 303109) (lf 15435874311) (lf 303109) (lf 303109)) (lf 8486285992611741450374) (lf 127007486189767) (lf 15772237994)) (node (node (lf 1450129) (lf 109962437656616) (lf 1450129) (lf 1450129)) (lf 12819243183) (lf 6376005711) (lf 745531)) (node (node (lf 119309428072601) (lf 123158724870216) (lf 119309428072601) (lf 119309428072601)) (lf 31339638497305) (lf 6376104027) (lf 3227941)) (node (lf 53330676293663) (lf 140200551866551) (lf 15101321425) (lf 1187845))) (node (node (node (lf 40134926082057) (lf 12214255633) (lf 40134926082057) (lf 40134926082057)) (lf 128105521225897) (lf 468418346611163144) (lf 62129856897103)) (node (node (lf 29139004497941) (lf 14362001460) (lf 29139004497941) (lf 29139004497941)) (lf 91882494582086001678942224) (lf 16040845519) (lf 17114734785)) (node (node (lf 102815008792731) (lf 119861129461846) (lf 102815008792731) (lf 102815008792731)) (lf 4094124075) (lf 12839352759550854397980) (lf 3277117)) (node (lf 8265006124671624741008) (lf 292768064398032928) (lf 57181517430822) (lf 13422862408))) (node (node (node (lf 1679505) (lf 819217) (lf 1679505) (lf 1679505)) (lf 129205167038635) (lf 8560262142083443753096) (lf 132507192058063)) (node (node (lf 47830836371475) (lf 12214632502) (lf 47830836371475) (lf 47830836371475)) (lf 30789882642452) (lf 8855446076609906966672) (lf 3227913)) (node (node (lf 6241394717) (lf 126458870415456) (lf 6241394717) (lf 6241394717)) (lf 35738221977629) (lf 105784551419033653416149022) (lf 3195211)) (node (lf 55528357437477) (lf 1613893) (lf 57731273498665) (lf 16107217008)))) (node (node (node (node (lf 1335429) (lf 13422362631) (lf 1335429) (lf 1335429)) (lf 88858040197222780681601030) (lf 56630687899719) (lf 131957033582792)) (node (node (lf 1695879) (lf 119856968712216) (lf 1695879) (lf 1695879)) (lf 11879686309) (lf 6241787981) (lf 508967238012370992)) (node (node (lf 18143619768329) (lf 117660629778496) (lf 18143619768329) (lf 18143619768329)) (lf 35737953558581) (lf 118761685827734) (lf 3277079)) (node (lf 12819112095) (lf 96114251522628260181950494) (lf 9371954918370892693662) (lf 3342703))) (node (node (node (lf 1351813) (lf 16107044871) (lf 1351813) (lf 1351813)) (lf 26940786663433) (lf 127008023044291) (lf 59930565189709)) (node (node (lf 1812111379) (lf 123156577386536) (lf 1812111379) (lf 1812111379)) (lf 16040452267) (lf 6375989319) (lf 8523735103)) (node (node (lf 7969822186296669536392) (lf 131954818023496) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 66524816023593) (lf 14899962010) (lf 3211559)) (node (lf 53330676293657) (lf 140200551833759) (lf 15101206689) (lf 10201636888))) (node (node (node (lf 110512261243017) (lf 12885426193) (lf 110512261243017) (lf 110512261243017)) (lf 8560081976655523119240) (lf 119311039013063) (lf 69826438324327)) (node (node (lf 83417800140907063963435012) (lf 15435874356) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 106114751766697) (lf 62128917192783) (lf 1843393)) (node (node (lf 120409073885339) (lf 128657222615126) (lf 120409073885339) (lf 120409073885339)) (lf 105015911211163) (lf 69825498701915) (lf 3309887)) (node (lf 23092294615075) (lf 12953575585) (lf 128108608413863) (lf 14362386518))) (node (node (node (lf 1417373) (lf 15704342545) (lf 1417373) (lf 1417373)) (lf 129205167022243) (lf 12175328519692063703115) (lf 131407411994831)) (node (node (lf 84023517438318590189256710) (lf 12214796342) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 34638441930791) (lf 6174711876) (lf 3244301)) (node (node (lf 10805813403) (lf 139653010145376) (lf 10805813403) (lf 10805813403)) (lf 35738356244535) (lf 140202833862875) (lf 3211601)) (node (lf 88255274378863047984037892) (lf 55531042021443) (lf 66527500755017) (lf 17046741118)))) (node (node (node (node (lf 1597575) (lf 14362001415) (lf 1597575) (lf 1597575)) (lf 100617059377319) (lf 56630687948871) (lf 1925227)) (node (node (lf 927837191354318982) (lf 128653061865496) (lf 927837191354318982) (lf 927837191354318982)) (lf 3288719399) (lf 7315628109) (lf 16175145169)) (node (node (lf 252219172996694024) (lf 126456722931776) (lf 252219172996694024) (lf 252219172996694024)) (lf 35737953558569) (lf 123709622509721) (lf 3244315)) (node (lf 14966579355) (lf 140200686117051) (lf 53332689952801) (lf 3195259))) (node (node (node (lf 188423) (lf 17046683655) (lf 188423) (lf 188423)) (lf 3837174991453258285064) (lf 8486466157489772093574) (lf 13429734148749316948012)) (node (node (lf 10403094675) (lf 131952670539816) (lf 10403094675) (lf 10403094675)) (lf 8781505959783715651750) (lf 14027448519) (lf 17114718431)) (node (node (lf 17044376608787) (lf 14630469716) (lf 17044376608787) (lf 17044376608787)) (lf 106115288719513) (lf 53332555817045) (lf 3162411)) (node (lf 106113677910169) (lf 1581121) (lf 59380608049188) (lf 1089588))) (node (node (node (lf 368657) (lf 688145) (lf 368657) (lf 368657)) (lf 1400875) (lf 128107668906181) (lf 69826438291503)) (node (node (lf 85771907383428) (lf 17046683700) (lf 85771907383428) (lf 85771907383428)) (lf 8855234388183685070992) (lf 101553310987325458780586000) (lf 3187075)) (node (node (lf 120409073868947) (lf 123159932829786) (lf 120409073868947) (lf 120409073868947)) (lf 12550750362) (lf 53332690001951) (lf 3227973)) (node (lf 93469629776035) (lf 1597507) (lf 1071984270166769830) (lf 15033475168))) (node (node (node (lf 253969) (lf 983057) (lf 253969) (lf 253969)) (lf 1053944578930204834) (lf 129206375243971) (lf 140203773452495)) (node (node (lf 100615985504407) (lf 12482936890) (lf 100615985504407) (lf 100615985504407)) (lf 34088619008022) (lf 1761367) (lf 3162383)) (node (node (lf 1302559) (lf 983140) (lf 1302559) (lf 1302559)) (lf 35738356211759) (lf 123710025162911) (lf 3195229)) (node (lf 94569275629700) (lf 55531042086981) (lf 62129454227497) (lf 10200743943)))) (node (node (node (node (lf 873787397950718084) (lf 15033171975) (lf 873787397950718084) (lf 873787397950718084)) (lf 127005338427555) (lf 113812943986883) (lf 131407411765419)) (node (node (lf 401425) (lf 11274715176) (lf 401425) (lf 401425)) (lf 7449468967) (lf 14027432133) (lf 1040475)) (node (node (lf 101715094462601) (lf 139650862661696) (lf 101715094462601) (lf 101715094462601)) (lf 66524279136281) (lf 123159866687640) (lf 3244321)) (node (lf 8191210140627843104918) (lf 140200686117039) (lf 436900847076114464) (lf 3342715))) (node (node (node (lf 1237127) (lf 11274616849) (lf 1237127) (lf 1237127)) (lf 128104984289447) (lf 44535120437257) (lf 69826572574827)) (node (node (lf 29138736029715) (lf 12482723892) (lf 29138736029715) (lf 29138736029715)) (lf 35737416605737) (lf 14966972619) (lf 2089201)) (node (node (lf 10404224882845128286226) (lf 15704342612) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 105565532897432) (lf 51133398294557) (lf 3178801)) (node (lf 123708011454617) (lf 35738221944865) (lf 57731273252903) (lf 12483338298))) (node (node (node (lf 630829) (lf 14630469649) (lf 630829) (lf 630829)) (lf 102816082665643) (lf 7969930299079227113608) (lf 140203907735787)) (node (node (lf 30238650343447) (lf 12214501430) (lf 30238650343447) (lf 30238650343447)) (lf 31339638464533) (lf 132505178595529) (lf 3326211)) (node (node (lf 1946378261) (lf 131956025983066) (lf 1946378261) (lf 1946378261)) (lf 35738222026781) (lf 69825364451415) (lf 3227975)) (node (lf 29140078338083) (lf 13356277955) (lf 1908841) (lf 15436128358))) (node (node (node (lf 647199) (lf 92369177608216) (lf 647199) (lf 647199)) (lf 3288703013) (lf 129207314800843) (lf 9372026984762097385646)) (node (node (lf 118208171532435) (lf 12483067962) (lf 118208171532435) (lf 118208171532435)) (lf 101717107859607) (lf 5839044630) (lf 3293455)) (node (node (lf 6375612447) (lf 15436021862) (lf 6375612447) (lf 6375612447)) (lf 69823350956063) (lf 140202699612375) (lf 3318163)) (node (lf 56627600613411) (lf 109964384813188) (lf 66528037642313) (lf 425991))))) (node (node (node (node (node (lf 548899) (lf 12483354682) (lf 548899) (lf 548899)) (lf 56628003266595) (lf 56629748359235) (lf 132506789404841)) (node (node (lf 1695889) (lf 109961363914776) (lf 1695889) (lf 1695889)) (lf 7315365933) (lf 5436448843) (lf 62129722499121)) (node (node (lf 7896026205551422750854) (lf 139650460008506) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 855785096552431766) (lf 122060287959238) (lf 3162391)) (node (node (lf 3468267126628559306774) (lf 16107110512) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 69823216672799) (lf 140202699579551) (lf 3162479))) (node (node (node (lf 565253) (lf 15436144742) (lf 565253) (lf 565253)) (lf 8486322024707295297670) (lf 127008023060679) (lf 130857655943338)) (node (node (lf 1712273) (lf 11274977320) (lf 1712273) (lf 1712273)) (lf 16040468655) (lf 7449747535) (lf 1702429935492874298)) (node (node (lf 6789122479188201341064) (lf 13422592072) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 66524279119913) (lf 423388948615217178) (lf 3309861)) (node (lf 35736342732825) (lf 140200551866543) (lf 15101321377) (lf 1089553))) (node (node (node (lf 79790579942186610048679940) (lf 12215001142) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 128104984289417) (lf 468418346611146760) (lf 62129856897071)) (node (node (lf 46731190542357) (lf 14630469684) (lf 46731190542357) (lf 46731190542357)) (lf 97318524526761) (lf 8781650092566125297862) (lf 17114603713)) (node (node (lf 120407194837147) (lf 123159664394326) (lf 120407194837147) (lf 120407194837147)) (lf 4094124059) (lf 1826911) (lf 3309885)) (node (lf 1335331) (lf 292766964886405152) (lf 495453140528185382) (lf 688133))) (node (node (node (lf 1286277) (lf 1187940) (lf 1286277) (lf 1286277)) (lf 102816082649251) (lf 1663051) (lf 132507192058031)) (node (node (lf 47832446984211) (lf 126456051843126) (lf 47832446984211) (lf 47832446984211)) (lf 32988905898004) (lf 8855446076609906933904) (lf 3260681)) (node (node (lf 4093878293) (lf 128657893703776) (lf 4093878293) (lf 4093878293)) (lf 11658630518499585654812) (lf 105785658228184424664121374) (lf 3293515)) (node (lf 55528894308389) (lf 55530236715075) (lf 66528037642343) (lf 983045)))) (node (node (node (node (lf 1597573) (lf 13422878792) (lf 1597573) (lf 1597573)) (lf 88859811084653856798556166) (lf 47834057990211) (lf 131957033582760)) (node (node (lf 1433759) (lf 123155503644696) (lf 1433759) (lf 1433759)) (lf 96768634470564) (lf 7315529805) (lf 508966138500743216)) (node (node (lf 18143619751945) (lf 119859653066816) (lf 18143619751945) (lf 18143619751945)) (lf 31339772813353) (lf 999917878962077846) (lf 3326231)) (node (lf 14966595743) (lf 106115691405495) (lf 1843297) (lf 3252619))) (node (node (node (lf 1613957) (lf 16107233392) (lf 1613957) (lf 1613957)) (lf 57727649128487) (lf 127008023109831) (lf 59930565189677)) (node (node (lf 1812127763) (lf 11275108392) (lf 1812127763) (lf 1812127763)) (lf 12819226791) (lf 7449731143) (lf 8523604031)) (node (node (lf 7969822190145161576584) (lf 13422755912) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 66524816023577) (lf 122060489179290) (lf 3227943)) (node (lf 87045020344130017658339344) (lf 7084410014100092207262) (lf 1013431976446263456) (lf 11274616837))) (node (node (node (lf 7379382255801213173892) (lf 12886089792) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 8560118005452542083208) (lf 128107132035271) (lf 61030076833871)) (node (node (lf 83418980732527781374738436) (lf 15704342580) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 132503030833321) (lf 53331750395977) (lf 16175079617)) (node (node (lf 102815008776339) (lf 131955757547606) (lf 102815008776339) (lf 102815008776339)) (lf 12752216234) (lf 53332690034719) (lf 3350935)) (node (lf 11208532131) (lf 12953526449) (lf 131407143297191) (lf 14630469637))) (node (node (node (lf 1679517) (lf 15704662122) (lf 1679517) (lf 1679517)) (lf 837765199746654370) (lf 120410416455883) (lf 131407411994799)) (node (node (lf 87421443301523) (lf 139650191573046) (lf 87421443301523) (lf 87421443301523)) (lf 34638441930775) (lf 6174711828) (lf 3260685)) (node (node (lf 10537361557) (lf 15435874404) (lf 10537361557) (lf 10537361557)) (lf 35738356244527) (lf 123710025195679) (lf 3244369)) (node (lf 95119098552483) (lf 46734412161093) (lf 66527500754985) (lf 1187847)))) (node (node (node (node (lf 1335443) (lf 14362402902) (lf 1335443) (lf 1335443)) (lf 127005338443943) (lf 98530627489893313900199942) (lf 7449976939)) (node (node (lf 1187857) (lf 131951596797976) (lf 1187857) (lf 1187857)) (lf 4228259887) (lf 3984911095072614334532) (lf 16175145137)) (node (node (lf 252219172996677640) (lf 128655746220096) (lf 252219172996677640) (lf 252219172996677640)) (lf 35737953558553) (lf 119311441666201) (lf 3277083)) (node (lf 12819095703) (lf 106115691372719) (lf 53332555735073) (lf 3219847))) (node (node (node (lf 319495) (lf 17046757502) (lf 319495) (lf 319495)) (lf 3837174995301750325256) (lf 8486466157489704943750) (lf 13429720636300764741676)) (node (node (lf 10403111059) (lf 11275272232) (lf 10403111059) (lf 10403111059)) (lf 1450033) (lf 14966989007) (lf 17114718399)) (node (node (lf 32437539397651) (lf 15033172052) (lf 32437539397651) (lf 32437539397651)) (lf 101717107875993) (lf 53332555817037) (lf 3195179)) (node (lf 123705863954585) (lf 35738356260913) (lf 57181383196708) (lf 12214255621))) (node (node (node (lf 630801) (lf 1187924) (lf 630801) (lf 630801)) (lf 10994520702001000833058) (lf 128106595131529) (lf 110620845065368920025317422)) (node (node (lf 1237015) (lf 102266795671606) (lf 1237015) (lf 1237015)) (lf 8855301943827497320592) (lf 101553901283135817486237712) (lf 3195139)) (node (node (lf 837756402579759250) (lf 14630551642) (lf 837756402579759250) (lf 837756402579759250)) (lf 104466155389082) (lf 69825498701903) (lf 3342661)) (node (lf 1351717) (lf 4765294659) (lf 127558852591782) (lf 819205))) (node (node (node (lf 385041) (lf 1187960) (lf 385041) (lf 385041)) (lf 1417261) (lf 129207314784459) (lf 140203773452463)) (node (node (lf 118208171548823) (lf 117660227125306) (lf 118208171548823) (lf 118208171548823)) (lf 30790016876566) (lf 52232641372183) (lf 3211535)) (node (node (lf 2214846491) (lf 17046683748) (lf 2214846491) (lf 2214846491)) (lf 35738356211743) (lf 140202833862863) (lf 3277149)) (node (lf 1368103) (lf 97926090784102505085681668) (lf 66527500738633) (lf 10201653272)))) (node (node (node (node (lf 1089541) (lf 15033491552) (lf 1089541) (lf 1089541)) (lf 127005875298467) (lf 118210990497987) (lf 15973834954)) (node (node (lf 663569) (lf 100066832859176) (lf 663569) (lf 663569)) (lf 7449600047) (lf 114362968260804) (lf 1040443)) (node (node (lf 119307280507017) (lf 13422461000) (lf 119307280507017) (lf 119307280507017)) (lf 35737953542185) (lf 119311374549144) (lf 3277089)) (node (lf 1318945) (lf 140200686117023) (lf 53332622835744) (lf 1105925))) (node (node (node (lf 1368199) (lf 11275477032) (lf 1368199) (lf 1368199)) (lf 128105521160359) (lf 468418346611163204) (lf 62129856929871)) (node (node (lf 46730922074131) (lf 12885426228) (lf 46730922074131) (lf 46730922074131)) (lf 62126769446957) (lf 16040714443) (lf 2089185)) (node (node (lf 10404368998033204142098) (lf 16107044948) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 105565532782744) (lf 53332555767885) (lf 3211569)) (node (lf 7084274890716363292816) (lf 292768064666533936) (lf 61029808136231) (lf 12885426181))) (node (node (node (lf 9887797121271134814212) (lf 14630920282) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 129204361732267) (lf 8560226109437932765320) (lf 132507192090831)) (node (node (lf 47830836387863) (lf 117659958689846) (lf 47830836387863) (lf 47830836387863)) (lf 33538661720085) (lf 123709085556937) (lf 3350935)) (node (node (lf 6241361947) (lf 14630715482) (lf 6241361947) (lf 6241361947)) (lf 33539064504365) (lf 52232909938719) (lf 3260743)) (node (lf 55528357404707) (lf 13624713411) (lf 62129454243941) (lf 15704342533))) (node (node (node (lf 647215) (lf 10200973336) (lf 647215) (lf 647215)) (lf 4094042157) (lf 129207314768067) (lf 1974385)) (node (node (lf 118209782145171) (lf 126456320278586) (lf 118209782145171) (lf 118209782145171)) (lf 105015642742935) (lf 51682885550102) (lf 3326223)) (node (node (lf 6375596059) (lf 139653412798566) (lf 6375596059) (lf 6375596059)) (lf 34638576148527) (lf 122610245099679) (lf 3342687)) (node (lf 30239724216359) (lf 112163408068740) (lf 66528037642281) (lf 1105972))))))
set_option maxRecDepth 524288 in
private def p2158521 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16d425186bf07da075c12485470fde1e9404b86a110be15f442d851d09f60cdc4e6884694fb29d443d887714d2213c4338a6710d6178443780a50142021c042806306d629dc2e181f70d4629f44258847069e0bc413881d1049a092419e86bd0cf2183435d85170a8e13ec42d4a778c7629da53ec36b14ea21ec421887714d2213c191885706120c0406b81211076032408881ad0d7e218a53ac69b10dd299e43b886710de29d42f888730d7a299a53ac86710ae210c53a887694f718a453bc6bd10e529d6191886f014a028453a81d703ce20fc53b824d0c0e1824439885314f318a436a4a77810a018c0fb8213043209c442382f306d60db41a7884a94eb029c05089e10b6a16dc429862907ca21cc536845f0d7a1b24201842710f6218c42d855309f129ce29a84ec94e318242e84a6f84320c22374c6e900bd29a6534886e94db1774302860710a620fc535c1e713c129a63608a678d3621ea532c0a501460c2c1898a6387a60e3c4234a6184a208644234a5f819213ba36ac5f714ad1b4e36a86d294bb103427c4a5b8be221ca52cc0c905c5295e1f985b294ab020432b86fd0efa1e2a3b1c7930ec5294e1ef849b07fd294610c8250949f0ccc1804a4d8a1611342884a4b884a1742524c6050ba5291e50087c6948b07dc2ed4a438a92166a520c4030bb528fe0fb82f2947b07dc2e94a3b83ee0c1251cc39b060528de1608238946b27ec3eb4a3381020e243a5c6fb0f121d2a518c5e7145f10342e04a2d8fce28ac19487b29457009401182e50f651dee3c9877a94530b241e946ff8efe1b7e04086df0dfd289e1e286850b3d2896269859e9447134c2234a2189a6287e2a3859e943b05541ab4a1b8aae1aca50cc6430b81285e32185df0b8528561c78302942708642e94a11874a0d42507c4270ba1283615780949417144c2854a098ad2142a388c7930e21281e0cd83b2940b161404a47138f2e1c4a501c47f0a612806013802309e127fe2bf851093fb17844fdc027004a16da4fcc57d0a2127de20585c093eb1e3c39749f3804a008c17249f1882a13e425885c093df109c2eb475d8f1e1d724f6c41509f127ae20185c093c30fcc2db49d1898627424efc677098602524ebc26d0c4d27461598094937705340aa815313760074130826700e611bc04a49bb829a054c239847900e6097404a49b988fe09b400e46d990c6207c3ea86d912ce1a8434d895512da277c4dc86c10d7a24444b5896913ae055429589ab0d76258c1b583a513a218a42f888e308f200742da81d71375275e36c896713721a844f049b98db2259c350895513d614a40aa869b12da207c43189d7074e15f42a387d512c625ac35e8969069e18a42f88267003a16cc1f289b893d71b644b3869b12da207c43186a112aa275c1d3835093bf1b644b3869b12da1ad44ef49e38406170a4efc6d912ce1a6c4b686b70db2259c3508955135a1b644b386a112aa218c40f834f06a20ab40a9809493a30ea41d38094939b03a407389a893470d3429946d9926e268c4b689d1139a277c4a386d912c5277e30e826b04da0994431881f0faa274c04a84bb08f612f4288801d0d7603cc1ca8471016602dc0e2817300e5274e1d485870d75268e4e689d104d609b4431881f0faa27aa36cc4f513a2273430e826b04da218c40f87d513c61af4488896b12d2277c4d188c906d60d341d483a507da0c8c04a89d311c6128425d801d05ea1b6406b85b1017202ec17249a393a22734135826d10c6207c3ea89e31222268c4b486bd12da27ae34e895508fe11f400e809502aa27a61a889e7833614b24f2c1550a59278e4e889cd04d609b4431881f0faa1b044b6869d12aa11fc23e801d012a05541c9835093c314b44aa49a393a219fc1da89df069a0dac4e6826d103e1f54464896b0da20c8c1d483a513a6238c00e82f5134613c24efc9d1139a18741358863103e0d4436886bb032a12f404a49dd81c20bd24ecc3f309d91f4e10182f28db3251c430881d0fa625ac2f8831905ea0bcc2da80e701d207dc0e480090bb61b5c36c8964939b27441358863103e27644e6896d0d3a25540a9809513b7187c262852a939b187c4e889d904da0994431881f0faa18e44e6865d0cd605140a7819503222594039801d131e170420183e30a220fec4a3840d1249276640f886313b214cc4aa869d12da0d441d489cd0c3d276629889550d3a25b435c835093af160c2c080948db31b6410589a4938300240f489c093a327441aa49d5874e0d5a4e8c34f13a218824e9c863103e11fc23d8955012a1a741d3896c93a3064c431881f056602544e7c4bf0c492736339867101291bde37b89cb80be1bae36c86ea939318ec2e149c78daa030c369c6d30011271623f8624938700244e0c05f0da626fe3c986e8937b17c42da49bb86320bcc0fb81d4936f26dc37a49b9928e13e420183e2936f1e4c3b549b5880613e24d9c47d1363160429549af884e141a20ec41d08f20f8a4d6c4bf0a5526ae35d834d0a5926a6104820b134f002404086d70f2e1bda4d2c6f70101268e06b80bb0171268619b812e933f03e4286499d884e08642eb499b919a179c4684999864623624cbc32d113d265649d85e7127d264e4c888d9064622ea4c8c313063222fa4c7c98d12ea25f42ef8986931b26344b785e712e526362f085f112f5) (ReplayFast.packedGroup 6 0x29f446e835307a6067c4a08b5704a21b044a18b4303ee2ccc49d821716b622240708a8c96b7204c42b81b5012a109434d893d0cda17425acca7d11ba0d4c305893f0c1224ec42a87c710221b044a18a191666105420989cd0ea92d5e021804d1112038418e811496ab01342324b538eaa2d025a8c6390d7528165028b418d82250a502c0d706a61d563668b408e97204c42b82f701ae28121a9c81312660d4c49d842710ae1d2c1648755140b14445028aab1285281635a8a048eab1d2c164893306a624ec304842714fa204c5a5881310ae145c02680f708c6025425b85068e9724cc1a9893b1026215c3aa8609084e145c026825108c6085c286850701ee12dc04a47418d3624f21c5c6450c8e02043a5838a86a71d041a989330d82250c5a88b42936f26dc0404b519432100c5a8875590ae1b343aa4a0593a6281435d4b5185921444555c81310ae2aac34e80950afe24d25a3c26d069d1d561a881c107a51d0649c83531266145c026812f14fa16ec40983d10e82182c1288253039e089c154834e8e83145c026812f07a229f446e83b510aa1f1c49f86c11286190c21c8229168e18c43198b33143207dc10584030492075c2db83e507ae0fdc22e875509921e3c346874105852d3e05a835096972bf408189b983220d421a9c6c112662d2c4a18a7d15fa1a7449a8813020615fc0c889b906a52d2e49c893310261f2428b804d01e62d2c49f82d10c16094c12881d7039e007420f8461169b0f942db49b990261f2434d869d127a24d44dc852a969724e436089430c860134499851701ee204c42b87c9069e2d1c314893d143209b413582650806025428384c5167a187a5a3c5b50d16170c0eb8b46969315f435d4b47856e07dc12441c1831205b40e04b45809a06f428c812e96871b2c49f4b3b8d16075c15b824894fb29f44a04aab8af61a7449a4a7d94fa24cc1998301043224ec0fb8b43123e17b45558333060207dc10c893b142a04044098857042a025459d89430b86204c3e483330602084450a80ff003a215c10a8101012a086449d864d127a11ec30f4b4386660c0410c893b1686178449c4b4386660c0410c893b102629f44998857042a2854080809503ee2cec4a185c30c72204c42b83330602085450a8101012a086449d8643127e0b4430584dd0d312cee2c28b4294fb29f44a183330602086459d86c513292cee53e894306660c0410c893b03ee285406b8b3b16872aac35d4b3b8a8e13ea53ec333142a0c0453e82191276190c49f80d716752d0649b8b3f8aa613ea53ec3330602086449d8a1501ae29f44ca8b3b967613ea53eca7d06012cf6238847b00e600740a483509677154c367893696730a8c1e94b378d82242a59ac4170e7a1d663c987589667190c2e14b3184320c02597c5f515712cb610f83089657103427f4b2987462742593c5510b3e2c9625184f8964717842e24b21873203d41814b1f86da0bca506c03f14192c7641980948deb1e4c37a4b1b87be120a58cc54909f12c5e33188728f0f1e4c3c34b1583c62c4e1b182e09623020407586fb0f121c32587c36b0d752c361d2830896170fcc21f4b0985821a3a573c0a70142100c2068ae6960f177c2d94b0586d62b8a581c83b01f2211a580c6c1075d2bfe1c1836d158e21ea57ec0b706a12bee26981ad0b412be60f382e495ef04a441d4af589a610fa579c2f5139a0bca578c6f901012bbe20684fc95db02ec575c0d7024d29861988a61107d2ba6571850a95cf11744294ae58c5216d2571c0d705e92b8630e848295bf19f430f4add865e2b1a56dc63b0b812b661b582f295af079c2da4ad587ca1172569c22b0d152b460648842959f03241724acd89a61662565c0f9066a04ba564c0f9025d2b1e360884e958b08242e14ac381460284185832f025e20ea560c1ad0b352afe0f385b6957b038427d4abb81ae13ea55cc2c10d152ade31c85c0956b214c559c5f713c12ac60d1859e94c30294050830b063a2982557c0a5014217742fc8253107d288e1f98a22955b134c3474aab8c72170a554c21f03a92a9e11583be954b0fc42d94aa387ce10142214aa181c22a7e1b682f4953b18b454dc3f50b6508c61188116834f18a42f885b2818b069c062811095330d941714a978306269a54ac0090e5a1b5e3cb86d69527029c0508609084e117a548c1ab0def1bdc0404a8f86160bda546c31d05ed26fe02f89bf0e552a2e141827d078d2a2607082f6950f134c3444a8585c605ac2774a8386ee2a0607482f494ff06941bb83c494f703141714a75819213c2534c3590781299e3f787a5012e036406e89a885f721bc43b884310ce29a44278a6710d629d443d8a7b05f620fa53ec1f70b8529ee2f081e714f616d253bc32306b20b8217dca7510f629a44278a6710d621bc53b8a7f14ea21ec43b8a69109e219c533886b0bc221bc42b80a50142170c2e081f708062a040eb824905f61ae405281f7014221bc433885714d2213c533886b10ee1784421832308062a040eb824914fa29d443d87ef0f4a025c288885b13e2104c35f851d066e211c4e682f485f7048417d833c9503029c05085b50b6e278431483e510a621cc305845e94ff29d443d86bd14d2213c533886b10ee219c2f0886f14ea21ec53b85c303ee170442b80a50142021c04288730cf218a434486bb0b66)) (q (ReplayFast.packedGroup 6 0x1460148050809f00a4027404981320122023c099008d012e04c804a809300cc02440478066011a025c033009502563d18094802b005404a401380260252008c01101290076417801c9017205c00e480790260072401c80b00391ffe401801c8ff7207c00e47f7906600723f9c83700391fc6415801c8f3f203c00e479d8ffe00723cdc7f700391e66413801c8f2f208c00e47958ff600723c9c80700391e3e40d801c8f131fcc00e477d8fe20072045c08b00390226044801c8083010400e403f807e007201dc03b003900c6018801c8e9f1e7c00e408d811a007201ec03d0039017e3a7805e80131d3c00447298e9e1ca2387c74f0e1d1cce3a7873281031df404047678efa1d9a377c7890ddd1b763c486dc8ebf1e243af46e78f121b9a36dc78f0db51c963c787248e171e3c38547038f1e1c0a372c78f0dc91e463cb87908eeb1e5c3ba47658f2e1d9239bc7970e6d1c8e3cb87228dfb1e4c37e47358f261cd2395c7930e551c1e3c987068d4f1e6435347918f2a1a9a37ec7910d4d1bee3ce86a68de71e6c35340818dfa0202377c6fb0101017e379805e8ddb1bb402f46dd8dde017a004c6dd00111b6e36d80088717190c1c549cd806a27324d4c0371351031619080c4946318ec5184b2980822ca2590c33516412d7e2f28ad696af0c4c4f949df8082277a076c03501d90b1604e82c4835f026c0d741b1813606c2067c023019d034601180d08587027416141eb804a07aa0f6c02503d903ae01a80ea841f00dc107420d806e083220bc039082d106e01c841a883300e420c43f9804e0fe21fbc02707ed135604f84d48093008402440478042011a26bc09f09ad012e010804a819b008c0664b5385162d4a5a1c0a51685139e05384e6886f010421b4431808210c221ac041086910ce020843287fb00bc1fe405180760142274c0a709d1139605384e481ab00ac06a42d5814a0b52169c0a505a50b6605282d885b7029416d41bf814606fa0e2c0a30389013e01d804e93a301044e84103807a040a082c03d0209088e01f8222820f00f408342d7814a0b5a0fac02d03e9070e05181c2844f00fc1134225807e08921ffc02f07fd1006017840083e700b40f941f1805a07c20e0c0a303812d160158b569637126c58d4a53805e294a5a1c28905ad2d060d6832107812aae026812e872b10bc2ed410f821e2aac1ca89431026215c1c88393012a1a7434d8935127a2cf623e866d0c3d2ce62bd8b3388fa14aa555c9390d9624ec0878395128624fc4a0838f11ba0dac36689370c861784461831314321acc17a84030a8e154c06b85111265043e3658941021e29f649f85f1127128160268130937706541a8475584ca0d3a37ac6f501011cbe264859e821f043c5a146f98b7e0bca1a9c29f053a0bca087ca7d11ba281419c88891682043c3aa8932821f2d041a9891f140a0ce44448a7d11ba230c366893709a62aac269830b10aa204431c864b0c86192449d89bb0346020437c878f0e5e043c2e985d103ee100c17b810d0889043e49d830b0452204411f85db1272100c222810d021e0bdc17281e1041d28161a9891f0d8228144998b330d9a250c49b84d30aa61a342cf82b716892cce36686c1128618f449e8643127618e41a9891f140a24cc599881310ae1f2449b84d30aa6167c0cf83d3059a0d3c30f826d0ba22cf45af4a058d82250c5998353123e1b3449b84d3140a2aae5558688940b204c42b87c90c72190c49d85d11376174c217842d033e280c59c8a0501292cce1a9891f0d82250c366893709a62ccc344868d056e0f4c0cf859f0aa624cc555caab12712cce1a9891f09a6204c42b87c90c72190c31e893b127a2ccc49985530b3e067c1e982cd047a0d3c30f826d167a176c5afc3e108612cce321893b0c7a24f431c8353123e134c40988570f9226ec0cf83d3059208f42ed842f085a0d3c5998094940b28141a849bb9026215c3e4859f0a8e153449a852b0a5a26ec1a746f180be1df43784b4b8aba13e2599c35104da28160a7801c8daf1b5c004435386a624e23a5c4030a1d0d4e1a98a7d11ba0ce44448a050e951bae161805f0dd61cfa3a5cb4312662d2c1a9830b14fa23744618439076a08a442a88110d82250c5af86cd126e2aac5b08b331276109c3a58b3583ee175a599cb3304162cd25b0c93316be10e4114885510220a4459a893b084e085c2eb4b35966a2862555c69d126a204c42b87c90c5224f41a7826b155614ac4dd852c96bf18e43218a0f12752d6e14b829505e52d2e1a9830b14fa237419c88891696038417a86c112861abc27d4b4b8c1624fc304893b06a629f446e88c3067210e41da82291026215440889330d9a24dc5ad894316662864321820b08062cd45af8aab169614425afc629127a2d76135834e966b16d42d9868b0d1207a41eb82c3099a2cd25adc3b5166d1d4e3cb875296b318a449e4b57816a05bc06a4b5383a207ca5a7c04d024d2d160cf83d29407074c1a7435394fa23741a98a03111228160708b5294070d4c5028b5716b20b4449f83d10592204c42b87c9009a2d1409389370d82250c34d893d16b607dc599893b04262d3c21085d10cda1a7404a893502a6280a5a7cb4f00392d6e36089430aa62d6c49d89b50bad1d56070875496b729f446e86c11286154c3aa864316660bc43594b5796b2) (ReplayFast.packedGroup 6 0x33ae15d83530d1933a6245848d09d9339e67283c102ca05842774ce582d6059c2774ce38a2e142a670c1f700d200a4016829103fe082c16b87b10fba18241264cdf8d1a0eec2d04cdd85760d4c3454cdb8a922b3266cc6770129335e10a8397060d335634d87e0962707a45894cd384d61882668c37905e5333e27582e4999b196c60044f385ca16c42794ccb89c61192664c4270fb92b5e2fc8ad6998f035c662c19f024d330e27d87cc998332b43f64cbf80d200a4016824f04a60a8c16b4cbd8d821fb265dc2c1046532e62068ada996f1a743c74cb597ba07a40f08cb3819632c61fa8caf87da270a656c69f0f7932ae0c781c2995307a42da4ca7882610544d34ca58a8e13e2651c3dd086d32860f388b8993f0b042ff868c993b0bd464683770de9326e1d2834e99331b6435288fa992f1b6447d47f790c6004c00887f6938307844e04c958072272c6474c938b0a19d435d4c918322040a647c4ad030a2692646c2f505360bda202c40509f9322e05e82e29913004c00a803c990f06f40984827864e209a642c65b0ba5320e04f8099088e2142640c6cb121531fe0e5827b04b131f62f888ae98f703240894c7981861b6a63bc32114b131d62fa8c708dff1bfc2b24c7387c212ec2184c7183ce2b92637c76b09a908d601980371042079c11a4c6d813e02743464c6b97ca079c4324acb837a14545654c69807200d427e4c6789aa319602f8770938f271c3744c6387ea18c45e34c61864e0c7c48d4c5f9056255a62ec513135d316e1e6830683f307e462cc69f11a9315e1958c55835a0f12629c517176d3146319868a989f076c05f4c4d83fa170a60fc6310c662ed637286ec83f31a7c45c8879106a1fac4b6898b064e250c5de8c1f12ee2dcc0f3882710560b941a2891d0192030c4f085b50b6e1b2c24983ed09d6262437686dd0dca1b6c38f8049039a08e40fc8687176a312e2cc817d0b41312626884930d11311e20284f8988b06ac0b4859a98871a8c4c24c41815603b2615cc2b036130fe04f8b7a987b07dc50b4c3b86b22e8a617cc2f0a5530e638180ce986f150461ac0cb09dd2e462cd859902f206bc2688b909867134c56681650b3d30c63658910985f06542984c2d835e30ae377871e9853167c246859a984f08842ed4c2584360c025cec03900662e744064c238d9623aa53dc48908d50d861b08a7a984307dc2e34c1f864e2f3a60ec6cb0fc92ed65bd8bb498370fbc2234c199086004400a80130f39042e085859a982f06142a889a4982b17942db4c1380261e52608c0130fe52d5e5ab87b6973f2e7c0674c0f815613ea606c4cb0b3d02be05784fa981712bc27c4bff8dea2ffc4d24c0991a2190c4664c07919e18f44684c058dea26945df84ef09da0fd41f686e901821b5a601c3f3088530063028a0e817f1bd44d28bbf09de031c05f8bff8dd20fa436b4bfd977e297a5fdc6f5134a2bc436d86e9177e0fa25fcc1d304dd2fde06580c30dd21bb43698bf58dca2fce0fe804904692fc61ac8b4097df24741b688ee97db03e45f5c517084e14325f4c21f085e2f2a5f3c3f309e12f9604c809d04712f8e14c829d04652f8637a89a50dd22efc1fa84f297bf1bd457889a50dd22efc1f486db17bb030c27743e987d213b25cac2f506a62e540764bdb818613c25ecc3f30b712f5e321891497ab098c3104bd386b22f460d283c0979f0d845e6c0cb05c52f2e00a8011007d2f2631884d10d112f1e0f385b8978b12f458d4b8d8a762e325e1c65b0ba12f0624585a0977f150429f89ca977b0c9c5d44baf8a7e2eba2fdc5fb13c12eee31a805f0f092ee643488250ded2ede07c850a976b06bc2d04bb3840207f44d34bb186b20b8a29bc537175f133c2cc4bad85820efa5d5c0f906052ea61af81e305c12e9e3ac8750974b0c541794ba385820c7c1df4ba1957a23aa5cfc7030dd92e7626984449737027c04d859e9733258c4a4854912ad217e42f80150022004c3c7400987f200243ab4b978d4a25825cac70b15e12e4e0d78b918dba1c7a5c7c53f171b0fd42764b8b918e15244624b8997120cb4191889c9713228c19388be970f2e1c18d832711752e1e44e8313113d20ae1ac882a970b1a7c34e88f897032e045c189550aba251a5c1c54d0aa625125c0c96d12a615244b04b7f8b0a161c00a4b7d896e13042314b7b89a2133437b4b7981c213fa5bbcb77113e0cc44404b77863a0c6c43e4b75832a05625b9c9770bf222e25b8c21d0bb52dbe136862096db12f430f4b6b808200f42864b69896e139a5b3c373070623625b2c19502ad2d8e262867d011e16325b0c08d011216325a9c6910c3d2d0e0cc8104943317d42ff897480a302840284837906e227c18b887c906f0cac18a8880906701bc0ab482f808200fc2ed482b863e209e0f382e0904711fc1f1481f835a0cac1e3481b86da0c543e94817862a080c11b8abd0091204e0f285b49017177c50c401d8fca0072403c7cd1015200e3e488068fff1f0440147fb8f721ffa3fbc7d50ff51fce3f487f68fe31fb43f947d18fc21fc23cfc7c50f3d1e763da879c8f371eb43cd47998fba1e623cbc7d90f2d1e563d887948f271ef43c9478f8fa21e3a3d4c38f06a102563d480948f131ea43c4477d8f4e1df201dc029007500c63d080308e9f007c3a7480f805a2d4a3d1c2a11685))) (q (q (ReplayFast.packedGroup 6 0x3c006800b14d2062a20dc1291956142a117c00f001a002c40184c70f821ee411787ed06f2057c3ea8067038613d411687ad061a00ac014800f001a002c3f985ab05ea0bcc06b8129024e145c19d87c504521f641f985f713c213c416f81e901860f040d2841a88830d8c5df422f8016003c006822f0afa1e3c2c2809500ce2dd4352879313aa1102267c26b06ad110635087e0845f131c0af80670386332c57084c70f820d941b1822d0f5a1f240af87d50f720c343d3802b0052007c22082f505e6035c1178129024e145c19d87c50452144420187d907e610fc22184cf0dcf2ed4023444189ea057c3ea822d0f5a1ee426387c1061a1e9c0158029003e0bd417983c501ae069409481270a2e0cec3e282290836000c0618bdd09e20b9429f83f30dda1c940f6441b8f4e1e8400f80ed0e121c345df89cb0dce1d7c2678baf07de0fa402386d708820824256841a9997131c0af806703862b8460d4cb7895a170260dc4f502be1f5411687b9098e1f0418687a7003e0bd43e482e105c60f041df8c1b04fa02ac0d28bbf0e1203b260dc15f0faa131c3e087b9061a0f040d283bf09ea08b43d6802b0052035c09481270a2e0cec3e287c904522f74076870905c20bcc391827d039227640f64bcd861a0bd2574c67519b12b8626387c10f7201a4007800d00160dac1b68793069e2b8435d4ae395c628220afc00b001e00340af88070d7e1fb45748569196d2ba626387c10f721afc3f68379045a1eb4005800f001a057c4038515061a2ba2541c2b30765275613589d48e330c34541415f82be33b22d5c365179910163d0801f05e20724202422f856e07dc014802d0bba08bc12687b089d3158420484f882bf002c006800f0f721f243f984c70f820c341bc82f501d2035c11687ad02be14643e2858f005600a42d58127067608a4364801d09d233bc3ec871907e60aec27883bf05be16da38ccce70f4e1e8400f89a50dea1b8438c804703620f041b189cb19d2306a657c19f025129a6186836d14d12b8615680950ce209c254bc7b909ea131c3e0830d001e003400580d7020e064417a819706da062e1a8879282bf1f64263822d0f5a13d40c5833b001e003400587f315c21f243dc84c70f820c343d387a1003e057c17082e514ee0d8c1b280c30b6e0fd41f686f10dda1cec36d85b5152e0fcc3e24a978f72131c3e0830d00d200a4007800d001600b454b801d0c5232bc2648ceb04b607340fb82090fba18242e9824d054e0b5a657c02f0052003c006800b08ba119420186090f3208245914ae1801e003400584e90bee1f9454b879e82bf1f240f081e90452163c11687a70f42007c0af87e5152e1f141f989d90daa13c424a80cb01861bb437286db008e2a8a54bc02f0052182c665415f8f72131c3e0830d03c207a43d387a1001e003400f800b152e1e644f88ae10b6633741fa83ed15e60ddc57889a50db6272c0618bdd01ce057c0584ae183c207a43d387a1003e16c431884ed09e2032c06186dd0dda1ddc36d85430826149427c4a9783c207a4114822d0f4e1e84007800d003e002c54b86290b6218c43e884ed09e2032c06186dd0dda1ddc37286db0a86011c34e852515461fb427c879f0cd6100c5384a97898e1f043dc830d0f4e1e840178029001e003400f800b0daa16cc66e879f07da182423284610992100c34484fd09f212c40738a96831700ac014800b025a04c40c58106880b101436b422d898e1f043dc822d0faa2b841bc8cec95c31f643dc87c90192131c3e0830d001e0034005822d0faa2b8417281e70f620784682836506c6042419e87a70f4200a400f802d05ea0bcc06b80e101b207dc403824f0492177415b83c5021a34243c7853b195e13c2684c56914121444289840318061f12682c00f001a002c52c880295c3297c3e4422d801e003400587b9098e042419e87c1061a00a401681ad15c20bcc1e281f7056e09243ca822d022e03244014ae180160034007880314be002c006800f0f72131c3e0836d0f260de43f6837706ea0dac18687a70f42007c03587c91a0a296429a853f0a82201c1b1878f139615f41a789a50a561aec2508ae09a0f152455e4d058f72038426387c1035a0c3467dc0c9022132561b18c94898f131c3f44c1d81922be22fdc1e70bf5131e3da8cfb0f72131c007800d00161e543ec834103ce0c4c56b82e505c2059c1da87a7003e0a1c1b387470de218c460e4d03869e0aa41384d01870e037417a4cff805e00a4271851308c9131e3dc8cfb001e003400584c719fe1e6a21ec117087a135a67fc00b001a003c1a083b510060c4c0648a5905ca0a0c67ec0c90f4e007c52f84f102d6124459cc36714431b743a244e98be21f62263c3390d9a1ee4189802b00522ce4093819f036a0f44007800d00161b2c00e87d519f61ee40348067005201ac016824904a607dc179836b06a20d3c0ac82a904e20254113847d0c1219b42e687c509d228842634b39867233ec3dc831300d2019c014800d001600b406b82f505ee0dac0fb8351069e09240c882a1020e05641388b390129321e0158029190d33ee3608cc088d30f642344cf98eba106267bc4150b8133d607484fa99e7054c299861d06ad33c6025811297a70dc45e94cc381ae03e46614a1b8c92286a677c6490ac21aca0b1c3c502c60efa676c6bf0fd9) (ReplayFast.packedGroup 6 0x1f443c981f706020e8c1d080950cda1f825a1c67f037a003c006800b0bba1f240af8cc70f3218346858c8706021f640af800b03ee08542e18a170c721fb435d85470332330c04a85851685342e007800b001a19fc66387990fb21f040af8069005600a4016836b054a09240fb82ff142e1fb41d287bd06b229641e087ad033e2d3a663c15f00d200a40168cc69a130aec61f4ced8d3a33b2682c6bd0fc933ae2a484fa831b057c033811b038606341814cd98d3e0e3c3c94cc18fda057c1c78cac995f057c18180d701f22bbc3e641bd837a1fa25bac47d1597197c30f41bd998206f43ea8acb0f5a0c2c0af8b7502be321c07c8cc30f9a154c65e4c878606057a0dec30b001e00340058c870fca33643cc8caf037a1ffa670c0f90a2a14321e1c15f005600a41b582ff198a0f0a66cc30b02be00a401686cf0f820cb43d886070432093a643c30b02be003c006800b190e1f7466c8b310f2a0c9c3da4cd98cfe336466ecb7502bd1f860af83050bb6035c201842f0fc13366185815f00d200a401687c1065a1ec4663c21916620a941244c87990e33063e08caf86461ed2643c30b001e003400581bd837a1e6c565c3290f6906f60af80291596321c28c81bc995714646434c958ce2160435d42a5854a0b5a5bac39b071e3302575c33501f22852504c0f90a2a2822570c3a50d752a9e1d583ad012908961578224937f06b467d47e189fa1f3228fc7c1001e0034005879502be07dc3f0836b0a3d1f860af8301061203e419f451f874a1ef41ac8aa714ed06f63e2802b00521f3428f851b081a06f457584fc8f731cb410644c78536131a37dc1c905c117264df820c898f0a541df415f82be1ed2220c1ad158210162d084a509ad0b4e34383c6845f0fd42d9822d892a13b20c5ccb10b6d057e0af87b9098e1f0420287ed06f21f820afc22f05a6131c3e087b9080a1fb41bc815f045a1eb41868067005600a417a80d7024e067c0c581c2845f08bc3e6815f0faa10143f68553098e1f043dc8379061a1bec19d86b305e618e427c85c9080616fc22087dd048a175237dc4050fda131c3e087b906f20c3451f42d3898e1f043dc84050fda0de41868a3f15c2063411687ad005200ac0cb8127011e131c3e0815f045e1f343dc84050fda0de43ea8553061a01a437d82d3048a1acc17984f90c7216fc20185d50fb91bee570818d045a1eb4014802b032e04a437d812695c3131c0af822f080a08b43d68067005600a400581c3020e0ecc0948127054a0abc37dc4410b9308bc0af851a888308bc3e6815f0faa10143f68553098e1f043dc8379061a00a4007800d001600b419d824d0c121e6435982f30b7e13e220dc4d30d191016005800f001a200c20d84c70f82057c3ea87b9045e1f3418685c90fc21bec3d387a1003e16ac65582f709f613f45ba8c1708822b8406184ed080a0fbc64a82e09957002c007800d08361e4c263815f0b921f841b5822d0f5a019c015802901ae04a40e1818906a11f863dc815f045a1eb426387c1061a019c015802905ea035c3f081288df71ee411687ad098e1f04186802b00520dd45ad8c8d078a035c65745c98f7208bc3e6815f0faa131c3e0830d045a1eb43e486fb04520cec65585c906ea07fc17945c9898e1f043dc830d045e1f340af87d5162a16ac38c800b001e003420d87930f4e1e8400f89a517be2efc4e581fb19d20bcc17b85c90b3132ae01580290aa22c9c66384fa8df708bc0af851b0f72131c3e0830d0df60dd417986bd19c11bee3d884c70f821ee4186822f0f9a057c3ea800f001a002c3e485ab0a361c6420d879300d200a401686fb05ea0bcc07381f716a232ac10487dd0c12093435e87a305ae332e1d3834e99571e9c3d0801f17be154427c8ca71837103c54a820e96a30d8c1708ae984fa0efa37dc22f02be146c21c84c70f821ee418687cd0faa003c006800b0f9216ac38c841b0f261e9c3d0836b16ea039c17885c909f2100c5748799082a269436f87130eca04f437d4a7b85c207341b1825a8df71f54007800d00161fcc27c8413082a1aa4007800d00161af400e85e70b8618ec37d85350a4e29ec2764ae98faa00bc014800f001a01ac005860908be13242cc85350f1e2d442c1858115d202542ecc2170bb12d4635d86bd0cea13922e4c36b00d2003c006800b0a8e152427b878f0b921f7435d8ae90cee19ac0a9827106ad17265a885c896eb131c3e087b9061a08bc3e6815f0faa16ac38c87a70f42007c17b84fb09fa152460b85510e262bc40a0875d152e2b8427683d713521062570c7a7003e164c5df836315160b82220c7a7003e0b8c22084ee952f030c05847e1833e070c0c6818b8312062a3afc36503560f0220dc00f001a002c401841b098e1f041ac87b906da08bc3e6822d0f5a0c3401580290782067c54b81288837131c3e087b9061a0d64170822f0f9a0db417981c903ee1c642d5815f0faa1e9c3d08029001e003400f800b005a146c1df82b704fa2d6c1158bdf0f62154412684f90c1210543cc422f898e1f043dc822f0f7a0db41ac8a69033e306a117c00f001a002c11687ad0836057c3ea822f0f92145c3e2875f02a61e3c29a84ed07e61f623afc22f001e0034005835103360ea43f6869d0a5a1e3a20dc4c7045a1eb40af822f01ee019c01580290835062e26387c10f72)) (q (ReplayFast.packedGroup 6 0x215c17d86150d521fbc04b80830f4a021c35f86c110c6213c3f6883b0a2e0cdc42d884713e2104c38c8af306d60dd41b686bb01021bcc29185888fdb025c3d287e5819206b43f4811717fa1b8c02547dd83ba272a3ecccb509dd1f56145826e8f93002c3e447cd86260b823e4c6390c8620bc3cc47c18aa62af23dac69f0f251ec634d87d08f5b158c1be86b28f4f154c2cc47a187ea0fb44e04669801600fc02085dd0bc21e6428fc65b0ba906f64f8841308da0f6a017c067005e057c0de42f989fa12b427d402f8b6a204c01741bd9766269411982811395057e1008be30b85025606f84fb02fa0442033c1e5005f076c4e1402d86522962015c333071e2cc200fc7e90dd1003e0f082e4801b0ccc183400b805e1fb466a800b001e00343ec815f0056007c3d6879d066e1e540f383350f821fcc53b8793005a1f7403382f90cd219b42ed84bb0c3d019e005800f001a1f640af802b003e1eb43ce83370f2a079c19a87c10fe629dc3c9802d0fba019c59e83c3037a02521e1c66f19a506f60af801f0f5a003c005800d00560cd43e087f30fb20cdc3ca879d03ce29dc3c9806b82a60d42033c00b001e00343ec815f0056007c3d6879d066e1e540f383350f821fcc0de85f914ee1e4c01687dd00ce01ac1a88159012203d4240830903ee08cc16087e50cb6187a017cd050016003c00687d902be00ac00f87ad0f3a0cdc3ca81e7066a1f043f981bd0bf229dc3c983a5005a1f741608c7104661f440fb851f0cd6176c18487cd0d76100c06b854709fd007e3da800f001a002c40187d9005606f40af800f001a002c064801f0ffe0ccc57c8794803f03243ec81bd0fd203243ec81bd15f2007a014c6391479007e01687dd037a1ec406487d90f4e00bc014800f001a007c00582e50b56078427883f507e60fb44e5879f0f421b8c30488070096109c08b8461035a144c3ea402d8016003c006815f00560f0c3ce802d0f820cdc3cd87c90fb206f411480c90fd216ac27784f10fb21e9c00f83f507e6272c36e86e30eee012c08b81ad0faa33b42a147a18f4e1e8400f86e913961b4c37180db19e11fa61b181e905d11cbe397845c8fc3037c2af84fa8f8b0af40f2823287871fa43ec800f001a002c3ca879d03ce179401687c1037a2b5c3e48c1514d6124c5a1406982020c22016ccbd0fb2003c006800b0056057c3f9879d06661e5456b81e7066a1e6c1da81bd001e0034005869f05c20a1c67e8802805700b436087ed195a003c006800b005a1f6436087ed0056057c034838f0f520d3c18082a903ee28ec0e083d30d960b5400e8219142e1e62015c02b005a1b0465587d5005a057c3f68cc10606035c07c8d0c805700b401580290f8a1f241e187cd14761f5428d87e10f5a04b406b8b3f197928ee366802c87871f143e4800f001a002c0af83c3060603e43cd87e18f6a1f642d4c3f314e90f0e66e802c831b132415b8698805b00b43e283c30f6900b63e0800f001a002c3f987e1031a32fc3ca815f005a1fb45fb87cd0b52100c27e8a3b01ae1f741818425154d16a6007800d0016007416087d90be200bc014806b08be1184264868f193e18a431c87d1195e16a42724caf82be01a40068093096e12cc35d8623074a09ba5fbc00f001a002c00e82c1005e00a40358bf708be118426485130a2e327c3ea84e50f3618e462b84b7161d2fde3ec815f001e003400584030846109c5538799060207dc591402d8f82003c006800b0fe61f840c6801d197e1e543ec8bf7080600b44058cc9100d2fde017802908be132464f86390c8617443ee402d801e0034005818d003a1f640af8403101613f43ee80d7084a0c0c334802c8f7b132422f418d831a1ef43e0800d0016003c3ce83590fb21f240de815f07861e7c657802d06060c0441582e30f62032410a8bf70f5900b63de87c1001a002c007879d06b21f843f987d9037a00a4016836b104e1ec412982b7077d2a9e553815e995f1f84007800d00161fcc017802909ba117c2018423084a1f3451d8798831b1f840178029001e0034005879d031a201c1e1879f19fe1f54657866909ba108c22f4caf8f921f040de815f1a160c0a334c15f07460e8404a43c38fc2003c006800b0fe61f243e087d902be00a401685f707e629ac3d8824f0432094c3cc82b713c213c406482df0f5a0f0c657418d801a002c007802d0f3a1f843f987d90f92057c014818d0f8a17dc53587b1049e08643cc840d14750636007800d00161fcc3f0815f031a100c27e8a3b01ae1f741818305044210941d18094831b13d40af802f005600a422f846109c6137428e818d0faa049c06b80f519862cfc04a85470fda19a41d086ba94771f640af84fd1646035c51d4d1183ee093a687c55d09f5343659f87cc9a17057c007800d0016035c07c89bf0f35331e0d6811097ef03d404a47e18f6a06f4007800d001617743ec87c90f821e8400f87e10fca2fdc3d8860b0c0e1f143cc83f30b66278414281e109e2030c06480cb198e123c24a83e9088e1b4c3708046998f1e9c3d0801f13961ba43718c878da6011c203844297ef17743ec800f001a002c0f38a6b0f3e18143cc8c1507ea2d0e1f687d903ce1e9c3d0801f05ca2c540648bf694d729ac3ec47e1837a003c006800b0bba1f643e0815f0cfe2d0c3ca860f03ce0b04638882b0466) (q (ReplayFast.packedGroup 6 0x21cc3258ae7046e06b41978ac10b3e1a1434083c7078a05ac1be8d0516f508de429810d10c6154c53687890c722aa404b87a510ae2dac3d384f9080617442ed860903ee20fc19682c10f8a08dc4e586e300912b9e21c84f9080617442ed82190c252ad643b8ae7021a13d43c486391a2a181428d4aa98bba17e4623478994da1e244cec5dd133a216c43b85f90bc217c4573883f10d621cc509865b05f526764ce88769527346c0f9499d8bba17e42f085f7107e21ac4ce88528f13043435480850106021c3c4836b06e6212c54984f50b1a1a7434d885f1a1621ba549ca6d0f120dac43b83b5010a020c043885b10ae306419189bf06120c0c0fb85c310d6086441f833f03ce2fb455a49bf821a218c06b80f9137e20ea3c4c8770f1221ac536810d10c6021404180870b821acc20185470aa6216c28880d701f220ec42b8c19035a0cbc67d478994da043443180850106021c554883f043221dc34d86b30d3e21bc34e85470aa6212c42f885b0a5a14ac0aa847f10ae294c68c87891526075442981d715652aa65368229010a020c03180870d361acc34f886f0d3a151c425885f0a5a14ac0aa847f03ea1e2468c8aa894db29b46864d1f8c661ba2682c2830b6929b6682886b0c7204341da86a90da2029c05280850106021c60c869914da215a682c8471a0a20fc18a8d1d86f21f4a682cd0510ed346e05280a104a6073c1284d1384a609440e781f29a0b211c68288731a1a18e418c8d1310d619344378083010a021c34e885f0d520ed41d9861f0c4211fc68c869f06a2212a68cc08300c2346400b826d02ad346604280630f1205541374d1787c210ca68ac0a7014a1a62689c6070ba607dc6684d0d908e0de404286a901060ed41d980870d661a6c34f869d0a8e21bc425885f1a1714ac296847f02aa2d1c3c44d058cfe04341da86a90da10fbe1f784ec954f028c0508061026204bc05980d48eff0aec55345678dbe1dfc2b34cff81be158c27d4c0b8962302a51bc601008a0cac51b4b03894a12c4344410d90ee1afc0864ad188fe14aa4e3c04b022d157616083c6847f176c2e8823f0c25043643380850106021c4e3885f0aba151c364810c8abb21ec05380a30b5e1b24086855d15a2216a4e3c87b10ce1fbc04b808501061e940438b030b461b2436682fb10ae21cc427852d0a5630642f8847f06461a7c42581550f12071c1368621069e19f41b583b3043e07540eb8b510b5616d42db82e50c620fb44e34cfd86f22772086c87b021a219a581c0a701462c0c2d74cbd819220ea623ca13107d2c0e2b48ae710b50436366884f10e617c458185a3021a211c18c837915ee1acc32482f519a2035c623883b01c2216c289885310ae14441f986d508061a0421f4c478fde025c3d285150a32216c429885701d2039c6238ab3134a072436b410d90e617c458186cd109e1fbc04b82eb197a216c086837b06fa33f4084851910a6215c27484fb07e62bc4278870b181e03aa67ec85b09f6035c1b586ad0be20c2418181f70b8621ac10c833e821b21cc35986390c8613e427d886b080617442ed81f7043220fc309832d058214641e28237021a20ea65ecb0315a31454289883b10a6215c1f98ad109e12c0e05380a3010a020c04385af15ce216c2b48cbc95870c64561832f16052b962f88ae499e314d442f4ced85020efa66ec309047e0c0a66ac1f70499334e0aa835499931b144274cc38eda135a65fc5470a9232fa52bc5f314ad32be0aa853095ef0e1432586b295cf32bc573885310ce215c06b83f31086028c05084f10176032457b4cc1826204bc0598106995f32bc27d4ae795ce33044358caf10ce029c05089b508ba182441f85dd07ca16dc0f38842998332bc05380a1136a118a657c55310c6028c2a380a70b5d2b9e4338caf10c6154c4338caf0d5213d4041808710c616340428083010e215c27c8ae707ca294c2768535197f14ac42f4cbd8d3a217a657c5e1195d328e2318ca308c932d621b83e10c3d32be366884f014e028c05086c90b5e21cc2a38643142e202c3598403081a2b9c1bc885307ca118c2db81c90b761fbc05380a3012e1b242d788730c1e151c3218a17101608a435987ad082a0dec0408731041908961828225060532b6136862499571b7c3c64a578c52295a0acc16d02b132263038bf7842e174a5f4c8470026004400a87fa9797009c01285b88f3720ec009801500221e6a5d9c30d05e51e9e268853f0f4d2dae0d585410b352d8631d88ce96872fc44214a5b8d7a296a553c2bf0ded29ee1eb84f893870c2c11484390fda20ec28b833710b6270c42349c1814a02844e08a7b10d6178459181f7049a170440786390c420bea53dc30b05f619ac50785d31426216c0fb884705e60dac65286ba9383100c4e0886b05f619ac2e849c18142029c201845f07ca02942f085b703ae09340fb85c30c722702005c00b191129ae0058be894b3002c5e5408b8016022a51ec00b16c102260058088807b002c01e408d8016023201fc00b007d28ee0058b6a8083002c020482f801620ba039c00b00e5270e38c87ef012e1e942ee86090c1621ac43989f105f618544e1841315e60dd41b689a50e6e1e4429a8ceb09da2f7417887d914f6329a4e1c9f10e321fbc04b87a50b8213f4591864705e208245a88c0493830c2c43382290872) (ReplayFast.packedGroup 6 0x1942e88a0f084214741ff8464887b0f9c42980c710f6029c050886f10ee10f441f86090d7a21cc2f886290b660bec5304237846e119221ec3e710a617e4063887b014e029463888730cc6181434c43e790ee031c43d8ac7018e21ec0868863088221cc26980850106021c0d685a10b3e151c1f3862910de19ac31086bb06d62d0c42589ab19e2215a1f3c10d10c6110443984d3035a10f4197859f0a8e031c43d83e70d1218e435d836b08860bcc4234443821a218c220887309a606b421e859f0a8e031c43d86890c721aec1b583a51686212a220c0c70d7a21ea068c70501a110f62fb887687cf031c43d81f7087a214c1f385dd0be62c5c2e943e7818e21ec2208847133a0434431843d10a607dc53685db0ba6100c5548607107e07ec0ff8045088a110c26583e7134e04540d68cc8934f1fbc04b87a501ba03644d34aaf890215f468c852c955310f4429810d10c621cc26981f714da176c201843f07e6215a54ac1c90b692a3e655865894db031c43d843d10a6043443186390cc619ac439886f09a629963148688888321dc220884f018e1b0443d4a63952a0832220c087010a020c60c80c710f61104086886303ee06b4531830901ae2aa40884a63821a218c1b583a517e2212a220c30b06620cbc41f884f07362cc221ec1f70882211c0868863018e21ec43b843d14c6035c184836b074a0e6c4258b43109d10f6063887b087a21cc05380a10bb619ac43782fb15aa069a220c441018e21ec0fb843d10e6038442d84270bae176c43b85dd0c1218e4335883f10de18a45698ae4888326742204a638806109c27e885a94c30f94232499d863a21da220c0c710f607dc21e88730b76323417a836b10ae21dc22085f1133a216c21385d70bb6182431c866b107e21bc1158a498c521a2a4cec1c9021a218c3f780970f4a13ec17c855515e202fc4fa81e5041d1106063887b087a21cc572886f0cd61aec2ed85470806109c5bc885a887b198c52440c7810a020c04388771832031c2ee85e1087a21ac41d8a610882031c21e883b133a211c43b85f110e617dc42985e110d617e441f85dd014e029405081d7155e09340fb8a8f01c2216c50784270cb60bec23140c790ee021c04280831832031c532883e88832b3c42b40c78d3e212c1148087010a020c60c84411076031c4278a63108e1b2c4398a6d1553032442b4a6d94da215a549c4cd0c921a22536c087010a020c60c8877088220ec19482e503d2003c680810d10c6031c3f780970f4a2ff439f8a6d017e0b0c26686490d1929b657b864b16b61a2c346859109e5298e05280a306660e3c1e94441818e213c05280a30d3e212c536883f067211045314a6d810e02140418c1910ee299634f884b018e213c5328857012e1e940f38ad705c20b942db8287019626de2498b38888321dc04380850106306418980c7109e029405180a10882075c0f3883f049207dc179836b07a51e2610c83048883029405180a105ca02ec1e98b05024d10f643b80c7109e018c2ee85f9107e0ce45498aae846f118c1ee83fe846306b451240c7821a218c063885b0aa621dc11b886b0bc21e2432986550c8621cc31c8d15046211042cf859b012e1e9427c8a5d0b7e214c26b860b0eda215c41f843d177d11062f0810d10c61fbc04b87a50356069437a86e909f216fc20688530c1620fc21ec32d0f8908c60868863171e215a063c10d10c621dc11b886b0bc22aa441d81ad088216cc06384911781031e086886310ee08dc43585e1155220ec19781ad088216d454587890caa194c32187ef012e1e9406385590d62020437a83c507821d0c37482c502ce08c2063c10d10c621dc11b886b0bc22aa441d832f035a11042da8a8b018e1e243298643012e1e942cf843d13961db426b84390a4110f611b886b021a218c43b85e1088216cc554883b065e1e2432a86530c861fbc04b8a6d136e06b42cf8c45087929b60868a6d10c51106086886310ee08dc4358aa9107606b419787890c861954329864d0fde025c55a8b230c6a11043c086f514db15645b58856818f04344318877046e21ac554883b035a0cbc3c486430caa194c3268a6d01ae04440638ab515862c8e1408287078d2b0e08688630fde025c31a84410f0231142ac86f4956b125424785a08883025c3d28bba818f0cbc0868863035a178404b87a50b6a16cc545885707e613ac06383f518ca1102536c877046e21ac5548a6d0f121934437864310e618e41da850d08062c8c0fb8d15010e187c68b860b067e0c12554c789046e21ac326864310ee29b407c8ab515862aa255aca6d01f221dc11b886b0bc2145c62388529553028c0508097010a020c3d28087025204bc05d833718321fa441f81e715ae305417489bf89260d945dd4237846e216c43b8ab514da1e2431c8aa91586215c0428083010e30644df850d084e214c5f38c0d19792dee13f82c4956b08dc42d887714da1e2431c8aa9156a214c5bd883b01f2311e42b8c0d87e613c41f98a6d014602840428083010e02ec093833718322afc41f4b7b90ee08dc42d8ab5021a04242904ae78aae303255ac10d10c629b43c4863915521fbc04b87a5084e283c60085170bb618244398857107607dc41f86490c960cbc1608c570f8a08cc1be8c4e846f0434431887714da1e2431c8aa90fde025c3d28553156a))))) (q (q (q (ReplayFast.packedGroup 6 0x2c5460c83a716871a8c45e4b178c420aac60c8b1583260ea42968b051179076e46586bd11a2230c1b580930cea1afc46481db119e187c3108b3d0976231c2e885db0a6a074c27683f31182182411183a5162a22f20edc8d31186232c2f884a1076a21043d987fd15ca295c31488c1084a17442ed860903ee2e2444e82c10f8a2cbc0ed83c50c8206946024b15967a2c1635288c695ff080c10481ea95fb013428e4af595760c221cec39f073a306207ec0fd01112bb634f88bc81df03bc0444add842a293a56ac52b118d2b4e2b58c188bc710342f185c0958f15242cc4ac391fa079c4504aaf816e055a554c92914b717cc52d4aa78bc6177c4964a918192220a543c0610022002a536c6bb0556189a533c8d116c22332228c0f301aa04c2225c44b08a2127a259c4b309321392530c5df081a296e1f98af494b308541804a4b81920c846634a21838607140b88a0d809a04b24f5c2b30cf1270e2098af293831184231849d07fd26ae0cb89d0934f0134129499d856202fa43dc1010a1502fe03080be90ef01842c38b7f002600445f4803f007a0c22192c325183921ce18b8cfc90df0c444ee486b8c5e32a2433cb9b1721218e2f98a8680cf009403347a1804a1e8242dc5ef13c5215e01c8ca690a7026c616484f8fb62ee2425c31f1629211e2fa8c6290871794409483f898a2db241dc66719111ffe01c8c8e8fdf19ac2ed47d58666335a3d2c2a917f11e6625d8d168a0707443ea44cb816e324225ac461096a1192221c0610026004400a8798870701840098011002a1ffa1b4ca4b05f701840088015002620ba086c8b7043225f2063c061141902fe0098a5880c3018443340a587060bca051c30d05c102860d28a90812f02f417240878bd232e2042c3a50601020e064831105c5019621f859114b9018e141827f04650186063887b017e20ec0328097108e2a9c17d806301f2018442d4063810a018c18183050d6e0e940504061818e21ec03280bf10762a9c17d810d10c6025c42380850106018404380d701e233ac27d885f0a8e14b4295815708fe346464d40a197f2188204bc843018e21ec360884f014a0db4425836b0d7a21cc04b883f058221dc18c82eb00ca267405f883b0146028404181e718e208cc172886f03ee080c05d886b024e04c433585db15fa140c08340a5812e20fc063887b0d82213c43b831900ca02fc41d80a30142021404180871832079c17a8aed05c9025e42180c710f61b0442780a503ee025c43b831900ca02fc41d80a301420bdc06b812f024e0bec05d86150886215a052c0971096019405280a104920da41b5880f069d0da605080a500ca09240eb80c710f61b044278877063202fc41d80a305ea035c09380bb05ca210a04bc0c710f61b0442788770632019405280a115fe0bcc0fb824903ae29dc4214065818e21ec360884f017e20ec0868863014602840428083010e0c2c032884b012e211c1b682f501ae0da441f8c1906b229a417181ab017604a442b89a71382214a1b4c2290675025e05f883b010a020c0438337183220ac41f406586162674063887b0d82213c35e8873017e20ec08688630fde025c04280830f4a021c0328847066e0e9460c883f03ce0b04638823310de07dc18480d701f2216c42b84fb15f213f42a3855501861aec335886b02be07f4653406580ca210a053ca2106d10196175834106162674063887b0d82213c35e8873014e028419d822910ae16ac4d589c110a60194304886b1386132c2d9844307ca18ec4e3c9eb08b9270e063887b0d82213c4ce85ab0d7a21cc05f883b0fde028c05080970f4a18a4318863308861bb437480bb018604a406b82f7193a082432286db046f10442e04065814e02840328236938321dc0868863018e21ec35e8873133a02fc04b87a507e6134c22386d5183e011a4d5c0c710f61b04427899d061616ac086886305d60cec11486bd10e602fc04b87a505f6185422184cb0c6218cc4e586e3008e269c5118852934f031c43d86c1109e21dc0868863138627024cec877018e296c43d481781ae27e23f6c0f90609132e3f780970f4a030c26584ed0f4216d2265c4eb0b65110e2d5810d10c6031c04b87a50fd213bc29f853508831bc4379443d84220c021f3c3c1078e0a5c16240bf817e110443940bf90ee031c43d8add010a020c0438857087a18e460c844307ce21ac2ef810d10c6170c36a86890d16133414a80be8887043443183e710d603242ef86390b82100c2e181f7018e21ec04b87a50c662ff4371872d0d6e1ad4360884f035a044408b80d7088613bc288830909a61a1c2c8885b108e205c0254443821a218c06483e710d606b4088800f0bbe17042e1868d052a327c2cf87ed041a12b42038a66887b210c42b80c9087a2f9c429443d821a218c1f3886b10ae10f4063887b0872132c5af8442899710e442b810d10c60f9c063887b0cfe029c050862910de187c529845f0c1e08a4221c7ed158d10f61f3886b018e21ec2ef808700ca100c2e0863b10de10f4221841f0c422abc30f40bf87ce21ac08688630192003c3f780970f4a2d7c2da81e917fa02fc37181a3138d110e0438d170c3d10f6201810d10c60214041808710b610dc27c83e1197d0f9e4218877018e21ec21e866b10ae0f9c42981090652110c3048c1d107d110e08680a70142) (ReplayFast.packedGroup 6 0x16046c44d8f83ea07526c6c5b712ed36261b581db1b0e36246be86b30c9a362e55f88b29b1322c455f896e9b0f22e455f89769b0b25942a9894a9b0726244a7855312d1360634d89789aff25ec206892c9afb1a6c4b84d7b92a2154c4b54d79916a25cc4c38ad711a135de4c1869b131535b66b6801b07ca0ffc52983fd00de115422b8cad002e14ac2b58d7501aa076c36883cd079204c46b7ca751add35d63a089429ae731d44534d7192a225244a781a7129935be44a869b113535b600d85810a5611bc1ff4d6b91a635a646888cf034e232a6b3c30b06260c145f44d6593520bca6b1c0731ac311dc30f4d5f832202dc0834d5d8bc2170a1bfc37f070226926adc2010ca2170a6acc5750ae234b60098d2c9aaf0b4430382509aab197c3308a869aa70fec22f849907c534de33586ba9a6b19ac5074d318bfa0b045564d278a0e142c21780f7150d1b9e0d581ad0dcd1d363718046871b1d341c64bad865a2eb2685c4271a1521de529845e8b9f161c2c280be843f087c2c286b90d6a21dc214c221061234c42828b70843f087c00b8d2708520eac1d68d168853349c35d85cf15a9087e10f86bb1a6a2cb469b8510843f0eac1d686b7043e345c17d808d0852354617f85da9a9f054c2214d4d8a6a297a6a5c335060d352635e897a9a8f0eac1d680149a8b1b0448a4d43842a0c1a69dc3371a7535063048c549a7f14d44ac4429802a10a45bf40fb875a03ec1844c558cea315269ec21913dd34ee1d68d3981ea0c1a69bc42d008134d60808cfa9a6301a41848ad519f634c401e4069875a01a2699c42f16520e841d182fa9a6310b42ed4d2f86661e22696c011002a1fc2695c4c503360acc0094d2995d20af411c4d2781fe1442692c66f0cda2a1a691c6650cce2a1a690c7250dd9346e2c381010b9e144268cc6bd129d345e216842f0022010210fc21f002619d41ca4d15802a0044009880685af0944127828d05ad343633886ba9a1718242ea4cfd84420eac1804cfb8cea19dc5434b7f96fe1442585c56f1615285619a8a1499e314d42774ced8a5a14ac0a68cd788ee01ca664c895065e245a663c6a30d4223e2563c535158d32fe53f8c3e997b0b0462b4cab84d2004a653c19f078132461438cec95d30a0c5744c8f862a07ec668439d873a233a030c65f0cc20042005c061001529ae0308a6a80270184009401180c2004200ac06100292dfe0308b7e9653018459449df80c2277a027c061009d274603089d080e701840394c8b80c20d3c1a88265029a01ca644c2e105ca16dc0b384930dd931c62f081e90b6a319614382e098c718143328c55884a1752628c061017e004400a801300821752627c5e10b652b2619b8ac8988f0cdc5d54c2d8642322a608c061002a304258ec0610b02160c58e4c1f9096272a609c5070a22145c0814c0d80c2005460949ab80c20c142eb89ab0ba526ee0cd89ba97f30de43594bc18c4a187c156826e97730afc6284b9180c2004c00880150f252de61b68b6186322bca240c4bb07c2120223dc01b08f609c2585c06108ee01cc0a3852c826f272c36b80c1026e02c24f7c60913dd2b5607f8308959719dc35d4aaf83222aba1cec69b11a9076e0ed839d0232235434e88c708fa04d21cec11911aa2b2c468839d0c7218f430f88ce9597076c08c88d50d362b2c467439d823223541b586b30d3a151c56a41db83b6230446188cb13b20e74461811911aa14d44638b1716c230621cecb0b118e232446181db1182232c58b8c1905660aac31088cf14ae0e7258bc19b16d92c2e08c8ad38d3a23524f3c5f71615076e56988c516f2279c464811911aa1a7446381db032630641558119162e23520edc52d023223540ed82ab0d3e0d5445e4b7993ce232408c88d50d3a231c1598c1903b62db60c9852c960b05341aa49e7823223541b5869d118e154c359869f0d3618e445e88cf0c420aac1a689e718312b4e5828b6d0a2e21fc582851311a630640cd81970a222934201842708a6233456986390b8217844654ad391a62b4c464811911aa0dac465880b11a21a6436582b718aa22fa582cb6d1832066c5824b6d823223545b0c2b305562c5e34d8621119d2c160cb850a95a70cbc18e88bf073222ea4e1c31d11750e7636488d083b7066c56941358d36233a08cc6b90231046e4f88af28233234c46188cb03b623342f0811916c222ec1ce88bf026a233c35f86bd1192234408d8a670c5207162668688826b04645b088bb11a6264458b88d303b6233446585e102322d8445d836b10821ecc3fe86390566170460c8403032e144446289f1138504660ed88cb1186234c25086bd0d8222fc5b68b050236187c25d81188237234446688410f661ff44678a6702690466030809301221b0458282eb075e1af44618b6d0d7e2324465861f0c4226cc2598a5308e211ec1a6826504da231c039879d0a6a13b427783f3017623040b980b9038a046408d845c960b22ec1d288bd0d46233c4d98b0496db1b0445f86bd11a2128446581db119a234c46188410f661ff431c8671119e04d445d83a5168504d631485e110b6069c1fa83f307da16d43458ac50b8209f415d81eb0e421c9c3ac86f50da61bc420b80e9026a2c5606080b083b7076c36088be83b7076c58a82b30cd6306446783a916852d861d683ab18312c560ed8b17119e)) (q (ReplayFast.packedGroup 6 0x1fcc72e87968f3b31d444f47958f3a1e5c55f87949cbf08ec15a4e5d803a069c3e84e5b84da0d5a72cc0bb09e136566ca80129caf187c70d867c9cab278c45d4adf9c36276c56f4e5392de22c448a882b1199394616c828e9c9f24541b688e69c9b1a8c49e4e4b89da242a032c94312a613b420680649c931a7c47d4e4783022692722c0bf150e0c1a721c0b700792fbe5f789069c831a7c47a4e3f82e601ca4edc47d13b538f66558dda9c7700f401f800c9c7323ec2a988f69c6f2354191891c97af2f5c48c4e358d3e34b2719c5910d19383e0488e0f0afe14b2718ce2f0ade383c2964e2f88fa15ac2954ddb8c4226746ed867c9c5b240c3518980963714b42988581163538ae35188f69c5323ec35189668abb22b44b4855d1221389e34682810d11389649b88c914ea223a706c01102963832711c93b1266297448f426f80da052c045826e9c432e6c4304da79b4e22f2690cd2103d5387e48c836d11d537fe6ff88dc9c3b13c40b484ec9b6736cc457482f85f62dc44174017802e294c6174dcb85b61a7c4a988ef157a226a16dcdcb11ad005e00b82da816702cc01e401794a6005c2954dff86da242a6f8cabd11090b6e6f882db0ada310a16dcdff05b6183422a845707fe294c0378531016a310c55783e50d8238726b7cabd113135a66b78d689c3b070c6b58129147a05c46b7cd991ade37a66f489389adf29d4351889488931a6c47442db85b637fc1f283fd0c1235ba16dcdf11bfe0d342c0857d163614c405a844907ca0ffc1fe883300de01c422a84570c121b0433b8aaf05b6070c5b8812904ea0ad411086971ad628f40b88d991c3a24e453a88909c3b069c49e88b3183a225270dc61f055a189270cc3130652220270bc69f11f9383670680729c2b38443218e138d3e240a708c69f11fd2f061378620802f0ffc529806f00e214c45b280171781383e047867d17a938363398e0b84be1882704c1510111381e0058c83842a0c0418483371905381633b82170bb5380e35d852b097e2c6a700c60b07f937fe6fa83ff14a601bc2958531185e187c0308b649bfb23c41bc88d69bf732ac3104bd5828e05445ea80729bf306440a8830903a6022205ac52b016a14c25eacbd5011137de47988f714ba23fa6fac6bd188502d60ca80b49be7104c27c4df194a614aa6f7c69f1209002e008800b017e0c226f6c36d1225193632686430c7a25e2326c97b0c9a26026f5c4ed1272250449f8de9834e24f26f3c8e50626232a6f2c4cb0a1d35565438d5508fa188a6f1c57d0a0d37866d282650c42189423e867c9bbf09941474ddd86361f4a6edc1d50115368e47a88378d3e250a34bcb89106e246a1a6cda30d2e294c312834d0a612cce59980109b47368c34b4dd985c623526d1ca531b4637644ed8a53106614c26ecc2b30c3d1ec63d887f09b7727946dd852a9baf004425e8cae9bab34b46e9c69f1721301e60388d49ba323fc32189029b9f24146e6c69f131528b634f88f68f5728b43d54dcb91ee2af44414dc9921a242448a80871231371e0fc89069b8b1a6c48b4dbd81260eba6ddcb1b07be02326d7cac3117935be0fc8a3c9adb23bc18988d4889311241ee8430990702dc0824a3d920223f448281a712051a5e6dd8a530a561ae46d78da31ada0f9434b8d7519060e3c1e486cd079a076c2988155168a28f400a857b1abe35bc09584550a3528f61fe8a3d08aa28ea641c52b0d72368c368856b1b7a36b234bcdbb14a614ac35c85471b5e368c6b686cb0d2e1b246e283d5002a14c42bd834d029a076c64183fb0c1601cc0f8828e990719fc1b583e50bba10042428dc719061a6c6cbc92b1b2e25e2641c7eb123a262c4a9897f12620c8c6418b2a9b8f17743038d870d3624ac459893d0bf625c26e2ca5307fa11542988155147628f26e1c011003936f600a80110f6136c610189c89b5f36ec5298da31b6a35b41b583e501260acc1578391074e0e84298852b02aa151c04583d5168a076c2ed89991b1236b43688daf0c1a168c2d38d5f08ae1a6c094894d11d22af444a4d898a8e36d41f285dd0cfe1b242c68dbd01ae291c286845508021214641cc831b7e36c4359869b1b1224f448b85b303d237062d58bba9b7f00d44bb8943130a25b448e85b710d62dac0f086e90da602ac2784999933223b4186891a933326444cc4dbd9b7a1a6c17a88e89b7b0bd44774833802a004441983fe9b77294c29586b91887310c6dcc69f1b3f1a6c4804c439886241a05ac0b51b3d36de1fe8401003220ca6dac44907ba0ff26d9c2c11225365613381d49b1f0e9c1d480129adb36546b6801b07ca0ffc52983fd00e214ac0cd8013018e363c0cd8013074e099c0638547195a0dac2ee81d503ae07d43058dad1b6316dc6c486b29b5f15a43684dad931636ae4bb8985034e26226c7c2670c12363a6d4c69b1301369e48288f5005a220a6d2c2b3055618826cac01b07fe294c0378d951b47066c0c9852e9b2b005c6ca4da1875a0eac0094d9f82de055a6cec90502e31a8c4c140d5825a04bc0b880d49b37259447f8915119a2fc44494d99927e234453a88969b2f29744a64d6d9ada0244529801700360ffc0378d9582ae14c26c9c1e7116536264b8864d12dd35b66b6801b07ca177452983fd0c0a182c6c44d918d36260a6c3cd8711a93626656852b0a8e) (q (ReplayFast.packedGroup 6 0x2b5c17082870f01057e0f28c790c22005c270815f0d3e23f418dc69119162dd45a98b651cca2c5c6fd847f1bae1e5a0afc01709c21774364815f114e22b434f8b8f1142227418d86cb11451ebe0088c0c863720f43fc87af0c2a19fc5b5832318e21bc43c18635189e16d43d080a919162dd45b28b171819057e364801709c2185433f85dd02be21543e388c3142a320456b832d05c2212c4df8c1482bf325c30a867f171e38840af831a9087128c2e0431b8cfe1b2c4fd8b89117e31c40f3878115ad057e7388e6b171e27ec34f8615065a057c5b5831b06d6210a270c47709c2127a421cc8b11790c6e34f86b3189a194c71241e598f218442a38e6703ca3844676826516ea2d946a7835483cb151c0f2831b06631a7c450431b99da09946698b7516ca0d540a98c0c83cb1b240f2832d06360cc43658c5283cb177436481e5190224dc2a989330a8e210c2a3869f0d561f4c47a85c111ba33b413284030eaa0d5428883a103263552421c36b06e623d4140c75519d907962ee8e690bba39c473586c9087219fc70181e5182a0fb41408c310aa6155c2ac8af10eba105c7374281908639ac4fd861502be324414088c89c071b242ee84391c06325e34f8c969ce7135c2d04c538a8e244446c88850aa6314c4864e5d81ae0442701ce711cd627ec2a985570ab2380c72e8af09ce3080432a85c29cdf1aac2e04e6d892a16ca735c039006e1712734c841064e31aa733c54718f21b2473281f911f939966768265138a334c3cb8e63968e2dd45b283550326004a730c477093d397e0a08a969cbb1d740fe4e259396029c5e889a4989b32444214281865a15642ab86b106f631347018af11086079414082870dca08e440f80489c07156460241fd800e07f420b85c49b8306ac2d044ab895611a263cc67f0bba1a6c43688290fbe25c44bc88cf116624f40af86cb122d1e0619386350f061bc406582e482bf079c19385b715ae124c0af8c790ca61e041be8c911b811e0619386f50f0231c431a4c7983ce0c9c2db83ed15ae31344258c8918f20b92700c0cb06ca0ba20dfc16d037d37b645789e311c937a658b80c69b9323ac44f8bad11b114262b485130a1136fe078803c88a71444229850a9b770b0c3464db791820c4c46d4d9991860c4c46e4d95864e0cc443f43ff87fe262a6c5c3e3011536266eb89e49aeb1a6c4a64d699b4a066c5e24d4b88fe0f8c30f84c31cad340e656826d03aa11f431082b10cf930be20f83e2982314b4295814d08e601ca20ec41d01192f160088c1096cf09946764b659b4a2d7259ec38f1a9511e623c801496370054544c1530a65280e0fd8bde90672d9c5f747b1926e134c48f4457914e080c46e43df8af615fc00a434d898a19ea0f8cdc9122d02d649588b3119e17ec49e4017802e0f7c295801707ba0f7c00c834d07ca151c0f88531185e07d405a8b6502da36dc22a84571bea310c2c0857d0d821ad44198a030bb608843d84a038c1e381c3d8cd5f1b3235ac0948a3d1ad20d6448d440191ba2a2444442619bda23f20f8c01707be14c40a68c2f07ba006c1a684010b02005435e82610cee38142ed861303e20aa415183fb051e01ca130c6bd0c1a183c1fd8073058e1ad41304401802e0f7c0fa83dd00360d34200807107f61ec4501860c957718a431e886294070d3c13882a9055a176a3d8c017080201c41ef81f507ba006c1a68a030f61285646181e7114d280e3488d030bb5100600b83df0a6205340fa8c2f0a8e0f741ea801b069a0f94039840104ee10e41a7825d002a1284262857b0ad6280c6ba8deb0da236b455d85bb0c12176c1118d711c42280427d80d709f2285420c8e25177e1d6a55dc60f0bba2cf42248d7115763372501c6050f63005c3d883fb090a01c41ef81f50a6204cc617801b069a0d3c13880931aee1b242c686cb0c22280c66e8c4701ae2c6c4a188d5123a25b4525889a96371a6c55fc8cf127a245c4b38a4b1129280e36486cb0a8e0f541f285dd1326280c34d88790fd620d44a1897711aa24744b68d8d1b7e2dac43581e10dda2a5c36d4a038d96233c4c2891711d20de46c447b1802e0f7c0fa83e50bba10043058a0287ff23b41bc891a84c3097472f828e83eb30bc4ed8e1b0029005e0fa83ff04c21ec44ed80171cae1ad430f4017869a005c55f87b087ff09841ff849b16a52afe294835084c309847008b1b07ca1774501cd870d3625c46c588ce84c307d43078b1b002e2afc1a683e50bba09842a38bc5185e0d3c501880f1b2a15ec2b58dad0da2293c2248b3d8c9a35c435984fb0d360bc42e1897884c3098459e4b1b802e2c6c0a98abf069a380c2c0801304ce0d3a6cccd5f1ad604a46cc8d6f91da35bc4a84d999b3237a40168895034e224255fc0171b762f1465787d1157e005c35e8dbb178a32bc3f987d10f2e0f940d3801c967b14ac296849b029a01ca1fec8e906f2245a183c03d007e0c2c18983070ff507d600b834d03ea2cf41e183fd04da004c6dac15306ad0ff600b85dd1b6a18241fe4db587ca1e545298cae8f6314ac24d83fe83eb07d430283fc8b97260c4b888cf116623a40f387cc84c309841a741f5802e0d341f283ff07fa294c6da80710c1232bc617852b03ea172c3d88e5d098a280c2ed4e5d9b2a08740094abf8d361fc22e5c581157e36542e5882e957f) (ReplayFast.packedGroup 6 0x43c7204807900e334c5164bb18aa62cfc277859b02c2219a4e3c269005e183c30680650d9a013400b8adf09661174201880a84d300bc307860d00ca09a46d445ad893e136626c8e5684d31f8c43886cd0bba09a42d685171b06253c27d85c10826105434f80d71206170c0fb89cd167a23aa2d6c2690d9a01342ee801715be12cc4e342698c7209a422c84550d3e240c7308d4b0c42276c4078c8b16ca340c1c98dc284d318e43668339009a177400b8d4b15be18844ed84b308ee203c22e8403196a171470781f71956092400e82c90021019601786d100ca3604017860f0c1a01946d48519009a202c05984030b5a16942968507168a04c409483371abd019601780650da205be017860d002e321c6a58e2f1c622f145b28dee80cb00bc368802f0c1a183c629816f00c908ee32185dd0d121324059c5dd0c86005c4e34065847606ec0378519009a177400b8d4b1c5e38c45d880b306160cdc70886430b821a7c20188f111ae11741bc8bf90b4a0bd403284f711ed02ce0978131150e034c05982691bb52ec603787f719162a1c4d083b28477005c6a58e2f15be11dc0398e31199e0a3c132825f1ba505be017860f18a6183428c804d0bba203c11d8243191201b40b781f296170c8c5d8416f837604c40b7806d0c42189429684bf0cfa2c2c2b48d2b184a3302644c1d7138a2b7c4ed862108ee18e433e807316ca369413b81ef0602022c4c980a9145631b434f880511fe22f447a88d70b6a32242db83ed158a1b6a629c919002e314c6aa806f1a96276c34f8e311206340c5b28dc29aab2b7c34f8477120601cc1328ccf051d314e46881d7101e090453b890319a6271400e8b0504c6314c0394d4f922a0c8c4664ccf8f460b1c3108625097e19f2643c4df1cc1320601786d0989b1ba44e586f50eda191c26a8688981b0dac1a74bd5810230fc3a18dba975f15a403249a380be1e063bc85428c23203c12444e186260bd20fec32310fd0196289850680c31a7c441402f8d96018448e802f0c1624c411480650a8e25dc4bf898b106a1fac43c85dd12860fcc364896d15661b545b58baf050a1ba437686e511aa078427880c30192321a017c6cb00c21b246e38061123a262c30886c912da22e419685dd128625dc4bf80170fd621e433f88d51b0e079c56b8493005e1854270878106d63132017c98b1172177419681fd005d13862708c8a80cb1b2c032469188061712032c061123a25dc4c5897f0bba1b244b68c0d0a5a14ac4a18e371b8e268c3058ad116ea11dc498879907e6019434885110c422f545578cab04dd30be37489cb0dea1db40d28e72981b1b24030896d123a262c4bf8c2f1c6e268e46a85dd12ee26144c5886b106a1fac43c8943153a00bc2a086e903fa182c49883f31566078427880c30a561b4c2338d5483fb23544bb88b91b0e079c667402f930a17744bb8a9d11aa21ac41a87eb10f219fc5ee89d91262182c45c8d8703ce356c1f689a31c021ba44e5802f0eb21b4c3b68c0d0aaa07f24d1c64f0b8212b44d14c2f93ca2b443f8826d1cc51fde582814d0d2b0aac1a843ff84ba0d3a0afc0150fed01860308d9100c2057c6be43df94ea011a0afc15f00c2182c33f85dd059e1b2434d89fb10da259c49e8ab30daa0a141ef85410a7e2eea1efc2cf0d36276449e431b8dc631e2167c69b1255018603082cf1bde005c34a8c8b16ea35a2167c15f00c237bc1678cec80c330bc0af83ff00c2385c00b869506350186305806112521f6c43486150cfe1774364896512762ebc6bd40618c2a182c114867f00c21a7c3dd8e7080c317743648e6b1c42353c711857f19023584330806107be200a6b0c61f08fe200c6eb826b19a5353e3648c970bba27ec30a867f171e35ec6a786b306d61a44645875500de358a6a7c6390ca619546b0867f1916187c0cd847f19021b2c6a74d7b93b21b544f085411cdd353e0cd88c11cce1e7c4848c710b56375c4e583a10e7e269446d82c514fd0ffe617815f1cca177430586150cfe1b244fd8e210d3e325c1ff88f311ea0fcc36a8ab3175e39da1ffc60b07fd30be73a8c2f0d9235ea617ce750a8e057c3058ad10a5a14ac23b87990d222f5464087f3016e1442167c2cf185e353a73ac15f1cea151c732ce651c2d39e61ac8323077d39d62ee860b1ce939de70e8e6e9ceb151c30a867f13f60ffc34f8e7191e623d442483f31566276436a8e1d092a39be1428bba87ff30bc67682cf04ca098c1ff8cd310051a5623b86949cd3027c04c8859081a1112733c8c1064636dc4848e03871e322a6aac40707b5129e25784a713cd353e1328cd304c61fca34ac695093d33de37d820c99032dd400986611bf5098e0f78263051d31e6023844698a711dc6564c3183c23012617c47f16ea2d9458d43ff851e334c0eb81ef15661e7a0afc15f07fe36424d1cb6b0c4716644e584a30eda30321ffc6cb02be37bc308815f002e1384469862307fe322c0cd83a116ea2f12311c15f0c22005c27088d307fe188c64543ff916e246c4be88ed07fe080c5d9462387460e845e2847d0cbe268c31144d780be272c3b884d69563194c67b44d7934a135c5584c1589ae1662606c9a509ae06942ce4b5388fe30ba4dfc0490471079604d809d0789057e63c86150cfe057c43487db116225bc49d86c912ca2e3c46681e7064e)))) (q (q (ReplayFast.packedGroup 6 0x644229426387da1f6418982e106862bca11ec6790d7507be0f781d5047a098a5a9c2cd07a5219e433897c9677060c2b34a9388de01ca22bc45705e62372527c32d14ee2ef45e98bcf03b22f7a504c6bd0019219e40d88ec8fe321a4734885086bf03a437b4347802600543cb4345924e25bc52e894884d31a8c6fb4241927624cc517891e83eb13ac2db411b874e2d1c045406584de055a030c47f03e900be1d48d8f002a0044401400d805e00344bf860f04521774032896d04820ed403089431312261431d89770c52262c41a87eb10f22b9406d8dad0d1627241f6827d0586072439e873f0da61c8c5df8bdd03d5036e32385c3052a1a2a030c017001a2354120806512da00bc4bb898b106a1fac43c860d0872183c11485dd1286046c44d80c9065201844838dd906c20d7c5678bfd03ae1b8c6a589db15be012c23b8113100e05bc05480db0fe2254c7078e3c8237005c120800d131600bc306860f00c2046c6b689db164234b46d28adc823723544838339009a17744a1801712ee25fc41a87eb10f22f3c13485b5189e05bc0eb83ed018a02a46ec8343068e2a5c06b8d4b13b603543f88e3d0a2e2c844a9811b11dd09a62ee894311aa241c4bb8017131218c440380bb10ce254c05d8339009a26244bf8adf13b611dc13480730372049c0b98d5f01ea2a1c6d28e0684d3250c46a80c3017625dc63888790fd62f3c37487630c2a20d429182cd04c60d1413484eb03c206f60de86d290cf0ce40268b530a2e04c409681b907a203cc55787f10a62098c66b480785ca1e062d884f08e5f081c2e145a590ce13ea26cc6470d02312c4d2434591aa250c5ee8977106a1fac43c8bcf02de18c427986e9017609a42d884ec84d3235419c804d128625dc41a87eb1b1a0b841f683450da607340fb8209049223bc40789c50fe203c462d8b4e8483019464041bf8e561bd438c820c818b030c3d040658d9a00344bb897f005e26244c5860d0c1e08a403289850c7618a448e858f106a21e421c85dd128623544de81a71aba1a240f083f507da1a2c56d82bb094613543b5872b0eb21bd41068719082d0196006802f1316183448e894311aa38dc032889b018a032448383591bb101964c4891d12fe235471b89430b1e25dc41a87eb10f217742918065120e0d6453b8bcf18e23764061816f0f4218c402f87790a8613b204ac1790361003600680951af901866a5806115bd0256017860f0c1a003404a86d112de25cc32181bf0d661a7c1b588fd100e322a0dfc54715a214ac0308e16812b35f404a869f11fa031600b8c87018a16946a589db086d0256366869f11fa019600b8c870b4a322c6a589db1c622d941d98a09086d00360068d91001a00bc3078017012a01946f7416f8b6a1e842d9406580ca11fc032806188ee018204ac095190104d655886f4812b00340b7401f937a16cc0f483f50f42017c3c08bdc801b0034017860d0bba007c6c081bf026a36a436883b50d36193463689fb112a259c49e8329179202542a0869f005a31c459c41bf826a1b3421c8da90b1e1a6c48b889510da20a43ef893d1992202c06484030fd22ebc4a68ab114ea33fc1fa8acf0b5616c4626409594be1a6c44a401f802e00bc306801f012a38446458da5162e276c22140c58d9a06fa00fc017005e183400f809588ee1364730401f8bba00bc306860f001a005c120801f1a961b344fd80611c26190c4058a17184a31b464b8aed0d3e220c47b823b0192154c59f8095001e1acc06d829b10ad01864ed8c8b072609a200fc01f190e1b4200fc6d11cd627ec6a589db1c6210dc2d280611c26190c4058a1718da07dc5768329003e372c34f8dd511ee369457a401f8d3e12b447888f711ea2e443d68a5f14ea13dc06482910dea1244062801e8b4b352c71889db19162d946f080131b1233b401d85a30b4a1172120c00d005e183430782410e5e201e23b8ade8e5f005c3668b530bba383c4ed82691c261a7c3218aed0f762014424888311f623d411d8b91019235741488da503ee293c27784f1159e31c446b85410b6234045498be084d3322c5b283c9018e37840098d8900762ec2120c02f0c1a003436881bf802e2d4c64385690a2638c429681bf0b5e113c283423b917a0ca444140b38552074c1134065995e32b46a587f2801b00bc307860d00ca00346c080b308b2115473089db1c22322c5b28393088502ce3668965067201340598d851296005c27d80d709f204bc201819f0e5d02ce00b8b5315be276c23b8e0f08862d94708400d848209a4321802f0c1e183403286cd067201342ee80b313f631b450b880b03ee201c3148967129a154c59f8ab108261acc06b89cd06d6003447440b38d9a013428b89c70c860ed411485dd0e8208ec31989fb18da285c40580b308061324283868d0a8e0a541618599177e1cfa4e3c69b12cd0906134802f0c1e183403286cd009a271c22c84550a2e090461248078c862cec2da42419cc2352c4ed85dd142e07dc4058e6b0c8631b44fd8339076a08a464b880700e6056c0dc8bb10482203c655824902ea051c15b852d0d1a1a2c2a384cd0c661acc14d8bd48483075431082410cfa0acc1e94bb183e6092416483cb0cfa322c5e048078c860ce41da810904ee0b341318249101e1884403867d082a2ec42a98b3f05222efc72386b2984b) (ReplayFast.packedGroup 6 0x36b648286bd1b9936362f68a2e9acf2a1c6b346e781361b9a214c3ab085117ae2f58db094d719fc5354d6585ea03a40738d648fcb0c843f24d8983ca389226bcb9b09ad359e05f8d6681b7177c06d4d87832637e2373c0210dcd10a633b84289b0b17f45564d818afa14aa626c3230ebd29ae2dd8c4c84df05341374833844229aa255c3411065122624484aa9ab315cc6ac447b812611ea234c48908d105660c481589af7272c37489a50e5e1b4a4d3c339134d35863748bdf0da615546f94bd198920fe2599c27d050a2a2c2ca868e906f0dc45e847f394ee0c8c5e985e706b20b8c06580c3102a21643e58d5b046f25242f38c7102de07843188bdf0dd2191411b86d2842320dc032894112d6234c48d8dcd199e22640b88211186e3582108c8d3061631844cc88b7009a08443f980f106060eb41d58b328fe72b443f94211887a08441d582d69ad315546b1c1a50b351cbe323872e9ac3185429180c5930e0d644a0895112fa21d441887e7131e25d406280c305c5356e32384c70b8503161ac82e305c207a40f080c51ab618c40b74d5b8dd21d8c3698413197d340632289a4997f0f6c27c855108d931664c388751062263c4ba862902dd06f60618b8f18e20784062805f0dd21da40de48378cfe37d435e883711fe241447a88fb11ee23c445e89070aa60c8c59f84f916d6105432a880510921eec30a88fd13e73404638800301ca2f7a32ac37b0caa1aca41bcdf50d7a19fc6e6883718b227cc65f4c598d3e24724f9cc590c2a0d6419189f305c62f3c061869f12fe20d443c8d0112ed355635e89069a9717845c78c7113e21ba437a8d2b8ca2344610585c29a071a6c48e4d018bc22e3c6388bbb02dd1ef620187bc9743253c44b8d83174133fe499890b11122a8446e4cdd9222245c4848cd78c52218a667c35918ed140e70d85030c49298e53186ba95430c5c5504cc983ae344265fc69f12d932d642b84f8995f2d140934cab929223144548c75129932264658629119d321e465889d165e22fa641c69f11e532064a68b3f12cd316e65f8b0898a700443cb4c4d8c9a18ec4c24c4b8026370a618c3f31261282623b852a868f00441a3430f8a0e1e6429540b7861e234a032c0650d820032032c0b700ca3672229cad11c1214b2032c0b700ca00343398671178a246c4be8a090c1e261c469845312a2241448d88d306b219cc3388bc502ea18e443a87e70bba2b442968b1702a206443f981c719ba23b44cc836d068630c442b85c098630aec1df44539412183405b8905001a114c07b86bf020222644b588ed17630db45f84065816e01946ce49eb8d4624123dcc4ef0e53032c062441f8e5207aa1a1c0e705e90bfe27582e2816f003435f80b684f71a8c48b4263957e0966351813283df233c53b8916826723ec47a88bd11e2292c4414119929a277444a40b7801a1b0450481ef02322ec430782290c1a1774131852d0a5604cc23384bf016e264c12c827a84c728240f781191762183c114860d0a5a14ac25f89eb0cf2320c17585dd08a603e406b8abf0d46098c45e427392d224fc48c88d11496225a08cca090c1a07bc00685dd0d761b041b58119162e14b4295846704e6298c05b82ff04f502de2298aaf016e01bc609841f090509ce006852b0a5a1aec58b811906d61b04504860f045207bc30685dd05d6292423c827304c60bfe3518971130225e443688290fbe259c49e8917129a0d0c1918a7716a227c415d8bd31861098e47e87bb11fe240c42488fb11ea2404131862910d62b944e48bbf01b607843dc42738232114c07c80d701fe0bfc557803d00da09cc0ea81d7157e301453b891915ca244a602c8fd15ca240a39ec917063223a213dc8fd11fe240c4808629034e2b9431d873d04f6186a5eac94b0c76253a39ec02711fa201447f8903109223ec47a890111ae23dc31483ed0c762b1406d89c913e230144e6855509f50966351873d122e23a41b6825894c702446de4a4987561aea39ec6a3119d1ce64658a67149223421a1c8cf1cf2245a131c8fd0f76201447f890311ea240445e863b0c522b9406d84ed03c235745ee83ed14c507be504860f001a1afc00686c1001a019433986711412183411486150bba14b4568852b026611dc30e873913261cf41a18263028e054403981ef0111098e60c829304c50d0e2298343150d1cf6354852317a91ce639c899d150e1adc1844739962e064466e472591ba22ec52f888080cb003435d861f0a5a2b444d98b170c4211dc7068dfb00c90d7e2488e6c85270e0c1b68be884c728ac12c8913122a202442688d912162444486838304c631c417a89f105222efc392425986b239e412c82930695098e48989151012213446c82631215096651581e518962ba412c88cb119a1ff446488c3118a22ec5c789f119ce0d7c17a472581d2269212ccae903ca39e41ac83c105c60d2c0b081cb04b21cec39c87350de21c9439e81ed058a18c42d983f507d624ec408893311ba27c45bc4263921a392c4f882629897079453b88cb119a1ff446188c5117616dc4f883ed16c1309615d8bde97fb24641ac88d097ab23f43dd88ff109223ec47a88bd11e21a9c1918b8f18e216ac36e4bc1930222cc64f8916976302440478678975f02dc2964af38846378a3ecc47d0c3d04de09b86330b6a09f434543438a5a)) (q (ReplayFast.packedGroup 6 0x35c2133c4f904d1078e2a3857d0462150429f8677087218241338b891ae2069c52384fb09f2208446588af1b6613c406b840314ea078c05d80c3058e055405c42c796e21e542ed83d503ee1b4c0ec823284cf0f941d38ec107fe113c1334247928e041c304821709f2100c2ea42318cee24f4461893918ea2fdc45341578a8e15f471083a70cee00642c185811bd6055c10e8e8f0152287415485d5080608c4123859b058e13e44a642c789de13e40b08269902a23144a487a115c9091e40e896712c623243dc8ae4846313e4499415780320e9c6f583e50a8e1824083859909923b02083c96712c6232463a88ac803315f42a38401003209a46cb40d5925a1b544b9401980321ae40ab40198afa3a9402885830cee100428d85470ba63a5c2e881f70442006420181070676035473e80b5067a08c20abc5810afa160c00d86770802146c5b485470c26085c00b85db080610c40ab83e108e60b1c12282470a6201cc67e816d05b6330419ece87067a18a474242db8c26177428d82b7048a091c67e8cc11ade264c751833d05b63a842d9835919fe0b8c27588868d2f186c75b85b28803100434a857d16d20e9c2a385290fee3aac4c7849f07ca35c40f88d97068a1fc40d38a5d1259100676183a71d060d3a118c401125e25ac48d82311131100634b84011be234c452b8e9115c93b0e1d38b69002e3b063fb849f0a521a5265cc933127e247c65c893a924b249449b4ebf822a20e275ec3a90d753aee026824c84370eac10d83089cff0cdc02682ca98d72104635883c9c3317e445a433d9cfe232a125c33d0495332e4cc899311a5270e70c89c310fd2aae19c8aaa87ff0e9c1ff425d84ba332a75ccb610c7637ca0d1c1a3187d3ade25484689d6b004c5c88eb38d461f42245c491091616625fbc60917ed39fe47282611cfd304646885f111951fde3fb8c109d6318ec4e4868b04fa2bfa0a8c1510a653abe568852d086606444fc4ead8d720c226c6c96f124e36344a44d8b8bc217b449347f18fe21f6c412892912f225944bd896f09a618a45668c3314ca1a3c2cf835f0c7e06943bf42678b02160c13383a70d2a05541a8834f0a52362c13842678026099c6c7834e9d5724bc4a88983130e021c4be4ea9873e0bea753c7ef055218822e6c5fd124d0ad62f9897484eb22dc63a88d282af00641f085cd0a620ad40ab806d04e93a9633b8bf69d4724644888aad12113a8646488d1155a2302698c975124e258c69888ae9d3f0b04556892f15ae2302241c52b090614b40378aae9d2f16042c18e9694c719d453142d784320b5a74ec5810b06005274dc011002a00ea725c011002a0072149c29317210a9e725899d054d394e72988fe9d3319bc5fb4e97886239c2313c66f0c4d3a5617988ea9d27054c1d483508037006c00984310cee2dc2748c8a503ce230210ec0131b1e19dc10e4e8f8cee022c21085d09d1b0e9c5654e8b89f2237a744c4c1098a1742743ce7312793a1627c894e9d070aa415685d29d03232c73fc94911ca21bc4484e7d9cfa2342655ccab129d39f649f8973116a17ec4964db59b6a24fa443c3f314be221a200c401126539ee13286209cef103c36949d19ce2031c4e885d2807f00fc02085d69ce7259c4c08e7312e139d600a80131ccd11e6049809108f214aa6dac63d127908762e9821d03a636d4628486391c6236c43188e49ce7296c4954e718bae26742e84e6f897e12ec2e8447388e6127a6f8c90d1be2236205ac0b512e130461ff807284bb2794133825d1822022a58dc08f01222c6a736c7df105221b437b4e698fae208443286f69ccf010401e85109ccb0c4456742cb8596085412846958d2a0d52192c8851146244c19288be9c1f141c28587991c1d398e2318461093a139272bc8fb126e24444478ccf119107b639081ec9c2b385434f8dfd0d6524964b18969124a295c4b34e4b817e0b5a723c69f11e138f63148dcb165e2292718c7db10d2259448a88930fca233252cc3a114b1389618683151139388e45d88e90f3a23aa70dc8e911ca239c47188eb1b96236a66ec91919ba244a709cc8911a1384647288e90c5223aa707c4cb0a650a9e15382509c1b00f401f830496c72d8c30f441b8bd2106a704ca7b0831380605f8a87161a2fa26fcc363187d37de16088b89beb0dd415d83c48dc31c5c0a041e38dc21ba402481e3047137ce20985c09bc715046f0c1a90b35376e0d2859e9bb31e444d24dc19b82272a6ebc1ad008604526e6c379061a35924eac2bb0d15046e08d815513a9314e1d38d8f075200546294b1b88fe2c6a08dc67304d6046c23f8626837f177c2e085c31b6210540df8750805f0e9c0174db18bbe28bc2e08bc908260fda5dcc5df09f210543d386550f5a1bd45dc86e896bb0e9c5ae456d96a21ba2151c72905c10846129824f0546089a062c8d304222414062856d1b9903164828db10189375638c8bb309f2082442b4dd3866e350a062c94112d6241448d82110a46373435e854716d62c7435180c506160c7c4cc88b70756296263bc91318ee22426dec011002a36f26e5c63b19ad1e7e008801500261e7a6dec013100536ee5ee816e8423084448286bf1b99084648282111b631b046e64dad971e32a44e58bbf186932a63198ca8842325f44a88905042224bc206896b128236b44c38a5b12e9) (q (ReplayFast.packedGroup 6 0x14fc5df877f06b60f1a5b8c0d7034a0dc406f859f078a21fc34386851ba6321a411c0a9181e022c27883e51045209e27d80d700720bac148897b1a9e23341ac8ccf17a60b8c4498c0f1ba62c4445884cd095e327a2aec4fb01ae00e41758e2105222594464841506460d6472b82e3005a374c607855d02f22c423eece211d0a13e44a587cb102a251c11bc8c516d60c8c1ac8a7717a60b8c0618236880300642be88a9110e151c08d80c51c42185414886a90a4623ec3dd880511e223fc47b8827117a13ec5b58415064610021a4c5470032046c2be80c51c42185414886a90a462da45b8803917b6244448687bf11b2245427d8abd01ce03a420a841310ae27344d288d90f7e264c45f8d65186e0d2442981cd18521f725edcb710a461aa42a3857d0522006430a811b018a38845b48bdb0fc6253c4bd88eb1c3e105420983191ac92f6e29186a90a8e15f414880190c2a046c0628e2116d22f6c4a589470fe71fcc4624bdb8072148c35485470afa0a4400c8615023603147108b6914022e945ed8c1b882a104c5bc84fb132622ec1ac802d05c62f4c6078b1097b7151c5b584fb14020a44473831906da0bcc07380e9119a2ea601c835916a230ec37d8c1b17bd2e9601c896511c610542098b7896e3148c35485470afa0a4400c8615023603147108b691d0a13e4745894b0f9620544a3890d06320db41798b6b041223141b6831917a62d445ef86450b812da640288ff11ee235c27c84fb082a03a46ec48878032046c2be88a9018a24dc49d8547052215f4499811b11ea242c44388550f8e230c191835914ee0b8c5e98c0f10ae078449c4b0b921621543e388dd1bfe0c6417982f50412039c0748cb491531af445489870032046c482891b161625d45b488b71056234a5b4c019044219cc2ed840312822da44b54b0b8afa046c482854716152da674c860912ea2d0e52d892e9617254447684f906da100c3f78e0503ee2e9445b48a9915200642be86730236151c585891912063a1420187ef184e07dc70f88eb06323a52585c0190afa19cc08d8b0b128e243447b8b6911be08845a185da96d315f418c836d05e607dc3f78b438ba6100c4a48a5b12421e56304879496170064339854709f2100c7534a67914236bc65d48a98032046c47a8a67080622a2533c90b0ce61fbc61381f711ba37fc527c31905e522a62be8887994a24ca00cc6c10d7a00623cac951118a1e54454482789f223da3fbc8f31b5e2aca3f8c941121623d449c88c3114e1e561ac88268ed331d448945c9882603a40738d7b10ae18cc0ef85b4883f24dc49e890b127e24ec49c862915ca069c31d89c91b622ae43458a950eae0afc20f41f19c4224940f883450fe2365c4fd8cb909f213ec5b58a9d13e235fc20986290c76272455c868b152a273415f85c88ea31a8c47841578d4623ea00cc57d02ae00644c1896b11a6246c062898f068225042a3857d12a22dac14885230d2e13e239cc413082a0c3464e82090e321d4442b8bd117b51a5e4c389750c5225f431d88750fce31644358a9d0006017c37887690e76095c34b4623882a2dac38c80e710ae26940e681dd0bb32efc4e5856d99d2166226bce2b129911ce4bc844f8d4623fa220ce4d11e9100637e86f3010235a40c0853f0ad900662be81570a46151c00c843903c70a444c783ff1c5a06f610e8e2103c624f43ef882912ce253448b897112f224040f78c3706460d640de82e283c738840f182470c522b940d38c7510d62f2c200881511ee24343948b0a8803078463484fb0f7238a461b86a3177e1e8447f872d01ce08344e443ff9c420a441d3833d127e20b43f18969129e260448c88d112e625ec7428c37171e13ec4f8832310d6188c26b80d70dd2099c44b86f5116a374c38c88ea867b388419e88c3119e1ff43d988c914ce322445f88cd1196231439c85c3179237cc2e08b6b082a13ec15f877f152a1ba407286d2867b0d0471086a9067a24f43ef896712e230dc6548b8f08810cf671081e305b61f5c4a4896f09f213ec4e484150826035c4e681f70612239216dc629034e21ac54e8bcb07da09a44a5894717aa243456d8a6516d613343748759082d09a657281e10c522f2c54e886b034e0d0463484f909f61ca436c8c370f421ba407287350ec62f8412b863f0d2d078e40889371266242c49c893b0c522d7c57281a70c7607840df415782ae36740ab80190afa078a123c6a311f9078e0f18e2c84631a8c48141e38a8e388433b8231048e078c10ecb43119d078e14881e30fbe20a44a6891712e224040f78c3709f20c8c1ac81e103d22e3c37489cb17a60b8c4d280c31ced078e14881e30c12085c2ea840309f238aa0f1cb8903c61f5c41088fd122622bc5b58bd31752293c61f863f193d078e57286a31585055e00c81571306261c469897518ea19dc5fb88b682af0e9c33b80190afa160c2c0854702ae177410e8e8f143a0aa42ea84031d0a17c427c894882af19dc00c84390afa0a442a38e2102ae24fc41687e312d2260448c88d112e63a145c78c37064621ac201862304ce0b1c45a41578a8e15f471086770032055c118824703c6253448b88cf12e213e4201826911660b1e30485d884d30c8c133c1e703ea2be20f1c5470afa08c42a083a70cee160c2c081e3043a3a3c0548a1d05521754201826709f2) (ReplayFast.packedGroup 6 0xa4408286730d82292448a88f11222244c4f888d9109a280445f89931b5a26941bf8a80820b0ffc27a80c514020a443ee81051a891f7636089108237006c35e808701be0a44291811b0d82246c48c898f03d702a436c81eb07ff1b0448b41eb9402041631d89c9020a1b04489410598da2b943148a9d03921a2c115827d05861bac39f8c370e4607aa054cc69140221a44bc896f119a0ffc134408781be006c27a8105018a0a4400c86a90a46263c5008c69010e19cc52485eb015221c44bd890311d60c6458f827902e213e2054c5230d520a4427a801b01be0414062898f0032021c3398a490c2a02a213cc55106da2de400282788d2f0fb465f435b94020d6c4d245eb98d228044b2886111f62e9427c84fd13e22cea054ca0103c617ac34b80a9013621044228a69109102a62a88555076a264c6348a010102269437987dd119602a445d47dd934a2f3c53b8dad166623945ef8209163d1a5e63483b509ea388427c8c1b16d117ae1da899318d2280443088fb12c623244718ba5179e0db42e0801f0d0639e20f1c3b5132621a44b288ff11ce23341b68b1f0e322f3c1a18279175213e2043c1051c5a006c27a80df020a03141da852308e6021c4b3897114c2078a054c36d0151078e27a898f13e231a450082910e4e078a043c0df09ea006c08280c50a460ed42398e2909ea263c31d8c6d010e27c46348a010522078c2aa89a50d4623f46d688bc820b037c00d82910a46046c082896b1306234c1d3c98710ea20c43f3898f12ea0e9c2aa85510bd50e9e1a084f9131e30dc34b41f18aaa1b7c4d2875717a213b42c88e27177d041606f83a702360ed427a801b0522023c0498523131e280463487dd0c7226741568a1d03e20ffc4f885c108061c9c36c8581010a0c241ab81051c0e048408e860f1cc635fc71e8d8c8e4f21b44b3898112e2233c2aa85eb9b5a26922c0c3b51326280463483ff0b8628bc2e089f10db215542f588710b0117ae2aa83b5132631a45008c6d0102269439385eb11ca36b445d45eb98da13dc6348a010bd62b144048739119520265728dad166607aa1ffc86912f225bc54e83fe8fbb0e9c2c1c0190d751606475897311a2115e61b8d4a87ff25e44b2896f119a15542a8886b186e1bda0f8c4f5052207c421c83fe81bf2cdc35e80de880337cc5bc40df9282006c4ca840111ea006403283b5126e037c2a88855052220442aa8af10dca24ec3e384f5012624e40df86731492237467f8dff0632206c5508b7908ae011c1ea8aa3086e247c0268a6d083f12cc43b44018522006c08d86bd037f24ec49e893f0c7625044ca83b5126e204442a8939083e2b943148c7503c206fc62740df966e100400d893b128213d41488019076a037c52486730881100600d893b12821af44ca893f023624f431d85c1074e1af449f88550f8e27240fb817115ea23720b8c413082a273427d401b80322b2c74686770d820aac00d88f10d46188448b401b8cee006456582af1d1a176420082ab0d7a16042c1801b120a18840b840a9971e0d6a00dc5510aaa0eac1b586c10522148c00d80a904f223ac46b88010f6e211447289a5171e264c1adcce70fe109e62a88555063228046348ce703ca1bbc4d286f50e2e04fc3ee82f304f22a8438286e884f30d6c1df827906951c16377870500ba14fc2778bff019a072453b47f183ca1dfc4e5835b077d1f7648188fd0be22e3c4e58b330c6616d200dc09309ea19dc15783ab06d616ec148808f0116176c4e881c70036100c2ee843917ee13f401a8a470fba235c42288e51b9226945c78ce506b6272a3eec0350632039c0708ce703ca02044d28af10e621b9402482f3041e34a45df8bfe8bb315f42ed458380322b2c1578677136a176a2c0c0191d1a2b2c155867702ae18844b3457d87c214aa200c01909ea10022aec2c1137d100633b8acb055e176c3608e8d012614ac1f0843117ee1fc2033cb6b06460d6441b802d05c613ec27c80c3082a2c44075836f0e122d442ec4019803216042c1815f163a019c2c08583088616042c18401150e02fc75644018b02160c0098e9d00222fa43ee85810b06100474e85830b0200440098dbd0efa1d3c2be8d150a8e13ec27c803116d60d1c0738415082603a44d485e7171e172432385c280cf00642c0858302be157403347dd8d7a00722aece9d0b0616040088013017e01043f787d105d638043518b9080cf160c2c08e9d0022004c58e86bd003a019c200c6c107050d26304845e80cf160c2c0857d1a2a36f42a38b6b1d3a004400980bf00821fbc3e8877d00621ad45f484fb01ce31442ee834715ca295c54e81a70f3e29ec30480670f5d08de01a8b1080331b0400c40df92662c2c47a40198d7a22a44c788870032046c2be88a9018a0a442a38e2106920bac1d58401046e244448688090f7e245445f84f909f6105420180d704362f6c41180df134a2c4442b8a5f159e07745df40df89f6035c61b84f9082a29743df8809052205e406f8c29110a374c4518bbd1396358437181d917e508de00c83490a8e046c2be80c51c420a443ee80390aba252c3e58947046e253a2aec40300720eac1758e2102360a4450084fb01ae086c2ae8827082a208c5ed8b7111a22ff45e9802d16212f6e1858d4317112dc65b582eb05222f6c5e98b7097b726945888ac1035a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23ec3dd880511ee240447e8a3d180a2e3c67380b514ae0fb4574805f0aaa1d8420c84f8848f1bd436980e705f100f602886bd1c5a014401e8d9c843b154427c403d80a21af401e411986da0d4c605835a820f1a8c46b40b595ca2ba42f8862917962a740f28ce70436272c3208c0b134900f600c8a630036264c5158441020e18e401e806b02ea087405a8901122e0d642e58609023102d63a885ab016a2d441234119810e264c51585ab016a2d44123890111d204640f78e7905e601340eb82b719a9091e0ab82670be2091a133c261048e086e3148a651a121a2a05ac827043617c413080b512020db44744261807200d427e88148437098447240b58c522994435868b052e30fa035c011002a3ad201ec441016a086c01e817500d60db43ee8900820f006c00c86bb16da0eba035c44104ba249405a806b01bf23046b583f3119502d6404891680d7264c5ce81e5104625344808e7312e224ac73c8409171e0aec1ad40518032006c02882eb15c20e9433a806b1c01014618b83a90d7a006c02880b50cea00441a440b580361af418b836b0752014405a843906820c940838871105a1f8c4b48987123226044758973116a109406f85f909422a74673852f0bf22a744358bb304ce07fc61741078d7a0c5c1d48051064a0b641b58cab020e25d441088e512c61f5c48988af119631344258c9f17661c6420e4107862e0ea40288325020e09d44c1410785b2006435e8317075201441928e2300360dac05a8cab13262804083833b07fe0414634828f186e172c48b88b317820bcc1b1841d83fe30fa16cc6bd062e0ea4028832505b21072297c52f0c5e173657485b48a5f362405382b9077d10961d48d8f1c9510764c086171af10b6618b83a900a20c941b5843305b225ac4c1891b12ea190431488b7058223b418a88310fce234c5d1836306ca316a16cc0190d7a0c5c1d48051064a10cc00d836b016a264c635810705b20d1c4a4882111ca25c43eb8913115e232c2508ce70e3219044258a0305e50b664c9836b06761284147894d0b96245c47488b3119e339c38c8363108e0d4c736428f8d7a0b6457281a703ae0f944f28425083a176c0e9828f0a562c14549433b8752363c008801518321ebc63a87d0864b006c3048368816b25046de893d121624fc46e893915ca230c50a8bb303ee3502028c31707521af400d80510c7219d401ec0110079014605a831707520dac35e801b0b9a33740288969130e25cc49688d113260fcc2fb8ab31bd613c40f381e905be14fc1e085970dce111a028c0190d7a0c5c0288613016a27941d480190d7a006c23c803c816b218c18b83a906d61af400d85cd10ce014600d80190d7a0c5c1b583a90b9a314419281c30a3624943d880510676330405a4325829a39bc29740b584ba02d41928e810c52295c74f88a490c71af418b83a906d6006c2e6886310cf261c4c0861701a9218e00d80190d7a0c5c1b583a90b9a184c3d8c52d0752055423c87b1178911e623c808d0426176c40bc4bb0a551ec61d48d8f002a314c3cf8a790fa117364a087c710aa204449b89331b7a24f4485893f11ba24e448f88c3094218a40d38c4d1b0a0fc438c877e88cb10cc4c38e1912e510ce50c8c7d116d0c5e18b80190d76279435e801b00d60d221ffcc89190d0d2633a8639178a0e0c4ef801500260d1c74d87d1003a18a40d38b2f0be21a241f287af09920d2218bc0190d7619d431c86bd0032279400d803d061f054c29642b584ba261c4b985f7125909762e682b5125d086e7088862823f24f43d88a65127100f60af801500261e7c1a387d119ae007200dc6c1023e09744828019003625444a0808f0126246c01e8a49075619cc4ce8ad50a56086c1f089f901f2226466788d2807b00f400c86bd023e25ac00d8951130e097448d890511da0db41ff881700ca0c3c28580d70a5612cc529846510ce22dc0268899062e0bd2187c03d04ba047c4b5801b12a2246c48288ed06da145c44c8bf111a500f608f801912d6006c4a886bd130e0ffc40b867315a2023c049830f086614844fc80f31bf600f240bc9750ce62d2415789410fde1766201842716850ffe08f825d1b39086e04984830436022a08fc0190d7a0ffc08f457d94a612cc20f8afd08b50ffe3398da50d7509664608a5b1195047e12e8e2d00320ffc08f85d90d8209644bc85e712f2292431c85c1080627e406b80f9157d096600c825d07fe047c52486390bb21b0422785e70b82100c4fc80d701f2096208fc25d1c5a09741ff80190bb21b04049811f12ce240448b873d11d20db417a80d713f2142c2be84330a2e22545f888ce823f09741ff85d9023e0a9e2f3844e823f0064360811f0d4623fc47888d70632205a08fc6c106d61aec351863900ca023c04988ff11ae2b6c42d8403114227e42838baf0206047c09082a6904f23ec471836d1221205e56d82f50806205a2ecc3ff04ba024c00c8acb0cee0abc2ec848313f2100c2138e2d0882208c74345cd8be21732411c6a30fb920264848a5712251f764798a5711f90ffe12e801b09ad097600c825c85b7179c3148a5714ca05bc16d859117b909ee27e85bf05ed046e5008ce50dd20a1c68241058aaa33d206fc319132d021e13d88f080371af4043801b0d82246200dc4f50036037c08d80c500321af44c78c69010e) (ReplayFast.packedGroup 6 0x1cc19b8e5081f718e436086bd0bc6170c0fb80fb0612022406b80f50a3a04cc29584b30c3a294c0ea845b03ae242453b88c08017006c00541e38032006c08d84430d82114c47f89151ca6233421e8ccf066e224a0a8c5331b0e189209bc03d00321af400d80510236263c017806b0c72019436089371b7a24ec48583ad0b8609040fb85c108062b44184830101ae03d4185851d1112375c4e0406b8032006c08d80650d7a1aec568806b1b420eb421b84430a56057c0088dbd1d361e5c20f8a610f3d046e69b866b075a0bea028c6c1007a006435e821b0cd6263c00d802f044e098403286390c2a1aa4291805111b2238c47388d717d223940df85e30b86236c2e0840302360dbc14a821c8237006401e8ad111c623945c7817511d621145008261134a2bc437a89f502360544196813682a3227c106857d038e0544044413785822cbc1e386330356272a028ca0100a204140f781e3109a246448a8913037e2b146f985c3041627345c781371349078e500805103de041418c836d03ca07c40f18b5b1cf223320f1c1e312f507be082884911fe23c40df8df303de2d82113c66b0c721f1c42a881111ea237449d85c1082a100459b405180a2259210ece791175086e2c186c1003600bc58b83ae83e30c640df8a0103de0bcc200820b0b7e09e427c41ef86da0dd46ec40519222209c2f5831900a100be01e801b003200bc0f5c9b3178a0ea46798ebc805f00f400d801903d626cc0178d150752325435d8cf31a2907ae17583a5192a322c7008477151100be01e802f0ce218e400c86bd003607ac1a086150d52148c4c7826103de0ea410d844283df006400d81eb06821854354852303de07c410dc15f17d2004400a8013037e04143be85c3041637620f7c1f1088500be00c8ebd007a00bc00d8a0104c21b041a086150d52148c35d836b03de26cc1c18c5302be2fa46c78011002a2e3c0df877d0de62d843b384130d2d07be75e81eb1366110a017c01b003207bc338802f1b7a07c658d81531cb6279404441ef8032006c75e89b31b7907ae69b866b07521f6417d41cf8bce170a0dec9a7039e089a090c8df0626231208ec8eb0626234205ac6ed0dd21b6c12380e71919019e1d68d4700223832028c20b05e500f63608051007a031435e88d31282148c4c3897d130625444b5897503de0e9a028c0671a32019c35e8e2d00ce014400c803d016a1af46a48ae10c72130c25c898f074a28bc2e1892d03ee021418480d704e60cdc08e81210c1e118a05ac01900361af4035823c810f2b8435e867880cf07ac26b81eb010e00f402881eb08e60bac00c801b03e21284714821d016a24044368a010bce0984467832306b2019c33f8d5b0e4d02d635188bd0a4638a450082610d4630dc2f3863b016a23f4314821b01b615540de421d83d611020f8c67f0cf21aec1d68da11a8e2e440088eb283d700f40f5805083df18a406d41eb8cfe006c00c8ae10cf212fc4d840b1851609c2028c05101621af44c340b1807a0144476898311a625f405885df12e902c64a8894112d630dc06283410a46041433f88750fce25d462c8ca9153a039c06186dd0dc202c208cc6791d7a2f12028c05102321af44c0411980a2346402881190d7a08c208cc05102321af4475411980a2046418c81ee823300f40288d49020e046413081eb0d7a263a0f5cd2b03d607be35e891883d706fc0828a0103d6170c6f986bd0682148c43889a5139a26a438988d1186e397a0f5c6bd10e223440df8105140230dc13d861903d608241788b5117bd07ae50085c509ee188a08cc6bd12d1041e35e893e80a300f4028893d0fbe20a44368967129a245c474873d12f2179c08281bf020e24041b6840115420bcc5bc835319ce04640028704837f105410e4107868225e448b89670d52148c083815784160dd41794107820a21b44148dd880a300f40288e2b037e0a9c1308157089e041c31d8c6d13e237cc4e48a311402041410589cd134a13ec39181f10c522b946d68eb0837f19fc3e38855102224dc49d88f5121623744ca863b080201fc2a88b0a80a300f402888df1296179c4e4820b118a243433f8bd51296251c4998319102a216429185ab05b6252205ac2bf0c561a2a054cc6d14021a2c3448ce90efd014633f803d0a46263c0df80a9122a07ac02888d88153264c13085230db2291c00d801903de128405a836b015231b4133896f11ca232c5188adb1be627241ba89cd0e71099e33f862914ae1a2c15d8581067902a614f863b015102d60f280b512de3ae447240b583ca339c1a08ae5153a02d4574807b0aaa09a46c441ef8cfe19e475e8be9068e110c60c810510d618ec61b821a837f19fc4c7893b121623740df80518c76344201ec6c10d7a014401e8e2c80d70eb46d08d471b8500f60288d9d00a2021c01e801b003201ac197832303de0eb446788c317123064465827514ae23020f7c30b0d7619d47228b89052e21fa035c03d00a2006400d81ef00d605d41d686bb0c72099c72686a312e2233c4158ccf1166225414bc2191a750a3e07582f884cf23d447d87bb100a212448088fd0be218a454e8a650d1613343bf8c37117907be02880190d7a16ec25086750d760dac1338e4d03ca128471486a30fbe20a44b888cf03de339c0f08bd316a2309473c427584323502133c1e511ea)) (q (ReplayFast.packedGroup 6 0x1e4c1a7835104de0924138807303de078c304801709ce3982145c01100260054366815f0d8234b41b5828b0ab21acc218c6cb0f920072145c6c106d6004400980150d9a057c696828b0d66151c2a984259cce3452145c6c11a5a1a6c179879b06720044009801506b61e3c3be803b006202fc3558353084a0204145878b09f216fc3e48656884b1b0469680150026004401d80bf0ca619242218d5701e50a2e1a982f305ea08a45ca8af1000602ac4fa82e5041e075c2dd800d049d0926166828b04910d6e360835a883b004c00a801100822a1c28985090a1e217c34e8d588803138c305846287ff181c28f43af802a004c008803b017e0944126830b0672075c60c8acf0f350e9e3218a2e873f002c3f7885f0d4200f21adc69d1a590d2635e80f2868711ac293433d8d3600f219dc015002600443cb800b1a5a0e0c5f483790a8e2f1440186b30f92002c696854706321a6c01e8cd1171e0de4359835316d6004c00a80110efa1d3c01880f30cd230645a886e913962eec395873f0b6616d454a8ad7041e0b14394865314fe2f82192ca7f1bea37e41e3431786f20bd435980d70a8e1d2c2e0430f881a202a16dc513084e143a16cc80f0f4609220ccc505033239c2153cbeb180203dc69142a390ba002c43c42978aa61524477800b11c109ee34e88ee84f3318c54342759c8e2472139c355069e064c541426997de12ac6fe426791c20de4487426389560bca123cb3f11ed08f648188fd101623fa118c69b0d3a256a116cb85172e241a115c6311a3d089e29c8de084470f5c20b421f8b6a1a2c54a827d0456348210ec3f314e5086e0cc81ea83ff1b7c3b084fb09f22c44002841883e313c44a141ef84a2093c16681f2837b0ce402681bd04a107ae2c4800b0b1906e60dc8a0483c7002c00641d5842e0b2412841d38a92074a063c093011e0b2412880c707a5025e194809683a713b458c859907ca1ef20cbc10512a505460bd817905e9051e56b88b2823f07a44de411b8016046c6dc800b0d46241a08dcdb9130904664a18c3112ed040e26d8b5481e7005462540df99d2021c34440c58ce62922043c493045901a64418083117900f600a801100261f4200fc5ab003d00be16081ff18560f12005c6bf0015006e1898c71186e2e3c0df81050ded00661f084308017002c043801908fa360200cc087007a00bc4b5800b003600645e280c502360eb45a48639020227e4201897d0d7a263c6108068818b2f1448288ed018a27e407b88990d82246c5d888d2818b100c062897d0d7a263c55b8bc5162e2d22062cbc50d7a261c4a08d37032e25d42ec89f8810f00bc4c189eb007b00bc005801b003200f457081eb135a2b845e280871a3601a201ec02f12d6002c00d80190d7a07ac4c18975130e03144fc80df007a25f46e58103125d00f601e8bc481bf035c360891b128203dc44c8a4b11a503164c381eb130603144be81191b96108c49740c5885e0c3c5e2402f805e26cc017800b0032031436080df0a5612ec4fc80d701f2098a06fc019018a00bc4d68ae0818b00bc00580190122006c06289ad16022d22062c0c5005e0244005801901be03cc211810393ca304a079c5211c1d037e017800b01be145c57940df805e002c35e80c51c3603cc081836b023e27e406b84e101bd047e00c8816820700bc0058019135a2d22079c98f127a24ec49f863b023d0316017800b192610bc33a89f91aa2002c00c802f085e27e401ec6c10122298c01e89e5020500f6217850713f219d435e80f30a2e11e430985d0805f006400d800b00d62c5c0058b490c72006436081510d7a006c035898f005e04044fc840303a600f421c81ef06060c2419f81f70452171c718896e807b006400d800b02a22d2431c86bd131e01ac017810113f2100c0e9803d028e25ec554896e807b051c4b2402f8032002c00d806b018a054401e80190d7a263c0058b490c721b0400d802f00d6100c0ea81e303df03dc67141e383c617047278d9a83c7170447f41d582a200f4005801900363abc03541d38b8224ea0a8c0190036002c01e806b162e34da0a3cd8b0b8104de175821e807b0064005801b00d62db400d800b1692006435e86790c7200f409b848313f2100c21381470d463a1a0a3c8fb1202240c47e8cd711e504de00d800b1692006435e867900d610b4062c9ff032214b2035c0111ce900be676826519a627140178b471ccd00f6005801b003227947498e74805f0ea46c780151ccd002e01e802f0016031433587d9007a00bc00c800b018a25ac00d806b023634dc5e2819306d619ac48289410a66119c4ba88d311da246c4a88999186e0d0c1ac82e105c621d441887e7171e20ac45b81e903c21ca437484530da6084c52083da81f70a8c276406b9a6e19ac75440658c8e3442028c1d30445002e01e89b3001624cc01e80190d7a253c00d80510236252c2f386c11a2a0eb435d8639121a251c2e181f70612035c07a888b14962312028c00b1292006401e802f128e006c68a88df0d7a253c028894b11ee24cc36087f31219014647b8d370cd60e7c568890d06322c7c0fb85db0ba61e54218400b807a00bc028806b0d6e00f400c86bd0036014408d898f026e00bc035806503c62b4421b800b01f623f40a884770c3a1b0448986bd119614b41ac8a770322051c63b81d70606) (q (ReplayFast.packedGroup 6 0x50e3378010811b0e4c008408b8a22142c2138520811317c44ae406d8112023404580108083091447786070cb6262c365891d0c42187c41d8c850ba239bc0fb821307c20104008806d00e21e940a7831915b20d42036c6070cb6188430f8c850ba2084c41d8e6f002201b40fb824511de262c365891d063201cc73d8b1f120d01b61f0804100de01b40a1848113d21e92124c65b0d32126430f42458432181c64242438cce1994008423189f613e4075807d0831089675d824a84071464026840083df0784001800f05c2059c5cf41a98d3e1a940c6c91d0016243a0afc04d176e03e4564818f1441049601a803705ee2002079c3ad0021037e4878c5f115501ae359869d0c86257201fc23112c21a844c2403d954e170a00ec4d3158d005e4748a5711c9005649386291255004e5ac8938802302fc0068d2d002600540088041002e0e7c221400d802a004c00887b500220054009801d183200343d7879703ce2f142fc83270efa1d3c1a0803080770b941708167050e2ce2018c2e10b6a16dc1728167050e26da00ec347067a004405f8013002a2a1c00b844303522f1400687af065a0ed43be874f0bf200c43cf8803007607bc34e8547075e1e3c0af82db1a2a339c2b082810cb6007455c8c9f01be3244633403b8026005400880170886010431c882e80630044009801510062f1400687af0bf20cf41da80170886005400980110efa1d3c1f980310c72196c0f7801d0d3a27641d78ab90c6218cc70e89a28063005c17d8442802f005c696803b0d5e00f4018801703de34b201ec03b002e1ab4696403b802a0044009803b0ff6003401880171a5a16ec543869b007a1a7434f878f0f2600fc68a822500d628ec2a386b30c72187c23b8529067e0d54092812304ca38fa01fc013002a004427a80171a5a1a7c3c9869d0f1e1a6c01e803f02be07ac2a986b30c7209ba01fc6c90026005400880171a5a1a743c780310d3600f42dd801d0cfa03ca01dcbc5001a1ebc0188383065a005c68e8d2c8063005c696800d0f5e2f142f78c19064e00c45f489e30d5a1f4a018c0110026005400b8d2d0d3a1e3c01d80310f2616ec2188e028077005c19e8d2c806338d400bc015002600443cb8bc50016217c00687af0bde306419381e705c21a943c986c11c020e0c1018bb3076e08ca006c013002a0044401800d1a5a002c42f80170a6a1afc0af4017801a34b4005885f002a004c00880171c02063200bcc19002e0e0c018800d1a5a002c42f803f0026005400880410efa1d3c05f86a1007a1fbc2218bdd09da297c3cd8bb30416375468a80150026004451d87970a2e0fcc3cf4031801a34b45e2803f002e0e0c00a8013002200ec54380310ff638043c98c1906460d6401684ef0f3602ec19b8ca7024d06363528792806306345e2801707060c6401f83bf056e0f040be800d1a5a002c42f84ef02c2004c00a801100821df401d874f006202fc35082f305ea2d6c01e80ab0fde110c1048c1916a20b845ff81d7095a12c412685dd0b8106365e2801707060c640068d2d0016217c2778013002a004401f80410efa1d3c01880bf02ce063435082f305ea00f40c180ab0fde110c105820917fe156c25684b10a9634542e0815f0bda10743cf418d802e0e0c1b18c18807f004c00a80111006005c1c18bc5001a34b401f8e0106321afc0058c19002a004c008815f10be1d3c01885ab0a6a06341dc83b70b420c941a4418d801a34b4005885f002e0e0c5e2803f1c020c6435f8c1902be14d42778015002600443be803101f60d1a01fc01706d62a1c05f8309052500360098011002a003400e8017007e1a6c01e869d0f1e03ce00980150022010405f85db0886190c140403f8026004400a800d01e61fec00b86a9150e18e433d867d0d3e07bc3c985470d3a00fc3c78789048a090c6ef8cec801b0034364815e81e700340af8017031a110c12486c901e509261c18379178a0c6400a801300221df401886430bce07bc17a869d030617042e184ad09ee082c37f418d802e063412482fa8503005400980110d3e07bc3c9854704df39ec67642498d520bac1d980150026004431c867b0d3e07bc3c985470d3a0a043c7418d802600540088041017e0ffc19e400d84921ab400b8383178a003418c82f305d61a6c01e80110026005434e878f04de010405f87c901e60ffc22185bf067613e4212400d8022004c00a869d0f1e092435686a9002e0e0c1378639008202fc3fd85db0886003432180f31c1a0c2c19b879b035a0f140c6859e84df1aac124c017075e07be1c18a87002a004c05f80110d6606a61b5837906121fea00bcbc5002a004c0088c19002e0c4c0f787fa802f005400880130d9a057c3608d2d06b607bc5f480170d3e1e4c3c78041017e0924137803d05160ffc0d487c11a2906a60098011002a00740f78be90d9a057c3608d2d076a08a43be874f017e27bc733803f0f3e151c2ee8a2509a62bdc3cb81a91c4e1a345e486ea85171b0469680150026004400684370d66151c67682cd051510de360836b191610c623b86cb15bd0ebe2a3855300d63452145c3af100509be360869b1a5909263608d2d002a004c0088430802f07bc00b8be883df1b0469680150026004466c8e3a802f004c00a80110f360ce460c835b0f1e1b343608d2d007602fc14586cb0d3e) (ReplayFast.packedGroup 6 0x32c444188f3038e14640a584531c86142c0398b9111ee097c14886210c7219bc3d6813511fd08c634f86cd11e20c8c36489030b56047c2f8858f0f762124402869d170a151c2d385690b460c5447b88d709f6007c06b8631100e268c60780c913b2220c11888f30a1e228218ac8fb0d920de43598639076a23ec18a869d05d6240c70a88fd19a207dc0c585d311ea228430488f305ae276218ac3190d9a23c2070cb850016241c47e81050be21eec42484f9062a2c9c2518c0b0b322f24713816513961c6c0704315801623f44838af7020a0f7c21c84f909f6039c2f887bb109220144d28af10eba0c541f083d71c3a23d21f0c4190dae190c56243158dea17c411585b309160c521efc8fd0be2002c4838523109220144798acd186613a416b835f0dea1dcc2a243158be22bc43ae85b30b923822070c4fb17f203840d742d791e623f42f983f31c3a16cc47e86310c6623cc42487bb1346134c4e586e311fa17cc1f9844713c222f40f383de848f15d407b82da823f18cc08f423b8afe2e42033c8fb11ae23d447e8905117a019c11d88a11b5e2e3c61b83270bf216d43dd884918ca2eec30a811b198d08ee4818d551206241445e823b06461b2c478423b92061b2c47a88fb045222f447e87bb109223c411d88f7048e0cdc44185a90fc9091e48288f5167e035c2a988bd11fa30dc42488050f1223fc2f089f10d36195418a423b91f61aa447a88bd11fa08ec1f984ed14ea14d444188f9066e03e46238305069237a211dc8f1045223ec3dd884911e61f94441815f866e145c0af406791f6235c1f0806711f60f8445088bd120a235c19188f104761b04483423b920a22f419188f104760c2c47e82d701ae03e412342d79a5e0c1461e88fe80cf23d447e8905117a30dc5c788a10cfe1eec424880500ce07a436e87450b7e030c5ee82e3100e14d41b386d511f20ed43f288f30016220c621890705ae162447f88f70c86154c5dc45bf909223d447e89050be222f461b87bb171e019c0f486e903c219fc40286d3196213b451e81a714ea14d444188f90dfa0cdc4ed85bf11fe1e2459880f51b4a2e422dfc643142e37cc0fb87ed11ed019e47e89050be222f447a87bb109220144de85b704560fb439a84330da6003c0338a908867030c172406791fa23d44828ab311e6013419b89bd0c662b9448085f10cfe22f43dd884900620ed416b88ff0e5e096c0e681f706020c1416c8da501ea18841d8867100cd0b5e02683370c123a6416b43e191ea23f448288bd11ae1eec424880503ce0c9c2198907186e16342df88f715f2154c0618231908e0c9c0f385f115ae2acc2db863304560fb41f087070eb208c22dfc8fd0cfe163444185890bf623ca2c6c3271839162607c851717da1434201823c886722f419388f5108e235c3dd8849100a002c47c86bf11f614d461b8d4d13b213b45ee843311ee04dc47f852907c110ce67585490b3605e44de80eb0e0e08aa0c5c905045236bc47e89bd117a23d41148daf120a0c9c17280c3086616240b388fd108e1eec4248805007618cc53381fb031516266d787cd11790ebe2da85b303c20eba2c3c8e50be223aa2c1c69f11ad160628982868afb14545db431593fa27ca017c315005d15e67358d7a843f017410f45778bbe36b2131c2eb04c514ee2f88a648a5f053c1a845298bbe32a2032c5df00c90526335861e80db0524036414f829e01b207fc0ff00d9034e069806c82ab0554036451f801623e429a86bf11f510ee21d84ec8a3b14d46b143ef8a760fba287c04d134114262af8cf489af1a7c47c445b88b624ea255c4ab1175133e74c84c28297052c03644c3802219b41b444bb89ea163c2a484bb1b050e161c283530d6512fe05d8cc48977002c4ae44b98356167a258c2430ba912ae45f837911a90a5e471829711bd12664908949128e253455d894e892710b42e844839a06245a240c64b1c4d11e64858a5f110911ce33886730021056646881591195116e449895912ca3534466444f842627ba221c8f911ea220c6a688bc873706a447840198556309c00c862680cf36840334331921e0dcc47c40b9817201b2034c8d700d223d2183ccc712021a944ad4199898a066216ac2c10cfe23043008ea082b3230452b88c281e32e2436582d5113a0ca443e8b89170e0c2c19880f1001607e445087a902aa056400588b905131a6c4594159968e018418340f186621b040fc88a10f520a240ac80f106050b563668b8885130f4c16a8289069d0b5616a82a1069d0cc61cd838f066222e20d1c59b03461662220c8c51716154c00588d4886f0dac65e44258aee1092218c4c503d510962bc8010883b0864303841d0612035c2eb85d30806090c08084fd12a5107612282190c0e175c2e98b291885100619b8d3887ff197c330801087c317943768bf519610ba618f8af8812f032431984f101920ca400785b1012e0ba40b58cb08767177c32288430d110ebe36b83eb13950eb63058224873f273c31043958cda0e521c1c3a1099d0d6e16085f504650d2604880930761087e2ef8ca90c66087a0c9c355069e064c1d943478b0e004219ec8d110fe232445f8afb11810cee4608a5d11890bee56889e500d90a4e1368354851710b4143c5070ae2066628681990a0d0a067448e70811302244ab426f8d4a23d2125c393069d)))) (q (q (ReplayFast.packedGroup 6 0x169e29d85808b4721642c4cb9b0b0b15242a982a28b031b2c43845718132027c1f985f7088d15762ae884d064621022aec6cb10e21b0443c855d0a47148c29dc53b18d915764228313108114ee31c84c3107a026404f864310d208642ed8a130806182422288508a4717c4432451f8d7e21e228ec5530b3d143e06b8ebe89b31a6c73644c3908221d4193805500f2015c03b805300ea39a40f385f917c912ae0808d24880b176c6928304860f0c1c2f8898887f310142cd437f87f22e9c20c418797ba061c276427d899a152c2cc4187986e32c209dc98b131217c44b689bd0b6604ec0c388d510f220d43dc8942830f15044a1413b9312262c2f885b302760fd44a1413b931626242f885b307ca26f436883b512da21e43f5883511aa079c0f081e9117209f437486ed1396132426984cd0eb21b94498804b12860fb439487a109de14d42c885970956254c20b813b12fe1824213845f009a226c194811682771cac06d8adb0b8a1bd437e820d02760dfc0718186895713e427d80e50832036c5f0419d93760672246c54f0a39114e266863f0a75018e0f385ff064e018c37886ed0e8e1b942ae836684e7110c13942af869e09cc0c982af0ba5110e1a783a30742004221bc95d0c7a256a19eca6b12fd0c1e5b985e1008225fa16ac2d50d2a14b429884bd00210b560a989e885331824528427d8d121a3c13e82990dd506362a4855303190af63048a12857317a4517410b881a2422068c549021633aa031c6331379011603188c715a6018c463889d11a60114466887f01a2230c31c86bf117e227446485351582151c35e86bb086e2342068c5ef1ca9018e02288cd11a6227400584ab1bba22ea022c04510fe22ec0318ad301a2097e35f88c881a3341c4624063808a234c43f88bb117e389444e88410f661ff406888d1058217fc15c86bf119206b465e837706ea0db440f825f00c60af40b3853909de230a15ec0a7187e2ad45844063884e17fc031828303ee1fbc4678ae51195097e43f88bf119206b446888410f66230416a833d156a14e412f42b995a60112068c0450d7a2b4a022c8c7008a22ec43f800b11aa21cc45f4045913a22ec45f8e25118e002c46a84430c7212ac43f88410f661ff44628c8f060e2b8c4648cbd18ae234415e8c01118201140d68c57022a045c1e08ae70572036406e81670dde2fec0684307913a234c45f88c7001623540ed88c5117638942218639095616ec43f88410ffa114c30a848d118201143018d29060e130c0d68c57022a2b9c15c80dd14a9130e46388c50c72002c46a88c90ad218845b38aec860f22fc463800b11aa21043d987fd058219243258163060e1bd43748aed090a322a246cc010a26234465e88c888a7231c005839c88871aa4255869d0d3e0e7446388bd0d66151c6768e7b04ca09ca1f0c6471a010f7e44680c912690e662ba887a868f171414e85c0868b16141a3431d8ae215d4008431b874612c218bc57f0af6004218ac33705ad0a06286850701ee0a0216bc0f90f110ac65cc834485430e5c1cc8010814316642cd848f0141096e32286811b82136211dc6e9045607a42dc418b93560c02014c02911e623d447e83f309da08ec0c5851f120d08ee01488f3120a23d445e88fd03d22aca0c5c80510921eec01488f3120a23d40c588bd11fa17dc1f984ed14ea13c406182250daa1a7434d82d71775089602e8495091a0ebc5e3831a831722f447e88f5005223cc1f980cb09e1019e32989f6805300a403388ff0c0a240c30488a103160c52033c0290b76078c47c801f04b500a611288f7005223fc48287bb1092201400f825b11f6019c45e88fd11ea23e41ef801b0016241c2a98384844b00a447f89050f76212400f88fb00ce0f7c11283b511fa178445e88f518e208bc0188c370de2075c6d7874706ce369c1718517134e0ce402680bb07a204c2112c02911fe0ac400f806705d609a447888fb087223f4112851711ea220c48287bb109222f46ee87e4844b241401488ff0562241c00f806711e223f42f0869b12021a7447c82eb04d20f7c18b86390c86240c45e862116ea2ecc2708ddd101e07dc06b88a1044a142c150823a8563007c00588f904b7019c47d89050f76212440288bd11fa23d418985e10a6a13b42778bdd0d420fd4065872902de31c43788cb117761cec104872f0333096c0e6402980520f8447d81990a2e0ac4483800b088506665078427033226ba158c02907c2019c50784270bae0ac40fb89050a2e220c18e811b170a0bdc26180d713fd0f86213858087bf241418988bc8053007c01440e189de13b45ee8cb2805300a4483831511ee23ec2a980e1120613e42018bc30235038648388fb120a23dc2a980e080530c5401488f70d8e23ec1ef811a805323dc175890511e20c6408d801f11f60f7c483826919a2154c01486b287bf002c33588f90ba20cae2018b18862b007c033430786ee06841e2425f8656011416081ad022e28dc40f8b2305be029a118c5591bb5046e08d8306803f241447a88bd003e1a7435f8906803f23e40058c4311fa241c1188a09003d052e0658a84826b23cc2d4888280c3190c18b401f970a1a7c48288bd0d52310c36688f1064623f4118852d0d92240c2d5811f0be238bc030858f0f762124402869d003e18c4403822b1346030c06489d909da) (ReplayFast.packedGroup 6 0x23b22bbcac5056217022b8c1e501f9061e0c980fc80a716f457f85b6806700cc02981868acf014c5c9406380a6018a112c03300a6089212dc0530066096a11dc05304750286019805301410386029803301c10f86019805307c10ebe0298033075d157601980531465087e029821e812f00cc02980968457014c115453b8066014c6dd41ef80a607ba0d1c033034500c602980308a47014c0198a8e864b00cc19241ff8066014c0ff451f8066014c658403b80a600ea287c0531a4105c60298170816b00cc02980b4899f00cc3f844c38066014c2b3402f80a600cc01740fb80a600cc07d401b8066014c00d40a9806602a211bc053046d124e0298576890b014c2bc40098066002223ac0530dd5116e0298bba88af014c6e6444d8066014c22b444b8066014c3bf43e380a600cc39443dd80a6268a0b7c053006605ba1eac0530fc90ec602980330dfd029e02980a68727014c60f438b8066014c3d0434980a600cc3dc433b80a600cc64e42d180a61ffa158c05310ad0a8e0298bbe850300cc0298bde84c3014c0198be0849300cc4294241806630fa11ac03300a6305a10bc0330dad084e01986da83cb00cc36941b38066014c4d2419d8066014c578419380a600cc37a418d8066014c36f41898066014c37740818066014c040414580a61b720a1c0530de1017e029805e8277014c376412580a6272a07ec0530dd1029601980530715027e02989cc813724440c6890c813304ec4bb40578c12133a01cc395028500a634f8028806f1a6c4ad40358d4a241a019c821102220c401c87f500ae1fe404c8825006e00d41308033101a34f454688008073204404c882500ae1fe4130809d101a2084019c831006600e404d40579062015c41a809f0bfe20b4301880d013220941308ccd0d3620a204fc831013e0c9c3fe409f846a1ff202bc7fd00ae1fe46348815106202644128327026e049202bc057103a204400588190a6a20c43fe8c69102a02644128a5f0fea0c5440083130249015e6348815102202644128033007215cc62e880d00ae1774601882080af204463488150ffa0264412883100ae1fd4194809e80af14547528056813f00cc01a8c7a813b182421385170501026e2fb8c02813320c473585e1104100661a483b10566006200ec3a9069e09941a8814500e601dc4dd801d07522d1c0a7861f0d7e197431c8189032234dc005808f012226345a28099093e0f8c27384030896113409485c108b502664c6848507aa002c1f283dd07f62dfc158824109e213b470e80991a7e259204cc05300460984627803d0b6e0a140e486ed0db6030c19d80798882232200ec3a906a20d3c03b8b47029e051430f89bb0d7e197413280730322002c0478091130e257c4b5894100f20f741fd8b7f125e00744a8407992d6127c1f184e7149a100c58c895080ef09b4132814f028a11d40394075811e0244221819280db0a5c7454057868a349a010c05300422ed4025405580a6008401986f680a721d404e886100aa015c03a807700f2014c734806d0bc221a42fb88510aba026404d858910b2109c5cd85470a0e144428b850e813b015402b807500ee01e40298e6900da17c4291887080db015402b807500ee01e4029806d1cda1a6c04e887100da046c43c809f109a14ec1b580a50cc615c2052c1e5054602cc1a7406d80da213404e858080db15740f281f700da0a8c0598845163e14ec606884880db0274438865b00da21342d3857110f101b60f281f7054621142ae806d1092029404fc6c510f101b6261883d0c0e0b441248bc30cb6079410982171cf601cc36788610b1221642498d1700da0e4c0d980fd0339027602a805700ea01dc03c80531cd2027404f85a90d1e18e4314886d0a3e21a42b888790b4e213443c85850d621b3471045858aba0a8c4228a3f03c915c60f284c3107a085c0fb82a3108a157456c81e50d761afc2e785a310c1147e02a805700ea01dc03c80531cd216a431c81e5054616ec059862089b31be435941e590ca0794428857110a907960f288610a3e21a4261883d13de168a0f2c5230b0a1364048808f03ca1afc33d41e58b0a147c434866b10f20a8c422855d0d9a079442645a98be231b226cc585098620f428f88690c1201e403b807500ae014c02a85a90022315433684d88b5301e403b807500ae014c02a86770cde136626c88788b0b130c41e851f10d218242e945238d9e1614426451f8a4621342d388790d7a147a2d3c2a3108a15740f2c37903c9161615188450aba027404d83c506f21b0c43c451f909a161415188450a760de428f458590e2179c42682a3108a027404f853b06d60de443c868d0c721aec2a38e208a471b2c36088710a4621e229dc55d03c9148e04e809f0c86179c346451d80da01ca151c55d013a026c151884d078a0dac28e84c3107a026404d830106120cdc287451d8a3a148c438451d8d921472291c07500ee015403c805300ae130c41e8219109e14742f3853b0a3d147643082a3109a21042ae84c3107a027404c809b1736161442c83c506d6311c41c811701922152151c05500ae01d403b807900a639a415188790d96148c43842a385461b1c43042a38aba026404d809f0b4e035c08a883901f22164675851d0545169e261883d066601e403b807500ae014c02a8789109e17842d38a3910f1)) (q (ReplayFast.packedGroup 6 0x248c1b088c705ca163c3e7895701bf047c112406792c20b944af86cd121e0d844638323005e13d433f858f05d60de417a80d70696256406f815700d6144c0c1892300ce0ec21a5c02f001a31741a58922844b0fcc53a84f109da030c11283dc869724d4463802f001a142c4ab851507e629d444642e5805e0d84006895f0bce17f43018958819f16d436a8ae9055100be01788c681130f94278402f92ae022401788e10d9a243c4af8323126a033c1b0894519ce02b42c787cf023e03f41ee84ed09de297c1a483f301760f7c1708ae51246018c37e8519115633bc19b85b9009a04b40cf80d7078a13ec2b1844a8113257c49a83610cfe255c044822e805f1b34487895f064624d40678361128a339c2c78bcd10de039c5a8802f06960254172871a8697257c366890f06c200bc49a89450646033c5a88bcd01ce1c646738df50d7e258467781b305cb19fc4af87cf12ae022431883ae805f24d44af86cd121e0d844a28323019e2d44437871919ce163c3e781250e3606c41e2844b19de00ba147c1810be5033e46386cd121e1afc4b0837d06f60de449a895f06c225141a5858f0f9e255c067811f0c620aac09283dd0e1206cc52f8bdd051d033e46386cd0d7e2584487837d06f6099c4af836106960dac33f89570112033a155ce1d019616c417240cf926a1b344878361128a1f3c2fd85b50326079c06782aa857f16ac11782b1057213bc1a480fb0b6a0d8c22d42b989d61fa41ee42b189da16dc0f483dc855713bc3f484f1092216ac07e40df92be243c47083190bce099c3218bf90b820bd403084f712890036364800d005f1afc4b0400d92ba151c366890f001a25643218bf911c20bac4af800d12b2037c4a2854712ba190c15c85e70d9a243c2c789350b8213ec20a85c30caa1eb40c6834b0ee200bc0018c0f0b4613bc2788c9f09221352017c41505d61f3c11b82b103922b3c463400d8d9a243c15f895d0b76257c366890f01be251400685470b1e24d427c84fb08060aac470826715ee2fe44ee80e919de339c0ce818919a227d438f802f0362083c1e281c90d0626f44ab42ab8bb607dc10c8957118e22ac0f3835a81bf15cc4b084d70ae6258418e80df069e09ac01b40df801a151c366890f01be0aac36486b912c20db44708bf90c4210da1b6c3a109ad037e0cd842510be12f406f43618d92257206fc00d01bd0d2e3668331921e0afe4af8323118d037e4b0869b0c3e256a006c4c5057e1ad44b0822d098a037c4dd800c857f0acc0cd801080ef09ac1328077002211c423d851c811b0e440464235863a15f20bbc0e7056105861bb81b280c3179c030413f83961a342e084a30365033e17588ab07be0cdc6238b31128a256432185c31562033a06fc2ad069d033e0e485a2815b0d041da80ad066225841b6836f06e20dac4af8a7706460d6417182350cfe1f3c08d86bf12aa037c06783c715160b044ab81e1027e151c0b0413f9a6e04fc4ac4161988a17aa09fc8ab11c2257c3e786bb018a343431c80110b8607dc2d1820d08020ecc39583610455037e044895e819f02b41dd895f06460d64171816106820ed419889610d7e2554351836f06e20dac53b8235027e248c06f8341076a02b4198896106da238435f8955035a22340cf895f06460d6417180bb066e057c5a7894501ae033c27d413f92be1f3c55684d3050a1a3431c86bb0a8e2b3424a80fd028a050c0c987770f0612bc2a289e70c6d02b64af8a7706460d64171823516a20f041df82bb0d46255c0b0835912be1f3c0f085f1057e31fc1a58177015a04fc38a87170e22084c0a2822b07d616ca15fc95f0be21f3c39d8735028608ac2d983f5126908d61a0860f0459072e346868b050a123c09240cf89ea151c47c835912be0c8c4aa8b81106e1544309895d019e0dac1b782350d7618e40e583c70b2616540448cde839723e41b7895f06460d644aa861312ba20dc15f83bb039630dc49a41cb92ba1f3c12085a1054624d2067c95f06460d641718a770ebe2d441df8bf10576020439d80cf015a0d2c3518c7e819f062438b81930e021f3c067813f0502072c1a54619813a2562309c8f90d3e1af44b0460f8d7a2572303c95f0bf21784455824512b1180e62e89228c030ee41fc45fb98162c0c59286888beb03a417a85f3830a13ea1a1c3430d4d17be2788e1d01990e36040838c8bd709042cf405180a218822f4c37702a20f022f2c68307c20cee1df817b078d02ae18c82e316a213845a0813b015630e2192c89302be24a206ec0dd067505ae2cb83c702d60c922e6c5e1192217322efc8cf019222520dbc0ab05e904be0db80f5025d17660ac88ce8baf079c73245cb8dca04ea095c19f025510a6214834482bb02b40ae813c82c7058c154c4d500be1dc2028c2a900a10bf617e89688ae3030c06585708b93279c34086d486c3223447c832906c1171e14d81810ab916fe360822c8b7b0c9c57c41b9867206e2146cc410e16067210dc24f051a09420c7cb7d043607ac0c7812e8b730cdc50245a987c2327a2d3c6490365168e0ce89f5041904a60db80ef025112ee0a187830c6d0eae314891285fb12ec4a740b985fa02e2079c3ab01e516260c98c6e85430694225409381260ccc1508a288b0b260c467831311d11606316803a8af3262c4bb8d5d12fd02de5c388b7016e) (q (ReplayFast.packedGroup 6 0x1942bb42318c4201dc30f41d7831a1e320c5c2190315005600a892c83a3002c01741a783560a82058c1d1016106164518769122d05a64858535122100fe34e800c806f112c18683c71bea0d8c0c3400d92ae003401b802f0da2257c01b890f118e048c0068955007e2e3c49a412386462c4a01fc67f0246248c0068955006e243c4af88c7064600bc4b081490d361f3c22d80fd0286017c56b87430ee21de44558169034e223401f818506fa099c1dc819302be2c9c4a241a7835a0f542a283f8830b00344aa8037121e257c4638323005e25840a487cf01fa19fc491803f030a07141188192830b00bc4b0800d12aa155c3598c0b0ca618644a2403f805e00fc4b0800d006e243c0c288e1048a057c4ac8b810ca906160178961118e257c01b890f064600341c281570c322e020b4c8ab0c1619fc463895f006e243c191800d12aa0b841f381d7035a22340268169077e0adc162825316b60cdc4704169806e243c0068955035a22340d2802f007e2584133837b048a181c0af819312b22ac44a2414986ca1d7c17186af1889048e017895f001a255446387cf12c21a6c49a80ad8bee30dc5c786d507e62acc4ec828514ea079c151845b0dc6134c63c402f8c1e255c463895f006e243c191800d12aa02b43e7811f0be2048c0d38629137a07840b4814904ae0b4407e8453030a064c31d81a512b2167c017868514fe2382168c95f001a255424581a684af231c4af8037121e0c8c006895506ca311417141858e6a1d8c12b84690c35052601b890f12be231c4ab85f1024618a40b489bd03c2069c08f80ad030a0d840a486390e6a1d8c12b84890c3506164ab895f0be200dc48788c7024618a4581854702d226f40f08c75034e047c05688f90366020439b87650e62095c244861b0c7218ec570820f11c22c3c5d941698c8227520a4c95712be17c401b890f118e0c8c08f800d12aa1f3c0c283610ebe18e45e480fc8247255c4af85f10d52231c01b890f064600344aa80ad0f9e1bf43c8814912b2048c11583650ebe06ac1718d5b078e17940b486870b820b442ce4123829225643e7895f001a255401b890f118e0c8c4ab86a9015a1bf43c8895b023e036c09181b302ea0694239836106db30a42cd80fd02d22a621b0c8c7006e243c05688f90a8e060c0c28ae1179a23820a4c7cf12be00dc48788c70646255c35480ad0dfa059c455895b06c2119c0a4416783ce2b5c2de82e102ce08aa1b0c02f11c21aa401b890f12be00344aa88c7015a1e4437e895b12ae17c4191811f0f9e0d841b6892306de151c69b836b0ebe03f4115835f07e2125a1b7c59909720d7c07e436d8cd6231c01b890f015a23e430480571a6a17441d489450806329469b4361918e257c01b890f064600344aa87cf099a134c268892301fa015c3af817506ea06ca198c2c10bce356c1e3833b035609042d441c5824a330a0a7cb5d0021048e2f38645038902862cc84f90946028205cc0f9176e14442168d3317560c2459681230172053c41942e588460042024c9d907f201241de8238845b122c1fb419196d605ba01bc0370d82258434d895b032200dc36089bb04590646006883f0b1501ae61b85a4806f01ac4ac895f118e1b044b0803705ca0c9c0c888aa85cb257c463806b12b200dc3608961076a1f3c365895d170a0d0401588ab0bfe255c09fc1e7006100de47086cb12ba04fc4af88c706261b044b08385006e25140068955020a0ed43e789350f4e2af461b80a512ae0c4c34f85f103d200c2052c2410ace167a01bc6c112c20b94470869f11f2029401b42e5801a01ac4ac86c112c20b940fc88f915d61ea41c7834f0d36256c5a38077011612ac30f42e580d625640c8c02b170904fe360803f0d82258426b806b12b200344aa8b830a8e231c4af80a511c200ac57588ab07be16f44ab40a580d625644af88c7062602940c8842f085a04fa0c8c3130a22035c17b81f70bb626e401c413f968e0d441a7814f04d6217a052c36b011a027e51f839480d724d4006895512be1b2c4ae85e7013e16fc1a088c7076a1f3c36089610c86029403585c3186e0a6c4ab85291792050c3a38367005a223457588e1070e278c3e68475027d02964b0895d12ae151c3218935001a25544af85e70f9e0b0c40589230806141c288851701ae22341ef83290222164c2ca84f30d11027e365800d12ba027c3608961170201aa04fc191128a00344aa895f0bce0ed414785bf068202946f981bf0f9e2cfc2e1829b013e1572161c3f30bc2134c5598c4f03ce07a42768447012e0a8c3a6401b80ca006a112ce2705850646360896080cf326c570826b068900be0338191044a00bc21489450a8e2bd20c8c219115607dc4af8191118e1af44ae85ff058208cc0f38956844b1ae401741918d820cc2033c6c1121d00be01788f90d82243c05688c6805f3a341d28ae10cea0044017830903222842017c8c715c2198c4ae821911560e9469b895b18ea255a006c6bf12be1b3448788c7064600bc006806711c208941b0895905ca15f4505819f111a0f7c72e4361844a00bc0068c5c85cb0db401782250a26258403388e105ca0d8449a88c7001a163c3e786430afa223452f8a75092216bc1ee84c91c4d0db64af86cd121e231c1a58934844b231c49a86cd121e257c112834b864616aa112c93512be) (ReplayFast.packedGroup 6 0xb643b087590182063411580da872b1afc46486bd11a20744461853504f90b6620b875b0ec2085c397818c8407064c1158aac834f0a940e8418f8d82234c35f818e8217193c4fb405589a6327c344868d0576015420580c50a9e0674372810b034e06b46248c788217168455a853908950156269868d0576389c64f8445087e31243738a250b42153c2a5853900a90316269859f0a6e069a01fc1f7039d0066345848f0d19000e45f800b19962e241948885018a002c6658b890032245445f8329110a00fc0858c61132213d410189090c16013428c84e319461b0c48e84f90942000c2f089128007158c442810b000613f2101c00b19962e2400c8915117e0ca4442803f021631844c886c3123a17b452e8aef09d2060c001c5c5068e168c00182368217100c67082030216243201fc8bf0652221400c89151996002c16c8909007e100c2068ce1121900fe45f8329110a2e24665800b007e031612b890c807f22fc0058ccb0652006448a82d912120e5448c85e7007e29742a380c5074e24721cac9190bce221411a890d145e190c1cb42d98032002c16c8395072f1afc48e4395922a244c405891885b32464665800b117e0ca4442830b1712006448a85e70806242c0d488f10d7e24745eb85c303ee016c1f284f105ba16dc489405b8a32013422e84db05b2110a02cc05b00b108c65b78230801b14c400643918a5a00320aac155001905360a6800c82a7054c00643618afe003218bc56f00190c1e2b5800c860b15a400642fb88fa003216bc57b00190b56237800c843f11fc00641ef88ee0032078c0f10899016602c821e800300040f740fb81f613ba0e5c025039505de5e583ae81d303a40bb40d581aa261a168cd8d12e9092e2f085b48047008c2b84075849601d2013c0270a3d0b2e012850e820714640814009804e0022136c39715b901de136807685432d5c3f34279860e262a133c58711d9010635e8040848b29f44a0421b9822234a090c12112a108566a7897c83c71cf44c141d39b6e24ba0e1cde712e906be6cc8940833735b44c5416d9c6e262a093cb73131503c64fe87e680d703c445b403f8032353c2f38adb122d006645f8329110a002c5c48ccb061600fc00c8908807f013428c812f007d00661858ccb171222fc1948885003203d43c4401999962e2400588bf0d7e120c1858329110a0b5c21c86bf043200644788b3114b21e242028d67165231cc21589d71b7d00661a08019166100fe10c804d04f1002e5c48ccb0616063c1918329110a002c48a821905ae026c01f891d010a0e6a01fc2d7121a086434d89170f12035c07a8d25148213fa017c04d0c12086a005c18f064600bc005890d031e0c8c1948885007e2e22005c06b031e0c8c0058a5d121100be0c78323001616ec19488851712332c1858799005e130421a839b14b2311c0cd8252805f00bc0c783230d7a38dc1cd869b122e32b434e82fb001901ae00585bb0a8e063c191809b19960ca444280f90a221e6401789110d7a38dc2a680be805f063c1918911001624242f685bb065222145c4822919962464269802f01f201ac2a385111216100c3cc8445008e1b9438e81270b4205f461b81ae824f05a405fc52b001901ae665818f06460ca4442800b1212246401780f91222134c2f685bb17120c2c5128acd033e01ac2018799088a010c56481270a022d140b4829880d7063c191800b121224645c48329005e221401fcccb007e094a017c9110bda243404d8b2b145e30cc51286470c8a05e4124400b8b76063c1918329110a2e24665815f121a026c00581e30c16003448c89130a5224443df890b02d201aa005cb891996063c1918329110a057c15082cb03ee063c1918b8919960ca4442815f121a0134488890b017e0b4448e800b005e05a40e940bf817e063c5c48ccb09ba0c8c194888502be2434026830b0122242c04d81a909f223c4201845f07ca13b427881690176003409381c302da0b5205fc2cb1712332c10a80bf031e0c8c194888502be026c2dd830b04ce091418142d19232179c2dd8bd70b850916665836b01e60e8c1228e3684cf099c0c742cb831e0c8c19488850616332c5c4830502be0a8606b809b09f6243213cc6090f12086c1658278831f0a8466588c5031e01e418584fb01ae0c12152c6a1119d0a8645f832f10fe2e24665815f11820a845c48ccb03ee0c2c45f832f10fe03e43c48d4f0bda1a4401f419b8336130405f403f9712332c10a80f90a22173c18b803f1c6d0a866658b89117e0cbc129887e831f13d403c8b89199608646a7818f14ba23020c7cb89199608646a781f7117e0cbc43f818f13360a8471b8c090b850a86005802f171222fc197887f009a23241858ceb01ae230c29a84ef097e290a14cc5330019099e35e8ccb06460ca444280f5011e0c2c71b869d001a1a7c478869b04ce245a0c7c6c90616332c5c482990d7a38dc026860b1192057c22088c5031e1a6c467869d09f200342018ad113810a6614c86bd11a90a66354839d0a2e231428c807919962e243058e7f06162bb434e800d09f6035c133cb7500220e8c181421b84320a6410d82a51661095e2be831d042a094e07c83370609091634f8dd10d6504e63048e8280a7082c104824502ee1054209818d03261d5c3b8872109aa1a24713822b00a604e458a83f6848b))))) (q (q (q (ReplayFast.packedGroup 6 0x2441898121023a06bc05b804511aa05cc0028195119200fc31c8c09020a02742e8840304b100fe01f80910626332c05b804511aa1a7c45e81730616041434e816502b2034c188415982b201ca0b2c1db06a20f4c0a982c90022063c0bd41599996024418980b70616076c5a9403f824200fc0488313043500fe665830b016e05cc04883130242065446481af008a235408e869f117a0f44002810502b2070c01f8d1303a6010c511415999960c2c05b817301220c4c1e883cd023a00fc0ac87550b0900fe026809d04a200fc4664005824206bc08284f5023a0244189804511aa332c36688c9049230240488313049223342ee80b7008a23540b981090452332c1da816514361acc2ac81cf0b82082c0ce80810e061d743a18225082e00141eb85ee844b134c112841a8493177405b809106261ecc0b98109045218240e181d307e62e3c36a84d3088e387431985cb008d059604883130f6602dc02288d502e60424665830b05da073c4668609038605940e9410581220c4c02288d50242332c46286cd119201e459f810505de1aca0b9c0911386097c46940d3829a0a4c0b980d3043e003207bc0f70a2e2aaa0dec311033505ee16a80be8123332c366809082cb0dac0b240918122074c45d88e305e2066c0e188ed0d361edc05688dc82cb134c2fb83b50d5e2b34512819f02ca05ec1e982b70d1e1a3431986310c960292098c1ef017d04863658cca812323b4180811d1386065447182f1033602dc0268091033e048404e851711ce179c32181bd07ca1704201813108b906f646e88ed138602dc090809d11ce0c0408e81c30bce22ec2db82dd09e104c64e185170992287c283412191da270c0ca82970242332c04881b5033e0c0408e88e305e2066c05b83b503861a6c2cf8585099a09243218a170d3e06f427d409191da0c0408e819505e2066c66583b50122239c2f38643038604c4090829709f61a7c50b8ab1037b171c3594131826223b44e180b7009a332c18585170303114455540c78a2e2aac07b804d018e06f400882cd096a108c039849d08c5024647689c3032a02dc04e8091080601b2048c2f111da270c0ca80b7013a0c04471819b02421824026830b035e02440c08b3e826323b418089c3032a238c178819b016e013418581af0262182404e812100da024459f84030303117c06b83e51cb22d3a098c2f111da270c0ca88e3199602dc180811d0336070c133815b009a22ec19487b7076a0c2c473827b0c8614a44058a171792100c0988121052e13ec359818105360292098c51702622d140068a5309661172193c2fb0c3d0c4634d85848603332c33f8c2285e31b0466541958d9a332a082c9c3016e163c00583b5021204740d7812b03a61a6c2c286431816192c0ca8175020a092602b88e683ff0534006419589f213ec0ff819d0626039c381875d1c1217ba095c7a70aa617f42698c33144a291c27484fb02f2159c2408248812306bc05b89c30b1e1324259812b0122139c0268301032a0bc2180c9c309ea0c9c06b8d5f19d60a62095c58f096613240d7811d13860c2c27a8301062212dc195851b03a62b1c0e8829903362d142a9812b14490cae18884b70992163c2598301016e270c0268327835e0c2c56381d10336154c2cf819f195e0a62188c1af0992163c2598301016e270c005830b09ea1394273801103d601c402682c91a2611640968b45158e0a62180c4f50b1e035c1808313052e13ea180c4f501ae110427d42f1958e003216bc32700d50a9634e898a851b05541c8425f86222262058c9831b22262c047c6a103a101d604780b100e9080e41d83a104420cfc18041df82a60d420d3c0c906421e04567418f86c20b5c0084187835606940c340f392320eac48b40c181e619d4214842f1aa21442028c94d0c522522009c013127d011612f80c103a2063c46081a70c1201144628b1908061a84467866b0fde1a9445e823114220142022c0c1031e23040d386c111a6163c0058609084e04dc45d804517d6035c07b82f719f629120d3c1d1054a03040c788c103a219ac69a85d106562312057c4a308321d6c3b087650e1e03ac05785270d42121c235418f83a20a94060818f0a8e076c69b418f8d7a23440e88acd0a6a230a062c4d3144a031425c81a50405030635f88c911960744060821d118503060d380d7018218e40c740c183a21a9445e86bf1192232c46988cd0bc21ecc6ae85c103ee03042a48171161a22ea0c7c1d10d4a22f435f88c90d7a234446588d3031e23342f087b30c8a191c0ef85470a9e15242928ae1033a030445d88c30b8a0bc41048cf109da0fb40db821283bf074435f88c90d7a234446588d30d8222fc0c788cd0f660a3458c841303be08b40bc8181144d08b632386450bc20f840c98753045a313c319868106dd077e58c84130c8e33c4563848d16d6303c340824107c2085c0ef89bc851b1af446888cd0c8e191435f88c90d8222fc0e888c319e214d42468ac10519069e0e886a50d7e23240d386bd11a2232c46986c1117e185446685e10d5233ac06085c1068e18e432288c319e214d41ca84ed07da0fd4246854707c20624389876502ba0d0a1cac1d1031e1a9445e86bb15c20dac17a88ba818307441ca86bf11921af446888cb119a1b0445f88d30f66230c2f08cf10a6a13b41f6848d082e) (ReplayFast.packedGroup 6 0x17a20bdc30502f5089e116811912ee250c498891d0fd6163c4a981f11c3a178c4bf81bb171a23540b6811f14ea051438f8ab305be0f040ef81b08377089c0dd422d823225dc4a18931123a1fac30a84a7045a0a7c126823f033618cc31885c908063874092816111de338444d8a7511a908fe31c89430bfa24743f586150b7608fc32c825b11aa1e1c5c6834b0475093614f89430fd6254c70e828f0a46064c1158c4e845b24c44bb8943123a2f9c46a816d045a2acc16f83be847f247447783190c72250c2fe87eb0c2a16ec73d824f11aa2e341a5823b06a61e1c32c40d58a1200fe1a98522803f007c484890b1232163c48985fd04bd007e00f837301aa03642c782b5007e23d447e825f11e500fe1b5803f0eaa094201fc2b506f20dec1b9837d06d61ab401f824d11fa23dc3dd823f11e509362c7824d04ce1f0c49389210d3a089c49489f11182073c2d58273845e0922133c24d04e61a7411382d0849b093413388da849b099c12642738b1e097e34e8024849b239446f87b7047f0fcc2748e1d032608ac054403f923e24e44998e410bc61a7401f893b044f05ec337866d062e004201fc93311ea237449d825b1696343c20180d7047e0c0a00fc0d9007e007c34f86b311fa1a742a3817b04be0b4200fc0d901aa00fc11382b5049a1a7c359869d003e151c12fc111072203bc10f807702aa09cc5b7424d8b1e1a7411780250f86248467787ad0492339c19188c0849302a4225863301ef0aa43464025845e0fcc4ec86d5156638742a18633004a03da113c939044e3904359869d0a8e04441c880ef00ee054c1a78da50021089e48f89330bc63904359869d1276151c0bdc17b1cf609220bdc66f0cda04760088153072100fe06a80d90c72093401f817b04be089c08e425f865a0cbc18c88af1122095c472411d81aa0364126803f02f6249c08e863901a61f5c73d824f07de232c1a58b51024905ee31c817b044f089c069422d8d061b520bdc639045a05ea12cc22b09aa112c347417b8c92192c08e81930b1e09640bd82b519061dd41f9829314020fbc70e812504562ba45ec403f81b2035415a824d007e18e4116c26701a71a7c00f403f8b1e00fc11680d31c2d08b62c1827b1459034e08e8c8302f60fcc3ba84ed0d3a339c1178542807f18e4116894911ca1a7473d803f10e6034c448422d84be08b4490827b11b508b634e858f07e6291c276822f156608b436a427b8ac633d212fc64b0c9204740c9827b0f86236c18c8ce7045e097a13dc06f032609ea149c3f313b208bc70e854284f7291c673822b0da9099e34e825a84bf08ac0928ae91379096e73d8249062e0c1c008826b07420d3a12cc6391cf6094634e824f860a0922126c643127618e434e8e41037739ec1248317060e0f0c00840d38376034a124c0bf03de087c039828d029a0a4a06ac92d127e1f8c2c782b512e60fcc34e89d9045e2acc06a822d9c3a0a141ee422782ea1a741828111072203bc0f7814d0022382c03941ed8bea0d4c0ebc1d70cad077e2af817909f5044618280be81b3163c06c40df856a16d4559801481b335dc15a85d9039e036434e869b090628ac4b8892b130224f42d580de81b304646d540bd817a03640884173842e079419881ec80ab015432384d303be05cc0b540e980ca03a4675416b830e16842cf8539024a059206ec225035a03742cf85c10d0a05aa112c59b0b3209f4268818681bb06b4113859f06da090425180dc843713e4209822d051e0694513420b845618c412d875f03560d941698cde83fb0d94115410d808a0c2c037831f021a02120efc6311549076e0d58539148500360f7800d018f031c0a983fe83a7000c19781fc805f0cdc01741cf8646000a0e1ca7b015d06f634e893112a610242ad84f8833f15242a68952833725dc627897e81671834059824c832b1a944824181923a0cb445c417b8632160a0b9c64513ed05962a781b282c30dd40b040ab86461d7c05540f7828a1dda077c2fb017d031e05b8b6f02a902de10f861e80df332c365806e80e306d407b406f82e602dc0b2804d000a332c185806f0d82066c0ca869d02f606046e780d300e62d4c132839f011901be0b98165016e01bc66586090d82066c026830b06221a74038812103de067a037cccb0d82066c00286cd12d601bc2a3854d017e07bc188406f800a332c360819b02e602dc0b2804d0616031c34e81bd00de0fec24d84550d3606044c18cc11556373c65680ee837b1b0434d898303de16b20c0cccb0d82001405b830b079a0f440d7834f1b9d01be037804d03020f341e881af069e37ba0d7c0b30c21060628b804d0301031e0d78ccb0d82066c002807100de02dc0b98165009a0c2c68983cb07a2031c4a884f90d36373c201898306a22d1c6a98154835f332c360869d0335067e28186250f4a093a0b2c2f103361a74002816505e2066c665817b032b0bc40de417b9bde048609083c30cda02340ef801082cb0bc40cd8005125e261c665830b12fa1b344b5869f120a06bc4ba8dcb061e260c4a88b6502ca14d40c780bf07220bec33e823082cb134c321841b056e2b342d085470a9a067c05f83d305f602320acc5410a7e0d9c0a2874482430f0c5b7861f05f6087c046852f0021047632585a6820b19b4193403f807e187a048c61f1cf600fe0f78072800b)) (q (ReplayFast.packedGroup 6 0x1bf4106855f0fc2003c27d889b0176035c28c83371419036e15d84c706ca006206ac38d19ce016a054c98b131217c44a1891d0fd6007c21c858f037602a45c680d5049212842ad82f909f2035c25183c3193e004445c83a314dd03560ba80d500ae37da029c01f002600f448e898912ee029c4c585f112a6250c3f584390b1e036c4bf85790b8237cc0328ac513e205c402c822f0bea02d4261814b00a5036e1a0898b131217c44a1891d0fd6007c21c858f037614245c680a90492156c2fd82f909f208ac07384a9081e1c440f288d5027a078400781f50a4d02a60dd89430a7a13bc06588d4814f0d044a989430c2a10e460580a911de029c4bf88d50c8e262c2f889531286302c3f5811f029608bc02d80fd0dfa157c06a84fb0d0603940b740a78c720d044c585f10fd618542dd81bb057a2e3445c82c101aa148c14f829d17c6339c5d687c503ce029a06ac28f03be0f12054c98b0be21fac2c780a912fe191c11785f5032603640a588d4815318542dd80d5037500f601e80d280f718240c5405199ce08ac54d84ce807b01444a8803d00f5021e319801880f7234c4a08975130e246c3f38013003e1a740dd898f12fa01ec1908c61113222dc558801f00261a7418589990a320134097808718c21eb405440878522021c32a40a98a520c34040805b0e620d9406582e703c2083450b40878a8e03bc008407b8d3a06ec4be807b0ac227b203dc7e70d3a06ec4be84390b1e1eb429485ab00b60aec00cc01901ed016e0d98193024a08ac1fa8b06807b01444c380130c8600f44be40518682004c2c780510f7e242c48c89130be21a740dd8915000622fc2948031029608bc0f083dd01c10146009861500a203cc09c805b0fae252446581cf0d3a1eb40dd898f12de052c55880a9010e12ec1b1828505c1016e09c80f300a2004c00f84390b1e17c402d87cb118a073c34e85ab0376252c2e08d5d00f601fc1d984ad094608ac5fc86b3193e1a3439583b719ed01ee6ae85f10b82036c03d837d0d6605fc0c1817d09c22a5c1e2816f058208ac3958759041a001c20b40db9aba040c32a80db0aca1dec11541038be2040c1d88bf880b717c400f84390b1e291c34e87ad037608bc0a3830b03a608540378b890b822ac450b8403049207dc70e83e500b5051e0dd85f1148e007c21c858f028e2334558824902b6339c70e836b07ca1d5403984df03de127a0a3c5f1023e16ac09d824907ba1c2c2b082f914be2f745fc80ea827303cc0288013003e10e42c787c7048a24e449988c3039e047c34e87ad037624ec6ae8ab11be6115c081837b05761a3400c81628207064c0b385a3152a07f437d40f380a2004c00f864301e6040c01e896e8207192432184390b1e17c434e86ab0d5a06ec4a587db18120854673811f09f208bc158813b07da33e2079c03d127501864538a1506b5014600986150b1e1f8c49f897311a2073c34e81bb131e0afa009c11b003e10e42c7805109ea004c4c58985128626244bb85f10c52235456b8dab11720fd4094833d12fe1a242e083b30205004e00f80510a26051c09c80b101e6004c70981cf1b521a6c4b889791016018420188e9034e338444a4139803e01440a38513087236a46c88139045219344c784f50e821a6c48b897112f2233c0e789bd1aba078406d85b310160ecc03083ed082e08343998760828f144c213812908ca04e405880f31c262e246d4869b12e222cc16081e706b608e40fb80430bb618e464f84c9169a117209ccd910d3625c40a388ce8253109c2898c5d089e18242ba831d051614341638e4301fe0ab454183568207088c26a875d0edd014600f858f036201440818985131218a44bb405180a2253a081c58f003e06c40588e13039e004c0798439140236a46be85f10c5218c408182ab12f2193455887ad0491040e0588a010682007c21c858f0be218a4319863105561a740d383dd0562225407084ef01f60f9428c81c70176018c4598609005e013408182af0272118433d8369084204a20d8cd7703621fac48e8985128626244bb88d502da36ac4de83f507c613bc35085ab057106f61478ce6836335d42418da9087235f42f881bd0e821a2c34487ad057633a40d841bd8be2291c6da8c07039e047c34e822f029616d42d983dd069106c62fd858881b31dac12c401f8362007c4c580d90d3a1a7c48281558222093c182839101de087c1328153002205541a782b31bf506c600f892f12a225d44c3898b03620c3c4be41b1803e262c06c803d01a5066e01183dd09dd00f634e81ba804b1c1c0c9837501d5007e2c7801f007a241c4bb8943131224c435285fd004905ee18c83530bea148a01ec01f023225dc4a1898912620364116803d0b76066c1b581b102f62e340de88d5069e29d41358235113506f64a185fd1c3a2f9c27a891d0fd623bc18c837506ee235411d8a7501861c1c39580ed15660bdc0e481e7041d06c60cd811912ee250c498891d0fd6163c4a981f11c3a0a3c0dd8b8d11aa05b408f8a75037a0514225871f156606c416f83c6833704644bb8931047e089a01ec977131224c42fe897f0336170401e86330c622acc20381c917ce008c46a423f928605ec5c6823f11aa29d444d8ab304ae328211fc9430bfa38745f384f5123a1fac4778319036e23545e6823b14ea1c1c0768ab305be) (q (ReplayFast.packedGroup 6 0x1fac4a9812301fa1d6427c84fb0b7619fc02488b9083a23bc0cb8abd00ba001c0f0800f0b6e27842da84eb083201fc050405d92a6039c3f58123024a03f44a180b5004e103c0f885b70366009416f84c71765016601a8943000625b44bb8985123a1fac029867f00b225fc2f08a9d0d46002c1ce8c3710d600640a1812500921d0c37188b900f224c41ea889b00ba254c0af88ef1a560b1453f81930c9e32da02ec5e1186e0064388886b153a04ec2aa805d028219441a38d5d1be613dc1038a97042501762aa81bf031a06cc0c3877105460fe202cc03512ee2614001896d128624743f580530cfe017420e8127030222e402c88d500932e3c61b85bd03ce017c09d80c90b6e0b843b886e50091017601a8943000625b44bb8b8f123a1fac029867f11de0c6402e839d186e048c02f813b0ee21b9405385f90b7a079c06485b705c201262758048814f1fac03c808792620f54153889a80f317dc1f989d914ea164463c405d806a247447783191286000c4b68977171e1fac4a981970aa201e461b812301fa04940c9816116b62ecc1e282050b26038202cc62f102500d634e803480af14d410e8c14806b37146be8003006a015c3a089c716d6014c33f80590d361f7c4bc85e100ba08bc46780ad024624ac22d8b5f05120f540af889480bb000c01a805700a619fc3a089c70d3625e432a85e10fbe2dac4a68c81037e2e3c467812308b639b4072819080b31d0408d86d90d362dac3ef897103c60ff44748979171e1acc2e683850ca637740a1808680af120c6be803500ae1d0402c805300061a7c053869b120201741b0818f048608841d083090a0a309a053c03500062dac029867f14021a6c4a6811b190213e406b8b8f0806233c05681231256116c3028ad71166086418d8a6e80b30164029867f16d61a6c3ef81e307fa23a43598639119e2e3c0918cd1015a116c0fb892b15ae342c45940598b76014c33f869b129a078c1fe88e909f21acc25781ec806b120c6be800300a619fc02b805900161d042a986ab0d361f7c46789790bc200d2043c1870e8600f202ccd7d00b2015c2a380530006002c3a0869f010e007c34d88cf07fa23a417a80ad01ae24ac153808a810f0174043831517da1fda043c08b01ae04ca02ec0b90116080c08082430022300421785210a0d006654e801880b3015c2a98d7480af000c64b405380061b4201cc529142e155c2ac869f006230dc0f0805b00660a5471940358b82155c11780ad029231c4092845b0eb600861118c4e803f0a843d940038d92000a00cc86b01f9004e29e8c34800b04d445e40038006029c4c54003803e000c00f801900260cbc00280210302095c44d4005800a007a010c05301a5007e00f891d0026006434f805311e1007e00f80130032021c289802100ae016401c897f00ba17042018035060a141a02ec057003e004c00c80590042241c28986390d4a0c14088839901de142c10f8dfb01fd00e606680390cde0c7202cc01f0032008402b890711de2a7c06b86a5060a282a02bc02101a500e606684ab05b5008600f80130032021c054858f02aa015c3f5894312ee00e44bf80590042170420188d519c2226c0d38a5f01aa2e341d986890d1614f461683b7019d00864bf897712861fac0aa8341010e10e42c786450c8e235408f85ab00ba008445c82c105d2211c19d80c900c500861148257113606840648117171a008206ac1a714be14f40b7405980ae25dc01c897f0032250c3f5801f010e02a428984390b1e23bc03280d50af2170402c840311aa16ac06d805d06ee036206dc5c108062b1425183b308221a34318802305c60edc06cc2f501ae143206ac05712ee007c00c8087015200e44bf88ef00ca250c3f584390b1e191406a805d06ee05442f48a4f05ea0f1413f820901c61a0c0138c4e81ab250c2d588d48073015c4bb8943003e004c00c80870152109c09488d51172079c1ad81f70bb618e401c8ab9048e069c44d40cd884e309c18e8c5c81532624053c05701a5021e28985dd131e109c14340578032004c029c69d02a901462ee8a0f131d00f61e28b7b0781006601e816d003200f44c58977131217c44a98943123a004c00f858f00a2014c2fd82f90c6618c402b8095193e22e404389f112fd025625184a509f1021e48e802f1136069c46a4057920e24743f5826911de339c55080e7024a04ec38d87030d4a02541ee8a69019a13ba029c013007a25dc00c8051120e262c4c485f112a6250c48e87eb003e10e42c7805302ea0dc467380871172015c4bf85791be6173446a83590d4a1bec117819a810f17c459782c1010d014e4c585f10fd610e42c780a904e501464c489531286247430a801f18160144029405d8326016c02e80d880a3163c48380a712fe262c2f889430fd601441b88ce70b9a23541ac86a5045e0f7407d40518b1e029c4bf8647131617c44a9894318161fac30a843907c2064c028824d07ea0364054cbcf11a9029e31c82bd117220ac46a4053931624743f5826911de339c0bd85f506a6173402d4019807a05b41a0803d131625dc4c485f112a6250c48e87eb0026185400f84390b1e029c02988ef015225fc2bc89f100b2036c45c82c1040200640de80d481b7262c2f88953128601644f888ef06821fac21c858f0452235406d80d5045e052c09280fd0e5a) (ReplayFast.packedGroup 6 0x34dc060803c806f074401b891702d224644048185005e11e201bc1d10b760bac0108c990a6a3534678848d09da0f8c0208ae501be25345f68894804316ec17581d112d2123409b8041129d003e00080071272002c4858003020e24dc0e8800f00421fbc2018b19126603042148d36804307dc10c8060801f00d40e84001800e000c00786bd0c2a002c02281d1003e00dc4c7800100260084489896311ca25cc4b7853519e2123413e815717ba13b40c481b30e2e1a940ae80511cd20a0411283e907de08242a482d90b8901461b182e103ba2ccc10b83d90a4d00860008013131e2e34010891102d233c4276853b07c600ee0d4803a80432e34009898f1932048c29a8cf1091a017c5ee84ed00660f8c3c283ed0b6a18d413e8485109e239c1ba8205149d00064c789371216237449c893b127e017402a800102ae06ac29c81db0ebe0d942d083c704fa0ddc3428687033a1704627875d044500060ab805d000209f4112854f00b2064c120820b0b421a3c0bb83bb077a06dc171400180ba01540ab835f0a4a03f406e87590002014402b807d14fe05ac34286870042170202bc12504820f84346859f07760ef4055405181d22c6201bc00b0d7a007c02281d100ea004c3528c990a6a2f742768037122624641c585f1006100de0e88c990a6a13b43528045002619ac2dd801f0d7a123402b88e512e623f413e806d1292014435486150b7600fc6248079089600dc0b083b903960b82036c53504fa13b42a48b1919b629ec00c837e80af3264246853509da2f746788d4d0d4a004c2dd801f0c2a2e3405680fb07da0e2c09180fd024a017c01187070eda1e1402b84f501da01b4475872511b6018c04e889e80db020417a89bd0c01015e3ac8b8d0a6a015c13e89bd0832020403640578a6a0bf44a78057012a1662040c6150c6a188413e8255032608140e6405180a2097203ac00b0d7a007c0e889371216237449c82450d4a23d403a893300f20dac69b8b5d068901e633589d3013e053a03ac6bd127e19ac0e885491632100c3f785d103ee0184527860906ea247c20480c4801f01d40038003008a07440078a010026326435085350d7a245c474897112f22f74276898f1302123402e8b8d07da09f42424075800e002c001804503a201d400786a519321a8429a86bd0fbe25c44c089d909de24ac2ef80cb019213b404e80fb07ea018c45940758b76001c0058003008a074401a8c990d4214d43ef891712e225344ec84ef09da2f742a480cb07ea0fb41c584f905c20d8c563813b012a33e202ec1e906c6028a02cc54b02c9014e4dd81ea809324544a5848d0081011e04d890d09f6166c0bc80418a6a13b42778549163233ac56380d114f610ec057403d8a6a23c447b8903091a152458c8ceb158e336c06881c2806b1a8449e400f927a023c001400d8d7a000a003c6bf000700341528003001a014c003800f128625b446a853509da33c4009891d0fd6185433f897704f22e341f185b50246116a012c23106a1003e34e800d800e014c007898b004a00346f74025801e262c0238dee801f001c029800f001a09d40298007001e003430a867f000600943f5894312da25dc48382790016235409185ab06b20b8c061816f171e116a012c053000e003c014800d818e00341c1835106aa0e8c132801100e60bec0ff400f800e1854029867f0006003c3f5891d128625b44bb88ef04f20c64012897f006a09a448385cd04c6206c1048041007a0d6411780fb05fe116c627403d971e00f2020c1ab06ba0f0201ec2cb08b6092a01ac31904f21fac30a834111aa30dc63886f3045e050a012c00700a6000c02080251b8d003e003861500a619fc0018035008e09a4720839b0016007c64b869f11ae23f445e88ff001e0bcc17a87d30bc217345c78c3702ae082401e845b00661acc627816f09d6194c0718260808f001c02980c716ca0e445038350807b155c2ac818901021c343a1803d035a164c62084ee806b000c0058053000e00947208269003e185433f8c970d3e235c47e88bd001e02b447b8ccd11e5009600380530cb602dc06383c316de0d44503828c803314fc2b6400f8aa609ec35984f918160d4c26c81d6800f35dc01a89850d4200d44a1800312da25dc4c2891d0fd6014c33f805916d6002c46a800712fe178454e886b028604943a1800f009222e400c889b004a23bc0af8253126207dc36a86170af1009645c867f1a560b1453f81b30c9e042c2e08ac51262100c208860b0a2e0134011808908c100660648be707a9003e4a187eb16d6178400c8707153a21ac33f895309f629740df8931038a167c0d281ad030e0124078889b0ca222e447780eb009a35743058337199210ca003c03511aa000c0058943123a25b402c8b6b12ee1fac0298007001e17dc2fc8086801f250c4bb8b8f0fd6048c09286e302861d0c33f804911721074477800f1136011c04e8931023227645598be7088e0b7c2cb83e6801f06b405e8acf071629d2003c5bb006a2354001800b128624744b6805916d625dc4c287eb00a6254c5c786a309f613e44838403024603f43ac800f0bba049c2fb85f9083a24c41ea88ef032e009400381e108320b8459383b9166a2eca012c0e7024603f420180030016014c05a840f004a2ecc0fb84b10baa01d434983ac801f250c4bb8b8f16d6)))) (q (q (ReplayFast.packedGroup 6 0x32404b84f2800f07e409f4005800a36a400280070d3e00244814005801635f434f85f1001600141ce82d7001d00160058001000e005c08d800b000a001c001800115d61a6c4bc8c81142e035c0fb8b3c802f00ac6cf400b8016385c004800680171a7c005401581f2006403887d505c9002e0018007000a17c400b800900020cd41da87bb117a005416b800a802b23d43dd82eb002a08f447f84030c860b0c50b88f309261d2400c8e3911ee1acc147829b0711006628b899e802b23d4084831500f623dc09588f280131a740044005800e000c00289631122232c49c80c919e21a7c47e8d7d001300041c787a90eaa0d3c13580770031001600185f1000a005400481f9001d00560018005000e046c0008333071e1ea40e0834f01262d4c21e8270800b000c0038001000a07e400a838f0f521d541a7826b00ee1a7400cc153029a0044039861f098a04c200ac0091b5e368c4418acf1179001600185f1000e00041da8c97000a28d400a869f1b4e220c45e88f511fe297c2948158800b0ccc015807b0d3e001447a40178006325a003c029000e005c6d44007802e35f400b80070be20d04037800f93f600041da869b073a364c0184007802e001c037844900060d0464b80010be227ec34e810f067204241da869b073a08bc0568c37006224ac0f081e9009a00cc0ac82e305fe008c00c8003186e03f43b185f1000211b41ed8403003a19344bc8025001d00763048a7103aa107c1a680be803301f403f85570149003e032805b070e1aca003c00f000611940038b7700020ed40fc88fd0f7622f4005cac30061001e0058341001e2ddc00083b5000e1f8c4b98981116a23446bc81e70b01001e007800b000e2394474879d1175001e007800b0002001c6be839d0d3622cc2eb88948017003c005897311d622d449f88d10bae225a005c00f0016239446e88bb1102163444f400b8006003c23280190d3a2ddc3d5800106820ed400e800b0042007c43f813f10f900864b786431bd9007e00f85d71812216c466401f80020ed4458889d18e2020c0ac8a5e803b1eac00083b51272230c50a80308033258c4718937111e23242eb88ac801f00646dc8019000600041a0810f192e00742a98da91aea000c0378019068200040878c97003a151c007869d003e1a6c1ce86ab12e200842f8802580020ed44b8803912f100860378609084e022c06b84cb0532107c021869b112a177c089401d9b52007c0378001076a1a6c4748895119e0e140168acf1bc60a0c0ac81a28033005c001806f003e00041da8e490d3e23f448188bd11ea220c03485f10062297c1418158802f000c00ac69d001b2d9400a818f137610c40068090802b03bc08e400f801e046c00080030d3a003c00f89250a420ed408780170042176400c801d0a8e005200bc92517420b3c24c80170aa62af409540218006176400f8925003a00542a383910996022a00ac0151b521a6c5668971012e225200ec69b12e21b54495400f8d3a013c0078028803302fc1c887991bc9003e0008121001e0f241e5808d035e0e7a007c60d00022d1c3aa834f03e608441e780b2801b05340ff839105f6014a005c121000100266ca806a800f24e449e88c3021e35ca001c6cd0003000c35e80010006011448d800d0642226418581d112ea001c4b58009130e263c00580b10d4a24141d2830301ea11cc012400d800607440228001123625d4003896b0012261c4c7800b128214d40098bdd09da0e2c05882e106b224145088c9b003a01dc239861e801725f44a0853511da01bc4a08c3500ca1f9c35080fb0a7614a45ee84ed06b208ac013838b0e6a08240cc400980060744000891b0b76002408681948013000c0038001008a1af44a0898703a225ac29a897512361f9c0098b8d1a9a08745ee84ed113224bc1c58009005e22dc23282c107261b8c4df400992ea0e2c476805d004e02c4335862104aa07340fb81fb0ba6182445b4001800e002c001804503a2003c0108a01002600044888169122624545c78bdd09da178429d838b0075000600180070016003c0108001008a003435e81d112c63534448853509da2f742468cf112de28041758973131e1a9447e83a50012252407c8c47061222bc6d981f71096171411983d703b20b7c0b940098a6a09f4276854919d6297453d8019046e1cbc004400d8042001c005800f0002000c02281d1001a2e340098a0105d6263c64c85351a9a123410e8bdd09da0e2c1f68a770d42048c07d85b508b609f4031848511620c94024402180061af449c800f12761784003890b126e002c00082eb000601140e886a9127e00840d585390ebe0d942cd827d1ab6153c352838c8043000c0228007001600040078937121624fc49c81d10f8e24ec2f0811f00aa0084499803504de00f4092803702ea11cc033403d979218e40334037874a242c37183e10b8607dc042830901ae03e4444833f035a0454114804a804324e449d85e10f8e07442a48ceb0436035c2e181f7161a09ba007c00105d6001c00181d10b76003c010891312c6123402081371291008600780030002001c35e85bb05d601140e88037004224440b48479043a24245f68046804319ac30a804503a2004c5c68a010b760bac3548021023e03f40a287110ec61a9464c853519e21234276827d02ba0fb41a1854715c2) (ReplayFast.packedGroup 3 0xc03787eb00020ed400580071171002e001800512ee002c4a1800f021218544c485f111aa23bc037896d0fd600041da8339001a241c5e780ad1262013400b8953032e006c5c7897f0c12075400c801d0c6608ac0828567100e004459380bb036a064c5a780d7191900762fd803f0d15006611482b716b6344c13b8474802f241c5e7898912ee25b43f58517013a25fc04c8c7100ca18c440380bb009a0ce408483b5025a06e406b8aaf09c20e441c085470149003e00289890be22354001806f12da1fac00083b51286004c6788535018613b41c586a50061002e0018005113626244bb88d500de1fac4a180098132)) (q (ReplayFast.packedGroup 2 0x250c000800700120cd446a800f002624c400a807b164209b400882fb16c603ba009c6150fd602b2007c33502121fac1da821d002614d4498801500f6254c0cf897f0a521692004c003000a235444d8943065226244bb87eb0011001e002898912ee000c003800b930a18a404c4007800a26244bb85f111aa) (q (ReplayFast.packedGroup 1 0x262c34e800d1bdd001600086c1000a000c4c48977001600144c489770be2000c46a87eb00020ed400388b903f20b5c09f4007800a26244bb800312da) (ReplayFast.packedGroup 0 0x436580050002000c3608d768007001400086c10006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2158521 : (runProg 6 (evenMask 217) (s2158521,get4 s2158521 0) p2158521).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1437 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1438 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1443 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2715 := (m.upC 52 0 [54, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  intro h44 h58 h59 h61 h122 h126 h128 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u126 (R u122 (R u121 Z2973 121) 122) 126)
  have u114 := (R u126 (R u122 (R u121 Z2977 121) 122) 126)
  have u106 := (R u126 (R u122 (R u121 Z2978 121) 122) 126)
  have u90 := (R u126 (R u122 (R u121 Z2979 121) 122) 126)
  have u62 := (R u126 Z3158 126)
  have u118 := (R u128 (R u126 (R u122 Z3195 122) 126) 128)
  have u110 := (R u128 (R u126 (R u122 Z3196 122) 126) 128)
  have u94 := (R u128 (R u126 (R u122 Z3197 122) 126) 128)
  have u64 := (R u128 Z3264 128)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2158521 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3949,(R u1 Z6 1),(R u1 Z6 1)⟩,Z905,(R (R Z1745 u106 106) u114 114),Z2666⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z4017,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u6 Z1073 6),(R Z1900 u69 69),Z2862⟩,⟨⟨Z519,Z4085,Z519,Z519⟩,(R (R Z1370 u89 89) u123 123),Z2201,Z3412⟩,⟨⟨(R u7 Z703 7),Z4158,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1546,Z2422,Z3810⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z3965 u114 114),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z942,Z1775,(R (R (R Z2748 u113 113) u118 118) u125 125)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4034,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u71 Z1139 71),Z1958,(R u61 (R u57 Z3122 57) 61)⟩,⟨⟨Z563,Z4103,Z563,Z563⟩,Z1387,(R (R Z2275 u106 106) u124 124),Z3488⟩,⟨Z745,Z1571,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3897⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3983 u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z990,(R (R Z1821 u44 44) u164 164),Z2810⟩,⟨⟨Z428,(R Z4051 u90 90),Z428,Z428⟩,Z1181,(R u71 Z2002 71),(R u128 (R u126 Z3294 126) 128)⟩,⟨⟨(R Z604 u5 5),(R (R Z4120 u106 106) u124 124),(R Z604 u5 5),(R Z604 u5 5)⟩,Z1428,Z2342,Z3547⟩,⟨Z787,(R (R Z1610 u64 64) u160 160),(R (R (R Z2615 u49 49) u59 59) u179 179),Z3914⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3999,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1035,Z1849,Z2836⟩,⟨⟨Z484,Z4068,Z484,Z484⟩,(R (R (R Z1291 u25 25) u58 58) u154 154),Z2049,Z3351⟩,⟨⟨(R u6 Z644 6),Z4139,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1487,Z2399,Z3651⟩,⟨Z854,(R u65 Z1679 65),Z2649,Z3930⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3953,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z913,Z1751,Z2683⟩,⟨⟨(R u71 Z308 71),(R Z4021 u106 106),(R u71 Z308 71),(R u71 Z308 71)⟩,(R u70 Z1086 70),(R u6 Z1912 6),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z527,Z4090,Z527,Z527⟩,(R (R Z1374 u89 89) u123 123),(R Z2218 u105 105),Z3424⟩,⟨⟨(R u71 Z714 71),Z4164,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1555,Z2430,Z3823⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3969,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z951,Z1783,Z2754⟩,⟨⟨Z368,Z4038,Z368,Z368⟩,(R u71 Z1148 71),(R u7 Z1971 7),Z3211⟩,⟨⟨Z575,Z4107,Z575,Z575⟩,Z1391,Z2317,Z3496⟩,⟨Z752,Z1576,(R u128 Z2478 128),Z3902⟩⟩,⟨⟨⟨Z163,Z3987,Z163,Z163⟩,Z998,Z1828,Z2814⟩,⟨⟨Z437,(R Z4055 u90 90),Z437,Z437⟩,Z1194,Z2011,(R u128 (R u126 Z3304 126) 128)⟩,⟨⟨Z612,(R Z4125 u114 114),Z612,Z612⟩,(R u61 Z1443 61),Z2383,Z3608⟩,⟨(R u1 Z795 1),(R u128 Z1620 128),(R (R (R Z2620 u49 49) u59 59) u179 179),(R Z3918 u106 106)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4003,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1043,(R Z1874 u5 5),Z2841⟩,⟨⟨Z493,Z4072,Z493,Z493⟩,(R (R Z1295 u58 58) u154 154),Z2063,Z3372⟩,⟨⟨(R u6 Z651 6),Z4143,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1506 u62 62),Z2409,Z3670⟩,⟨Z863,Z1698,Z2653,(R Z3934 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3957 u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,Z926,Z1758,(R (R Z2697 u114 114) u124 124)⟩,⟨⟨(R u71 Z312 71),(R Z4025 u114 114),(R u71 Z312 71),(R u71 Z312 71)⟩,Z1110,(R u6 Z1923 6),(R u128 Z2890 128)⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z4094,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,Z1378,(R (R Z2222 u105 105) u123 123),Z3441⟩,⟨(R u71 Z723 71),Z1562,Z2437,Z3865⟩⟩,⟨⟨⟨Z88,(R Z3973 u124 124),Z88,Z88⟩,Z963,Z1794,Z2765⟩,⟨⟨(R (R (R Z391 u25 25) u41 41) u137 137),Z4042,(R (R (R Z391 u25 25) u41 41) u137 137),(R (R (R Z391 u25 25) u41 41) u137 137)⟩,(R u71 Z1155 71),(R u7 Z1978 7),Z3231⟩,⟨⟨Z579,Z4112,Z579,Z579⟩,Z1395,(R (R (R Z2327 u105 105) u110 110) u125 125),Z3505⟩,⟨Z761,Z1584,Z2560,Z3906⟩⟩,⟨⟨⟨Z190,Z3991,Z190,Z190⟩,Z1002,Z1832,Z2819⟩,⟨⟨Z446,(R Z4059 u90 90),Z446,Z446⟩,Z1207,Z2025,(R u128 (R Z3315 u124 124) 128)⟩,⟨⟨Z619,(R Z4129 u124 124),Z619,Z619⟩,(R (R (R Z1477 u89 89) u94 94) u125 125),Z2387,Z3632⟩,⟨(R u65 Z824 65),(R u128 Z1633 128),(R (R Z2641 u113 113) u123 123),Z3922⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4007,(R u70 Z279 70),(R u70 Z279 70)⟩,(R Z1053 u69 69),Z1881,Z2846⟩,⟨⟨Z503,Z4077,Z503,Z503⟩,Z1339,(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),Z3378⟩,⟨⟨(R u70 Z670 70),(R Z4148 u114 114),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1537,Z2413,Z3696⟩,⟨(R (R Z895 u90 90) u114 114),Z1705,Z2658,Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3961,(R u65 Z32 65),(R u65 Z32 65)⟩,Z933,Z1769,(R u61 Z2715 61)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z4029 u124 124),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u7 Z1120 7),(R u70 Z1935 70),(R Z2908 u118 118)⟩,⟨⟨Z558,Z4098,Z558,Z558⟩,Z1382,Z2267,Z3469⟩,⟨(R u71 Z730 71),Z1566,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3870⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3979,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z977 u148 148),Z1799,Z2806⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z4047,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1168,(R u71 Z1994 71),(R u128 Z3247 128)⟩,⟨⟨Z587,(R (R Z4116 u106 106) u114 114),Z587,Z587⟩,Z1418,Z2333,Z3521⟩,⟨Z777,Z1590,(R (R Z2567 u58 58) u178 178),Z3910⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3995,(R u6 Z259 6),(R u6 Z259 6)⟩,(R Z1027 u5 5),Z1842,Z2832⟩,⟨⟨Z477,Z4064,Z477,Z477⟩,Z1214,Z2038,Z3320⟩,⟨⟨(R Z628 u69 69),Z4134,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1482,Z2392,Z3642⟩,⟨Z847,(R u1 Z1647 1),(R Z2645 u123 123),(R Z3926 u114 114)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4013,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u6 Z1060 6),Z1889,Z2855⟩,⟨⟨Z510,Z4081,Z510,Z510⟩,Z1353,(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),Z3385⟩,⟨⟨(R u7 Z691 7),Z4153,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1541,Z2418,Z3749⟩,⟨Z899,Z1716,Z2662,Z3945⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3950,(R u1 Z15 1),(R u1 Z15 1)⟩,Z907,Z1746,Z2667⟩,⟨⟨(R u71 Z301 71),Z4018,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u6 Z1074 6),(R Z1901 u69 69),Z2863⟩,⟨⟨Z521,Z4086,Z521,Z521⟩,(R (R Z1371 u89 89) u123 123),Z2205,Z3415⟩,⟨⟨(R u7 Z704 7),(R Z4159 u124 124),(R u7 Z704 7),(R u7 Z704 7)⟩,Z1547,Z2424,Z3816⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z3966 u114 114),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z945,Z1777,(R (R Z2750 u118 118) u125 125)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4035,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u71 Z1142 71),(R u7 Z1965 7),(R u61 (R u57 Z3123 57) 61)⟩,⟨⟨Z569,Z4104,Z569,Z569⟩,Z1388,Z2276,Z3489⟩,⟨Z746,Z1572,(R u128 Z2467 128),Z3898⟩⟩,⟨⟨⟨Z141,(R Z3984 u90 90),Z141,Z141⟩,Z992,(R (R Z1823 u44 44) u164 164),Z2811⟩,⟨⟨Z431,(R (R Z4052 u90 90) u106 106),Z431,Z431⟩,Z1184,(R u71 Z2003 71),(R u128 Z3298 128)⟩,⟨⟨Z607,(R Z4122 u106 106),Z607,Z607⟩,(R u61 Z1432 61),(R Z2353 u62 62),Z3550⟩,⟨Z789,(R (R Z1611 u64 64) u160 160),(R (R (R Z2616 u49 49) u59 59) u179 179),Z3915⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4000,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1037,Z1850,Z2837⟩,⟨⟨Z486,Z4069,Z486,Z486⟩,(R (R (R Z1292 u25 25) u58 58) u154 154),Z2054,Z3352⟩,⟨⟨(R u6 Z647 6),(R Z4140 u114 114),(R u6 Z647 6),(R u6 Z647 6)⟩,Z1492,Z2401,Z3661⟩,⟨Z856,(R (R Z1687 u105 105) u113 113),Z2650,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3954,(R u65 Z21 65),(R u65 Z21 65)⟩,Z916,Z1752,Z2692⟩,⟨⟨(R u71 Z309 71),Z4022,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u70 Z1089 70),(R u6 Z1918 6),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨Z528,(R Z4091 u106 106),Z528,Z528⟩,Z1375,(R (R Z2219 u105 105) u123 123),Z3425⟩,⟨⟨(R u71 Z717 71),(R Z4166 u124 124),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1558,Z2432,Z3824⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3970,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z952,Z1784,Z2757⟩,⟨⟨(R u1 Z370 1),Z4039,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1150 71),(R u7 Z1973 7),(R u61 Z3225 61)⟩,⟨⟨Z576,Z4108,Z576,Z576⟩,Z1392,(R (R (R Z2323 u105 105) u110 110) u125 125),Z3498⟩,⟨Z755,Z1578,(R u128 Z2480 128),Z3903⟩⟩,⟨⟨⟨Z164,Z3988,Z164,Z164⟩,Z999,Z1829,Z2815⟩,⟨⟨Z440,(R (R Z4056 u90 90) u114 114),Z440,Z440⟩,Z1196,Z2016,(R u128 (R u126 Z3305 126) 128)⟩,⟨⟨Z613,Z4126,Z613,Z613⟩,(R (R Z1449 u25 25) u157 157),Z2384,Z3610⟩,⟨(R u1 Z798 1),(R u128 Z1622 128),Z2627,Z3919⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4004,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1045,(R Z1875 u5 5),Z2843⟩,⟨⟨Z495,Z4073,Z495,Z495⟩,Z1322,Z2135,Z3373⟩,⟨⟨(R u6 Z653 6),(R Z4144 u124 124),(R u6 Z653 6),(R u6 Z653 6)⟩,Z1534,Z2410,Z3689⟩,⟨Z866,Z1699,Z2654,Z3937⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3958 u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,Z928,Z1760,(R (R Z2699 u114 114) u124 124)⟩,⟨⟨(R u71 Z313 71),Z4026,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1113 7),(R u6 Z1924 6),(R u128 Z2894 128)⟩,⟨⟨(R (R Z551 u44 44) u140 140),(R Z4095 u114 114),(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,Z1379,Z2254,Z3443⟩,⟨(R u71 Z726 71),Z1563,Z2439,Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3974 u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z973 u148 148),Z1795,Z2766⟩,⟨⟨(R u65 Z396 65),Z4043,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1156 71),(R u71 Z1988 71),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨⟨Z580,(R Z4113 u106 106),Z580,Z580⟩,Z1406,(R (R Z2328 u105 105) u125 125),Z3506⟩,⟨Z768,Z1585,(R (R (R Z2562 u49 49) u58 58) u178 178),(R Z3907 u90 90)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3992,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1003,Z1833,Z2823⟩,⟨⟨Z448,(R (R Z4060 u90 90) u124 124),Z448,Z448⟩,Z1210,Z2028,Z3317⟩,⟨⟨Z622,Z4131,Z622,Z622⟩,(R (R Z1478 u94 94) u125 125),Z2388,Z3633⟩,⟨(R u65 Z830 65),(R Z1634 u94 94),(R (R Z2642 u113 113) u123 123),Z3923⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4008,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R Z1054 u69 69),Z1883,Z2847⟩,⟨⟨Z504,Z4078,Z504,Z504⟩,(R (R (R Z1344 u25 25) u59 59) u155 155),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3380⟩,⟨⟨(R (R Z682 u94 94) u110 110),(R Z4149 u114 114),(R (R Z682 u94 94) u110 110),(R (R Z682 u94 94) u110 110)⟩,Z1538,Z2414,Z3742⟩,⟨(R (R Z896 u90 90) u114 114),Z1707,Z2659,Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3962,(R u65 Z33 65),(R u65 Z33 65)⟩,Z935,Z1772,(R (R Z2723 u49 49) u181 181)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4031,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u7 Z1127 7),(R u70 Z1938 70),(R u61 (R u57 Z3116 57) 61)⟩,⟨⟨Z560,(R Z4099 u124 124),Z560,Z560⟩,Z1384,(R (R Z2270 u106 106) u124 124),Z3470⟩,⟨(R u71 Z732 71),Z1567,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3871⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3980,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z981,Z1800,Z2807⟩,⟨⟨Z421,(R Z4048 u90 90),Z421,Z421⟩,Z1172,(R u71 Z1997 71),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z592,(R Z4117 u106 106),Z592,Z592⟩,(R (R Z1423 u90 90) u124 124),Z2334,Z3524⟩,⟨Z778,Z1595,Z2594,Z3911⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3996,(R u6 Z261 6),(R u6 Z261 6)⟩,(R Z1028 u5 5),Z1846,Z2833⟩,⟨⟨Z478,Z4065,Z478,Z478⟩,Z1215,Z2042,Z3321⟩,⟨⟨Z633,Z4135,Z633,Z633⟩,Z1483,Z2393,Z3644⟩,⟨Z849,(R (R (R Z1661 u41 41) u49 49) u161 161),(R (R Z2646 u113 113) u123 123),Z3927⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4014,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u6 Z1063 6),Z1890,Z2856⟩,⟨⟨Z512,Z4082,Z512,Z512⟩,Z1354,(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),Z3386⟩,⟨⟨(R u7 Z694 7),Z4154,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1543,Z2419,Z3750⟩,⟨Z900,Z1720,Z2663,Z3946⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3951,(R u1 Z16 1),(R u1 Z16 1)⟩,Z909,Z1748,Z2679⟩,⟨⟨(R u71 Z302 71),Z4019,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u6 Z1076 6),Z1905,Z2869⟩,⟨⟨Z522,(R Z4087 u124 124),Z522,Z522⟩,(R (R Z1372 u89 89) u123 123),Z2214,Z3417⟩,⟨⟨(R u7 Z706 7),Z4161,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1552,Z2425,Z3817⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3967,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z947,Z1778,(R (R (R Z2751 u113 113) u118 118) u125 125)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4036,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u71 Z1144 71),(R u7 Z1967 7),(R u61 (R u57 Z3124 57) 61)⟩,⟨⟨Z572,Z4105,Z572,Z572⟩,Z1389,(R u61 Z2279 61),Z3491⟩,⟨Z749,Z1573,(R u128 Z2469 128),Z3900⟩⟩,⟨⟨⟨Z161,Z3985,Z161,Z161⟩,Z995,(R (R Z1824 u44 44) u164 164),Z2812⟩,⟨⟨Z433,(R Z4053 u90 90),Z433,Z433⟩,Z1186,(R u71 Z2004 71),(R u128 Z3299 128)⟩,⟨⟨Z609,Z4123,Z609,Z609⟩,(R u61 Z1437 61),(R Z2354 u62 62),Z3602⟩,⟨Z790,(R (R Z1612 u64 64) u160 160),(R (R (R Z2618 u49 49) u59 59) u179 179),Z3916⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z4001 u114 114),(R u70 Z273 70),(R u70 Z273 70)⟩,Z1039,Z1851,Z2838⟩,⟨⟨Z487,(R Z4070 u114 114),Z487,Z487⟩,(R (R (R Z1293 u25 25) u58 58) u154 154),Z2061,Z3353⟩,⟨⟨(R u6 Z648 6),Z4141,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1493,Z2404,Z3663⟩,⟨Z858,Z1693,Z2651,Z3932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3955,(R u65 Z22 65),(R u65 Z22 65)⟩,Z919,Z1754,(R (R Z2694 u114 114) u124 124)⟩,⟨⟨(R u71 Z310 71),Z4023,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u70 Z1095 70),(R u6 Z1920 6),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z532,Z4092,Z532,Z532⟩,Z1376,(R (R Z2220 u105 105) u123 123),Z3427⟩,⟨(R u71 Z720 71),Z1560,Z2433,Z3825⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3971,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z957,Z1786,Z2759⟩,⟨⟨(R u1 Z373 1),Z4040,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1152 71),(R u7 Z1976 7),(R u61 Z3226 61)⟩,⟨⟨Z577,Z4109,Z577,Z577⟩,Z1393,(R (R (R Z2325 u105 105) u110 110) u125 125),Z3500⟩,⟨Z758,Z1579,(R u128 Z2481 128),Z3904⟩⟩,⟨⟨⟨Z187,Z3989,Z187,Z187⟩,Z1000,Z1830,Z2817⟩,⟨⟨Z442,(R Z4057 u90 90),Z442,Z442⟩,Z1200,Z2019,(R u128 (R u126 Z3306 126) 128)⟩,⟨⟨Z616,Z4127,Z616,Z616⟩,Z1468,Z2385,Z3611⟩,⟨(R (R (R Z814 u25 25) u49 49) u145 145),(R u128 Z1623 128),Z2630,Z3920⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4005,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1048,(R Z1876 u5 5),Z2844⟩,⟨⟨Z496,(R Z4074 u124 124),Z496,Z496⟩,Z1327,(R (R (R (R Z2138 u41 41) u44 44) u58 58) u170 170),Z3375⟩,⟨⟨(R u70 Z661 70),Z4146,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1535,Z2411,Z3690⟩,⟨Z868,Z1701,Z2655,Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3959,(R u65 Z27 65),(R u65 Z27 65)⟩,Z929,Z1763,Z2700⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z4027,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u7 Z1116 7),(R u6 Z1925 6),(R u128 Z2902 128)⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z4096,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,Z1380,Z2256,Z3445⟩,⟨(R u71 Z727 71),Z1564,Z2444,Z3867⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3977,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z975 u148 148),Z1797,(R Z2777 u62 62)⟩,⟨⟨(R u65 Z399 65),Z4044,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1158,(R u71 Z1991 71),(R u128 Z3245 128)⟩,⟨⟨Z581,(R Z4114 u106 106),Z581,Z581⟩,Z1407,Z2330,Z3517⟩,⟨Z771,Z1587,(R (R (R Z2563 u49 49) u58 58) u178 178),(R Z3908 u90 90)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z3993 u106 106),(R u6 Z256 6),(R u6 Z256 6)⟩,Z1004,Z1839,Z2824⟩,⟨⟨(R (R Z472 u90 90) u106 106),(R Z4062 u90 90),(R (R Z472 u90 90) u106 106),(R (R Z472 u90 90) u106 106)⟩,Z1212,Z2033,Z3318⟩,⟨⟨Z625,Z4132,Z625,Z625⟩,(R (R (R Z1479 u89 89) u94 94) u125 125),Z2389,Z3635⟩,⟨(R (R Z840 u89 89) u113 113),Z1640,(R Z2643 u113 113),Z3924⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z4009 u124 124),(R u7 Z285 7),(R u7 Z285 7)⟩,(R Z1055 u69 69),Z1884,Z2849⟩,⟨⟨Z506,(R Z4079 u106 106),Z506,Z506⟩,(R (R (R Z1345 u25 25) u59 59) u155 155),Z2170,Z3382⟩,⟨⟨Z686,(R (R Z4150 u114 114) u124 124),Z686,Z686⟩,Z1539,Z2415,Z3743⟩,⟨(R (R Z897 u90 90) u114 114),Z1710,Z2660,Z3943⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3963,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z937,Z1773,Z2742⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z4032 u90 90),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u7 Z1129 7),(R u70 Z1944 70),(R u61 (R u57 Z3117 57) 61)⟩,⟨⟨Z561,Z4101,Z561,Z561⟩,Z1385,(R (R Z2272 u106 106) u124 124),Z3471⟩,⟨Z735,Z1569,(R (R Z2459 u64 64) u176 176),Z3872⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3981,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z984,Z1812,Z2808⟩,⟨⟨Z424,(R Z4049 u90 90),Z424,Z424⟩,Z1174,(R u71 Z1999 71),(R u128 (R u126 Z3292 126) 128)⟩,⟨⟨(R Z601 u5 5),(R Z4118 u106 106),(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1424 u90 90) u124 124),Z2336,Z3545⟩,⟨Z784,Z1601,Z2604,Z3912⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3997,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1032,Z1847,Z2834⟩,⟨⟨Z480,(R Z4066 u106 106),Z480,Z480⟩,Z1283,Z2043,Z3327⟩,⟨⟨(R u6 Z638 6),Z4136,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1484,Z2394,Z3645⟩,⟨Z850,(R u65 Z1670 65),Z2647,Z3928⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4015,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u6 Z1069 6),Z1892,Z2857⟩,⟨⟨Z513,(R Z4083 u114 114),Z513,Z513⟩,Z1356,(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171),Z3388⟩,⟨⟨(R u7 Z695 7),(R Z4155 u124 124),(R u7 Z695 7),(R u7 Z695 7)⟩,Z1544,Z2420,Z3756⟩,⟨Z902,(R (R Z1743 u106 106) u114 114),Z2664,(R Z3947 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3952,(R u1 Z17 1),(R u1 Z17 1)⟩,Z911,Z1749,Z2680⟩,⟨⟨(R u71 Z303 71),Z4020,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u6 Z1077 6),(R u6 Z1909 6),Z2875⟩,⟨⟨Z526,Z4089,Z526,Z526⟩,(R Z1373 u123 123),(R (R Z2217 u105 105) u123 123),Z3422⟩,⟨⟨(R Z709 u143 143),(R Z4162 u124 124),(R Z709 u143 143),(R Z709 u143 143)⟩,Z1553,Z2427,Z3818⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3968,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z950,Z1780,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z4037 u106 106),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u71 Z1146 71),(R u7 Z1968 7),(R (R u61 Z3129 61) u62 62)⟩,⟨⟨Z574,(R Z4106 u114 114),Z574,Z574⟩,Z1390,(R (R Z2298 u41 41) u173 173),Z3495⟩,⟨Z751,Z1575,(R u128 Z2471 128),Z3901⟩⟩,⟨⟨⟨Z162,Z3986,Z162,Z162⟩,Z996,(R (R Z1825 u44 44) u164 164),Z2813⟩,⟨⟨Z434,(R Z4054 u90 90),Z434,Z434⟩,Z1190,Z2005,(R u128 Z3300 128)⟩,⟨⟨Z610,Z4124,Z610,Z610⟩,(R u61 Z1438 61),Z2382,Z3603⟩,⟨Z792,(R (R Z1613 u64 64) u160 160),(R (R Z2619 u59 59) u179 179),(R Z3917 u106 106)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z4002 u114 114),(R u70 Z274 70),(R u70 Z274 70)⟩,Z1041,Z1852,Z2839⟩,⟨⟨Z490,Z4071,Z490,Z490⟩,(R (R (R Z1294 u25 25) u58 58) u154 154),Z2062,Z3355⟩,⟨⟨(R u6 Z650 6),Z4142,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1505 u62 62),Z2406,Z3668⟩,⟨Z860,Z1696,Z2652,(R Z3933 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3956,(R u65 Z23 65),(R u65 Z23 65)⟩,Z921,Z1757,(R (R Z2695 u114 114) u124 124)⟩,⟨⟨(R u71 Z311 71),Z4024,(R u71 Z311 71),(R u71 Z311 71)⟩,(R (R Z1105 u94 94) u118 118),(R u6 Z1921 6),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨Z538,Z4093,Z538,Z538⟩,Z1377,(R Z2221 u123 123),Z3430⟩,⟨(R u71 Z721 71),Z1561,Z2435,Z3854⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3972,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z958,Z1789,Z2760⟩,⟨⟨(R u1 Z379 1),(R Z4041 u114 114),(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1153 71),(R u7 Z1977 7),(R u61 Z3227 61)⟩,⟨⟨Z578,(R Z4110 u124 124),Z578,Z578⟩,Z1394,(R (R Z2326 u110 110) u125 125),Z3501⟩,⟨Z760,Z1581,(R Z2483 u110 110),Z3905⟩⟩,⟨⟨⟨Z189,Z3990,Z189,Z189⟩,Z1001,Z1831,Z2818⟩,⟨⟨Z443,(R Z4058 u90 90),Z443,Z443⟩,Z1202,Z2022,(R u128 Z3310 128)⟩,⟨⟨Z618,Z4128,Z618,Z618⟩,(R (R (R Z1476 u89 89) u94 94) u125 125),Z2386,Z3613⟩,⟨(R u65 Z821 65),(R u128 Z1631 128),Z2639,Z3921⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4006,(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1051 u69 69),Z1880,Z2845⟩,⟨⟨Z501,Z4076,Z501,Z501⟩,Z1328,(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),Z3376⟩,⟨⟨(R u70 Z664 70),(R Z4147 u114 114),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1536,Z2412,Z3691⟩,⟨Z872,Z1704,Z2656,Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3960,(R u65 Z31 65),(R u65 Z31 65)⟩,Z931,Z1768,(R u61 Z2702 61)⟩,⟨⟨Z315,Z4028,Z315,Z315⟩,(R u7 Z1118 7),(R Z1926 u166 166),(R u128 Z2903 128)⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z4097,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,Z1381,Z2258,Z3446⟩,⟨(R u71 Z729 71),Z1565,Z2450,Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3978,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z976 u148 148),Z1798,(R Z2778 u62 62)⟩,⟨⟨(R u65 Z405 65),(R Z4045 u124 124),(R u65 Z405 65),(R u65 Z405 65)⟩,Z1163,(R u71 Z1993 71),(R u128 Z3246 128)⟩,⟨⟨Z586,(R Z4115 u106 106),Z586,Z586⟩,Z1409,Z2331,Z3519⟩,⟨Z772,Z1589,(R (R (R Z2565 u49 49) u58 58) u178 178),Z3909⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z3994 u106 106),(R u6 Z257 6),(R u6 Z257 6)⟩,(R Z1025 u5 5),Z1841,Z2829⟩,⟨⟨Z474,Z4063,Z474,Z474⟩,Z1213,Z2034,Z3319⟩,⟨⟨(R Z627 u69 69),(R Z4133 u114 114),(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1480 u89 89) u125 125),Z2390,Z3641⟩,⟨Z845,(R u1 Z1644 1),(R (R Z2644 u113 113) u123 123),(R Z3925 u114 114)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z4010 u124 124),(R u7 Z286 7),(R u7 Z286 7)⟩,Z1057,Z1886,Z2850⟩,⟨⟨Z507,Z4080,Z507,Z507⟩,(R (R (R Z1346 u25 25) u59 59) u155 155),Z2188,Z3384⟩,⟨⟨(R u7 Z688 7),(R Z4152 u114 114),(R u7 Z688 7),(R u7 Z688 7)⟩,Z1540,Z2416,Z3746⟩,⟨Z898,Z1715,Z2661,Z3944⟩⟩⟩,⟨⟨⟨⟨Z35,Z3964,Z35,Z35⟩,Z939,Z1774,(R (R (R Z2747 u113 113) u118 118) u125 125)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4033,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u7 Z1130 7),(R (R Z1952 u110 110) u118 118),(R u61 (R u57 Z3118 57) 61)⟩,⟨⟨Z562,(R Z4102 u106 106),Z562,Z562⟩,Z1386,(R (R Z2273 u106 106) u124 124),Z3472⟩,⟨Z739,Z1570,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3896⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3982,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z986,(R (R Z1820 u44 44) u164 164),Z2809⟩,⟨⟨Z425,(R Z4050 u90 90),Z425,Z425⟩,Z1178,(R u71 Z2000 71),(R u128 (R u126 Z3293 126) 128)⟩,⟨⟨(R Z602 u5 5),(R Z4119 u106 106),(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1427 u90 90) u124 124),Z2340,Z3546⟩,⟨Z786,(R (R Z1609 u64 64) u160 160),Z2613,Z3913⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3998,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1034,Z1848,Z2835⟩,⟨⟨Z481,Z4067,Z481,Z481⟩,Z1286,Z2048,Z3328⟩,⟨⟨(R u6 Z642 6),(R Z4137 u124 124),(R u6 Z642 6),(R u6 Z642 6)⟩,Z1486,Z2395,Z3647⟩,⟨Z852,(R u65 Z1673 65),Z2648,Z3929⟩⟩,⟨⟨⟨(R u7 Z297 7),(R Z4016 u90 90),(R u7 Z297 7),(R u7 Z297 7)⟩,(R u6 Z1071 6),Z1895,Z2859⟩,⟨⟨Z516,Z4084,Z516,Z516⟩,Z1365,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3390⟩,⟨⟨(R u7 Z701 7),Z4157,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1545,Z2421,Z3757⟩,⟨Z903,(R (R Z1744 u106 106) u114 114),Z2665,(R Z3948 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2158521 ok2158521)
