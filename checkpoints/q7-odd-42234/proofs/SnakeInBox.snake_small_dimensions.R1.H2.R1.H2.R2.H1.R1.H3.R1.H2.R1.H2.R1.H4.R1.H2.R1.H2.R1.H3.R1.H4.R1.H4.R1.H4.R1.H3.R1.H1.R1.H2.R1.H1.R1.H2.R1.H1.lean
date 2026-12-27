import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2160723 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3359031) (lf 155653) (lf 155653)) (node (lf 8560118009301034123428) (lf 128657222615126) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 127007486189767) (lf 141302345490649)) (node (node (lf 1812127763) (lf 3449251) (lf 1812127763) (lf 1812127763)) (lf 132504104607913) (lf 7449731143) (lf 128108608430249)) (node (node (lf 50031738724379) (lf 13422878792) (lf 50031738724379) (lf 50031738724379)) (lf 34638576050203) (lf 48934106603593) (lf 1153054011731804368)) (node (node (lf 8265006124671490523280) (lf 15033172020) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 9371806279240076607646) (lf 12839352759550854397980) (lf 17248821441))) (node (node (node (lf 172037) (lf 3506497) (lf 172037) (lf 172037)) (node (lf 102816082649251) (lf 128658162139236) (lf 102816082649251) (lf 102816082649251)) (lf 114912455614661) (lf 15504007331)) (node (node (lf 117108525670547) (lf 1089543) (lf 117108525670547) (lf 117108525670547)) (lf 1396149973103861798) (lf 53331750395977) (lf 7449960491)) (node (node (lf 981886983818403986) (lf 426001) (lf 981886983818403986) (lf 981886983818403986)) (lf 855787295844155546) (lf 53332287234073) (lf 8658034777)) (node (node (lf 55528894308389) (lf 16107618358) (lf 55528894308389) (lf 55528894308389)) (lf 141300197744829) (lf 1826911) (lf 3514795))) (node (node (node (lf 79791760605864921497911300) (lf 3424599) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 11879686309) (lf 58829979623499) (lf 1612349146718330918)) (node (node (lf 118208171548823) (lf 12885426181) (lf 118208171548823) (lf 118208171548823)) (lf 1515577) (lf 14698602707) (lf 61030076833871)) (node (node (lf 8117414157133615939732) (lf 10200973336) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1564735) (lf 136903762026649) (lf 2089087)) (node (node (lf 88858040197222780681601030) (lf 116561118134336) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 15235342531) (lf 123710025195735) (lf 3227927))) (node (node (node (lf 1302663) (lf 3514795) (lf 1302663) (lf 1302663)) (lf 16040468655) (lf 630859) (lf 57731273498665)) (node (node (lf 84628054252200188107210772) (lf 15704563818) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 66524816023593) (lf 990909030104334484) (lf 140203773485287)) (node (node (lf 12819095703) (lf 102265856147496) (lf 12819095703) (lf 12819095703)) (lf 106115691372703) (lf 1558297154224209946) (lf 70927023808577)) (node (node (lf 8486322024707362447494) (lf 16107765832) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 8412670172895966150788) (lf 9371954918371161194702) (lf 3260711)))) (node (node (node (node (lf 1204357) (lf 3506487) (lf 1204357) (lf 1204357)) (node (lf 8560118009301034107016) (lf 123159932829786) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 127008023044291) (lf 9445746397716005191888)) (node (node (lf 12013707411) (lf 3187075) (lf 12013707411) (lf 12013707411)) (lf 8855301943827363070096) (lf 14027448519) (lf 136904835899593)) (node (node (lf 10404368998033204142098) (lf 14630838362) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 105016045559987) (lf 66526963769431) (lf 1153054011328954544)) (node (node (lf 11476967587) (lf 1966132) (lf 11476967587) (lf 11476967587)) (lf 35738356162593) (lf 14832853205) (lf 141303419248833))) (node (node (node (lf 1220741) (lf 3342663) (lf 1220741) (lf 1220741)) (node (lf 837765199746654370) (lf 128658296356966) (lf 837765199746654370) (lf 837765199746654370)) (lf 128107132035271) (lf 1876069)) (node (node (lf 954848893111279748) (lf 1089553) (lf 954848893111279748) (lf 954848893111279748)) (lf 1396149973036613654) (lf 123709085556937) (lf 131407411962027)) (node (node (lf 4093878293) (lf 14227767313) (lf 4093878293) (lf 4093878293)) (lf 35738222026805) (lf 119311441764553) (lf 141303956054201)) (node (node (lf 774711505958748292) (lf 109963645616186) (lf 774711505958748292) (lf 774711505958748292)) (lf 141300197728441) (lf 69825498701911) (lf 3227913))) (node (node (node (lf 7379454313395251101828) (lf 3359067) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1433647) (lf 129206509478091) (lf 128108608643271)) (node (node (lf 118209782145171) (lf 14227767301) (lf 118209782145171) (lf 118209782145171)) (lf 66524279136309) (lf 14698569875) (lf 69826438291535)) (node (node (lf 2080595991) (lf 109961363914776) (lf 2080595991) (lf 2080595991)) (lf 69823350956091) (lf 9150593986187843240136) (lf 14093889002892771967038)) (node (node (lf 100616656707747) (lf 125357211287616) (lf 100616656707747) (lf 100616656707747)) (lf 55530236715075) (lf 123710025162959) (lf 3424537))) (node (node (node (lf 1695903) (lf 3457383) (lf 1695903) (lf 1695903)) (lf 12819226791) (lf 761933) (lf 66527500738601)) (node (node (lf 101715094462613) (lf 16644087928) (lf 101715094462613) (lf 101715094462613)) (lf 101717107875993) (lf 1540282755513507862) (lf 140203773485231)) (node (node (lf 1318945) (lf 123156577386536) (lf 1318945) (lf 1318945)) (lf 105015911309487) (lf 122610245066955) (lf 17249067249)) (node (node (lf 89462576903014139050622984) (lf 119860995244116) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 56629748359235) (lf 9371954918370892693662) (lf 3424553)))) (node (node (node (node (lf 1335431) (lf 3440955) (lf 1335431) (lf 1335431)) (node (lf 58827831861283) (lf 139652607492186) (lf 58827831861283) (lf 58827831861283)) (lf 8486466154191170060422) (lf 9445746397715736690848)) (node (node (lf 12013756563) (lf 3383707) (lf 12013756563) (lf 12013756563)) (lf 12550824099) (lf 14966972619) (lf 136905372803241)) (node (node (lf 120407060603027) (lf 15436144742) (lf 120407060603027) (lf 120407060603027)) (lf 103916399648923) (lf 66526426882073) (lf 15168323762)) (node (node (lf 12013854883) (lf 105565330604086) (lf 12013854883) (lf 12013854883)) (lf 96716463925156082222497824) (lf 123709890928845) (lf 3195139))) (node (node (node (lf 73735) (lf 3457353) (lf 73735) (lf 73735)) (node (lf 368683) (lf 16108044394) (lf 368683) (lf 368683)) (lf 128107132035269) (lf 128108474179749)) (node (node (lf 47830836387863) (lf 11274616837) (lf 47830836387863) (lf 47830836387863)) (lf 105015777091751) (lf 8265082710607389065360) (lf 130857656139946)) (node (node (lf 12684861595) (lf 15301640209) (lf 12684861595) (lf 12684861595)) (lf 35738221977629) (lf 136903762043081) (lf 136904768684216)) (node (node (lf 1368103) (lf 123157785346106) (lf 1368103) (lf 1368103)) (lf 9445602263833815416992) (lf 52232909938767) (lf 3162383))) (node (node (node (lf 9887797121271134814212) (lf 3539291) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 7449485359) (lf 120410416439491) (lf 131407143297191)) (node (node (lf 7896026202252887867526) (lf 14630469637) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 31339772715033) (lf 119311307530437) (lf 140203907735787)) (node (node (lf 86441664369572614550798358) (lf 123155503644696) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 69823350956079) (lf 52233044189259) (lf 141304358756543)) (node (node (lf 127005875314855) (lf 136352327729216) (lf 127005875314855) (lf 127005875314855)) (lf 125908377182403) (lf 140202833862815) (lf 3162395))) (node (node (node (lf 401425) (lf 3342701) (lf 401425) (lf 401425)) (lf 1450033) (lf 14027432133) (lf 136904835916005)) (node (node (lf 6789122479188201341064) (lf 1187975) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 136902151184537) (lf 122609976533143) (lf 9372026984762366017710)) (node (node (lf 35736342732825) (lf 139649252048936) (lf 35736342732825) (lf 35736342732825)) (lf 140200551866527) (lf 999920078253867162) (lf 141304358969569)) (node (node (lf 97318121824421) (lf 128657088397396) (lf 97318121824421) (lf 97318121824421)) (lf 47834057990211) (lf 106390194929471084095537232) (lf 3195179)))) (node (node (node (node (lf 1597603) (lf 3350935) (lf 1597603) (lf 1597603)) (node (lf 129204361732267) (lf 16107962464) (lf 129204361732267) (lf 129204361732267)) (lf 99135164195684672269221896) (lf 15369789635)) (node (node (lf 29138736029715) (lf 3506559) (lf 29138736029715) (lf 29138736029715)) (lf 1499191) (lf 16040845519) (lf 8855486620552901755048)) (node (node (lf 120409073901723) (lf 16643981319) (lf 120409073901723) (lf 120409073901723)) (lf 105015911211163) (lf 66526426865737) (lf 827477)) (node (node (lf 8338730055520019054755) (lf 123157516910646) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 96718788228420168508112928) (lf 15101304989) (lf 3350935))) (node (node (node (lf 1237127) (lf 3244369) (lf 1237127) (lf 1237127)) (node (lf 368677) (lf 17047617662) (lf 368677) (lf 368677)) (lf 8560262138234951729288) (lf 125909249589412)) (node (node (lf 84023517546408279781031942) (lf 12214255621) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 855785096552530070) (lf 14430150867) (lf 7181475885)) (node (node (lf 14832378013) (lf 1966225) (lf 14832378013) (lf 14832378013)) (lf 12685107357) (lf 136904298930389) (lf 2097340)) (node (node (lf 56628540153895) (lf 16107651130) (lf 56628540153895) (lf 56628540153895)) (lf 13624713411) (lf 69825364451359) (lf 3326223))) (node (node (node (lf 1679533) (lf 3375457) (lf 1679533) (lf 1679533)) (lf 7449600047) (lf 981897982156300482) (lf 1071984270166769830)) (node (node (lf 13745439023113) (lf 15301640197) (lf 13745439023113) (lf 13745439023113)) (lf 66524816023605) (lf 121510330671253) (lf 132507192058063)) (node (node (lf 14966595743) (lf 136349643374616) (lf 14966595743) (lf 14966595743)) (lf 106115691405495) (lf 12765570287955624935450) (lf 140754602934462)) (node (node (lf 127005875364007) (lf 119860189937736) (lf 127005875364007) (lf 127005875364007)) (lf 125908377247941) (lf 140202699612367) (lf 3408159))) (node (node (node (lf 1450129) (lf 3252619) (lf 1450129) (lf 1450129)) (lf 11215908654132681342992) (lf 1695823) (lf 132506789404873)) (node (node (lf 7969822190145161576584) (lf 1105972) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1116998273120665752) (lf 999917878962077846) (lf 141303419363561)) (node (node (lf 87046201075363972919820304) (lf 13422362676) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 9371810785588751548590) (lf 1810525) (lf 17249018081)) (node (node (lf 101716705222821) (lf 119861129461846) (lf 101716705222821) (lf 101716705222821)) (lf 113812943986883) (lf 106390194929471083827036192) (lf 3391797))))) (node (node (node (node (node (lf 286725) (lf 3408183) (lf 286725) (lf 286725)) (node (lf 8560081976655523119240) (lf 16107880534) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 127008023060679) (lf 141302345490641)) (node (node (lf 1234000593027235859) (lf 3473785) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 7084346957107568115856) (lf 7449862223) (lf 136905372803301)) (node (node (lf 50031738740763) (lf 14227767303) (lf 50031738740763) (lf 50031738740763)) (lf 1414164371881812010) (lf 66526426882133) (lf 1153054011731804336)) (node (node (lf 1335331) (lf 15301640244) (lf 1335331) (lf 1335331)) (lf 1581121) (lf 123709890978005) (lf 141303956250849))) (node (node (node (lf 303109) (lf 3522881) (lf 303109) (lf 303109)) (node (lf 129204361715875) (lf 16107995236) (lf 129204361715875) (lf 129204361715875)) (lf 119310502125765) (lf 15772442819)) (node (node (lf 117108525703317) (lf 1106053) (lf 117108525703317) (lf 117108525703317)) (lf 1396149973103861782) (lf 12396576851988690042896) (lf 7181262891)) (node (node (lf 1286173) (lf 1187892) (lf 1286173) (lf 1286173)) (lf 846779546229620890) (lf 66526963769369) (lf 13872528070709319761976)) (node (node (lf 125905424130211) (lf 136351656640566) (lf 125905424130211) (lf 125905424130211)) (lf 106115691389089) (lf 53332690034775) (lf 3547567))) (node (node (node (lf 110512261243017) (lf 3473751) (lf 110512261243017) (lf 110512261243017)) (lf 12685025453) (lf 58829979639883) (lf 1612345848116068390)) (node (node (lf 118209782161559) (lf 12885991488) (lf 118209782161559) (lf 118209782161559)) (lf 35737953558581) (lf 14430134467) (lf 61030076833839)) (node (node (lf 1302559) (lf 100065759117336) (lf 1302559) (lf 1302559)) (lf 35738356244535) (lf 136904298930377) (lf 1720445434923434078)) (node (node (lf 88859811084653856798556166) (lf 117660629778496) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 15235375299) (lf 123710025195727) (lf 3277079))) (node (node (node (lf 1433735) (lf 3359079) (lf 1433735) (lf 1433735)) (lf 11745452199) (lf 5436448837) (lf 66527500755017)) (node (node (lf 84628054252196339615170568) (lf 1966085) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 66524816023577) (lf 990910679573102740) (lf 131407411994831)) (node (node (lf 14966579351) (lf 105564391079976) (lf 14966579351) (lf 14966579351)) (lf 140200686117047) (lf 122610379350219) (lf 70927023611969)) (node (node (lf 8486322024707295297670) (lf 136352864600136) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 8412670172896167501956) (lf 8265145767599913156766) (lf 3309863)))) (node (node (node (node (lf 1335429) (lf 3522871) (lf 1335429) (lf 1335429)) (node (lf 1400875) (lf 125358956118106) (lf 1400875) (lf 1400875)) (lf 127008023109831) (lf 8302034753247350751392)) (node (node (lf 10403111059) (lf 3219847) (lf 10403111059) (lf 10403111059)) (lf 12550856883) (lf 14966989007) (lf 136904835899561)) (node (node (lf 87421711769747) (lf 15033491552) (lf 87421711769747) (lf 87421711769747)) (lf 105016045559979) (lf 53332287348761) (lf 1859795)) (node (node (lf 12013838499) (lf 16643981364) (lf 12013838499) (lf 12013838499)) (lf 70922862583841) (lf 121510733455517) (lf 9482770504547611443392))) (node (node (node (lf 1351813) (lf 3375433) (lf 1351813) (lf 1351813)) (node (lf 1053937981860438178) (lf 16108011622) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 128107668906183) (lf 128108474425541)) (node (node (lf 1237015) (lf 1187973) (lf 1237015) (lf 1237015)) (lf 105015777091763) (lf 132505178579145) (lf 131407411765419)) (node (node (lf 85837127663781805736280084) (lf 14362001425) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 35738222026797) (lf 136903762043093) (lf 140754200363224)) (node (node (lf 1026913085091496068) (lf 116560715481146) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 141300197728433) (lf 53332690001951) (lf 3178765))) (node (node (node (lf 237573) (lf 3391835) (lf 237573) (lf 237573)) (lf 3288719403) (lf 120410282221763) (lf 131407277777095)) (node (node (lf 118209782210711) (lf 14228168788) (lf 118209782210711) (lf 118209782210711)) (lf 35737953558569) (lf 1744981) (lf 69826438291503)) (node (node (lf 4228112411) (lf 116558433779736) (lf 4228112411) (lf 4228112411)) (lf 35738356211759) (lf 8265118743802991411352) (lf 1720444884026638398)) (node (node (lf 127004935774371) (lf 126456722931776) (lf 127004935774371) (lf 127004935774371)) (lf 117111478853827) (lf 140202833862871) (lf 3473689))) (node (node (node (lf 1695919) (lf 3506535) (lf 1695919) (lf 1695919)) (lf 16040452263) (lf 14027432139) (lf 57731139051561)) (node (node (lf 101715094462601) (lf 17046683653) (lf 101715094462601) (lf 101715094462601)) (lf 136901614297257) (lf 1540279456911376406) (lf 140203773452495)) (node (node (lf 35736342749209) (lf 125355600674856) (lf 35736342749209) (lf 35736342749209)) (lf 105015911309471) (lf 122610245066907) (lf 17249067233)) (node (node (lf 89464347826474012186542088) (lf 123159530176596) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 47834058006599) (lf 1843297) (lf 3457321)))) (node (node (node (node (lf 1597575) (lf 3506491) (lf 1597575) (lf 1597575)) (node (lf 10994520702001000833058) (lf 125359358771296) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 8486466157489704943750) (lf 9445746396616225063072)) (node (node (lf 14161240211) (lf 3408255) (lf 14161240211) (lf 14161240211)) (lf 12550824083) (lf 16040714443) (lf 132506789159081)) (node (node (lf 120409073885339) (lf 15704580202) (lf 120409073885339) (lf 120409073885339)) (lf 103916399583387) (lf 53332287332425) (lf 991333)) (node (node (lf 15235080355) (lf 116560447045686) (lf 15235080355) (lf 15235080355)) (lf 96718788228421268288241712) (lf 15101305045) (lf 3219847))) (node (node (node (lf 319495) (lf 3490121) (lf 319495) (lf 319495)) (node (lf 3288703013) (lf 136355146301546) (lf 3288703013) (lf 3288703013)) (lf 128107668906181) (lf 127558718603460)) (node (node (lf 47832447000599) (lf 11275378728) (lf 47832447000599) (lf 47832447000599)) (lf 105015642841239) (lf 8855378520966094717072) (lf 130857655943338)) (node (node (lf 14832345243) (lf 15302008932) (lf 14832345243) (lf 14832345243)) (lf 11658630518499585654812) (lf 119311441666201) (lf 1153058409375531192)) (node (node (lf 56627600613411) (lf 125356808634426) (lf 56627600613411) (lf 56627600613411)) (lf 1597507) (lf 69825364451415) (lf 3211535))) (node (node (node (lf 1417349) (lf 3178845) (lf 1417349) (lf 1417349)) (lf 3154468903) (lf 129206509461699) (lf 1071984270166999238)) (node (node (lf 7896026205551422750854) (lf 14630821978) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 66524279136281) (lf 121510330785989) (lf 132507192090831)) (node (node (lf 10805829787) (lf 125354526933016) (lf 10805829787) (lf 10805829787)) (lf 69823350956063) (lf 51133398212635) (lf 140203773386943)) (node (node (lf 100617059360931) (lf 139650862661696) (lf 100617059360931) (lf 100617059360931)) (lf 117111747322053) (lf 122610245099727) (lf 3195163))) (node (node (node (lf 663569) (lf 3285391) (lf 663569) (lf 663569)) (lf 35737416622121) (lf 14832771277) (lf 128108608659657)) (node (node (lf 7969714099905612644488) (lf 10201653272) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 136901614182553) (lf 999917878962176198) (lf 8855513644349823500462)) (node (node (lf 53328528777241) (lf 12214255668) (lf 53328528777241) (lf 53328528777241)) (lf 140200551833775) (lf 999920078253801626) (lf 141304358969537)) (node (node (lf 101716168335525) (lf 16107864148) (lf 101716168335525) (lf 101716168335525)) (lf 56630687883331) (lf 106389051217826615441096736) (lf 3260715)))) (node (node (node (node (lf 873787397950718084) (lf 3375425) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 102815948431523) (lf 136354475212896) (lf 102815948431523) (lf 102815948431523)) (lf 99135754527523827993837576) (lf 15369789603)) (node (node (lf 29139004465171) (lf 3539327) (lf 29139004465171) (lf 29139004465171)) (lf 34638441930775) (lf 8781650092566125297862) (lf 9150634525732254580904)) (node (node (lf 120409073868947) (lf 16644104312) (lf 120409073868947) (lf 120409073868947)) (lf 102816351084699) (lf 48933972287513) (lf 827445)) (node (node (lf 1351717) (lf 125356540198966) (lf 1351717) (lf 1351717)) (lf 106115691421881) (lf 14832804045) (lf 3416479))) (node (node (node (lf 1368199) (lf 3391829) (lf 1368199) (lf 1368199)) (node (lf 499757) (lf 139654620758136) (lf 499757) (lf 499757)) (lf 8560262142083443769480) (lf 127558718357668)) (node (node (lf 100615582834835) (lf 12214902838) (lf 100615582834835) (lf 100615582834835)) (lf 828762948696850582) (lf 14698586323) (lf 200117827764268)) (node (node (lf 12684861589) (lf 16643981329) (lf 12684861589) (lf 12684861589)) (lf 12953559213) (lf 123709622493337) (lf 17181671612)) (node (node (lf 56628003266595) (lf 136351925076026) (lf 56628003266595) (lf 56628003266595)) (lf 15235326147) (lf 69825364418639) (lf 3424531))) (node (node (node (lf 918828892453732484) (lf 3408225) (lf 918828892453732484) (lf 918828892453732484)) (lf 11879702699) (lf 1053955576194228418) (lf 1071983720075411622)) (node (node (lf 31338296188951) (lf 15301910628) (lf 31338296188951) (lf 31338296188951)) (lf 31339638497305) (lf 990910679573217476) (lf 132507192058031)) (node (node (lf 10671579287) (lf 139648178307096) (lf 10671579287) (lf 10671579287)) (lf 106115691405487) (lf 1558297154291458074) (lf 140203706269886)) (node (node (lf 6715398561535624495238) (lf 123158724870216) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 7822338331541218279556) (lf 140202699612319) (lf 3178785))) (node (node (node (lf 1712273) (lf 3375481) (lf 1712273) (lf 1712273)) (lf 132503030849705) (lf 5436465227) (lf 132506789404841)) (node (node (lf 7969822190145161560200) (lf 12214919222) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1531963) (lf 999917328870719638) (lf 132507192074449)) (node (node (lf 7084274890716363292816) (lf 14227767348) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 9371810785588751548574) (lf 53332555817045) (lf 17249018049)) (node (node (lf 128104984289445) (lf 123159664394326) (lf 128104984289445) (lf 128104984289445)) (lf 118210990497987) (lf 106390194929469984315408416) (lf 3424565))))) (node (node (node (node (node (lf 548869) (lf 3424567) (lf 548869) (lf 548869)) (node (lf 8560118005452542083208) (lf 136353804124246) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 118211393151171) (lf 123709890961617)) (node (node (lf 10134659219) (lf 3506553) (lf 10134659219) (lf 10134659219)) (lf 8855301943827497320592) (lf 100949364644900102929465414) (lf 132506789388489)) (node (node (lf 50031738707987) (lf 14228185172) (lf 50031738707987) (lf 50031738707987)) (lf 1414164371881811994) (lf 48934106603545) (lf 1085498367650955440)) (node (node (lf 2617548835) (lf 15435874356) (lf 2617548835) (lf 2617548835)) (lf 35738356260913) (lf 15101305051) (lf 141303956250817))) (node (node (node (lf 565253) (lf 3547567) (lf 565253) (lf 565253)) (node (lf 129205167055019) (lf 136354743648356) (lf 129205167055019) (lf 129205167055019)) (lf 128106595147973) (lf 15772442787)) (node (node (lf 702645114753925252) (lf 139269) (lf 702645114753925252) (lf 702645114753925252)) (lf 1396146674501730326) (lf 12396644407632502292496) (lf 61030076604459)) (node (node (lf 2214830107) (lf 12215001142) (lf 2214830107) (lf 2214830107)) (lf 855786745484361882) (lf 66526426767385) (lf 141303956185305)) (node (node (lf 125905692565667) (lf 139650191573046) (lf 125905692565667) (lf 125905692565667)) (lf 141300197744825) (lf 69825498701915) (lf 3383707))) (node (node (node (lf 6198790635083801870468) (lf 3490135) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12684992677) (lf 58829979607107) (lf 13208364209916567142438)) (node (node (lf 100615985488019) (lf 13422362629) (lf 100615985488019) (lf 100615985488019)) (lf 31339772813353) (lf 14430134419) (lf 69826438324303)) (node (node (lf 2214846487) (lf 102264782405656) (lf 2214846487) (lf 2214846487)) (lf 35738356244527) (lf 136904298930329) (lf 1720445434923434046)) (node (node (lf 88859811120685952352403462) (lf 119859653066816) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 8338874188302428700867) (lf 140202833862875) (lf 3375385))) (node (node (node (lf 1695879) (lf 3408231) (lf 1695879) (lf 1695879)) (lf 12819226795) (lf 6241787981) (lf 66527500754985)) (node (node (lf 84628054252200188107210760) (lf 1966213) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 106115288719529) (lf 1761367) (lf 131407411994799)) (node (node (lf 14966841503) (lf 116559507521576) (lf 14966841503) (lf 14966841503)) (lf 140200686117039) (lf 122610379350171) (lf 70926620958785)) (node (node (lf 1384489) (lf 139651399532616) (lf 1384489) (lf 1384489)) (lf 1630279) (lf 9371954918371161194654) (lf 3375401)))) (node (node (node (node (lf 1597573) (lf 3359035) (lf 1597573) (lf 1597573)) (node (lf 58827831877675) (lf 16107913306) (lf 58827831877675) (lf 58827831877675)) (lf 7896134315035445444742) (lf 9445746397716005191840)) (node (node (lf 12013723795) (lf 3416479) (lf 12013723795) (lf 12013723795)) (lf 12282388643) (lf 16040730831) (lf 128108474212521)) (node (node (lf 120407194837147) (lf 15301640199) (lf 120407194837147) (lf 120407194837147)) (lf 105016045559963) (lf 66526426882121) (lf 1859763)) (node (node (lf 15235063971) (lf 17046683700) (lf 15235063971) (lf 15235063971)) (lf 35738221944865) (lf 14832853197) (lf 3162371))) (node (node (node (lf 1613957) (lf 3408201) (lf 1613957) (lf 1613957)) (node (lf 1053944579064430763) (lf 136354877866086) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 128106595147913) (lf 128108474425509)) (node (node (lf 30238247673875) (lf 10200743941) (lf 30238247673875) (lf 30238247673875)) (lf 101717107957927) (lf 132506252353741) (lf 129207851638955)) (node (node (lf 10805813403) (lf 14630920282) (lf 10805813403) (lf 10805813403)) (lf 35738222026781) (lf 119311441764505) (lf 140754200363192)) (node (node (lf 1026915284114751620) (lf 117660227125306) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 9445602264933595545760) (lf 69825498701903) (lf 3195149))) (node (node (node (lf 368645) (lf 3440987) (lf 368645) (lf 368645)) (lf 3288719399) (lf 129206375243971) (lf 131407277777063)) (node (node (lf 6715326495144419672198) (lf 14362001413) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 35737953558553) (lf 12544200349672429617172) (lf 13503516619794991923246)) (node (node (lf 4228112407) (lf 117657945423896) (lf 4228112407) (lf 4228112407)) (lf 35738356211743) (lf 9150593986187843141784) (lf 141304358887647)) (node (node (lf 100617059377319) (lf 128655746220096) (lf 100617059377319) (lf 100617059377319)) (lf 117111747289283) (lf 123710025162911) (lf 3490073))) (node (node (node (lf 927837191354318982) (lf 3539303) (lf 927837191354318982) (lf 927837191354318982)) (lf 16040583343) (lf 13758980293) (lf 66527500509225)) (node (node (lf 101715094446217) (lf 17046741118) (lf 101715094446217) (lf 101715094446217)) (lf 136901614297241) (lf 12617996333166656798742) (lf 140203773452463)) (node (node (lf 53328528793625) (lf 16107503656) (lf 53328528793625) (lf 53328528793625)) (lf 140200551866551) (lf 122610245001371) (lf 17249067201)) (node (node (lf 89464347826477860678582280) (lf 125358553464916) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 56630151028807) (lf 70925010329633) (lf 3506473)))) (node (node (node (node (lf 1335443) (lf 3522875) (lf 1335443) (lf 1335443)) (node (lf 10994736874783114616866) (lf 126458870415456) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1646665) (lf 15504023779)) (node (node (lf 7748434236364146507923) (lf 3441023) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 837769598262853778) (lf 14966972615) (lf 136904835670185)) (node (node (lf 102815008776339) (lf 1966087) (lf 102815008776339) (lf 102815008776339)) (lf 105015911276715) (lf 66526963769429) (lf 991317)) (node (node (lf 12013887651) (lf 117659958689846) (lf 12013887651) (lf 12013887651)) (lf 96718788228421268288241696) (lf 123709890928797) (lf 3252619))) (node (node (node (lf 581639) (lf 3490127) (lf 581639) (lf 581639)) (node (lf 401453) (lf 139653681234026) (lf 401453) (lf 401453)) (lf 128106595131529) (lf 127558718603428)) (node (node (lf 47832446984211) (lf 425989) (lf 47832446984211) (lf 47832446984211)) (lf 100617327796375) (lf 8855446076609906966672) (lf 129207784521898)) (node (node (lf 10805813397) (lf 15435874321) (lf 10805813397) (lf 10805813397)) (lf 12953559227) (lf 136903762043033) (lf 17248788669)) (node (node (lf 30239724216359) (lf 126456320278586) (lf 30239724216359) (lf 30239724216359)) (lf 4765294659) (lf 52232909938719) (lf 3244303))) (node (node (node (lf 1417373) (lf 3318163) (lf 1417373) (lf 1417373)) (lf 4228243495) (lf 129207314800843) (lf 1071984270166999206)) (node (node (lf 1253401) (lf 15033171973) (lf 1253401) (lf 1253401)) (lf 35737953542185) (lf 121510599237829) (lf 132507192090799)) (node (node (lf 10805829783) (lf 126454038577176) (lf 10805829783) (lf 10805829783)) (lf 69823216705591) (lf 52232909840411) (lf 140754603065566)) (node (node (lf 127005338427555) (lf 116561655005256) (lf 127005338427555) (lf 127005338427555)) (lf 125907840344261) (lf 140202699612375) (lf 3277083))) (node (node (node (lf 1187977) (lf 3309935) (lf 1187977) (lf 1187977)) (lf 35737416605737) (lf 14832738501) (lf 128108608659625)) (node (node (lf 7969822190145161576596) (lf 11275395112) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 864792845495894168) (lf 999917878962176150) (lf 9372026984762365821102)) (node (node (lf 53330676293661) (lf 12482723892) (lf 53330676293661) (lf 53330676293661)) (lf 140200551833759) (lf 990912328639266970) (lf 141304358904001)) (node (node (lf 128104984289447) (lf 136353669906516) (lf 128104984289447) (lf 128104984289447)) (lf 56630687948871) (lf 106390194929471084095537184) (lf 3178801)))) (node (node (node (node (lf 1089541) (lf 3408193) (lf 1089541) (lf 1089541)) (node (lf 129204227498147) (lf 139653010145376) (lf 129204227498147) (lf 129204227498147)) (lf 99135754527527676485877768) (lf 15772475619)) (node (node (lf 29139004497941) (lf 57349) (lf 29139004497941) (lf 29139004497941)) (lf 31339772698647) (lf 1712209) (lf 9150666052579047833768)) (node (node (lf 837756402579759250) (lf 17046757502) (lf 837756402579759250) (lf 837756402579759250)) (lf 855787295844221098) (lf 66526426865689) (lf 696373)) (node (node (lf 29139809902627) (lf 126456051843126) (lf 29139809902627) (lf 29139809902627)) (lf 106115691421873) (lf 14832803997) (lf 3449251))) (node (node (node (lf 1630343) (lf 3359063) (lf 1630343) (lf 1630343)) (lf 11611234469) (lf 8560262142083443753096) (lf 1892455)) (node (node (lf 118207768879251) (lf 12482723845) (lf 118207768879251) (lf 118207768879251)) (lf 855785096552431766) (lf 14295916739) (lf 1957999)) (node (node (lf 14832345237) (lf 16644186232) (lf 14832345237) (lf 14832345237)) (lf 12953559197) (lf 136903762026697) (lf 1802428)) (node (node (lf 56628540137507) (lf 139650460008506) (lf 56628540137507) (lf 56628540137507)) (lf 13624729795) (lf 69825364418591) (lf 3162391))) (node (node (node (lf 647215) (lf 3440993) (lf 647215) (lf 647215)) (lf 11879702695) (lf 1679437) (lf 1908841)) (node (node (lf 48930482233367) (lf 15435874309) (lf 48930482233367) (lf 48930482233367)) (lf 66524279119913) (lf 990910679573217428) (lf 140203907735759)) (node (node (lf 12819095707) (lf 11274715176) (lf 12819095707) (lf 12819095707)) (lf 106115691405471) (lf 12765570287955624935450) (lf 2105473)) (node (node (lf 8486285992611741450374) (lf 125357748158536) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 8412634141899923931268) (lf 140202699579599) (lf 3211559))) (node (node (node (lf 1204243) (lf 3408249) (lf 1204243) (lf 1204243)) (lf 132503030833321) (lf 5436465223) (lf 136904835915977)) (node (node (lf 1269787) (lf 12483354682) (lf 1269787) (lf 1269787)) (lf 34638710399003) (lf 1777753) (lf 141303419314385)) (node (node (lf 8265006124671624773776) (lf 14362001460) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 9371810785588751483038) (lf 53332555817037) (lf 17248952545)) (node (node (lf 101716705222793) (lf 125358687682646) (lf 101716705222793) (lf 101716705222793)) (lf 127007083520195) (lf 141302345490653) (lf 3473717))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3473719) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8560118009301034123400) (lf 139652339056726) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 127007486173379) (lf 141302345441489)) (node (node (lf 10403094675) (lf 3539321) (lf 10403094675) (lf 10403094675)) (lf 8855301943827497287824) (lf 14027448523) (lf 132506789388457)) (node (node (lf 10404224882845128286226) (lf 14362402902) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1414163272302936090) (lf 53332287348809) (lf 1153054011731607728)) (node (node (lf 11208532131) (lf 15704342580) (lf 11208532131) (lf 11208532131)) (lf 35738356260897) (lf 121510733455565) (lf 141303956119745))) (node (node (node (lf 1122437) (lf 3227975) (lf 1122437) (lf 1122437)) (node (lf 129205167022243) (lf 139653278580836) (lf 129205167022243) (lf 129205167022243)) (lf 119311039013063) (lf 8634112179769926238370)) (node (node (lf 954848892909928580) (lf 1187845) (lf 954848892909928580) (lf 954848892909928580)) (lf 11437260579666835849238) (lf 132506252353743) (lf 1630363545428901930)) (node (node (lf 6241361947) (lf 13422362641) (lf 6241361947) (lf 6241361947)) (lf 1548349) (lf 123709622509781) (lf 141303956185273)) (node (node (lf 125905692598437) (lf 105565599039546) (lf 125905692598437) (lf 125905692598437)) (lf 106115557171377) (lf 53332690001999) (lf 3178761))) (node (node (node (lf 7379382255801213173892) (lf 3539287) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 846773498580123812) (lf 120410416455883) (lf 1612349146650951718)) (node (node (lf 118208171532435) (lf 13422862408) (lf 118208171532435) (lf 118208171532435)) (lf 31339772813337) (lf 14698569923) (lf 69826438324271)) (node (node (lf 6375612447) (lf 105563317338136) (lf 6375612447) (lf 6375612447)) (lf 35738356244511) (lf 136903761928345) (lf 1720445434923302974)) (node (node (lf 96218610196643) (lf 123158187999296) (lf 96218610196643) (lf 96218610196643)) (lf 1613893) (lf 123710025195679) (lf 3408153))) (node (node (node (lf 1433759) (lf 3424615) (lf 1433759) (lf 1433759)) (lf 16040452267) (lf 663629) (lf 57731273269289)) (node (node (lf 84628054252200188107194376) (lf 16643981317) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 136902151184567) (lf 1540282755513507910) (lf 140203773485263)) (node (node (lf 8191210140627843104918) (lf 117659019165736) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 140200686117023) (lf 121510733373595) (lf 17249067257)) (node (node (lf 57727649128487) (lf 117661971955796) (lf 57727649128487) (lf 57727649128487)) (lf 47833655337027) (lf 9371954918371161129118) (lf 3408169)))) (node (node (node (node (lf 1204359) (lf 3391803) (lf 1204359) (lf 1204359)) (node (lf 58827831894059) (lf 136354072559706) (lf 58827831894059) (lf 58827831894059)) (lf 8486430125394151096454) (lf 9445746397716005126304)) (node (node (lf 14161207443) (lf 3359103) (lf 14161207443) (lf 14161207443)) (lf 12282388627) (lf 13893198023) (lf 136905372803273)) (node (node (lf 102814874558611) (lf 15301927012) (lf 102814874558611) (lf 102814874558611)) (lf 103916399648939) (lf 48934106505241) (lf 1728691)) (node (node (lf 11476983971) (lf 102266795671606) (lf 11476983971) (lf 11476983971)) (lf 70922862567457) (lf 14832853149) (lf 3187075))) (node (node (node (lf 1105927) (lf 3424585) (lf 1105927) (lf 1105927)) (node (lf 1417261) (lf 139653412798566) (lf 1417261) (lf 1417261)) (lf 119311039013061) (lf 125909316706469)) (node (node (lf 30238650343447) (lf 10201636888) (lf 30238650343447) (lf 30238650343447)) (lf 101717107957911) (lf 132506252353737) (lf 130857656139978)) (node (node (lf 10537361557) (lf 15033573472) (lf 10537361557) (lf 10537361557)) (lf 35738221977645) (lf 136904298930391) (lf 140754200232120)) (node (node (lf 1026915284316102788) (lf 119859250413626) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 9445602264933327044768) (lf 69825498701855) (lf 3326221))) (node (node (node (lf 630789) (lf 3490139) (lf 630789) (lf 630789)) (lf 4228259887) (lf 129207314784459) (lf 128108608413863)) (node (node (lf 7895918115861830975622) (lf 14362386518) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 66524816023607) (lf 121510599237843) (lf 132507192090855)) (node (node (lf 6375596055) (lf 119856968712216) (lf 6375596055) (lf 6375596055)) (lf 69823350956087) (lf 1794139) (lf 141304358887615)) (node (node (lf 127005338443943) (lf 16107700288) (lf 127005338443943) (lf 127005338443943)) (lf 125907840311491) (lf 140202833862863) (lf 3522841))) (node (node (node (lf 139273) (lf 3391851) (lf 139273) (lf 139273)) (lf 8781505959783715651750) (lf 14832738507) (lf 132506789404901)) (node (node (lf 119307280490633) (lf 1105937) (lf 119307280490633) (lf 119307280490633)) (lf 136902151184553) (lf 122610110881991) (lf 9372026984762366017742)) (node (node (lf 53330676293663) (lf 136350717116456) (lf 53330676293663) (lf 53330676293663)) (lf 140200551866543) (lf 999920078253867210) (lf 141304358969585)) (node (node (lf 89464347826477860678565896) (lf 126458065109076) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 56630687899719) (lf 70925010313297) (lf 3522857)))) (node (node (node (node (lf 1597587) (lf 3178813) (lf 1597587) (lf 1597587)) (node (lf 102816082665643) (lf 128657893703776) (lf 102816082665643) (lf 102816082665643)) (lf 57729796874311) (lf 15772459235)) (node (node (lf 1220629) (lf 3473791) (lf 1220629) (lf 1220629)) (lf 11363464596172608667668) (lf 16040714439) (lf 9150666052579048063176)) (node (node (lf 120407194820755) (lf 1966215) (lf 120407194820755) (lf 120407194820755)) (lf 105015911276699) (lf 53332287332377) (lf 991285)) (node (node (lf 15235113123) (lf 119858981978166) (lf 15235113123) (lf 15235113123)) (lf 96718788228421268019740704) (lf 15101305037) (lf 3285391))) (node (node (node (lf 1122439) (lf 3178833) (lf 1122439) (lf 1122439)) (node (lf 4094009381) (lf 16644964472) (lf 4094009381) (lf 4094009381)) (lf 8560226109437932765320) (lf 1044961022799544484)) (node (node (lf 47832447049751) (lf 1089588) (lf 47832447049751) (lf 47832447049751)) (lf 855785096552530086) (lf 8855446076609772716176) (lf 1071985919098699946)) (node (node (lf 12684894365) (lf 1966097) (lf 12684894365) (lf 12684894365)) (lf 12685107373) (lf 123709622493385) (lf 2097372)) (node (node (lf 56628003282983) (lf 128655343566906) (lf 56628003282983) (lf 56628003282983)) (lf 13356277955) (lf 69825364451407) (lf 3293455))) (node (node (node (lf 1679517) (lf 3342687) (lf 1679517) (lf 1679517)) (lf 7449468967) (lf 129207314768067) (lf 1044962122311188646)) (node (node (lf 18143619768341) (lf 15033475168) (lf 18143619768341) (lf 18143619768341)) (lf 35737953542169) (lf 121510599237781) (lf 140203907735783)) (node (node (lf 12819112095) (lf 16107372568) (lf 12819112095) (lf 12819112095)) (lf 69823216672799) (lf 1558297154291458122) (lf 140754603065534)) (node (node (lf 127005875298467) (lf 117661166649416) (lf 127005875298467) (lf 127005875298467)) (lf 125908377215173) (lf 122610245099679) (lf 3522845))) (node (node (node (lf 1319057) (lf 3482023) (lf 1319057) (lf 1319057)) (lf 11215841098488869093392) (lf 990906280989769924) (lf 136905372803303)) (node (node (lf 7969822186296669536392) (lf 425991) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1116998273120780456) (lf 972895731106496662) (lf 9372026984762097385646)) (node (node (lf 53330676293657) (lf 12885426228) (lf 53330676293657) (lf 53330676293657)) (lf 7084410014100092207262) (lf 999919527894007962) (lf 17249018097)) (node (node (lf 128104447402121) (lf 139652204838996) (lf 128104447402121) (lf 128104447402121)) (lf 98531217821735768159698950) (lf 106390194929471084095471648) (lf 3375413)))) (node (node (node (node (lf 73733) (lf 3440961) (lf 73733) (lf 73733)) (node (lf 129205167038635) (lf 126459138850916) (lf 129205167038635) (lf 129205167038635)) (lf 99135754527527676485861384) (lf 15504007363)) (node (node (lf 117108257235091) (lf 1105925) (lf 117108257235091) (lf 117108257235091)) (lf 34638307581975) (lf 53331750412361) (lf 1925227)) (node (node (lf 981871590655615122) (lf 10201735192) (lf 981871590655615122) (lf 981871590655615122)) (lf 855787295844221082) (lf 66526963769417) (lf 2039929)) (node (node (lf 29140078370853) (lf 128655075131446) (lf 29140078370853) (lf 29140078370853)) (lf 106115691421857) (lf 8265136760400524181660) (lf 3482023))) (node (node (node (lf 40134926082057) (lf 3408215) (lf 40134926082057) (lf 40134926082057)) (lf 12684992683) (lf 1663051) (lf 1612349146718330950)) (node (node (lf 100615985504407) (lf 12483338298) (lf 100615985504407) (lf 100615985504407)) (lf 855784546461073558) (lf 14295916691) (lf 69826438324327)) (node (node (lf 14832607389) (lf 92369177608216) (lf 14832607389) (lf 14832607389)) (lf 864795044787617948) (lf 119311307448473) (lf 17181671612)) (node (node (lf 56628540203047) (lf 109964048269376) (lf 56628540203047) (lf 56628540203047)) (lf 14161600707) (lf 105784551419033653416149022) (lf 3211543))) (node (node (node (lf 9961593105864873607174) (lf 3490145) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12819243183) (lf 5436448843) (lf 57731273498697)) (node (node (lf 48932092846103) (lf 15436128358) (lf 48932092846103) (lf 48932092846103)) (lf 35737953443865) (lf 972894631594852500) (lf 140203907735727)) (node (node (lf 14966579355) (lf 100066832859176) (lf 14966579355) (lf 14966579355)) (lf 106115691372719) (lf 1558296054712582170) (lf 70927023808609)) (node (node (lf 8486322021408760414342) (lf 128656283091016) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 8412670170696942895236) (lf 140202699579551) (lf 3227943))) (node (node (node (lf 1543675923) (lf 3424633) (lf 1543675923) (lf 1543675923)) (lf 132504104607917) (lf 7449747535) (lf 136904835915945)) (node (node (lf 50029859676187) (lf 12886007872) (lf 50029859676187) (lf 50029859676187)) (lf 33539064422427) (lf 53332287348821) (lf 141303419314353)) (node (node (lf 8265006124671624741008) (lf 14630469684) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 9371810785588483047582) (lf 53332555816989) (lf 17248952513)) (node (node (lf 6789194545579406164104) (lf 126458199326806) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 118211393167559) (lf 123710025179345) (lf 3506485))))))
set_option maxRecDepth 524288 in
private def p2160723 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x444e88cd071a239c02788b901721efc3e087c3116a1e4c3ca87970fa61ed43f08107157a1fdc3d2880d00ba017c12a83030652230420cc77b036b0b9c396405d917206c41c688e70cba000c44e805d08f207141af86671182238c46281770a622a4446a404f83620e34473865d01ba05a405588a7113e013c4528025003e227414f81b9036a237454788c50cd6236447186150cae19541f2840b0d7a1b5c36d88eb00da17b444787a51056106454b805f0f621e3c41b84a502ee23043c28a9b8e561f56295838f954222d21c6c6650faa2372002c1e70362036c0a480ab009622940118021003e000444e8005016622e454e88e7116a0e340f787e50fce1e943cd888f0ff2209c45e810705162afc3e982bb057e11e43c982e706820db43d988c111d6017c12b8297071e1d12413c8b50046008414b83b1864e0ca4460877b0e710e360d888b9104e093402588a5000222741d8805f0f661e4c3e98107071a2a6c55743b188f22afc1d888bc957f0a2c55f82be86bf229c44f82e7057a0d841af806c957f229c44f836b06d201b254dc7a5101a0c0a002c1e701b60524055804b0046007c000889d119a001445c80b90f7e1e4c3e98107153a239c45a8abd0ff21e6c3f38a9b03dd2af60118021052e1c7419488c9118214ac55cc77b15530b9c3974a9b83620ec61c68aaf0f4a0ec4413c34107120af417388c0871b09c40b4838c876309c40b4880d06060e36193838d11820b9c41983b08fdb232446286c188062a6223ec41b04261fb2002c8cd03ce06c406e80db029202ac14f81b9036a23743608a9d11ce2a3c46288cd11ba012c4528025003e0014000889d08fa017c3d987b50f261e543e98827020e0fdc20d882b0f4a203454d830288fb008c010847d105a1e6c3fc87f315370e344608833116a1c7438d88c911b214ac439c6710e5520ce3c288e28603106c109c7a11065079e12981e70602084c32e86670cca238c46288e7116a1c74464853d0eee1caa17fc53d0e55084e0a4821305fe036c43945b18b261cda180c1e70292094c10982ff060206c406e80db0096229401180210006000444e88dd153607143ee87df0fc21e4c3ca87970fa61ed43e1810900be02e42d888730cba22d414b87f70f4a20f45544aad918205dc46a4aa79082220444a48738046008400f81ef10e61f9a54dc8dd0362037406d80ab0046008405988cd0d8219743ea88e7151e231433588d911c6185432a86bd0dae23ac2f6888f0f4a2ab22f6c7450e961d742f6872b0a5e235254bc49d093e235429787830b9a18423eac65d0cd219b446c88c50c2a100c32b46c1919a237445280250046007c002889d03de1fb43d088330d82231423e841b00be0fdc3da8879104d1b062018a8f15322a6c47341e78292094c10982ff01aa227c453801d03ca011406e80db009600940118021003e00040f387d502122a5c36088cd154e2abc3d2883d153a239c45a82970e3a1c6c3fc88c911b21e6c4168ab9157723141f7841a95730f5c29e868908721cac1f2877909ce168c46a4ab78d7e1d1255ac59315671df439b4ab18b620fd42734aaf80460084556c7f70fe52a9e12981b1114a008c0108003113a23740e287df0f2a1ed402f85b1153a239c45a82970fee1fe43d2879b107a20b4553867d15512aae30a8a469553139c1f286570c2a2a8e38d88d88d83094c055804d114a008c01080030002227427280b90f7e1f043e187930f2a1e5c3f887b50fc2085402f81c50d8222d414b87f70ff21e943cd8863105a2a8c553c47d11892a8e5518aa587ca18fa551ca9915431c744644a978292094c0f381b101ba036c05580b303722a5c54fc8e7153b1c5c45a4a9b8e2a232254cc4b90a5213da54bc8cd11ba084c17f88a5004a008c010801f000a227454788c51532017c3da8795104e0fdc54b841a9533008c010847d152f20b4439c79b0ff21fce14b88b488fb009400f847c8fab079c129804d114a000c44e87d30faa1e4c3cb87b30f7e1f743f9805f042a21cc45a4a9582ee2354471852f152719dc548c7830e5521ce0d880dd01b602ac01280230042007c14b87f70ff21e943cd8863105a21cc05981b9119a237438b88e7151e231423ec41b08fa107a547c4030cfa14c432b870b09ed21ce0018001113a02e40e283f50d8218fa109c04d0096000c000810704261f5443987f2951b11bc39b4a8b897214ac27a4a85892e2a12544c6ed092e01b2543c1cb0cfe195a542c26d00d92a0e3b7875495030dc41b7806c94ff186c3884a7d8dba1da43aa4a7b8542190453cc80714ef21dc4344a75863e05942b84a73823615c2538c0b3054529be0dc82a094db18743884a6b8c7218cc34581a894d3163402d4a6785220a4c00d4a658f661eb602887930f591e363c6800694c7188c22b86b494c3001c028878d11121eaa52fc8911001297619b873c94b711542ec856e94b31c345244a5786aa1d12228c40309e50fe61fc8451078929560de81bf14a7001c02f879111161eca528c7b300bd293e1dd83b90d5d293626184c50035292e06184f69493074432b4a4787ae18ca522c2d91321290e170895e948329044fd851f13ad2906284850d13b528fe164899105b225ca164c2c9059e25da281ca3f0a06279c28489ea8a07145428189fa947f27d450284ff143528f6389871513d9) (q (ReplayFast.packedGroup 6 0x239c54a88eb0eba0b3444f801d0ef223542908517118a232454c8a8b07f616843a3888f0f4a206c45a839506520c9c45e8a67063d013e27e851d0a46149446488d5118a12e42c984db07ae013a566c51d0a4623241d888d4952b1dac3b388d50a46239a3d0c8b9059a0014010801f01ce1f143d28801159a0d04150834102921e82241c74709061d123d0c7cd0f4222143e4879d103e1f1c3cd883b0f8a1e9444780fd004a008456d8a9511d62b844738ae90a5e14ac46a88c90ec613341ca8579064e1cea54ac7c90f3a207c3e3879b107600940108a9511ce2ba4297852b11aa232426685790af6234426085d50ae12a5656f8765152a235256fc395064e1ce2566c7c90f3a207c3e287a5111e20040a48aef159a2b7c4758ad9869e0a82566c75d15b223ac1a78745072e09445664aef82920a7c5774af191aa172c3ac4aef8f9a1e8444287c90f3a207c3e287a5111e012c4528001113a2b6c56f88eb15c2239c574852f11aa1d8c1cb87470e8a093424185a515db017c08487b315d7222c3e94ae98e562b965728ae7952e22c2572c1b911ba2b8e33b88e295c31d841cb87450e4609c435e865d0e06238a56fc8a7113e2b763ab87590bbe177403686df11c52b6e3ae8397049a2b344758ad98ece2a7a566c75d00962294000889d0e8e1d14241805f0f661e4c3e981090b4a23543be88e2800b00140598acd118222e454e88e705ce1dec39688b515af1c6c46c868311c50e361c6874695ab1e94447874695a70a2c15c4ad183d622c2567ca770c852b360bb88d5153a239c45a871d11922b163bc85b095830f6402d4ab18f3e1faa54ac71511921f6e2c984b38ed61cda002c8cd0156001454e88e7096623043ed88eb14b222f41aa88b905ce22d438e8ac094b31dec19a87388fb7229c44f801d0ee622d438d871d11b223243ed8a8b0a5612e419e833b0bba1cac27b805b0d1219c4207859b079a136a3edc76d0e711f0e33f87bd85de1cb2259c8cd02d202ac453889f02ee23540fa88eb096610a20fac1490096000444e8349069e041c05c87d311161efa0bcc6d70ead036e2cd8736800b233400280db153a239c0bc88dd03ea0a8445c8a9511820b9c45a871b0e3a2ac23a7c6150ce2194a2f6c8b50f361fe455e41f583ea22c4011801f100220143d2879d0fca22540f481eb04e22a5432e88c10e9e23ac2f686bd11c61e14381474f83ea22c4011801f152a23040f5865d0ee62a6a365c52f0f0e1caa0fac67f0f8505e654e88e7119a001406d81490156012c000889d0c7a1d3c45c80b903ea1ef43df87c111d61e3c3c987950fb61f4c3da8107021205e44588a5911aa05dc2d288c105ce1b2a561c35f0fed2966011801f0a5e22d455e87f90f361de43f3872b0cba07aa0bcc8cd0c7a07d4475804b114a0bac52c88c102f21694365c6cb0d921d2c44787a50fee1f8655e88b48d97229444e805f0d961d2c44a879d10ce190432e87e094b30bac0bb88d50a5e2a5c398474f8046007c15088010f4a1f9456188b114b207aa1d7c52b0e6107d60fa83ae8c1b14ac39743af82d2227c21488d502ee2304173877306c60ae415e83af051a09740ee44298a5e1dc42e5861109ea13e426184890e5610a420741f585d605a444f874f11aa05dc460877306c60af41d781f50e5912ce29787710b96184427c860d0912100c239872b0cee12ca558c8c911b214ac556c6710e61296632e866711c62314298872b0f061e14556482d8a561f7e25c84f68e9f14bc3b885cb0c2213d427c848909861cac34a840e8a4f1d7c1fec5a50e8d0ec625c85270b9613d2129c1eb0fca03763d28801054100160558005158a02cc06e88b9116206c41a082bd05d62a7a06ec0ab0292036c06e8005158a02cc1fe865d117222c40d8802300422a7447382eb057a0aec45a870d05161cb445e875d07620a5c12987f711ba1e9432a888f0d7a1d3c3a288ea87fb22e445881b10046008454e88e705d60aec15e88b505160d0445e83b1052e1fe43cd882d07fa094c46e43fd80ba009400f867f14b20f941fe841b1189094e02588a5004600840018001113a0a5c3fb87a5101a20f4181825303821f743ef87930f2a1f4c3da81091562017a548c52f15212b2e19c873c9593177c36f806c958f0cec02d4ac5919a00144588a9d11ce2b0e3e18a978d162a5a560c8c90a562abe3bd872e8f871f0c46082ef0fc12a5e46c871b1169209e38c88c88fc320cc39647c382ee23543cbc52f0c1f1de4395440187a2136a1c6c87b06bf224444741e78baa13ea027c71311b100160d880db029202ac0f380050cba013c05988b9071a239c1af8479036222d40b4804b114a008c0108001113a100445e810705161f4c15d82bf0f260b9c1a0836d0f662304475805f02ee095c46a860f111e1e943fb8297064e1de439c460f8e961d142d085b30eba23444718585094e183a200c8b5104e1fdc3d2880d083223040bb832908022352252c77b0e590d7e45a835f157e230445e81770652209c46a87f70f4a2034200c303116a0d2447587710e5614e4550438d917219740d88169114e227c33286690cda238c46e88d9118a185432b865507fa100436d806d00ba0afc1b088c102ee2354257871511921df42c985370c25017644f801d051e0a3400d404f800a19740f381b101b60524055804b114a) (ReplayFast.packedGroup 6 0x53405c87c10f2a1ed402e8341116a1d7427e88a5113a0d441a4805f117a11e41458abf057206c417588b103d21e94447804b0e861b2417e404b8b4216dc02584f483d3008c010801f0fca1fdc0f48385052d0bf646e87ed05f90c0646688a7113e0c043658341069e2b7447546cb89fa02ac36588eb16022c22365c0df09fa02ac57484fd15fd0c064668003015608541a7805c842b01743ae88b5042a0bf63bc88d4842b13f42908517118a232425c8a8b0b421d1c449879b10961c6c46c83d709b615e42c4855b11a1012e26088d08007000c54f400580b60f6431c4003800a000c2e680b3117202ac0258341116a085446082e70b760af445e877b05fa1cb40fa82db0d9622c43d288630e4108561a080fd05ae07d419382fd117a0a2c18f4149860221aa025c149000a000c2e6804b058208543c9c8b505b622c454b872c8e4319740d881d10d2a237446283ef0c851b2e160882b116a0b6c458872d0cba009400f87c30d2a2aec46e4215842a1dec4604215842a012a2f6c3ef09cd16ee1ac8ad281bb074432a404b803e008407387c50f4a223c3e4879d103e012c39c832701b9012e3ae804b11821e1c3b988d511d609462d4874680971d741cb804b0ece23aa025c04b114a000444e87470e8a16ec2d9825115d9173627e85110a16143c47388d5118a1de4581429d8bba1bac3aa4003953a000a06ec1f51169013e2018652809b013c466400380960524000889d01ba0a6405c87bf0f261f4c08388cd000a239c00182fd116a01340fa82c105b60b5c45888c10ef61c8214dc35f10b107d60118021003e039c14b829d0f8d013606e88e700060d04000804b0292227414c80b90f7e1e4c3e981070f821e543da88cd114e227c45284fd009a1cbc17388c1068a07d402f88eb08f2238c084c75715921d62026c0010096052444e80dd053202e43df87930fa6000c05588e70212153c466804d118207d402eca9511d5000e473804b0292000444e80dd053202e43df87930fa6041c466800500060174160829b0faa1cba210c26900d90d863ce885c85370174125c77b1182085616b88b480bb008400f80e70bda1f1a001c8e700960524000889d01ba0a6405c87bf0f261f4c084854f020e1f043ca87b50fe2233400280ab09fa037c00182e70e5e013617387870ee61e842e688c511922a641fd8a8b092a01742f383610571000e47388cd009a2294001889d11820a6c45a8abd06521fdc3fc87a50f362034447881d06060e44125805f0842085228ec6770e55108621088eb0e3a2c0446444218b6e1b143a5429b952a23ac3ae829a86670a7440e429b91821f84452889d0fee1fe43d2879b111e20743a28747072e16dc128805e81bb233400281491172108446080dd05360a7c28e8a9f0046008400f833301ce1f2c3cf87eb153619740f58ae6866723040118021116a1b2c3f3879b0ff20a5c17e804d0096000408387d10f1e205c19946cb89fa008c00f87b3118a148446a86cb0e5e19741778ad08f671cac011801f0cba1a54568451d8ef62a7a14ec88d0ff1037614e80dd153e2b9454d42d38e5e1cac17788b5116206e446e86711545037614e80050a3a037416082d105a622c447387218e5a1cbc345852b104e236228ec29d015613f406f825311ce14744648721159a23aa390c4fd04a6239c39084b90f65094e011801f0e5e1cac177865d04a622c214ec005029202ac010801f0eba2bc414e8a6701ce1f143d2888f0f022354585804b114a000444e87470e8a16b42d2825715d9299e2e688c90f42231427e8a671532100c46e81b911622b7c177873095e300145788afa96171db447547cd90c21f3257dc0dd058e22d257cc747118a0c0444c40dd8042007c07380dd0f892bc605580df15e223ac3b98acd11cd2bc62e688c9097213f43ae87b28b9b147428b85cc94cf239c291878111a91ece57c84f48f43148429285cd91aa1e1c4734421917223340a480fd0156229c44f804b114a0074000889d0f421734210834103ea0d2c1a188eb117a041c3e987930f66017c23c8a950eae1d642e585df11aa01b4290851704ce2314464832515320fec53344219172233457d84fd114e227c578842111d62b3458088e71192145c28d872b11aa231433e85cb085213e40ab8a850ea92bc621088eb1602232428b8af096032b3447384fd07621cac46a852116022312210c383161610844734b0b89fa0b3457fcaff1613232428d8b0796062312582c68f0e552c0e3958b018d1e238a57fc89f151612e439585a109ee1254577874715fb1d8c47188d50d1e19dc2c9840f076e136a57dc8b915f623323f6c5210a2e1fb257dc2cd009e239c3ae8a950ef223ac46a851711922a2c57cc5a10e8e2bbe44a879d100a0a8256dc3d309b5200640088911035173646687a111720014055829f15b62bbc2e64adf83622a3c56f4af78f3a21fa577c8cd01fa2bba57ac37f04ca0c8a579c8890fa12bbe3ae88b9059a0e0c44f801d152a23ac02788e70ef223542908517118a232454c8a8b07f616840b2874706f60dfc4478a6704ca1e94191881b064e0e5256dcadb0b992b8643f8881103d173627e838308422ba4473442189fa0354453851d0a46149446488d5118a12e42c984db09ba12e454c84f508421734309813502f52b7e46e8695037222c256dc0fd009e))) (q (ReplayFast.packedGroup 6 0x1e663b780530f3229363858691116e260c52681a30c6929ee416882700da05842ef8a8b00a61c644bd48a385be06e453d479985ea1cb2214c76f0bbe05841ba8827105a2a04582833d1579052601f814880a72c14416876f067a209c27280530baa13043ac87550f322a0436f806d06ea058455e40538ede0cf438d84290022004c451890f0d061cb439587370fe614ac297813f0f3e014c19b859f161211cc0d481f90e1110a641688270ede04244168827150210a2582c82d104e1dbc36b8abf0a3a19dc3ab85df09de1964210c03b08412c0636f836f0ead20b62ee8a7c88531dbc19e80530fe50cf62988b0480a70cf436f86dd0da2209c3b784e50fe2014c2ea84c10b1a1d643cc806d02ba05842bb84fb077a116a029c7f1027e1dbc413833d0dba1b7c36b8b0100b2014c1228429002620b4487868316121cac26a879e885301b42ef875902ae05842148a8b0b3d20b601c803d10592c063f8813f067a1b7c36e8827067e2c1c2ef806d11461f045804b098d0618ea583c76f104e1b7436f875907360d9c397872d00da14ac34189050e32243a581c7370e1204fc57fc243067d0cf6413876f0eaa1d5c2ee85df067a2bfc396872b0a5614d458182eb06ee097c3814b0385ea0dcc0368b018e3a241257fc76f104e1d5c3aa85dd0bbe0cf42e586830d1e2bc457f837300da00e401e890f105b1c64416890495ff0ddc57ec25f0e0d2bee38e871b13d92be625c852b09b92bc625884730e6d0cf61b2833b067a0e7403688a300b61cdc239870695db246c0364ae982c213ea55ecabd09f5222600b8019114d1ec644487b095cf0ee422d4ae58ece1d52571c76f0e552b7e11386b495bb0a2c38847c991021f22417c881105d24ce294893295af1be43574ad38d7e222a405c82510152b4630b8632959b1ab41924ac981220472563c08b063d2afe3b486d70ea92af6207801700322aee1e088a7852a1c42433c867114d2a8e57b872295430d0415b48b98a4a1c8a419c8330e45219e43388b892730f94273486790ce24e254fc685148d219e03d80790eee219a54ec4b909e52a6e1a48744952f02cc166882b069e20f41514a958cde18ca43bc3ef10d3139c421887710d218fa534c66d0e45299e30b86ae94cb1dfc383493d853617d21b0c1770eca17d41b0872290bf218442f493389721142475c01702361fda46ec70f08ae15dc18d8a6291ab1c3435748cd82ee20ac46685f491a3185431a48cd84962162460c6f70d5d22f617680f8917324f438b89229163030c36448a792661c6c491483b90761c42413c76900f601e43848923104e1a0c38d8932914b1aa419248678d061c223cec8670f3a22543a1489d880619f4298843a911f05dc2fa488b8372190243fc895100b22044024875912a218e440886690af18743574841818603e241ec84510c2202241dc015002e189a1b0c36110fd06860d082969067092c43d48318126047a415c0b309d1209e38b893c90470bac3da43018ec60c0240bc5890add203617582ba8ffb075c32d47f983ae195a3fbc45b0aed0ff61a483fc8fe71da439c47f18ed21cda3f7c89b072a1e8e3d188228fdb1afc31f43e78d7e19021e4c3c907ce106a3f5c0b30fd30d0c15147e78cee1ddc39647e58eee1cda3f0c7670e6d1f7e2c487368fab05c404e80e08f23222c3c847d382ea1f46532805e8f9702cc15247ab86520e523c7c7ab00a11e363c7878c8d9b017c36687b710aa21d23e3c20d0422156c2ab8101020a11142208a608f8b0ee423683e08f8712ec2b847c18efe1efe39c80db0f651ee604680cc8f6b074410347b3867a2b1a3d2c4710c651e86546845888fb102c23e479f88ea0f6a3cdc47507c11e6601c803d09f6241a3cac33d0e751e4e39b87390676163a390c2db007e039a365ca070a5627da2c7c58f14d11b2629687de8b9b068c2e4c61b0c69146e0e482ba899b21dc418447d8db2194a1d8c6150c650e3e0eb82ba870f091402d4149829218fa1c2c6d115050c062d482fd869e1d1a169c5a904a20a7e55384e684a72204420424b912220f20fac3ef0c7d013630b87108003000454f40258c2e18d2011c8570007017c3cc87b880030004160824b0f2500060008023016622e4001804d04a6009446088b505ce2b5c3964025804a05dc46a8539071d00960128021003e039c3e287c70f4a1e6c424883b116a07d4193873b0af2133446485390b12235446885a30ab5094e45a8ad70e55085638686b083d3046c2bb4023919a008c12587d501730b043974023919a1f5402688cd000202ac05c88c1155222d445c81e9053e2a840128023003e12e458184f70e5e1cac46283e505de1974458847d03d507a655488b905a6094a05cc0ab00022334026838f0046008400f84b9151613dc2d0849503d21e7c3e587fd01ce05dc46a83b111d602e41c387f283d31cac32e84b909ee0f94012801f1062106c58340b987ca1cac44f8afd0171037e1db840e81731cac32e8025003e2c0c57c404d8eee238a000c5cd00020134473404b8f461fba000c8cd0002230441988b515ae2a6a000c8cd0156000402584fd15c61caa02ec8810fd1012e02588d509fa035444f801d1606231428d88c909722a2c27b85c9081e005c1db84df09b61654052404b89fa14845834001860222e446680df000602ac000889d042a) (q (ReplayFast.packedGroup 6 0x9140d44b598d9e194a5abc6710c652d563e7889a96a714d43974b51939219c44e543f78b4202ac54543b5876a0fda5a7c52b0e552d363478a38969712e42968b49818613d25a3c1b70366294a5a2c52d09b52d0e2be84a10be11e963d28282838b030c15c418583de07b40c281c4967f2cfc5a0c7990e6d2cfe30b8739048a08fc31c86b10d6a0f4424987a0967b217c2f84b3b9022213459cc7c706052cde30b87370e7218cc23a8b35827e167a599c1870c692cc659889eb0a02276a598c4ff0a0e2752597caa70e852cb61288b2316571e8c44d4b1b86aa0a8a58bc49708192bae339863294c312f41e883c4949b1504508c2ed0e5d28260828a6092bf15044af49f98cfa1caa496c92d0026003c008806c92bf0bc439749139226041a0a2c14501020494083491d85da1cb248dc5790e6d245e4bf85a312f9244e5758a5085c3244c17082d912b9244e4b182dd12ed24464888913141216cc4fd49138b4a16a44fc4911943a281c2d18a10921f0864359490b8bba177c00949098916125421d490791ea0f0427b490582be047a480c26704d6066247fc1d50cb523f611386b091f7124435748f980c201942f148f5807a00e427b48f1892a1042477c8f111dd23ce1a48355132123c63a388ed149923be4d382fd131d23b61aa87468c97178424c85e700ce058c37b864b09ed179603385e88bc3179403485e091c3019403085e891bf12f4311871091af235c46f851f0a4a254246fc9db0a46252246bca1b12b214844f140758c3e194a023c075008d234e469895f059a24fa469c2df0596250a467c019032a116435b48cb8c46189400d48c789be04f426d48c381920ae245fc98112fa14244c548bb80ae047245bc03d0076196a459c6391143062445048af8a7a22ae3448730915305dc16f8398914308f40d4401b91ca006a44fc8cf11e9224646588f2911b230c4784881917623ba43cc8d7113d2186474889090ab23b4446484f91c22202425c8c710f1212645b8860908b22bc42a483591be213a412c8db109520664598848902b22fc422406d91a620d2024c8ab104900de4548818804f009c01b402f914200ba00ec01d1029011e0138048808b009c0224041804e011a018c06f00620102009c01300d90046008806c801f003c036401b922e006a47ac907003523ce482801a91e323fc00d48ef91f6006a44fc90b0035224648d801a911b247400d48819226006a43cc9010035218647c801a90ab23cc00d484f9222006a425c90f0035212647a801a908b23f400d48359212006a412c8f100352066477801a80c7018c00d406180c2006a01ec03d003500ee01d801a806f00dc00d402f805e006a40ac89f00350196032801a807300e400d40519032014202fc85500bd1ea643c87a881072204041480f911a212a3ecc88d101d1f5e44888488257209409547cf904a20523ddc8250f9d121643084848f6f218442747af90c22112242c835090905463ec815082571f5c09540838f76020a02fc7b700bd01463d7805095130f5c31d4a5580662952413c03d104d024e048809291d713244754a878efe1e4a451c61716351f5616b87d48f7b0bcc58b47b98d161ef23cfc28d11451e6e01e8a8884f301c413c427780e209da0e1c0330385070601981c0838b00cc0e243f7806a0fda25bc621150d128e03984a28083007c02040df807a037a25ac02d0f3d12c6016879a882700e43dc4411807a104a206c03d0819103e01e841087bf00f42074289805a0f7a024c037009101ee03d84b6850701ec25840a580f612d2014c0290149029e01480a680f301e4141428780f20a1a0bdc079051101de03b817a82ff01dc0bf4045806e01120c0c0770301011e01b8046950b00f454240cd80720332067c039019d034601c80d083c300ec0f041db8076076a069c03901a50f6e01683da815300a4054428580f20a120d7c02b035d05f603b817c83bf00ec0ef41e38076078a0eec03b03b90f8601683e087bb00b41ee43e3805a0f8a0d6c02b035906ae01581aa835300ac0d44ae788da2b9a3e2c02d0f892ca63458730964f14444154b2585162a02591c17705ae0e52590c4550add1236381848d0e111b8e22a861d0dc61aba58fc2c714e11fee44087fa963b069c31a486f911a21ba1d6c12d07592c6e357846d0c652c660af831e9623087c18e47b18f62017a12bc25904ae0a822d7c5af0e8d2af62d984e689db02cc16382a5107a13b23c8cb1105de2af2003c791000d085610a831c96232c4458a8af115792c5e34a85470e652c5657d897a962715e439e4b118ef62af2587c5790be92c36059894a96171afc3a14ac785262b1a583c4c10e212af655e89f4960b1a443964af18d161cb255ec71712f520ee1ea86328127024c41d4a8183a20ada53dc3550609295e52b8745149b0d244c848a383ae0afa1bdc16102ca2a2a1bcc37b00ce0de23fcc6210ff120c6059850f09d520b61458711063a0c8c1b58830904f103424484970e091e662ce859b00b516662cb859900b5042602b8059067d014e02988f9021110a6165836786860a82084c82d104e1dbc084836704be1b7c3b788270eaa172c416833d15e21c1a1b3c827105a0d040298b050ede0cf403685df06ce0dd40b087550d7a10a4261840f09f214d453d8a4d0f32197434189c91336287c4a988a312d5) (ReplayFast.packedGroup 6 0x31a61e083de88230f042084c67846a0e4a632c11b06450b9638682e505711436286887698c70c9c14b40a98a8e14f40544c618e36248a49ec1771279317e1dd83e098bb046c2ba4c5b87760f72047c08f011a1c4262cc71712452ff621d8bfd0879070602f87e30381315e34882eb0e592f665278bd884ab0aec12a82b8983b1c744b94c0b8f6e2262602c50f10ed2fa625c852b09b5244e39b85990cf70cdc39c414b8ac2155c0a581271225073e33d81cf0ca924963b686ed06ca1d5a440c9250022003c009888096ef186430d888085031dfc1408708923f12ec60287c2908b247c0088013001e21125b8c2c305410fd621e83f508712d0609d8028801300245a04b6b80122fa23dfc0090f7d0e1e0048386958300245604b3f80122dda59cc00916d5001600480049607002459f40638012018a470c00911c1018600480608073002401c40658012019201dc009007523d600488f4807b002401e48b7801222da483c009120d1e6600487988b3300242cc47c180121f023c9c0090f251ece00487b2950f0024543458f8012163a535c00914d5016e004805a91f304fc0998320909316cc3a1401d803a006a155cc0b104901b62368458809308fc60e402f84860a1200ec01d005e1cda01bc1310239007600e8739005f1ddc016401d801201942cd858908b201b402487990af22ad443c87c1111a1c3c3868061007200f40178037003a0c9c19b823f102a1ad442782ab10aa179c3b185a5069213ec44f825111261f644078b3885570024032859b0b1201243cc8337052a212439a8579156a21e43e0888d0e1e00e401e82ab00a613ec47a86c9153221842d084fd108a0a0c16c83610cba2c0a155c00911f2310415587170e3621845b8882498ab08f41144c5391221c644124c518c3a1b8432d4c4f8b5217c221bc3d5086d038605980e0989b150c39549f98a8627e2554c7871551305e30e86e5182d312e370875691b71da43ab40dd82b6033a015c67b01b900361f785a309cd002e1ef84fa80130024006800b0056236a624c0cb057d311e2d984e8988b14e43b8872e988716cc3a34c418ed21d6260fc5a309d12fc633f8bf091d315bc24c86ae91cb1d6c37c8758805b306c430402b805a00ac60f88e511d1095613481dc849b0954126839289d720f42754c3f8d061caa61ec7770a3930ee4028895060130e61198392972714b45c94c37844a0c9261ac26d06fd0d36161834d016e0a8a570cae107291eae16183430f5530ce2d08754986319fc3984c2f8f9a2082616c72f0e561a2c17a4c2b837213b61f784ec91cb2c244724c298d8a1ec2613c26304550d5e1ab80af054530962c48c2389761382610c80b0549307e006800b0012306a5b6c34716d93076187822898371c5c4244c198e2a218260bc2250d6130562e78a7c9827084c4104c118a6a303e179872e981b141454b415581f603dc0aa817c91b7236c605c71b1091054e387817d02a6300c2b84c098e3a2122603c77b0e6d30162488574980705640be4389837202cc1f78667007e20c4421884715621eec40581ed01ca0e2415343f5877e122420843f387e60fd452943878e721cdc31a813f070d2d0619b8b4098031c6c38e8a2707ae27da5ffc4af08752ff61db841097f70c7c11f832497f3056403b4bf786da0c72497c92f0022003c43c4b598c3a2d625fac15b01992fce151825505492fc60e882eb04092e363c28b8c9583137426f813f15812fbe318847697db0f4c5e94beb8b2618225f4c011002600e25f3c68515112f9627b849501bd2aa629c8aa897c70f6454a45b78b6e1d0a5f0c085005116fe21283b707b9008e01185be97bf218c0fa4b758f0e150c5ba4aeb8c2a2baa5cdc6151735160e595874685bb0b7416a89d08a6f14dc2c184bb17150ed629083b4872f0b7c0bb839697bb06cc3204bbb97761ac25edc3b917b311b41ee4bd7973a13825cac34917292aae3398aaa97ab0f5c5e9c4b90a52136a5e8c5890e792f3e29684dc979b12ec2c484dc9157151c4554bcb88da15d25e4c6350c721a241ed4bc7897212ec48848bd818614d445e44518a6211423ebc7d710b12f161a48746978714f45c54bc195f22e743e14ba1974215ba5dfc639177b228435a4bbb914218d25dcc4c9176f0a3c3884bab8afe2eaa5dac34917670ca45914bb1892a179a5d7c28d175b18943884bab8202156a5d4c80f0ac12e9e01f841a974b057c04a4ba3973a15d25d0c15f0ae911962fc84650be92e7e0ec865a973b04bc0438028883f04bc27043b5807e10741da841e973719cc0274b998606082c35843eb893e0fac20e46698cba19a4332866d130626145558978972f11ac1414b9582ee0e52491c923001e004c0088848972712e426f4b91802220625c7c01110c100864d1802112b12e3634181b481c71afc51640218b4216a45a58a04803f14ac2a0894c8003008400f800101c52e2e1eb84da971305dc4a04b87837225ca5c2c679009d2e0e0dc8aef95de1d125c0c18f04512dfe2a38b7496fb274c1a189a496f714d45084b798a66100c27b4b7783ae102c5b54b758d121caa5a9c2f116a52dce2a389f896e31a0c3964b6f8c4a08743584b6d865205bc1ca4b6b8026003c01d4b6988c21a9a5b3c8a10d612d9630b863896c71854337863496c312445734b5f96aa0c125aec73916b7)))) (q (q (ReplayFast.packedGroup 6 0x6626a7c56f09760f841448471084a126a6a6c42f08e20f6a6a5c16102b60c926a4c0fb1652011a636c4c718d9351e385861509ee13d424a8c68836f06dc36186409a2f004468b4b4d87c211c45a6843a9a8b12ec48f8ae70ae9350e10e86b49a831b843ad4d3f8c2a19d432a4a09820228222e5c5cb157d34f605d82f89a770a3c146801c9a73057c1458325163208fc1154d218bbe177469c81d91a421c341468d230cb534860ec82bf1a4213c447f4d39851e003c0ec8cb69a6f1c6c4124d35851a0182699c66d1171236e36f88da9a630f4430c86329a5f0eec26d4caf8a5232ba696c1cd057d34ae1b98375002534a626f88c70051349e0618b4b05d2242c0e682bc9a4b180469240bf85d202fa692c5fd09b502fe1ba80bf0579348e204803c9a0f032c6834d2198920afc65b8d071a16347401c4c4986ea312268fc2f90575292630a8a489a3b102432d4d1b86b20c7a68cc7b30e7d345e007801310a908de24c816504da00420f7c23704ea07ba382c0c9098a13ea328c5df01960dd4033879f0ca21c1427d84c500c1345622b82289a27004c0078011113d34460ec8b3f09f5343e103820504820a12686c05b07b2136a685c6210c3e00e2684c53b0b221372683c6eb0dda3282382c90b098613ea13dc6d504f61c12614c6c71851341635f850c9a07074415d4cc3998615c267fc4bb0f86330e2b78113089e016a54bc5a50a162a5a5fcc2ed05d601125cac52b15392c4619b8b1095531a5429e82eb0e611f963098bf90c1118de29e868f15c5160e0d18636899f12e425d8cf5140a12fc25e889f0e1e1c2c3a084cf06820d241aa89c3132a2aa417382b7122206c40c781870392075c4b389ff0b061e7450086b10d7a330c3a1479d8d7e1e741f345838cba198431a89fc899f12e467a8a050b06133c3f28a028b07160c25c8cf5140a34143974583897225f416084b919fe270c3a084bb19ea28141948d051a0614e400f89fb1222160c5ca4d058eee280a681c4b919ea28143958d030d063402681c4b91405340638d89fc99ff12e467a8a0519fb1dec3df4b178caa2c5c32b42238446004267dc73d07421cda67cc18f045a01ac480865b0caa19cc2064cf783ae072434e4cf589721c5c4be4cf38b4212543a1865b0d7e27fa678c70b0c720f642698cef8e7a33b619c8ceb866e016a674c4410fa1339e38586b099cb1da43f88ce38e72319e19b87988d9b1df443344838e8a120c3664c398476319a11bc2371871338608f805b02ba337e19b821b0639321638989829227027c642486790ce244a004c86700112dae4338b6a8f7f219c3df438790ce0e1a560c86715812cfe4338b3e800b219c0024b0390ce2c0a008c8670021003e433800e8027219c009490b90ce242a3ccc8670f31166643385988f83219c3e0479390ce1e4a3d9c8670f652a1e4338a868b1f219c2c7479b90ce1e6a022c867008901064338040950b219c542405b90ce016a66ec8671186003c0098011007a1962420c2e91081161e433858b0b0e016a66dc2450359336617481c499af186430d8860971f219c0098b8e95db219c2ec85db15d9334e4338cd30bbe17740074cd58b421d62669c8670bbe1774008890b10c133463ab8b39057d333e51c834f139d33361a782a299971c343858a7f0c3220625c8c86700262e425a3c8670576195c5a38654999302140664b1982ca2c62663c3ed093e10722cac26b03b5164643385910b2a016a662c749198721d432042298d6a1abc133822899831abc359862504ca08a265fc8670ef61e4a41dc86710760e1a65ec86b0f5e141c2d485ec997706e43338642974b1c343858163174932e624783bd08b132de06482be996b068c4804ca582b63292658c165196132ce3378654996305742b84caf87fe13ca656c6bf130d32ae36e8754895b219c381870104fe12b42cc87b30e7d121e2438b9685530d541544ca9848a0c72653c46f08b51fa616187e8994b022c08e4ca390ce1d645a387549943219c0078b6a993f073415b417f82fa05fc09a804301ed327613286b098ef1774373875498d710e421d847107c12d1e0b08a84967309ac461c86716710e2628783888de30b3463543618a460d82377c28f11850fce377806b0de10e261658388806b00d41f9403380662d1a286c6630a192e563b18b94919f1c34467436185c60d825dac76317690fae28383ea91f7126447d49078e16241a0e7c6db039d23fe31088fe95bf189456f4bf785162fda530c61914c12e061318b8098ab123c63b4049832a01220c4c18918a92fd60458bf49937219c008800f002620d264cc8670022003c009888c81bb022c06e4c9790ce003c0098011116d108643384209673004459c48ab85da22aa39dc3350e7532561eb84e099270d541504721812e1c82648c2910e211f4e0b787d2989f0a6c6274c8f89721c42646c5070bd9322e00a802899131c744914c8795f2021454547738ee6257a642c53f09b9079e26081e699071d7439b4399802e00a211ac23504760e62640c46908ce17ea63fc4c115b931f6436880b15b131ee1048207030e06b263cc7630b4a0bf263bc3bd07bd21660bb8ad510b217e25efcbdf112931d62d985ec98e71bdc3584c718ce21cb2637c4c70e2116f605885bd09d129ce2648a7298db115c2b74a498cea2922635c34f14e1) (q (ReplayFast.packedGroup 6 0xf3c62e8d57007600e42d0875106fe0aec3938cfa9b3f0c5c3884d9d90ea2ada6cdc013001e3062656ca73195a15ba4a6c06b04ca097c6c18ae718ba15d4031830d02260f3c4a64d05801e124462e4cfb8c5631fc5db8c5d10c2019442a866f1b3131762648c5c90ab215444f884f1096341441a412d99f604b20a4ca3313c628b44b78a0512b21afc1f781489b331bd464b4c09981222425dbc46d07720f6a096cd55073a18ac0f0812d06f20df40358d8315ce1cf42ba8131176e04726cbc30513752536123805a915b28ec51989e3140a28b455b83ef10ea1fb2000c001115904b61ce862b03c204b425d894d0ea21f7a096cd7f0259306660c88909aab01a45738d7a86ef0ca4182412d83c204b46aa84c70992360c03083769aab15c42b7815d15ce35460358376825b0e74318862b03c20dd44a6870f098e132401d8027007232b415d8573025e047402b812d07b62f24219868d01e60be24a6c7110ae215bc0488cac873b0e746aa894c995b2b9c1dc8064929b0e746c9873d1a8a1cdc097813107422f3408e8433002e04241ee48e1995a2612206c425074b0edc206439d83c21f141ce8d570e6e1d441d2877911c10e961ce87c5074a07844a68d51066a1cf26a8cd570e6e1d446bd878b0b8635424a6c39d0f8a355c39b875103c21df4470c8e1098e253243bc6bf10ed23863e282890866360426084c911c136062ba811b1af323d447045138a2627ea6a8c013148b003c00d43a5873a1f140f08d8312990e8e1d189a3058627421d1c2c914890e763e28d7b1aee07841d28d5107020df41d18613117615bc24c839d180e36121cec77f14ca0e7439f4d518f8a35ec6a886131b010e8e6bb87c50aea15cc38784c709821324144803911c200ec21983a3057535462ec856f1177131c26480648c27004c00788bb07c10e7e1cf8612874b1f140f08d830aea019c6bc83a50cfa024e0498d58874b019c3e281e11b0615d42b78d7f1af210cc12f826d00d635dc1348d850e0e1df42f484f71aa232921d1c3a5074504be043812e9b07131c264806287470e8c3094d7985120f8c00b88ba9aef10c423883e284d310941db828883c307841348d930022360c6bb82691aab35546a24d7783c209a46c9801104ca09b46bb861b0c621ac45738d451aa235e2615ca2b12da27844d089571856280a6cac4ef0819364e0b2815d0f85364638987171305363e51d8d8b8e2e26326bbcd771b07189464e4d7780ce09a425d8019002a351408e812f00ae353c1ee426983c200646bb8d830c3618c46c58269002204640b2857315ce113c11383db0d6219cc34286f684d30a441348d8d844206626c5c36f06e200426c1cd7703c200641f087c5051201646ab81650022088421082911b0606640d786931b132bec4c44d838e1625326bec96b143e28844cd8ab710ea2b4a6bbc1e11afa35dc6c14d87969a1d1a6c2c9890e2e1c744fa4c9d84da32726c1c1e100320f843e28d7b00ae005408e85731b0615d426085e90e7a1cdc3c081089b07005408e8d818ae635fe3a887369afb006414483db0c3618c402b846d1af335e46bdc16502ba15ca6bcc0150022108408e82650aea1c3c0cc412f825e0472520ca4113c628142838a1a845b186c146871083c308b40f08069002a356448f4d4f88661372116c0191a9e08b422383db1aef1a146bac38d13e535ce07b80f9026a029a6b1c71d13150e3638e8988845b078403580691ac60df460381e11a9e01a40358d6307020df4318861b071a35cc24c86af045a0f5467bc7b30e7908b6146801907b633dc1164d7380d200546ac8572845b066402c822c871b01a40f0806b071a358e0f08069002a14146acc11d1aa304c439e4d4f83c201ac03487c5002a00641f08057023a141467d837c8a0b17642b9438d950e0df20f0cd6303c1038e0718a3283c3141400c81e10d1e1a0c14441e18a0a0a4400c83410cba078430d86850c621a1c33783db08da2b7c6a78d590b42174c2e18503150e1cf439b830b0eba06640d88d51071a35a46b3879d1465359e17087229aa328ec38a89f69a9f1a142ec86dd1ace35420f0c505003219741f087c5051201642388adf0cf21a4c4a6870b1a9e35640d7849900d61cf42d08291061606640d881e106b201e4383875d1ae228f4519879d1459353e2ec86dd1a9d35c651d8713144d35a6516871513dd14166b185049abf28542d489fe969b28e450185a9143114166af85050032005432e8b4d0d1219c434583db1ad2011c02b846d0b42174c2e18adf14b21cdc60180a70e4a1c9c07d84ff1adf280c51c8a2b146233146b6c6bf10d135ae51c8a2b0f3a28c2662ca2b07de27825a6cd5f0a0a0a4400c83410cba0f843e2828900b211c456f8433086a109433e86951ad616844a6870b0e7a1cdc0d7830b0eba06640d88b4d145628c435f8cc4969b2d341444d6b95be0fcc24d4d699ace18c430d8505052200641ed8d5108da2b7c2b983f3063219340cc4d678c360a445834d65940a16a450d4d639aaa247a6b0c6210e21357e2828d591abb170c6adc73d0e6e0cd43c5494d9aaa15d2282c5d91ab113fe4a684ff1296142c4f544ff89fe14144a8494d93f6279c28b894c9ab3355c2238cee9aaf15cc6aac30d0e79354e38a897a9aa318c430d829100320f6c23684710ae6126c18c840f0c9e) (ReplayFast.packedGroup 6 0x222c4b94ae789760e046a28ae700d204ba6d0c0e90e5d23066b188e91181362e31587108963079c3b387df0e6e1ce423a84b10b1e09143158bc8992f288c615c71b13112cc650f89d78e3626123f2c9e11432280c4c485071855144e59889d70a26279a0f3c7e503cd2b5e2c48424936b10a464b8806885306e421441e799f6079c33782c883cf079c56b8cfb0e6e1cf44da83270eba362c4dd8a33145a28ec35f8da307b235143d980fd1b4227426d1ca3b0c5619745db8a37150e33e4260857517421d345834d8b83ce2b5c67d87370e7a0c9c3ae842507b235143d980fd1b161c5c4ba897711c236861a48b5f15352b5e67d8ad70cde28dc56b8cfb0cde088a69dcd3b0e212b5e67d81e715ae1a1c1644d3d978a273a56bc7370e7a26d4193875d0c6218ac32e869d150e1be456b86b1176e082c11f84bb000a04c409d8571179a16846d089bb147627441a48d3d1789368627e85a11ace21ec1af87171b3f26346cdc975178a25da4dac3d70c2504ce3a389b50265364e4618ca1057926d635f89b49aff13d46acc49507bd2a8e55188949a83022c01c4b7d96fa26f267cc9bb115a0d244e849b5936a0d244e54b2182c62c82652c34f134d312e6b28a3a9643056c2b94ac983ea281252dc0a309b923a622a88e89067263416c89d28e9b04c456441e799f618ac096873d0fe22c840f38cf9043204c45648710859328dc111c717131108662b885750bb22b9a0f3cb2119f61cf439b875d09661fc41cf862b025a197452d81e70b42176c2ea874d081a1c4411186b118960124031828f1afe290451589e1146e280c2f682c91065079e5908a5b19f61cf439b875d09661fc41cf862b025a19742b88d410ade04c42368ca500b6086411f811d0d621af43888c511afe0f7c0f38a3714820b24391888314ee35626c1ca1503ea276a6bfc3d71b0935ee38b89809aab1d6c6aa8572906327844ab89a1198a20c267cc5db00ce01a4318862b15ce15bc38784bb098213243ad80610de619cc32683db0332016467c43ad82620eb264bca77197503c617b80f092031c3c4808d828f0f17643c348ff939e0d0c4d048b7992e23fc45b4035837e02d401a4d77810a00e26b1c6af04ce1ad2476c9a111da26e269ac0670ded086637482190d6131461478d349897350430e86e31896176c3a68c510d62098c64b4d5589262b9a6a1c9a7069e263a69ecb550605317e27b808511e9088e31282230d612bf63128d42936f0afc15b8d3d007126b627b87110192189401c43818ade0e042ba475382121cf21c0c15f025d0b2616483a312e507864d98349139104ce4db834913990476007811c825b04b40998afd0ea6131c1dc83bb070207844d6863115ba317c2c78d5514b20dfa6acca2b13c207d45014d5794561afc5184d55866e353a4d6c12d0b1204cc3a98381098e07841dd83b915fa04b423a83e30d2a131c62f89ad0b1d34ae2e1849a935b2b7452c833706fe353c4d6871098bf131c6958c5e8ea704b423a8afd1aaa18ac31887529aab04b46a9c4750b120f826a7c26504be091a1c0c3bb0772131c35a8c9d149e0c642bb8165070134ae1b785d90025317e6cf857697b3087c35a4a3d947a0e725e5ca010b52285a0f0c16503c12d4e3888293052223d24d6c291035526a664e821f0d621ad422a86f692c3058465049458cf6163a276c9b1131e25844de8975135226d44d68945037216a428384ec964312ec3094afd825a1f962c486128ea716245e4413382661d4c1e887e514cb1a0c6ba494d947228643b189ce922727dc47dc71d1319229e3b089ce8fcb04cc3a983d10c251e1e0318d9a8ea704b42c481330c6218ac09684751792184e1ce84258e2e354a1cfc76d0f250e766b189f48703126400942b384da2bf2099c12d0b1204ca0f0c06902ba2b9c2bb4133825a11d43e282691aee12c462f83e3002e131c21981330b0a15dc0b281e1073a0acc2f4806b06fa2ae41c042b389ee1c44159841306f21dec5a9439d83c205942c784c7073a004c1be84991b0a09fc532439d82ca1614035826d04be17a46c28a6506f22c1c15984f683c3131c00c80170bb234ac45341338266057408e412d825a0e740f0862b0e7a0cdc19c830b00b611b435a41e1873a078425d873d066e0ce41868bcb00b507861ce812d03c21f146bd8c5d073e109430987530932004c144806518321a3c33e86f68c271abc359870b063215d2212c26d149e018a1cfc56f0ae61c2c18c86b4873b04b41ce862b193a0e7c6c983d9084a32743e186131ab10e7e096839d0c5632740f0878702ca23ec009839f0d121f92212c73719ee10923f2c1651b351e1e096839d0c5632740f08c6d073e1a14218801b0c271324590800e8863057403084c90ae10e7e5db894d07b50e7609681e10c26364c1ce873d0e6e0e7c1d084258ea20df21cfc4bb0ade15c45ed812f1a9d0e760f0812d0c26364c25d806b04da099412f839d149e2f64227806308661094218891309ba04bc04280a10f862a6402d8d7f0bd233ec34a81ab048e0e7c3bc87e4873f1e1c1cf4cfb9b2222ee512871b1315184e3e28d7b073a184c45d856f11f6126462f80591981184e3e28613002615d41f0870b129b0164114439d84da243c660412d83c20e743188d55025a253439b873d061a0cdc19c8309066a351402d846d07aa))) (q (q (ReplayFast.packedGroup 6 0x14540a945db8c32186c42a889f0b5221e22e3c57309f507a662a81e90079170e12283208ae7186430d80388ad723cc5be40f1808e03c22b3cb4d0fc904a6094878e83ab25940dc8992806f2f6410f856708aa00dc5fd81d50641152638e89768a331c744c044b3997e253221ac23f0d6900b621a802d1ae90f8e57d897b0e32260a016c02d09661a0c23a868f0b120f8a282ca371af61d944e744b38c2610d62c4802c806f0a4410d8324805b00b400b84c707720eec39e857517421c4418880368867275428f89ea881b264c3e5894a826704cc3a143e1946e229c51c4389871228ec4e8876314350e261c487610ebe271a1c4ca1d0eca274a1a8c9f5140a0fbc280886885571cf41e68cea851305243a3427193460d3c4e841538a32276a096c48b09321c1a07dc4c7174223a46b18012805b320c01640a78e3a27ca016c0a702a61cf40168337055500b639e832701f600b40538153025a16845b08c5d0aea2e8408983110626296439b87670e4a1c9c3bb87790e22362c6bc8d6103260fcc15b82890ba6004413782711472355c3a1889b0f4626244d08149139e0b0c1c94289866e016c32e835105121a54282435187a60d445158a391aae1d0c44a88631b490d465148a3513be280450b8d57197a07d20e3c76f1601065e4c689850f3a261a0c1c1970e2103ee07d873d005a029c0a9812d038e0ce419b873700b61d9c392877908da3602069c31b0d6900b639e812d02a6034c0c181c7014e00b20e3cadf0ada0702016c1c7005a0866386856d15990756149830f00c631ca0e3c1c708da33b20e3c57506261ad20e0c2911aa9060e07d80d399061034069821903aa060c1c480a702a604b432e83e10b422d842ba8ba10866079434982890e7a1f0400483130df21bfc0e3801108f2174c6b88d91123224ec51989d1145a22b41a88353069e07043ce41c7838e09ba219c153014e0f845b085750226034c1c4869b0e7a0cdc02d83d314790f860a981d50522029c09683e0881b1cf40a980a7025a034c1c481d5081a2d842ba811308661a5a110cd570e8508663f88153014e0864089811903aa0a441c480d3025a1a5c20685d90022088418e8433866e016c1e98d88881b0a441f0ccdf05550e260a980a70c5632440ea42ab8ade15c4236811300b509a64cf834f139907560538153195a2d84016cc5d0059034e0a9812d01a61b8c60b81d50522089c008811906490756069861d014e054c01682930e2103ee053815314ba330a069c0a702a603ec069867917b631740cc802c835f002439f40d3814e054c0698d450236006c0ccc6211921034e07d80a702a60f8414487c504d201643408c5d174215bc0d780d30036357414886211aa6075400840d38bb2066438680d28333006c3108d530c9a22da07dc15301f635141ec811314ba016a07dc67302a6029c315866f176e31745d0856f01a61c44148819881a71c441488786814f054c25d84c907121f140538adf0555029e1c484bb07c2034c14486950d1e10d421980570f8a103426484c10e1e054c096865d0966296439b875d0e4e1de40538b210a91029e053817d01f6033c2a4c2b90a0b140c4f987191201140e513871b131912ce3f080d2871312ec06984c902a61a0c3448bb707122b7c00d43898e16034c25d86311792015c260840d0d122edc345868309921c3c0a9812d0cba296439b875d0ece1c9439387791462144c0538389023215cc2d08d6e871305f46a480cf05720e245158da7112a052455b4389945e25c44f28a07134a274c1c4895a881b19c433e828881a712ec0698a3c8333018c03280611b31034e0cc80d28293333c4d040d382a612ec0698433176e13042a48d4d0c6205220e9c9cb069e26720a4c4c1081e171c26484bb0e161b34259814881a7034c0ccc4bb099230640a9873d097619cc1ed8471176e19bc31884c90e1e1c2c0968adf03a6356c2e3840d0b8615cc18981990c9e193469541d38e1e1c2c2828325033215ac326875a81a712ec6be83db08e213042078bb70c621324385815301a61b3425985c702931a745b783f31a563064387870b0bb5034e25d84c91832130425d850302a61cf419a87370eba13246be83db00ae029c2388bb70c621c3c385812d078e197456f8d850fe21a1c37c804701a616842b58c03064a08840c7814901e602ac5908b6b03a621ec6b38d6913c6281451d88771465074e2d0835f049613a45008cf3140d0526281814881a7011c26084bb0a061324053840f0e1e1c2c2b9849b0232074c0be80d301e6052621281491475361625d8d849afb054c1ea8cee9aab089c1924901933627241a78d7c8bb700440e38d5283a700440e98d528b8f04642e385728a0b0c4c1108d550a0a176a206c4c10c6218ac20689009aa736340084901916e24046cc45db8bb6004242ac85510c12dbe56f806503cf1abc6b186f682a7079c0a98d530e6e1ddc64b45e58e3626ca258c06b0bc90aa638d8a2282a712c40f386290c561a0c3458689008e36a425d85890fbe1cf41ec8711180e1d7439287270ef21374573813b0112016c0a9801d005203e41468b6f0156262451c86bd055226e25a8c87f16e10aa652b8895100a268415487e916a206e43f489629b53079c34486310c562f2425a805700b2301c19f873c9b4f218c5188da58fda33145014da392ba) (ReplayFast.packedGroup 6 0x22b64f589e7138227dc4bd894b06922ed45958250914f062c31a47eb859a1faa44fc2c3058e251a446c341060921e6179873090ef11cc3844793801621dc25d87df0b121c943c94877801629941f148618192095242acb2b1769213e4fb89eb0ec6270241ac0691a691fde0088a4483bf003c0ef47ef90da0b440598c208fcb151450845018a02143c4a547e1830e00ea169c3ef05a51e4e01684da8f0f005c066478191c22632339c9f10d7e27da2c6c58d0e6d002e339800b146d1dd60d286388ea328ac4e789a1085225b237fc245067d19ce00582228bab01a46a845c58e7a15c4122813100b50e7e4e78329131109be03480670de5054e11e8a62806f055c0b080f880171e0433986850f0e278c51680370016175450283ef15da1b7c2e28a410b421a1c4b7802d04de054c4d1839f1975054e0a9875684df1dd44e887510dfe1a144f185d5140a0fbc57686df0b8a29042d089bb0d0e25bc32e89b5134609bc0d887918c860e7e43587af0bd909be13788b30e1a186430d89b680171e1c4dd86730d0a278c343896f145a00dc3b4839f001629f44e88a050f260fbc3c847058e0a28b23e5c7690fbd1f161f789b48f271e4c47283750d011e4e1b988e48f2326d44d147818f0200da3c3c0370ed21f7c21247818ed225143f847058852268a0a9c37506e6054c34045658fb22e62037c93500de249a0efc01100262092005c5d503be002a219c56508651bf600b845a8ce71c143ef8a3c83bf130437e81df02a6239436f8960823b047400987f6801713042ea86fd02a6239436f867300151c661b987568ce717540b0815d0ce615da382c769006d19ce0ef867281f7188c22b80fa8dfb17543aa469d817a00e234dc895100a1bc234bc7ef156d1a4e26e8197173a3512327c9810a462502316c44f19d90b664e582d91309176e3838b970d651766132831e842f085c18e45c784161a9a2e1c013125d158e2c785630aca01ce19b821f17b21c34191406f80e601bc49583ef08390fe600c86231a290d6e3a18ac306b500de1fc80371175170631288fc8adb161c67f44a9801e2e42223c4ab08ed10ae121807882270c7c18e8113043e016a1fcc0371b210d6e2c48c230e7a025c63143518156039201bcd8f006e1d743c9838906a20f8201bc037146e00dc11141978976136a01bc351006e2a1c3428687005a19740cb835b145a26ec4e8898b1466286c67c83490e3a1afc260874513ea226c2c484db0a5a1e8c5da895886b70b8421287170976162426d897512ee238427e8aa31535065e30b8639032e1cdc39c82450b1d0d462c28ab2817702ec01c41df89f610ac27a414f83be161c5eb4147829e051c072417182e21f42138c28b1a3507a61388a3a83bf161c3e141538bb232aa01bc02d02a6185c31c817b032e1a5c01b858f0e7a0ce402d844f18ba2dba01bc617048a26a401b873c832f185c34386f916cd05ee4a2873682a7363c0a98a3702a6065c0bd8d5b0b1e162419b87390f161c543c8417b82f600b42c287370e160fe430d86191835065e0a9869d03be2b5c6ad417b82a6355c016865d0c7207a4516817b0d1a068c0d389e30b1e1cdc6ad873d0672016c1ad8861099229cc69285a10b820d420bdc1e9146628b4016863902a60fcc32e869d114205ec6ad858f048a069439c85c30f16065c430417b92de22844c585850e6e1cf43c08339066e05ec4e882dd00b606a437184a9030e268c23b84470e3215a61b58369002107a6016863902a607a40d181a70b1e1cdc6ad873d0672016c1ad8c1b09920fe65398d2508490d6e26386930896180c5f741e9805a18e40a9869d0d3606942c78d5b03bf14dc2124197914206a412285c3098e0fe40ef835d06b6004a0a9cd8f0ad2186c30c870d0e161b3454383890d0a1a1c32e815319ae28cc4e8896f145a262c16e86e31346065c2d0879d036226dc1a0836b06d222b42e9800e832f046c53981e90b1e22b41a08bfa82a715a4316861b0c321c343668a8707121a14343802d0cba054c2d085c70bb61cdc39e86fd06720cdc02d84770ada306c0cb870506d6193a382c325184e26da0cbc717130a25745c381968bb7163c2c48565066e2fec58c8d4f001e30222e3c06900d601942e98d05023629042c78bfb1ace0d043c3415385c2186c30c870d0e160e240a985c714e61cf42b885731996213c41a803b111a0c3437182bf16ed171e634870b0b1a23ac2e385da82a701a40358065023629cc2bb858f0b1231545fd815306820dfc6b387050f0d15a66c786cd150e0e2434286870cba15a45168a3312de278c4e8898b0d7e0b7437189a318fe35945028bdf0e851b8e0dc8c7d15a515a6343802d0c7222843668a8707121a1432e86e3052206940c3858f0e6e1cf437e86f90dfe0ce402d8477088e1c641a0830d0f8a15a453f47c58ae21f0c26081531ace1e1e43d835f15aa357c55b8bca8e330a44192826f02320042371c687005a1a6e31c81a9048a2b5c39e45c3852631920efc1a9048a0904450831d0b860a2c08c81de8d2f131c22b83c50d5e125c0f346938ae215bc089844b00b5077e0ef826f00250fe61fc80648b8722842e181a88d03003c5c74679995206a2339cc5509f5002e0098ca10015193e1b4800e83d331fc30c861b03d2184e38285c688672fec2c342798f621fd413c41538866)) (q (ReplayFast.packedGroup 6 0x226c3d189b913120a165da871b142507fe06480410052015c02a83dd18b60a1400c81ad03fe0ad43884ba3979a16245d14be58a5612e45f24c1b8a5612e460d8b4f0e5e3084345867f05d633cc67f8be597ca2a2a67fc52b097233fc682c06902c6037c5ca4cff9992033426e80170b360f7267cc6910eee2d3a679c4b909be34a4042801719af2a2c6ac84f6983f02cc2858c1e98bb150425f8c5c995314e43074c9f8bb6269258fc293193d2a060cd829687db0fa41f68a5282e715fc0b9442d885a011a503c77910cd1f7633f8a8082e30e4c1ca827302e10f16386870f0789178e2f1839d0bd107c60f886568b4f283450c8c1f140509863d2863300d609842d387008f4b18cc24687090b4f10bc3d243f193ee281c3658be9005a1cc20e1c9a5137a2634272832906861c7458f8ca913ed001e0e187dd0fc6001c02f85a707e2139a58fc98d163e256c402881f164526c62968a4a919f13cc27b85dd0bbe023401c8ca10dd2233a4d7c6e70dc20f7a1fcc5890b2626bc2d289b082a7054c1fc4971955625e23fbc0130fed17261b687588b1b1b7c38c439d8b920e743c9876719ae19c430a858c89d7279c4d58993120213ac4b84ceb8fb20dda2bbc1190aed338630a866f0ca523ce4798a1495ab037c319479b93e6310453e837515a902fe52481d119be02fc3cd4cdf83a234fa659c6151965290e31a81a700b50b3e1678a4286570cac3d64cdd8ce218545ef4cd78b920f8a1cec5c9073a17242124ccb874a18ca08bc017022d047613e8246822f045c08e4cc3874628fc4c545838d1a160a65fc08900390b360d3820081c305dc16680e0997b18543884cb796821cf265ac9fb0cbe284a657c76d0f7d32ae09d87ca99531d743ef4ca78cc607d2632c769146d1f2e02d873d048a18d2189c3130e7917263e58c64834b06942e44c6598ca0b2208bc1170aed329630f862100c1327e148801c992318541e88bbd0e220a4c01d4c7f8ece1caa63ec17507292d5e30a8b5698e70a346b04c6f83a2343a634c767149931963b387de85ab0b5449f414f8976053a631c54111b104d60be8135027213725ddc61717752dae00b8019052a237a58ccb6b16722c6262ec09f09bd309e5ed86b2959f06e4333892316e22b3c4034c218a82303a60dc53d0d2a1caa17fc68905fd1fbe1f787ee983319dc60c47ef997606e43f74b478c6a18cc0d4805907b52a060e882eb168e2a0260cc6d719b930364028b2098130dfc1154bef80ce0184149822a8c07125424c8652845708ac192425d84c2097432a45ff8bfe180c3954b1f940e26344d28b1f12b5103620689e69733181439547fd973235d2247c493091e1ff210dc21b06452f8e26384c9007700ec01e86568e771dec39d4b6791ca2d9a592c2eb16492f7e32b8b390ca52d5632a84970cad2c3e1758b54960b07f438449318c2e2f62486c70b0c6523661798b288f0b236448689310fa10bbe17787851609071606182ed161e07125ebc37d1b2523ce4d888f3138d2f2e38682be977b186c64845d98bb20c8a5dbc473175b1c24380826100f12e663bb817a972f032c6504b9185222eb25c7c77718ad2e1e21d843908e202923a8c75113712dde09d873c85470a8c58d8ca496df0bcc4b4427984f235ca5b5c8c31a1d2d9e1a78aee95e30bac57845778aee329c2b84b5585160da464f47ed9b3a1fb259fc2c30596257259bc73d08ee33b2590c2c305452c060d3863a853717e414d8b0a84d32c040e98b01161609a247ec8fd1455112e39e844b19d92c6613082068a37030c28d4b0f88420aea46ec03900760aea2b1c4c105220a4c47a80fb0ac62372586c92316071c7456a4b019aae1d2257dc639005a18d2115cbfb04550d460bb835082e705cc2fa480d8516203243cc5470d2a21e20eec2b9057e0bac0ee403585862014129834d16e20a8c01a84e695cf1d0c35e85c08e67188c63742058a861a2439941e38412081412e81e28bb720ac41e87ea84cb0dcc573425f84be09942ed4aed907a2c7a56ac00f00262b52573c76f0dbe1d5a425c00f002600444254ad785e62bc256ac0111121163e3bb86830b1e1caa459c7770d2222ca566c85f161d2b0e3a08d86824300540904279802a09e252ec37314b929160b28a4490771a1441d465f8cbe07d2543c28f196d29963ef8b0290c31d0414442d38a0e0b4a090cce1024109e6147886080e301c413c46e385aa1b8a52ec6ed1a4129160338d388f131364573443182ca10c2256c789095928f65818b368c271c2c30947fd8c421ff251ac4b9195d28be30d8cb4801b141c0064a2983b22cfa2b5c2fb0ad523961c188e48eeb186c3ba41978b12065a3a6c4951b2916ae30a8be286230c443a6406d877201b20b7c5ab02de17d20ddc1bb0c81285e36181bf0c8128462d48b0a94030d0462049e593b626fc4bc8bb51291277e1a48a9b16aa0dda4d4c71d12f9267e38e894092e3279c4e0894b0fd6264a4b4c5350e611e4e6ba87770f261cac1f1858f8eee1ce42c687370c32163c1228243161235343844945848624ba49ac27d125f1c242468282925716a46064927930225dc3b1898c8b1b16341c34901961a279a47ec9e10cce25b2479c999085225a2474c54511d123ae30b86330c6a2edc5de48e985e61cca472c89f059a250245bcd6303121ad2459c2f30e59) (ReplayFast.packedGroup 6 0x7dc0ef884b0d1e009c01e853d08720f5c630882483ef1a044408d130022004c007803d004e077c42586090bc61a6c64c861109520b2c2e1889103ee151c42280b31256345c1ce8c19125a326c60f81b9108e202c50082a683ef0044009800f112200f401381df109618242e1868f0d36326434088810ea631ac21d81f7093a1e4c571892d1a2e15ec3b18c4f18f118de0ef884b0d1e0044009800f007a009c3048ca111862a3c298879309f22b8c2f346118022004c00786110022004c007803d004e077c42586090b861a3c34d8c990d0222043a9853d0c6e165421d8d171a2612741a787630b5221e442c884483bf004c008800f161a31840ef87ab108a1e0c63188188f072c34007801100261654689803d18c2077c0fb8c9b07de1a04440869b19321e0c68b834f159d1eae0088013001e2c342ca8d130f06345c586869b19321a0444087530026004400780b30eee1f7c49685b3188e176c1298815112a1b3463c85c28f072c3420a869b0d02004c008800f124634dc3b7868315c61cb439b85390a821e642cd893505e91a6e49187c116051a060098011001e248c3408b8d1a6d1a06586869b001e00440098b0d0b2a344c34088450b86178c3c1839d18321dbc31b892d1936315c42585a30952199c60286bd15c91e0e34088451932170c0bb800f0022004c58685951a26328446187531a2e1d8c3bb85a9003a0afc1a082510e6e2b3444c45958a561652304c5430c111a060098011001e0bb4340876f0e5a29343418c528ea7003c008801309fa15ac58685951a261fdc01e802712461d4c2e1850710961a3c21c83d71a6d1d4e2b58b0d0fee1a6e3c185b08d03004c008800f11ba0a2c5eb461199122242304c68f17fd165625c88f48ad73164340456389be11d457c443589e2058c5ef43ff8c2a1d3c1fcc5950cad00ee524840903a219d430a8b5519be2a1c01d828d0f3e28bc5cb407797fa01a448486090c2204e403b43f785d62ca2196c13f0c4618e423a83b9086a016a195cb3d11310c06196832a85471a6c180428596fa15ac6a14269932e0d3c4e241ff8ad60a820fbcce10db233720e9c2fd069e303444a402999f200a464b415f92821c6c4a940c790360d7c40f880511de0fdc151408590c2225444d88050f46044c56c82a106aa269a014c0cb0a5600a425c80850c2a0f641e880c715f223440d381a300b6028447a40c7963a1e62014c52b01961cc417582c116de306c3bc877b0ece33e4014808507ae0f445f280c715f203366828cc8818f2fd4055875d09721e6439a81a7034a18d401288f50e1a031c06685d9181103360fb89d3143a256c4c689a5137a05dc3d588010fd102160658be916021e62014c52b01961cc41758b6f18361de43bd87670eba33e425c802917d2137c0cb8d290b361e645ce8015002e02140448c5f15161c4465c85a10c4e01cc0e985028053032c5b7852b0e620bac60d8cf9005204cc54c83ff0ece2a2c3bc80cd0bce057c1bd83d307961dec3ae81ff19da2c7c18f41ff951616840ff8132819b168409983d30ef21dec3b3875d0a5612e45e68ba30bae2e745b080cd03ff074c600898c83a726e44c4895711da226c3d18285139d044e0e98998819b158c6768af5022500a629580cb0e620bac5b78029179a16245e08163199100a60658b6f0a561cc417582c1183633e406680290b3a2be46438b4103fd07de6ab81f714ae350c3a241ff8b3a1cf2014c13307a603345ca8cb9146a2fd41e5877b0ece016c0148c87018e023400783f90e6a17641bc402997ea02ac3b3877b0eba14ac25c88f50052137439a8afd043628e46ab8905100a22540ff826887f328d405587670ef61d7425c8015190e031c046800f17f61c4451c8627121e1af44828805112a0a240ffca5707f1033605587670ef21dec3ae852b097216840b18cc9019a179c26e806b0e6a0dfc5638a3911da07de44a889b100a1e8c32582a303a725cc4a18991176a263a099c52b19e633fc5f240cb98361de43bd876719f214ac25c868b0d2a1c9c33f80cb0266030c5a589b117ca125446381971806179c45e837b03ee0af2099c65d0ef61d9c3ae852b097204cc3cc8be915f22f94051809f0156016c1e688f503fe074c51c41ff97221d4a0e9c9051aae201c4028a77112a09a42d08b9507ca18fc0e9874482671d9c3bc877b0eba14ac25c813309ee13cc05580bd018216840ff8a3904d2225440289048c9726044e3864b133124160a489cf13122c844d0464b869e2c820ffc1ff056b00b40cb41ff80aa24142f3849100e607fa099c0590ece19743bc877b0eba14ac25c83e518aa16fc62e81970266192c15a8a388c972bf45ec83c111e90ad66ab864b0e861d1415a89c70b4a2712325c89510c618fc51542b5869e268210dc291043504ce02c85bf17d214ac62a83e50ece19743bd875d0972140c0ff8d57056a00641ef8495151602ac32589a7139a04cc4e5464b8c96225440288630c7e074c4c28b211339192e3a18a9b07f10ad655d88f483ff12e45b58afd11e9032e33f86950a56032c67941338ad61fb2065c6950cfe2f943458cff0192032c5ca85bf00ae166c0148af8819712e4295868b0d2a2f6c5d1867f17ca33fc0658c1b0e4e1de43bd87670eba33e42d0864b0bce01ac0ff84dd0b360f7462d8a4f15ba28e44e789570266))))) (q (q (q (ReplayFast.packedGroup 6 0x1a0c084833f070e091430c84b5161107ce30a8a9483db08441f64031884a00c20eac5a106c1071e43886ba806327d401889f30cee1ddc61e87e7038e0bbc0da83e30c2a18cc31a81d50f4a098413f83a70d3606a439f8657003211d421183da83ab185433b86350eee06d417784ad152227e436d869b0da9071e4fa803113e6071c61e84fd0fce19dc0ea8a910ea60f8c30a863503da2e3c0f984eb07ca00420f6c6150cee18d431987530eee27e454887e705ea1b540eb8b4703520edc122824119c21cfc21d870883ab00c44f989f50fce30f43bb867707c618543d282610c6a09040fc8078838f30f43bb86770d9a1cdc07083e30c2a1e9452c873904c210aa0a6c5cf104901c630a86330e5a0bd45b983ff168e101c1d2403193ea00c44f9404b8ece1d643ab826f0932178a018c777006230fc1f14031853614bc4f5879313d200c402989f70b4a14d44a589ef09fa01c444c885f009627044278177123617d2038c2fd13ee27c4585884f00972e341f14031853600c44b289ef03fa275433382fd13e2264c0258ad300a627da025c03112ca0a6c29a894b13260b444f781d503fa275401f852f13d6199c27e890310d621b4109804b1016331c0f681eb14de0a94127823306820534038834315b226ac4fb81c70d021d6214dc1fd13aa00c44b2879313d227bc4f383ef0536264c3f78cbb129621ac2a2881885370bf44f8879313d213f44f3803112ca27bc0fe89d50cce0fbc30489f70536152c253891c853730542c680130ba21e6a0fec4fd00621e4c4f489ef05fa27c42a185470a621a3c4f5804513ce168c0fe81b507c60a6c4fb87f104ca1e6c3f9883b027e18642cf88f1095610da14dc9eb129627040bb87410ec60a6c456849d135619ec5d641fd929610344b2403187c627cc018877715e100c64f982ef0a0227cc3bb87bd067a264c345879313d227040188543095e081438481fd00ed00c64a589e70eee27ac27f85a3152e176c4fb89ab00621fc2280c50113e51ee63bd87b88b2b169414d450193de27542ca899312f6252c163850113ce1a2c3c989e905fa27c4464892912061ddc54882ef00a630b44f5884f138227dc33984fd0b4a05dc5b3834f03a60a6c0df8697015e127c250832f06621f42280c9d509ca0fbc28089f30eee0bbc61684eb140e152a2cac8b313e510360ea899305a2264c4a589e7081a20f460f42fd8b2a0bf41f1832d8c2e1ce439b813f00b609141968bc89073185c35a88b7114233b4070873c8b2b0f8c2ca82fd10571cdc54684750035165634582fd0b2920962e8801290331ebc00689ea902b302c3a1481383ea21d442448018f6e204a3fbc29300c11fa600c8621162d1f96655873c8fc3167426e47d58c2e18cc31a88b7114201b603684930d611b565aa8ccb0cad193600c80150fc2193431a46d38da61b5400947ab8ef21f923d4c4c5197907de03481f68f4f29e444547838e161bd635884930d69131626284c300c117ce1b48c368ab333b43bb80da8a93102c3018b948a330bc4557437d80d201ac1be437f918211b43e58bda869b23ec4fb86950a7a1cac3bb8a3885fb1ddc4f940e180621ddc0708988820f0c8c18e815d06fd03860188777014d00c6070851901c21ff42bc8a590dea35d417e8691171e07940838c1d0a9226a43fe88e509fe15e438e894112fe24ac0598c1f02ee263441f884704a62b8c40787bb10ba152c07285f3082a0d3401889870f5220e42ab845f0886128a1a6c6d10e721c042558cec820f22cc6ba40e18ffa15e452c86f51aea0bf43488b8f03ca0bec4bd89c113d2264c45989e7058627ac494890309fe252c480882b02ee20fc42382530e56203c3dd880b10ba152c07080e50faa0d345f985f3082a026401887a715e61ec4083847b0ab10bf63488b8f1822014c39584fd05fa27044f589e91326252c42789f7127a31e217ec6910e5613f40298c11171e14642a48c1d05fa1c7449342fd92260bf444c885f0bea05dc4cf46f58ffa1bd44f589e90b4a168c4fb89e700a627ca37ac5a10dea1d543ac826d06e2004c53e838c8deb23ec3fe86f50b4a146237ac71d12fd028605080608cab31b453980608b23343c0338b188b0712fc25e80610e160f5c2c1443589ee10d427941fb8b2234320f8c1fb03e10d761ae831c80c7348c32d80630841131e32a8b550de9019626484c700c1018e0b28ae880c3018403280630025153627184e109721532086c10d0ae91d4e2a28a928db31b6c36c80128ae7186c2b989068df7005c694469b830e076a14fcc43154e311a0bfc5b3053e310a021c0431692030c420815902fd00ee66f803b03a2292454281610576102462846818bbe177400942598e8609643a346378d1a291a308c779189918262d98d6c8b871c6c4b945b58ee21caa2cac6170e6e18cc2c2c475070d15ee1ba80128ad71c6c50544a98ef21cdc2cb85850e721664121823f077e164c21d8709094f1a0c1f1443b8ef21bec5cc43bf8d661ac438383c3094e1162153c5d50eae12643ac41f780d60dfa0efc50b119905ae29584030cfa24cc4848b86804f2c5c1df86568037185c5df40118cea0042009c00f0ad5004630a8656801f00440078013004e006a0a8c10302d60d1c2da80b119d6054201ecc470b662cba013c0130022003c01385950c6d009e0098011001e) (q (ReplayFast.packedGroup 6 0xabe02989ce855b014c518429380a6325c2c484bb0526150415684da8527014c4c4827f0ef212ec1ce895705aa14ac14982ae85ab162425d8692855f28e43ae852b14062d345de80610c322b744d080b303a50a4e2c4801505250ab61ec8cee852712ec1ce811b052629cc48f84b10bd232c4115427f8fbe1ff2139c371002509be671873681170a2c1b685c90eae126413786f319a2099c5fb83250672022c08f426580a628643d589a084b729644dc424f8e1e1c2c3ee41f983f2251c16a894083f307e416d82d712c507e64bb82df12b9078637386e90025057e25c803082a302a43cb802502a223ac29584b9009a062c65f8b1f179a1f520a8c6170c6600941e883cf077220e2099c8e5113e25da058c5a5161502a6014803080ff110c67440538eee014c037c7bf0061014e1ea877700a601bc5bd83f901521a3c33b81f9162a14ac25c872f19e62f9415783e280f31c6c4c0406f80a60fe41d380a90d1e19dc348865d0eee01bc3668737072e27ac28989d513d227bc4f385a307de21a435e824f00b22a34239870700f2096c13286b30ce501be0fc82fd00620e9c0fc83ff015219dc0fc8b3103f202a4348867702660cf43bb8053149a1a3c32e83ef03c2163439c832704fe0ab40ed84790dba29f43ab85a106820cb42f6883f1086211c40784cd14ee1eec3d1806f02be01fc4c1896b1392284c01f82db02a205dc5d5841d0722128413982750f0901fe1f786430e36257445a8977130200fc16f81770792039c072807f01610cb6287815e855b163413f83ef052a0dd435e8c410b4221a4602850712a109fe60a857b055907860fc80a90d2204cc19e877700a629341d3868f0a0616c40f085070a1e25420f0cc7504a6225413f81e106590efe1f78790826702a434781f907b5014e054868f03f20f6c099840701521a440fc83bf072e100c029896b1366266c4e487c513f9014e099840703f20efc02985a108060e9c19e83eb0cbe1af457285030b660ffa1f5c1f9074e21b440583ff0266101c054869100a619dc1cb87770b460faa203c3f903f22c52099c13300621ddc4af4403815219dc0fc8b30877f04cc25c83be87ab0e5c0184133880e02a433b89d70062101c2e180a9080e1a4420180a90d1e101c1ea80a90d1e19dc0fc8133081a25043f7897c881b1c6c203c3f901521a3c33b869103f225ac4ee8a1f13da266c4a981330fde27f21fcc4cb00610f8e39c87110212316a058c0b100650efe2a080a903f21ddc39780530b422a2c54e80e909ba137c2cd85be80a70e9c05486770d2219740fc877707c6014c1fc898312d6266c4e48a0b143e289c0dc86e3069e2dc451088050e6e225439c8c790e96284c35e85990b2e08fc12183be87f302a433b89d707c6014c1fc871b01521a444c6895d12e625dc1a78b3f14dd0fe6054867707c6014c1d386910cba201c4028a77112a1c6c4c6897f12e625dc6d18c7911c212a44c043e381521a3c0fc83db00620e5c05486770d2207e41f1896b136627f44cd89c90f8a287a1f1c3e3015219dc0fc8b310b861ddc05486910cee00c41cb83f907de32ec201c71b12b90ffe2b5897e87f321b4405886b0f5e32341f5c5b111e50f8e38d897c87b727741eac71b12f10e9e05486770eee1f7c3c943978eee156439c434d937a256c64f89d284ff244438d895d124223dc45a897f12fa26044ba8977124e25044bc8d9b04fe00fc3358895112622641398275105e094c407885f07d616f45d58b430fa10cf6680897c865b284c4fe89c90ec6094204ac09500c1044e08989a485fb17944ba42ad91b6053462042958eae05943aa41db8026178c36f8a82818b05943ab4039818a00e208bc593006103864b9871b133502a605487770e6e1ce409f872d0e560384160805b0f6633b412187090e06123430286bd125e151c29e8427049e1e4c5ac86db0cae045c0ed871117c612dc3fc82f483b70ab40c88294822f06c41ce80151772132408b81db050a16841a6874b112a226c40287a30542044a054c7770e6e1ce409f870b0e56038402d8ced04861c24381848d0c0a24bc29e80a9084e093c3c98b590db21b6c6528ba5022d03863bb872d027e016443b85970b3611cc1d38bad01c20cfa0fcc7770d060bf439687370e7204fc12183a700b611d42398b0903f22eb2195c5850e6d0bf634187770e121cac39b87390c0a21dc09f892f00b610bc1228b0885df14c433e840308a2126421a429b947226e45068a030b662f12140c3f90ca509fe1a483fd16560e5a130c32b178908ce4be89170b520e744c642058ef223a20fec82b065907c63b38b7e80ef302c2ad403180621c744c483e300621c5438e898b00ee07f43bb8b7e80ef00c438a871d1316163c341877704660cf40f8826104fe0f541278205095e2c1403b427f8eee1a0c58481a70e560bbc39b87390a86038409f833e84c300c438a871d13161ddc11981f1067a1a0c022807704c22c24319861b16b901de341877716ea12bc2a1807684c308cc1ea80310e3a1c544c587770b1e093e39b8b350e7107c6341861516c62bac28e89f9085e108c3d287010cae07c4120864d035108ce018871d0e2a262c0fec6830eee1cdc39c81fd0f660cec23a8473161218cc14082138c3606a20fec7770e721cdc34181fd0d9a0cdc67680e1176d07f63bb8737027e) (ReplayFast.packedGroup 6 0x1d9c3ab4171823e1c42063c2df02e10216099808480e30a64063406380c601c2045c39d01150e461ce88ce871f043c4db42618ec60982025c05300950dfe08789ac83ff0a640ff40d1898603421bec76307f90dd6146851a869b04545f7432d898a317a16dc06519590b4625d832c858b0e7425942c3851617ca14dc6e110ad0a3e25e8400823f12f4147410f851a047a030c10f00c1042e0858060822b045403040c98192018204fc09f00c1046e08d806081230244030408981120182046c08d00c10a3e25f8060810f021c030411f851e018203ec07d00c1005e00b811e802b005408f40cf802a033a149c0cb009909e669e89b884cb00b44ab420585b625ca068c90b09e5023e04780d083e3234c4a3896305a226420f6c5b3132a0d3c4e141c597722ebc030411182220182065c2910fed02f639e863b064e2a02016c02d006101c606182ed008e09e2016c265017a28340168541017a283425d832d073a09940f88071179a00742c4809f11960dfa05ec9890196268416289cf05860994038854103e202f40f68a190b6a28e41498a030b660a6c0e2820512d90a6e2a0875d0e550a4e5a7875d052507b605e89890196268416289cf058615040f889e100e228ac0f6800d14062dbc5a7834d12d907b6129889518f231fc51c40bd93120dd40f6837d147219742a782c5139e09944c480cb134215040f889e100e228ac4b6869907b20f44315838f14320a6c518839110121ebc0068a03097202f447a8c8f119e06544d786b0872328ac0dc82c313c20a940558be51406141c2d183be871f1dc42d8429b8ece28ac4d0896d0372273c16189e1126e2454471829b04de1ce44018807100a26e419387d914ee207c47f8b6d136a0ddc1818641142e0fa424081050422294a0f6c65d058a273c06589a1131201c451581f113c224dc48a88e30eba30844b68699053609bc53287391006201c4dc8a31064e1f6453b88ff06ee0c0c65d8a17020604140f6437d858a273c1328989019626842a081f100e20df43ae8c0f0cba28ac4b686990dc62994518437d939e26843a0898905860a4c50185b3038a25b41bac68b05510a4e3a084b917ca02ac14985a10b4a13cc50c80df09121de45f5432d8146162c26e42c585e2150455742658a8214642a08197141a262406589a104ca25b41628071065a1cbc1a6c75d0ef21d9c50c8a390b4a0712196c26512da262406589a10a8207c44f0807114560a6c4038a7719760f946628a0309722e4c07484f68537273c4d0896d145606e43a88b71199e0a263b3826e84cb262463182a8819709942a0829b140612e44638a4d05122d24176873103e20cb460188bd0196011a196c54105da2aba14dc54105da2abc63481f100e2099462e854105da1cc432e8a4d0f56273c51c8a2b09ca1d744f08a19169a141c0cb8a0d001a0b4c6b782530692232c44a89b915ba2b9c25e806084cb01c42a082ed0e62325c0168a0d0c5618c451581f1065a280c526875d053227843bd82650ece273c0068253112a0a6c1458cf10e210cb60618be4851312e46928b48817b02f45f28c5c83e303e41788547155d03e64c480f91406151c6ba871b14461a241eb863318ba15ca0e2ca39145626840a4828910fe29ba01bc4b901860bb41458a4b006e10b44b440f99312139415489cf0a8e01c4515868916fe236445581f10c1e1d744b689a1029228e45a681b916a21d1a038c98900e21dec38d8a23006219c44e7834d147207142a08aad05da268407c860f143103e655682c1140603e40d88c3b15b103e630a8671148e1b5201bc2b901f203dc01b80a302f901c619681c506ea01c464b437592be00c21a6c34d038a1d9c64b8671123a01c21a6c773006101c64398ad70ce218545bf854100e22ccc36a432d949a00c20e2c1c505fb19c464b41c582be013c0e2853518fd013e33e8b79009e02f468541c58a6a14644c48535038a2ab415441c59312071430a82a8838b018c4c4815f0a6a071443982a8838b262439381c5141a1c6c51182f382a200720e2c989139e0aa451c854f0eba26844c482c31aea15243bc81511432169463c8293112a02ac40284f515b2179c0d88067098d018e17680c300c61c3c1c784c480c70bb429a8b491496102c179816500c61c340e242f38dde0bca031c5351496102c5a48165038a2a14146828f00c50bce69184f10f3d0bbe0ba85f8835b19fc17581ac826704cc4a1897305ae264216dc977069e263216ac54105e630c2027c2ef009d06b65f887b5048206b2149ca391342074c4c4420989ea300c07941c385d630c20c8c1c313a5007600e803080eb102403a401d8b121cf400e81970a820a4c61287df0ef6162425d8381173a32dc084891f0df9024e09d86fe803b064414987df0ef21dec3ae858900a60e743c48d45179a2be407e85410e4a1ca429e80dd0082024c1ec801d17a204c44c4833f0f96091412181a50e1a082412a8a3909da355c4ef409385261e245e6853d0b12351425d8bdb1742024c2c484bb05261e245e6853d17b615bc3ef877915f22e842f1877b073a0df42d08d450a820374394872501fa1d7426580530c061c3415c873d064e0e7427e82d5069a1b2a16ac86111261f644dc8a7b134106463ef877b055d00762c484bb07a20f6430a8b170f961c440c8811100390a4e2c4873b0526))) (q (ReplayFast.packedGroup 6 0xda41b58747002622640ce885f0e6217d4158850b0cb2102c501405f80ba099400e8a0d0046355c20c89cf1aea32a450c8989015e26e42d28177014e1af403a8a030a1617d442e885b04a6203c02f4075851601d429584b91ac203241a683ff09ed017e1458a030b4e2af4055855b07ca1e7c07e840d04550176132801d141a008c6ab8419139e35d46548a19131202bc4dc82d70b4a05dc053829914621b14363893711c6245431e85790afe15f40da814d02c21d1c41b878f00be0d0419787e3164a25b413a819f1152207c410805d0ff6094c42f8297012e2be4501850b157a311c2fc80d90946105c0c241b59aae008c6ba8ca914320994016819d038601140da85210a1627840b58a02836b355c0ce81c312da00b4022889504a61f240118d751952286400e8a0d0afa15fc2bc898904ca10644e78177036a280c0b58af90e4227820dac01d141a28c436286c704ca24dc47189151aae1af455e85bd07ca1ec43a7878f0d72288a0cec89504a6262400e8a0d1aae35d435e84fd0a56280c55e83e50e9e0aa2057c85506f9029e3a080230eba06d44c4894d1952029a011c02305fa355a011ca39022e1af40118219072e0d0418040ad84ca283450c829d1405008e10c86bd14720e5c5728767022e19740118681079e09241b289cf06ae02a434489e106a224544718937005a09944b68a19134207c401f852102ee10a44da81b9100e202455887cd03d6039405780ad07da06744c4435186a228aa1abc02d14721af41cb8ae50d020d943b3821906ae1a5429882f50e5d0d5e1a880a90d310d4635e8a3915ca0d4434089250ece177433f8219052a00b41c682f513e60e9c397435184321af451c83970682045c180c01d053f09945068a191406262414ec9a115da307a079c541026a027c079421994721d9c10c825795e2325a10cc6bd072e0db41e78ae50ece1c6434083630682168408b801d0cba30ac10c825713122454471893704ca28c44f08a2b12da283450c89cf14060e7c662803f0a1e0034139c843108e094c26687a3167610742f78bb284af19c451142198d12288a0ffc28b0e6612ec56e8baf0caa046c1618575123e004c218821883bf077c2ec85710aea124400941df823229d20a6c1610f6230a42db41298e2e25da052c3d70d1214f421e843909120292011c7550eae0dbc340400392ba11e44c58003130a19944bb89730062008c4c68129111621b453b880b110610a44ba826f0eba1dac3278d66825325744c589850cca25044bb86bd13121da43f887db0af226046198360804700c4011897f08f2262c4a089730252031e4c48ab51301008e0018479131625cc4bb8b3f12ba0e74005898d0902238435e8bbb1b21000e011800308f2262c4a0897712e6031c4be851101661fac4ba814d131a08143b0829e829b077c4c0876b086e1bac376814d04e5077e4be89770eca08cc0ef81ef8af2051e3f88988818f2624011800308f2262c4a0897312ee2cfc4ae80c7131a120409489730d7a26046c8877d1966219c0d881ff12e904a64bb876112ba148c38a8c7912f6225457b80e78cd2359a063cabf0dae1da414e81790bbe10846598c848047000c23c898b128225dc4b9802312fa031c3b289891302172c3b0898c818f25cc4a084791316202c4438977167e25743898715130625ec33488b912e1008e40487af164e16842d9898d157e2622001c479131625044b98977167e25744bf839d131a1d84001851105462604011880b110e1c4c38a8a69130625ec29b8978804725cc4a0839d131a1bc44bb400392fa11e44c5895d12e625dc59f897f073a263424086bd040a25041a884fd00061874583802312f22e144c440238d7a1d8449088b511ee00fc33688b9110621ec4438ab1099a297c3d18ad904ae0d5c0f781b10cb60f94204841d0836032c23f846312ea294418080c6800713f44be86bd131625fc1ce898d0ec218f44b98b3f12ba248445a88f7130e1b1c362848312f200fc33688b9110621ec4428887156213341af87cd0f461d1c0f781471852000c011882902ee0ed40738395094204a2241c48313150d464bf897d08f2262c4ae897312ee2cfc1ce898d09021af4102894106a225e4241cb9b1b210d464bb897f12fa13041ce898d0ec2248447b803f0cda22e4292887b110a0d7c3e68483130e1b1c36287470b42051c27a83510045120e52f835f12ee0e744c687610c7a248447b869f04ae0d5c241448192821d04102897712e61d845c189850e8a22544028af70e2a25ec6668a71015625f43608d3312f111e6029898888eb0e64645832c88e733243c383dd09bd114609d8320887709b44b041178ee2045c39b44378eae1d541b7814c885f2b14018442d9062280a215c61d05162b7460b811f15be089c24785690026352c3cf427384e61d62213c69d04110d4e1a985ae884b14ac1768cf2881b07645e58b9e880f1b642108658880710240874017802e056c00a40179a82056c00b44018be217d423387d282c316e41a98746819f058406743ff94520afa1fec541073105460a886d480c714d403143eb8d12291a1f4ccf307a2084e0648be4814b0f5c0528a470c76016410943e399462e521edc5410e610f563ed803080870ba42998042879f014c4dc43c99316268c0e989d0821700e40858094874f311429585e2872f) (q (ReplayFast.packedGroup 6 0x1e6412287750c7618e432e8619028e137c5c98529128225e40cb836106820d242d087591319051e2bc84d71aee027c27a81d512810506049863881b7036c01840e78e2e262401887c10e2e36440c685a30282094c57b816f131a1d7c21f803109ce0f9453082b10e7a1e640a38985191a25e4342836301ce25720a3c71700622d8c0a381a70cd22572158c717131a1d7c0c685a31b2210fc01882b102c20f6423b85ab095610844c24161864e1c5c4bb898d116a36440c6854f19da25d46cf834911261f6440783050606154c10583db130e185c0b042b1864e25dc4c688b5006215e42cd873519da29944ba8d9f130e0d2444982598fb2203c0bac3db060505be38b803113121fcc3f88799048a2d8c4c28c8d17ce25e20a3c71f1ace1c8c5248cc282830504094871706ae26220a0c147031a05042bc8765070622542d18d910e2e10fc01882230fe2367c4c68ced0e8616ac35e8a670f0105a61eb86170c6e006a0a3cb1302831d9442e818d0b46364438b843f0bea17c40bb845f08f625043b2885d0b4617c424e85f502ea21342ad80fd02de1c5c0a0816900621e641c18895028e26346cd8ced07b22cda0a3c0310f32051a0b4c327116a08bc19b823f07e225d42058345082e261c30b86b482831c5c42e87650bea05a445a85f1093a05d40b788950062050411783f1081609644c687f3131105063cc814100b6071e1ec84768283028c0a0405180a2071a155c3030aa60f6a0cbc17705c62b8445c418d8e2e10fc0c68d91006212ec2c4857501fa15bc2d08ba10e6e0aac1ec8477184a065c692848b173a14b42f142ab873a263401885890e6e1d745e8832719ee33b44bb8d9b12ea0d245af418d8e2e25fa0c1c68d06c6160c64a41638516058c009410d821a12ec2c4844b1741058e1b5822a821b04640c68183019612ec0b28163086604345d041838976032c034857702ca046419281830699043608c831f17f6113c0e0810d00b506362c487c282f728ec4c589a312b2355c1aa82c6829f0ac44c5803102f6053a032c065023615d20bdc2ab066a27440bd873519da066c3ae839d14760f642d58c250c662b445168619031a28cc35f811b013e1f0c4ac85a105ae0d6a158c17b0e6a2bec30b86150c32186c005811b056218ea0a7c39d006210c425d858902f6356c19c8ced066e07ec1ec86010a76053a218cbd10061108e50d8a051896168c1ce8a0e854727241518a12884332344bc441d866231f20feca3d0d1607f2200c40d07d50bc60298a22838b07141784295852a0714200407f838a0a5403f43ed852a07141f64007852a07140034035838a00d220dc295038a282220cc295038a30a20a5c295038a052a20bc1c5052a2cea206c2950f19102e14a81c514a10ffe0e282950f6101460e2805087e307143d643eb838a1e3a019c1c500650f6e14a81c50f8d0ed60e28a54875b0a8c4a043a78cce07d215bcadf08de09d2067c2bb019e0ada1c6c05313410dd602b816086db005c27b436585d20dd214ac8f7052a1c5c48c43639512069c3cc429580a62452119c61b0c320a520a6c2331301041e0338069029a041a1abc77f00dd0b1e1638aee804f1c2c01343518b062e2a0accb4b006104d625c8541169622f40ac8134865732bc01842fd8ece0caa0f8c3cb09b5071649082fd00a624da0c8c3ad002d054630e81f080db009430e806d11420544531819100610546012861d00da22843588a630dca05440c3869b00ca07120a8c61d0c66195c211815085fb1c5c49d42f19232239c52942df87a2134409942db8416063c5508302838b185c0e242c587960e6426f42b180ca0b6c5b08574855719bc005429d84de00c2086c065027e04ec086845701290a5604f84de84eb0064312816084e7091409d805a82a7024c39e41138c2e2bec0a98113032312ec388818b01122f32099c10f0e21044e29587df0c2e0fac2a08041058a2bec45b844f08aa054c25d84cb073a1ca439285890b8a1c443e5873d0b4212c4087818b0092015435881a90d7a16440d8811307e2064450e411382660a143a4889b15de1e8c0894269822202846a28c2483bf019408d85750c5a077a0f6c7430e8a07b4134406d8c2e0094450863300da1ad212dc6890c2109262ce8799066e0a2c10f88df029a20b419187830c4a021c26f421981961c420f8c6cf0d6107ae1e88292838712f426e84db01460aaa0dac053129903960bb82df01c9067e25c852b172a13dc0b18472833b014c51c4185813e137200ac15d0029058635886b5092611620a6c31d06d60da400940d98d120f5c1d780ed172501e603c8a1280bf0bb41ed405d85e20f6a011c0231462017451c86bd00bd029e05580fd0129017e3b3872b09fa0e5c1a08ae50b421cb414a811714320e745068265126e238c48a898900be280c2f180ad092a0d8c1b682b105d6273c1e7865912da0ca45158d750a7a278466288fd001a00fc139405f8ece2d3c6ba405d8046099400e8a0d00ba268402f80a7140602cc2d984e9108e202c1c689f31952286415189cf094a0b0458d825a814f35d4011805d005a01d65a783af00521dec17a405f84ca00b46ab802309fa183c50c85170a42142c4f989e1140600a4022816a80bb007450682651aae008c35e80a70832273c6ba8ca9143205dc2d28989015e26e402e805f0682) (ReplayFast.packedGroup 6 0xf441eb88e7087e066c39b82290eba28cc02c8441017a0c0c40887d90ff6201440e829716420d9c1ca80d7036225642968b16814f002445d803107ae278c1e883d9078e01b44e886151316007c3cc859309a6135450d8711192234ec31a8387034a26ec4d181a70eba02341a1896f05ee0a0402380f707ca256446b8bb318262e9a036c00900621f0451b4059946616741d9844504d2283a00fc01f05621974004803100b228dc39c8737156a166c3cc824504862a244974059803e002451b8009003e0ac406d86171466029c4dd803100b2164c50d8589141e1cd4036898a81b7002400f80a7137600c402c859314361624507873513160ac432e843f0c6a22dc5198a3700db1f043f989d114760ca403640a78062197415880590f32069408f8009003e1cd43ae843f126228cc1d680310b26286c32e8799034a162450785790c32185451680a7151218ec4f184d5146e1f043f98a3b0b4a02c444a8253191a28146a380ab01920f22053c615145a18643868031023e286c31781a7047a25bc1918667010e278c51b84df0a5214fc3e084fd140a108c4ac89d1014e223a02cc75d0012007c4c582b10cba10fc01880590e7a0c9c6768335029e0f640e389d1141e18cc31d849d0e16186430d819b09c2136c04b809f09fa181c4ac8a1b05ae05dc14b87ff10be17e42a885fa80b30ac432e843f00b2185c45b802480b3002400f89bb0eba262c158843f006228cc39e80db0e1618545168059141e0e742ba8381147603f461186bf07b2277c3d989d080b3002400f82b101b6185451686190c3601f4385803114661cf44dd875d11ce197421f844508860974270863b09b6027c6bb82730126091427e8959038e01643b6877f074206a424e8a1b14760b942ca89a302f605b41da425d8012007c158803114661cf419383d90f66274451b87f10efa28ec0368a1a81b700c4004801f14661cf419382b10cba18cc1ec87cb0f6604c46a28a0f01b6286c3be8a3681b7002400f89d100da319451d40bd841a084406d406d8012007c4dd88e706920df42d288930fb2203c1558d96803f0ac432e803100da007c29e858306c62e2a059c61510460974637401f803e0f3c018865d19520ac403687b906d606d40ce835518c600a4029843f062224445e288951136094c3d189e506e600c41fb84fd016628ac30a82df16ad02ce2f68a02803f00c432e8ca9056201b43dc836b036a06741aa8c63008200a4029843f062224441c1802301661d0c58782eb07ee22546378d0f0ff6094c4c481c91456047c1b0873d19da0f642708097017a0b5c4a88949003e00344a740b3887e0ac418880b2842f353c10b43ad806218cc38883d101950e0e01886170c662b7c1e8811f04310c4601884bb0b1200745d08575009a0c4439e40b38062197465482b100da1ee41b581b5033a318c0148911075a22541c1880501650e0e158806d06d60674018802918c60d541c18148875b1ee40298860870700c415880530cba32a401487b9015905264b983ad12f902ce4a889fb133202cc32540ad829202b21b9c35b079d0dae158806d0cba1d9c63f80310e6e0d863cc84d516010d6e4c488ff01590d563dc82ae80db00c432e8053056201b43bd82ff0e5623f430a863307b2135468c406d80621974654805305620b1c02280a511fa28644c4861500da008c00e89cf06aa31c41d787310eba1d9c0ce89110c661d0c268889b0f4632441abc3cf176a255a1aac053006232a402280a505ea0c7e0ca8615006218cc1e88d3a858f014c01640ed8062150402983d7014a03b427184df0f321dd408f40d981b20292158c00911760a6e1788053185507ee2cd83d3088d075650d85a10b4a205c50741cb92da19845154195823e12e40eb8026814f217442d8253101e13a4053855a82c3058408f418d81da01120b7cc7910fe2b620b0c1cb0fd1051e1b9857a81cf040403f40db87b20f4402d807d02461002063c617116e18e202cc03107b211dc303803107b2016402b81fb0077138c645811e801300c438b80c71b221c5c21f85eb0012142428f8979006233d427e871707ae2e2c26f87990eea193c4be80db013d00266c887170e3e10fc01880e719ea25f4004803b07ae14a45ea8aab09be1e643ba80db013e02246bb89890efe1a141b1800305f2095206dc3fb14c100ee0048717031a00ec2d280db1319037e01886171ac61abc35a829b009a1b9c02481950e7a1e6411e8b6507a2037c26a808d09ed00ee38b843f1b22039c4bc80090eba25f40a389870c2e1abc35e89890ed21dfc01d86cf131a26143a186631545051e38b80e7001225f40188cf50bd6051c0b0877f1311058638b898d12f21d746c8871f00621e2c01d816f130a18540b0866f0c662574534887b06be32446cd41619b2200c42d58b630c2a1a1c31981a707a21e640b0873c82df198c5518b0a80771c5c4bb871f00620b041718cc305c200ec4a080c311621a1c2968b4b1a8e125456a41478e2e002406dc7691311002639c871701ce36444be803119ea17ac06d83d90f6625dc3b287370e2e00c400489751b220f643d983d107ae0c9c53289870af21e641218147070e1974099871712ee22d40c68973147e0d0c391887d15ee1f6420b85550609051e315892f1311036e19387170062036c3d98ced12ee25d43b287370af2)))) (q (q (ReplayFast.packedGroup 6 0x2402980271456009c0048767065600c417f87390e6e1e641228053001614ac0258be51a8e18e2025c0310012012c306852b05fe009c21f84f114c201f40168c2c80fb12e4212822d0425012e1f18a8a8017002c004803380a6280a005c027001210fc18881170ece0cac01882ff14ca09bc1e78739064e15e41568799045e014c01184e500960d0400589d912f223144df85a3082e218c05e855b10020dda005c01f03ea21943ec86a30605002600480330016026a037c3d919d9002e0048a370012002c507807f14661104222803300620cac4e88799045e15e403e88650fb2239c3b4873904de0c9c03789ba80ff002401988bb00623194532407d8066002445d800b141e009c51688e7003e10fc0188083137601f40638799045e02f403f40c7801200cc04dc7f1146d020e004803100663194137407d80660024632807c80ff28cc30b80c702d21abc26989e30d7a037c564407d801226ec019898b1176002c5078027145a00c45328a330656274403f807d1236156a03ec03300621f6c2d08009131626ec019832b13a20ca403e8027145a007c0188a1b0846335425c875506821af46cb863f0fb20f9440e84f3164603a203fc8510f9e213422184450012239c00f843f00620ca41bb830706820d1c1a183450422083435289a300fe071431f86410136020c1f281b10156298408782be80fb00cc004898b1176002c5078027145a239c018875d04de29944dd8a33088a110c39c832b0e6e0c9c4e885790f3208bc03e8865017a035c2ad88510f9e0c1c1828211041e0d1c1c581c500fe026c09540d780fa219401880330fb60cac28280090eba009c516801f0b42108c66a8a7d09721d5421d86bd154a13ea05ec441088a007c081841b020201fc36181ba80fb00c43ae800911761cdc3cc822f0af200cc19589d10e720c9c0058a0f14ca28cc220844504de26ec47387d900df01bc1818307068e0d14073406f901e1f6410883db0836223466a403380661d74018873700de164c1c44033801228ec45d800b141e009c516801f087e00c405e803313c603ac4098a05097201f406b8a77112e1d0c07781d481af00c425c800912de22ec0138a2d003e10fc445863f0c82268c1f281b114c222c4116810f0192095415f839b05f101f60188009004e28b401989e31476007c0058a0f087e22ec05e896f01d6204c50284b913161cf42c98a1b01ae16943e0874313a20b7444a809110c6268c31f864107ca06c41168a61116203240878d1e8067002405e896f147622ec0058a0f004e28b421f803107ae006c51980e10e7a1afc2208443088a0024473801f087e00c42bc87990b2608bc3ba8a1b0b4a02c43ce8895112606cc431880f0c7e156c1f28a6100fa00cc20680ff07d5038605e8009117600c406b8a9f0d0a186c5ad8a88817b002445d843f006202f4070868d03062a2413981fb146d0386004803101c203be55a8a3681c310fc0048027145a22ec51d80eb017a0c9c0058a0f11ce00c450d85a50e86224c3ec880f01c215e42cd87350f6633b453289d1137628cc1a4817481c310fc0048027145a22ec51d80eb143602f439b80e10d0e28da070c01f0012009c516800b141e16943a1889510c619040d8803113c6204c50284b9117603844e887b307520eac1ec820709b61384077804081d71af435f8a6714650386004800b141e16944f1898b1176009c516801f087e00c44098743140a225444c84b910c6217c31f864107ca06c407080eb07b2071c26d849d09fa14b42fc817712b103ae01884b919da016c4dd813b015e2b04074c52d12b10386018824504860b34101804101d61b2206dc59b0f321cd44a240bd801228ec45d800b141e009c516801f006202f44f1873d0f32164c0d38a1b0b4a035c343827d0c6a0d840128a330d7e1e7440981b1140a08041018d4701d6010206bc009146d02f600488bb00621cf4053c68d06c502460dc816e80f312e45e7400b801222ec21f8031097616242ba8009004e002c516809109c20f6403c89bb00621f7c3ae898b01fa16241ce8a3b086233dc09889d10f96277c30b86bf1465024625d8589070201e60a78bd0804f002403c8027117619bc51b4079804e19c433b808c80bb0cf403c80e10ece1dec0ce805d0e360a8c4a9404f809e00c42a08be909ba1cf407484f70812027c1ee8d6105220422046c08d131101660d68aa90081009e02c80270535023638d82f0810b00b417a405d829225da013c0310c2a0ec41eb8027006218541d883d707a201b41ec80590e2202142a0805d14b61f2a02ec03107ae318c023854100ba0f4430a8ca90b3a1e6426c81a5011a0a04079820900d20e92042c0310c2a0ec41eb83d100da0164042879909aa1cac39886350ef6069c17a408580620ec41ec861500b21f2c042877b0f290216018861507620f5c1e8806d00b2021401482f5075d021621f80310c2a0ec41eb83d100da01646488ca9162e06c418880530e6e0bf43ae819d1222021202cc0091176185431980091176185401883d707b20f44036805909b21f92036c1951a75016600488bb006218541eb8059004f047c25c8b33004d016600480a7117600c430a871109ba229c00488bb0062324430a871107a210fc0488575141e18d400489a300da27444dd834313160ca41d188bb00620f6430a87cb00aa) (q (ReplayFast.packedGroup 6 0x136c6bb873d03ba20341938341061606c45618c27112a1af443180ed0c8226244e589ff165a255200dc42f002e00640138031023e06fc0678053033a0a2c0d5869900be07e401b88df0036057c3cc84dd09b6025c5ce8d7705861cf40ee832706820c2c5618c27112a1af43fd886301da262451181a112c6259c596893e806f00c41458171023e189c1dd8cf300f6136a013c031051605c408f80cf00a62aa429e81ab0336015400d862701f20b1401b807a80370cdc10f8247042e0a1a00cc0310516005c0b88615003201fc457853d0d12033200cc053051600c400b811f009a008c0b88615037e033c217819d003624442f0801904420bac5878c630d16225402088631a1e06c451581bb0c8d006e0318026803300c4145801702e2185408f804d085e244404d401780a610bc018828b0032039c0b6829b0c3629fc5e384b9030e006c024809b044e1e0c00b8ce6813710bc04d404985d6318c024409b80a623f404d8a18830f2aac338806c82db06fc029842f00620a2c0d881d70326063c0e48711178e061c0b681c700a635aa0e3c05303960bc20c3c0310516064c388818719e107160048556807f148401f4069815a00f45014017802e1bda033c06900ce058a00bc369002d00be19b802f18f5057e0af8add1722188c0648d7f06fd033e3bd80ce837f10bc3ae80cf036903e600c84bd02e20eec045c4db07fa138203dc01d085e022c48880530e3e06b4137875d0442224c407877b0bc20fcc14585790e6a16742cd80e7023e05c431383c1078606fc2ec8163093601ec29e80f9058906fe05680fd0ab5022e0298767011506ee1f28cc5172a280a0d9c3cf137506b60ce8a3a83371e640b5419185162b7453686210c3e0d340648d11057d063639e8189842a05ee10f879882931b443b481490ead05e631186ae81cf1674073416b823e07c40b540ad815a25fa0bac26d02ca126400940178516099c13582c3063a005c15f40ad815a1c5c507416f826e059a0b6c6b50d6220d42498b3882d7047c26d84dd07a6028402d40fb8b1203ec06581de81f7162407d4169851e137426d809f01460f6430d87ca81c314fc07040df8eba14141c4803101be1cdc0a7c14f13760e745078109143615e43cc8243048a05a40bc8cd5145a04b40b5858d1882334c5028cfb0012155c4268253191a2f9c4f1416b93a205e40b541698f320914121814f021205a40a3812d825a29f20b4c9bb13a217540b4801302ca2afc0b5ccfb17ce28b44d1892f05061974343870712de1af43d3870482d31b7c159870305061a1467d414f98ce1fc20a4c37106de004c36e8a7d09221acc185873882431b5c3378700820706fc1a582a08087010c1b284c481d30f641e883d709720e7430b871101d20e42062c76f054e03140ed410198ee1a0412f875681ff297434040f78dd61bb4683814700261e7c32884c51892100c27d40cf84fe0cd406740f382d624cc44e867d0bfd006e29e801a81cb1164359403f807e039200bc131002d03be2d485a3033a0e7405640ed93b632d450a40eb99fa1f0416440e999720f7c24b86ae81cf166c3cc858919da048410d40e187ae2a7c385823281bf1d7439c40d98e16137206bc71f0e2e22fa067c2e70b760d640c8827080fb2fa403e8af880b3093c639805880c722ac29a83f7008e04d403140cd97f2002a063c8a10cf102b60298a0c814b29940fe4083878a032a035c06b00ce178a03ec0cd17c9012614680ce80770f4437d40278a560fa2005c3d7087210f42448411148d0026004800b0535007e3b3829c80370f5c4578bc30d120fd427185830319002e004800b033a006c39c875d00a601f4013843f062200c456289110076088444a886300921cf40418731003e029c05280ed0089007e004819d004e2444110889510c6008c00f80c7013709944f085211add020e0048023004e1a24345896d140627841d38a2a80771ce43bd831100622b1402986170e7a079c35786b50f32125c10e8a61023e04cc0568988803701f4005843f00120c440188ac51222014c013801f003600ec04d80498062002429e84fd1222009c00f8d6e807700c429e84fd00a61c945328d6e80370c9c03e800b087e00241888031158a24440ce80830d1600ec30b8a6519fa358c00d86af0d6a1d7439383d90d7a082c024874319da05c444983cf0fb20b6c142830280770024041868900fa002c21f831100622b14488819d00a6009c00f8023131200ec2cd87b319da253413c88951136218c3d189cf018e02f601683568077014c3448031158a2624011819d180e253411088951136218c3d189cf018e00b4029803106ae33b419c83d90076136a041c00900fa002c21f831100622b14488819d00a6009c00f872b0eba1dec39a809b004602f411089890106225444d805f10c61e8c4e780c706ae33b41ec890d09b5031e6c189fa817b2f0c3858a4681070024395877b0eba002c0ce805300fa10fc1888031158a244443082c70105026e30b8d630d6a00941c181888107009c44a8253085901f600480530062009c03e802d00fe14ac25c8cf300ea362c5f28d05082501fe014805304b6029406c804480fb00c4014805300fa22bc12d8bf9014901f601884b9045a14ac55c8029008e012c3978779026a0fa2005c00900a6045c0058a18809701f41e884248017) (ReplayFast.packedGroup 6 0x6000805314b2273a000c0310e3e000414481ac801714f4344800a80030054007842f00020e341a78053060100560298c2b144600c400a861907a2007c31986830059007e2958015097200ea00ac4b9177a005200dc52b0972335a00ac4b9002a35dc29584df0d3a032c0008d8b00e9005629584b9002a2a2c27b849500fe0f7a00ac015001e10bc029801d0e7a1ce401180ad0af21d743b38a19033a16943a188930033203c0e24017808e055200ac03119da166c39b80190e4a005425c8be9003e06641e6832d0c922d4a00ac017006233b42cd873700a610bc00a4019802e00c4676859b0e6e0004029842f14b2006400ac02d0029006625c83af009e01d200bc03100de2d5a00ac00100b9003e0188001002a005c35e801b001e12ec056811f038203f4562826f19fa0a243ae819d178e2b7c0f6843f1752224a007c017002a006406582190d520c746338b91003200e400780870432036429e80410036005c08a81e10a72005406586a9063a000430e86d30526336c13787290e4a078c2b34019801e005446f862306361ad41dc801911f2107a00cc00f11be0c6c31186b5077210fc5c8801901fa2b1404580ad0036005c35e857904de0a243ae819d122220542ae400f802a005c02488df001e00f401384e1005e09ba013c3cd004e016a01ec015002e012400783990a8200f200cc01914c500f613781c3005f1cd43cc821f0641003e007813b027a1cf2007c015002e012400783b90d5623e4270400f8512006c0008015002e012431187e10a82023c29c8b910d6a006446f830f1ac6178439e84d50272020c0b38497001d006e00b8015000212e45c8801b005e0184024402f897214ac463805500ae188c1e583d107720edc0cf8d6309ee13cc16880a31a12034406084990bcd006e25c8b91002e005400d805b003e00bc01e80498196229410c403d8036016c1e6879917d100be04388df0c46113406940278e1a032c1dc8bd88037005425c852b066e087c18e83210e1a032c5ec8a63077a0db200bc5c1023e005c10f801b0e1a032c013852b0d5e293c22688c700b5009e00b801b01961c342e0821f149e29ac00b801b061e032c00a8001158a09bc0c4805d0a82070a00dc0150b8205c430e8001004e237c01c8017043e00bc0b5807d081e047c26e8d770142013426d8c5b08e2006c3568019044a2b141cb8cfd0bc2060424d8167001d00be2e088df004e00e4000811f009a14ac29c805d04dd009e0bd80168037005c10f87990626005a00cc225043e04342b685870026124448f806506361cca00bc0150b82005c00c88df010e0c9200cc019002e00542e0811f0e1a032c35b83b909b615041cc8b9d08a1006600a801b19da085200bc019002e006e23786b2802f005400c88f9002d00662e0811f09ba138429e81eb184d005e358801500b61c3458840158002005c18b831902ba237c00a811f0236021c0b8804d19fa006400d82890b3607dc072401b81b2138429e8c26802b005c18b88df06322e4431284bb06ea005200bc3410002005c0138b910c4a089c25c802f04ea2b7c2e08c9d0f0611ac11b801302ae006c029829e805f089c15b4027802e000408f8cfd004e237c3118315007a14ac1bd80190d6e0ee41de845317d2231c26f8b9509ee11d401785e70bfa368201ec02711be0c54184862319fa005c056834100a62b14144894d122206743a38893101e1cf42bc86b5087e155a017c37106de003a013c11f0196086401386ad064600bc08f829300022b14137873500720172017c0cb023e086401386ad064609bc676873508da2fa2013c02700e61e6439e830b0d65009e08f82190c3a33f4000801906e2014c41a401f8a56158a00dc5390c1500660f08c34802f12ec5c880fa800300c400080170b1207fa00bc01d0003007c0188019003600dc000873d003200c400d80370002005c14581710c3e02b4029842b004606740df80cf004e280c01c802f007a02ac024809703f2212444a87fb064e288c4c481a112d90126018828b02e2047c06c8095035e1ca439e830d057100e608f8541030900de16a8058800300c42ce8579085e009c4888053003610ac011828b002e05c430f81bf019e02b40ce8a031092224c407855b01fa019c0be800105da02ec04f854101e9000602980cf037e00c400d842b0046009c501842f14321e641178579033a02b417d802f03f20002013c0310516005c0b8801b0c3e10ac08f842f0a56009a017c0530062006c2158265085e2864145801702e2187c08f84fd0a16280c013c0c9151613dc5228bb08003169442488990f6e155c2ad885f112a1f2401e80010bea17c4092814508be2bcc1f5401b8032005c0df8053085e02b40ce80310516006c2958911006e09bc01385790e6a1e6410f8b1106460d0407e80771585009e39e8031003614ac21780170032009c145803711be103c13787250e52150402085e109fa047c0df8053033a33b401782550156037401c8d7700d20b0c00984e10d7a1124238849a805f033c0298b0f005d00de018828b02e2189c03d8acb01f1006e00c80310516005c0b8811f003600a401b862700f634ba01bc031003610bc00b8019004e0a2c0b8811f037e067446f804909ba027c01b40498b36316c124403780620a2c46f82eb0e6219745878029004e047c067805309ba))) (q (q (ReplayFast.packedGroup 6 0x30622e846708d21184676873d014a16942fb87d70aad02fe11c823b046a0ccc14b40a3846a014204dc61504de00f4337819515b901ee5088aa7191901d61058ced063901ce051809b0025013e3ec804e80e314fc56d405f814a024401d807500e601c400f805f161501d61458045007600a4508801f15ba188430f80af00d708ac03580b280e32b740c8862100e2187c04d80af02c5017e2d08061016611b45ce805e80d318a4032402f86920964449837c80371ce403487f0803301d400d801912f200c455580648033006c4c480190b422afa00cc989017e00bc03d801910b501ee4c480bf004e147c19589770eca17c424e801b131201ec03240bf8af21fc200dc065130a262405f83d5003502360d3811c803725d400d8987005e0cac4bb8027116a002c4c08765006200243b487f30fe2003c0848579027e1e6457f8245011a2f9c4bc80db0506198c34387070e46257435e86df10fa220c009880f14ee050c2af81b70c7e2f7408283ec817f2624672803080eb0f544c0400f9302009c00785150a3e01d205ec2cf006e0b2c02340bb8a9e1162056c575015902e62b780ac816715c405640af823602b2054c1110159029e08c80ac814b162405640a38bae02b204dc5d30159025e22b80ac812b113c0564091897602b2047c763165902363b4812c81170b2c04840878eca065a042c6871485020e087810a80ff0d74083407d8ec60d4a03dc769024101de25c816080e7166c5f640438522039a007c64f004d002e38b82e112ee0b8c4a0800f001625e2007c04312fa01dc0a680d712ee0b8c4a0898105c2019c0188d91001e26341ce80ad017e0b64646883f101e07bc0e2400f92ee0b8c4a0876505c2019c16080730d7a337c16c898911c20b4c343834115a2009415e83d1001d01ce2868743130a225452482531271010e4bb82e31282260417080670582030c1b284c5008625e403d82d90cc601cc0d880830d7a01f40428a770c8a0f9403f408385c2019c03981cd12ee0b8c4a0808319b2043c043898d12161d6a043c06705c225dc171894112f20b040618365098a01ec16c80730106021453b8cd90362198c1f3807f130e315446a408599b2043c14589770eca225c0188d27169616846cf408385c2019c0e6897705c6250403f815902ca1254461407f8106019a039c2c100ce0b844bb82e31282030c3b28073057a01f403f8083916200c203fc34100ce043c4bc82c105c225dc171894101860d94262807b05b2198c1f2840518aa051c41987ed11aa261a03ec06712ee0b8c4a0817502b101ee0e88d03057a1c3408784091a3a05d427d407789ca053406b82e100ce06c40e882d900ee25e433183be80ef0b844bb82e31282002e0188d910a7e002a03ac97b01c225e2039c0c305d20aea038c70d0c42076430f80c9057d000600080e280df000406f40698002053a033c001198501960008cfa80c7000421140618002075202fc0010a99017600083e080b300043824057800203c202ac00103d1014e0008388809f00046cb404d80020e3a025c0011481008600080208093000446b4047800225ba022c0011435010600088e6807f00044e8403d80021e2a01dc001146500e600082f6806f00044d14035800228da016c00113c500a60008a04804f00044c540238002256200fc001145900760008a2480371b440a487690e6e1fcc00e833b00361eca00ec7690e6e0524368839d027e0cfc121823f025a1ac431187a10d65006e3ab846f19810056000812913a1003e0d180ba800300c467e80008017029c1a8400784a6001a000c29b0062003c0058053085e00041e7835b00a610bc00081130039001e01a8006801f00c415780290002002c1c6801b003e139431e800f033a10bc0da8053004e2cfc4c480150179006e00d829b097214ac00f800b085e19c430a8549086a102401480750c6605a402384d90f3216740d28426803f014c00f86890119007e00580a90062014c04283ae80170fe400f800b00a6009c00083cf005a273c5158265131227cc011852b008a03cc01b819d015e1c6c0568a23056a0bca01bc00b01fe03dc572401f803e002c029802913e5007e0058037082a18f42178047003e0674018852b026a33cc5f280ab00a6009c00083cf139e09944c4896d176a30bc01f401f806e105431e801f001500de018800b00a60a6c03f89e0801700c40298989001600dc3ae8af1053500de0058053004e00041e7871f139e09941cf8a03006606b43b3825680670d24596402395520b5402082eb00a619fc059803680170b1c1578479004e00cc077800b00a6009c2178001079e06740da8d3d16560d5a005c0450072014c011800b055100e601c829b0ce20c7a01ccaab053500be1ce80ac804f10bc0134023885e008c013c0531431008e00d8033085e009c1ce80ad001a210c53b80530ece23f44c4871b05e2029401181f4804f014c4f0401f80a61d9c018860d169e012c34c401b80a628aa00ac001103601c41af879318f202b2007c00f0066014c014896c801f079414c800f19fa00545018001097214ac00d861701d2323c26f863903162dac044401b8a56005434c8c7e802b045c00083850ede1b4408080c4801f014c50180530046014c0f28767169e1a6429580b9097223f40dc800105321904436880b054a02ac00d8d471111) (ReplayFast.packedGroup 6 0x42402783d10012002c0998047003e00fc1a48059000e200c35e85648017185c3438085004a173405488b70166121c13d8072801306b40d98349005a01141698028800b00bc032800114ca00f430b8003035a011401f8009003e002c00284b915ba00dc04580470d0e009431981a707b21e646774005805e000c02281ad0002002c2d2806514ca00f4004801f0c2e00b4014804b07de00340bf82530682015444a828b00ae017c5738b110d7a33b419c800503521a1c451400b812200ca000c0010007012400a871700ca088c001802f001626344c08985001e00444ba801306fa22544498af7101e1c8c01186630cca15e44bc895d17ce054c0c14013802200bc0328223001e000c05280910e7a0c9c00983d700422f9a009c091131a25d41a489851302002c4bc86630e46021c43d894106be367c2d0814d016602e42968079025e056c62a84f8802300bc0328223001e26044c688b50006002c31480110b4a004c4bc8a9f01c2185c4a080610f021d0c44c889b10be1e8c0b984650145004e4c685a5130a198c391887b06be092c63c8743001a25cc3c08cf50c2e2b72008c02f00ca088c0078003130a26044c6800b014a0244019873d0f02261c193801112f22a7c07080510e1a018401d83410d2d00464c686630e46220c43d8a7706be329c31f87450e8625f41f282050b42184c56e40038e2e000a004c0650cde34c45b185ab155600bc04d8ced01961cf43cc8043003a090411e87a9018e01fc41381f7080d000e0328aab044619bc69881f30b561854017800b131a25e44c0800f000625d41a480170b4a149c44a8893100a2bdc4078a690012008c4ae85610af21734042807701fa0284008802b01061b62008c66f155601dc2e68d310c2a16ac04280a109ba25d44c6837912e62c6c64980ab03622c5c5aa81cf00221cf400984ef02dd005e3378d3116c616ac30a8aab014a024439e87cb048a016c098804102a21b3c059874d17021962001c065155600bc04d8ced0e7a1e642ce84d509b200740018039002d0146019805080bf1d1c3a183410d7a0632028c529014a017c5e9805109b900ee01980a5007633b419c83d300e213845ce8c8b00d500ce052826f007a1cf40198cec80c32e244bb4033812a02b401980a70da5017e0388cee80a32e74028402f8b262acc017405b812204ec098805109c1015e42487430b4a27ea028c0ad16c202ca027c14109c101362c98c8280931c5c00c404180b61e645bb84dc8077029439e4033806617040574033812e05e2017c2230069008e38b81c50b4a2602000c03100022ad401a4001800200d2010c09309c100060188021000232bc0d64021800206b4018801b8ed2006a000c0010061001e0238741006e01540dc8037007e01bc05e8aee8003001c000401d8c2a19d458e40078f8200d2000c069007600cc003801f0002011401f806f019a226c3d1889910be224c437880f0fb222541298805004600743a0802f0532008402081b304de00f4070802d00921cf467683d9009a01ec014404d89722d12024c02d014a010c006811f005214b456e80c31a8d01060208579038a0292020c03f069201bc00e8741008a010439e8737064e00f4182830301c2083c118802d009213f4283804b051e133c03c810f14fe027a024c04908ce127c028812705290126177826108d20142017c06f007e00743a08045008200dc02a802f036610a4013806713be2dc4590841d0652040c61c8b6d010206f41c983030d46012439b803d01c2014413b802d08ce1fd41f683ff0b5a1212024c579014a16940e2402f8e82015401b806f007e0074022804104de009c033803d083a30e45378051008e11745b48ced04161cf40468798800f00cc0118069003a1d0401d8615000e09bc01e85ab0cde33b4319873d09a63242003c027007e011402081b30652001c2bc80a50b4a00ba003c03f0366009c1948349155618540378741008a010439b873d007a04245b1866f04e618cc3e5807907a204dc0148063009601b4128803700ce2254449889b03a602dc05a88050fb21e8c0558b710606015c126821103ca001a019c027009a00fc022817701aa01bc01d874100d2007402082d7006606cc0248235009e2c8c1a0805500be0a2c062889311360004437806100a2027409580fd0012171c192406188ba01d45b4404f806606cc034803f008a05dc037804101820322024c033036600ec034801d006a00fc022817701aa01bc020881b10420d7c42f805f156e013c00f80c915560124640405f80de1d04022803b06820154062801f0162029402f8cee809f0b5c0bb808f0d2e00a400f84b90c2a19bc1d64033807601a400e8035007e0b5c022817700de2ed41a483290066207440d869700521f641af801f09720c0c30a85ab0cde1a84319847d0e920f4422d8060809b1d042bc804d007a1cda026c03f00d200ec01382d708d201140bb806f0996007402080c9009a01441188235017e207440d8099101e21bc1af800900fa1a9c36386c50832214c2c085a506fa052c3a3404d807e009c16b8579008a05dc06a806f00761d0409181270afe024439e804f19da0f642d584e1003e2e741cc8be11916022434b834100aa0c9411582631a5a0132027c02703662ed41a4804f1039033655b8b0b069e0082064c32f06620142062caab0135)) (q (ReplayFast.packedGroup 2 0x6001802f0002006c01a400180ca00bc002800114ca185c54f803c800b000c0d6802f008a009c01f80650002299430b803d000a06cc1948349000e0df444987d90606082c35a86b10dea1be4698863307b202ea003c003004e00fc00281b3065200bc032800114ca00f430b81ad014a024400b873d003e) (ReplayFast.packedGroup 1 0x6203ac018800100060064002871700dd001602680008007000402e8ab500a5))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2160723 : (runProg 6 (evenMask 217) (s2160723,get4 s2160723 0) p2160723).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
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
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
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
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1603 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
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
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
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
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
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
  intro h54 h56 h58 h59 h90 h123 h125 h126
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2160723 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3572,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z999,Z4127,Z999,Z999⟩,Z1778,Z2467⟩,⟨⟨(R u1 Z379 1),Z3861,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1207,(R u7 Z1977 7),Z2683⟩,⟨⟨Z590,Z3956,Z590,Z590⟩,Z1442,Z2225,(R Z2906 u118 118)⟩,⟨⟨Z791,(R Z4055 u90 90),Z791,Z791⟩,Z1586,(R Z2354 u62 62),(R u126 Z3306 126)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3618,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1041,Z4148,Z1041,Z1041⟩,Z1826,(R u121 Z2529 121)⟩,⟨⟨Z454,Z3897,Z454,Z454⟩,(R (R Z1344 u25 25) u59 59),Z2022,(R u54 Z2704 54)⟩,⟨⟨(R Z631 u69 69),(R Z3983 u90 90),(R Z631 u69 69),(R Z631 u69 69)⟩,(R Z1478 u125 125),Z2241,(R u58 Z3064 58)⟩,⟨⟨Z860,(R Z4073 u56 56),Z860,Z860⟩,Z1617,Z2382,Z3337⟩⟩,⟨⟨⟨Z164,Z3719,Z164,Z164⟩,(R u70 Z1095 70),Z1860,(R (R Z2616 u49 49) u59 59)⟩,⟨⟨Z507,Z3913,Z507,Z507⟩,Z1375,(R u121 Z2102 121),Z2818⟩,⟨⟨Z682,(R Z4016 u90 90),Z682,Z682⟩,Z1534,Z2265,Z3211⟩,⟨⟨Z919,Z4091,Z919,Z919⟩,(R u65 Z1682 65),Z2409,Z3425⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3763,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1146 71),(R u54 (R u6 Z1915 6) 54),Z2651⟩,⟨⟨Z550,Z3930,Z550,Z550⟩,Z1393,(R Z2168 u122 122),Z2843⟩,⟨⟨(R u71 Z729 71),Z4034,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1566,(R (R Z2302 u41 41) u61 61),Z3271⟩,⟨⟨Z949,(R Z4109 u56 56),Z949,Z949⟩,Z1744,Z2429,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3578,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1003,Z4132,Z1003,Z1003⟩,Z1786,Z2482⟩,⟨⟨(R u65 Z402 65),Z3866,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1215,(R u71 Z1991 71),Z2687⟩,⟨⟨(R Z602 u5 5),Z3962,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1455,Z2229,(R Z2911 u118 118)⟩,⟨⟨(R u65 Z824 65),(R (R Z4059 u56 56) u90 90),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1595,(R u126 Z2361 126),Z3310⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3651,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z1051 u69 69),Z4153,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1831,Z2541⟩,⟨⟨(R Z473 u90 90),Z3901,(R Z473 u90 90),(R Z473 u90 90)⟩,(R (R Z1348 u25 25) u59 59),Z2048,Z2739⟩,⟨⟨(R u6 Z650 6),Z3993,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1482,Z2251,Z3097⟩,⟨⟨(R Z892 u90 90),Z4078,(R Z892 u90 90),(R Z892 u90 90)⟩,Z1626,Z2388,Z3353⟩⟩,⟨⟨⟨Z190,Z3733,Z190,Z190⟩,Z1110,Z1881,Z2623⟩,⟨⟨Z516,Z3917,Z516,Z516⟩,Z1379,(R u121 Z2109 121),Z2823⟩,⟨⟨(R u7 Z697 7),Z4020,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1538,Z2270,(R Z3236 u59 59)⟩,⟨⟨Z926,Z4095,Z926,Z926⟩,Z1696,Z2413,Z3434⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3789,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1153 71),(R u54 (R u6 Z1925 6) 54),Z2662⟩,⟨⟨Z556,Z3934,Z556,Z556⟩,Z1409,(R (R Z2193 u41 41) u59 59),Z2847⟩,⟨⟨Z739,Z4040,Z739,Z739⟩,Z1571,Z2313,(R u126 Z3292 126)⟩,⟨⟨Z972,Z4114,Z972,Z972⟩,Z1749,Z2433,Z3510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3593,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1022,Z4139,Z1022,Z1022⟩,Z1796,Z2486⟩,⟨⟨(R u65 Z411 65),Z3881,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u121 Z1260 121),(R u71 Z1999 71),Z2691⟩,⟨⟨Z613,Z3968,Z613,Z613⟩,Z1460,Z2233,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u65 Z832 65),Z4064,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1608,Z2366,Z3319⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3656,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u54 (R u6 Z1067 6) 54),(R Z4158 u56 56),(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,Z1837,Z2583⟩,⟨⟨Z481,Z3905,Z481,Z481⟩,Z1353,Z2059,(R (R Z2748 u118 118) u125 125)⟩,⟨⟨(R u70 Z667 70),Z4001,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1493,Z2257,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z898,Z4082,Z898,Z898⟩,Z1639,Z2393,Z3382⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3741,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u7 Z1120 7),Z1889,Z2639⟩,⟨⟨Z524,Z3921,Z524,Z524⟩,Z1383,Z2145,Z2834⟩,⟨⟨Z709,Z4024,Z709,Z709⟩,Z1543,Z2278,Z3247⟩,⟨⟨Z933,Z4099,Z933,Z933⟩,Z1727,Z2418,Z3441⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3817,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1163,(R u70 Z1944 70),Z2675⟩,⟨⟨Z574,Z3942,Z574,Z574⟩,Z1420,Z2214,Z2854⟩,⟨⟨Z751,Z4047,Z751,Z751⟩,Z1576,(R Z2325 u125 125),Z3296⟩,⟨⟨Z978,Z4118,Z978,Z978⟩,Z1757,Z2456,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3613,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1034,(R Z4143 u56 56),Z1034,Z1034⟩,Z1821,(R u121 Z2522 121)⟩,⟨⟨Z424,Z3885,Z424,Z424⟩,Z1322,(R u71 Z2004 71),Z2696⟩,⟨⟨Z622,Z3973,Z622,Z622⟩,Z1468,Z2237,(R u58 (R u57 Z2954 57) 58)⟩,⟨⟨Z840,Z4069,Z840,Z840⟩,Z1613,(R u126 Z2371 126),Z3328⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3691,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u54 (R u6 Z1076 6) 54),(R Z4164 u56 56),(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,Z1849,(R (R Z2592 u118 118) u122 122)⟩,⟨⟨Z500,Z3909,Z500,Z500⟩,(R Z1371 u123 123),(R u121 Z2093 121),(R u54 Z2760 54)⟩,⟨⟨(R u70 Z674 70),(R Z4008 u56 56),(R u70 Z674 70),(R u70 Z674 70)⟩,(R u126 Z1517 126),Z2261,(R u126 (R (R (R Z3206 u118 118) u122 122) u125 125) 126)⟩,⟨⟨Z907,(R Z4086 u56 56),Z907,Z907⟩,(R u65 Z1673 65),Z2398,Z3390⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3758,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1130 7),(R Z1900 u69 69),(R Z2645 u123 123)⟩,⟨⟨Z529,Z3925,Z529,Z529⟩,Z1388,Z2161,Z2838⟩,⟨⟨(R u71 Z721 71),Z4029,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1561,(R Z2298 u41 41),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z942,Z4104,Z942,Z942⟩,Z1736,Z2422,Z3462⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3854,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R Z1187 u56 56),Z1958,Z2679⟩,⟨⟨Z578,(R Z3948 u90 90),Z578,Z578⟩,(R Z1427 u90 90),(R Z2221 u123 123),Z2890⟩,⟨⟨Z763,(R Z4051 u90 90),Z763,Z763⟩,Z1582,Z2329,(R u126 Z3302 126)⟩,⟨⟨Z988,Z4123,Z988,Z988⟩,Z1773,Z2460,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3574,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1000,(R Z4128 u56 56),Z1000,Z1000⟩,Z1780,Z2469⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3862,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,Z1210,(R u7 Z1978 7),Z2684⟩,⟨⟨Z596,Z3957,Z596,Z596⟩,(R (R Z1450 u25 25) u61 61),Z2226,(R Z2907 u118 118)⟩,⟨⟨Z792,(R Z4056 u90 90),Z792,Z792⟩,Z1587,Z2356,Z3307⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3619,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1043,(R Z4149 u56 56),Z1043,Z1043⟩,Z1827,(R u121 Z2531 121)⟩,⟨⟨Z460,Z3898,Z460,Z460⟩,(R (R Z1345 u25 25) u59 59),(R Z2034 u56 56),(R u54 Z2710 54)⟩,⟨⟨Z633,(R Z3984 u90 90),Z633,Z633⟩,(R Z1479 u125 125),Z2242,(R Z3077 u59 59)⟩,⟨⟨Z875,Z4074,Z875,Z875⟩,Z1619,Z2383,Z3339⟩⟩,⟨⟨⟨Z187,Z3721,Z187,Z187⟩,(R u70 Z1097 70),Z1866,(R (R Z2618 u49 49) u59 59)⟩,⟨⟨Z510,Z3914,Z510,Z510⟩,Z1376,(R u121 Z2104 121),Z2819⟩,⟨⟨Z686,Z4017,Z686,Z686⟩,Z1535,Z2266,(R (R Z3232 u59 59) u61 61)⟩,⟨⟨Z921,Z4092,Z921,Z921⟩,(R u65 Z1685 65),Z2410,Z3427⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3784,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1148 71),(R u6 Z1918 6),Z2655⟩,⟨⟨Z551,(R Z3931 u56 56),Z551,Z551⟩,Z1394,(R Z2169 u122 122),Z2844⟩,⟨⟨(R u71 Z730 71),Z4035,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1567,Z2304,Z3274⟩,⟨⟨Z950,Z4110,Z950,Z950⟩,Z1745,Z2430,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3579,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1004,Z4133,Z1004,Z1004⟩,Z1789,Z2483⟩,⟨⟨(R u65 Z405 65),Z3868,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u121 Z1255 121),(R u71 Z1993 71),Z2688⟩,⟨⟨Z607,Z3964,Z607,Z607⟩,Z1456,Z2230,(R u121 Z2942 121)⟩,⟨⟨(R u65 Z826 65),(R Z4060 u90 90),(R u65 Z826 65),(R u65 Z826 65)⟩,Z1597,Z2362,Z3315⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3652,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z1053 u69 69),(R Z4154 u56 56),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1833,Z2570⟩,⟨⟨Z474,Z3902,Z474,Z474⟩,Z1349,Z2049,Z2742⟩,⟨⟨Z656,Z3995,Z656,Z656⟩,Z1483,Z2252,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R Z895 u90 90),Z4079,(R Z895 u90 90),(R Z895 u90 90)⟩,Z1628,Z2389,Z3372⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3735,(R u6 Z258 6),(R u6 Z258 6)⟩,(R u7 Z1113 7),Z1883,Z2626⟩,⟨⟨Z519,Z3918,Z519,Z519⟩,Z1380,Z2117,Z2824⟩,⟨⟨(R u7 Z700 7),Z4021,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1539,Z2271,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z928,Z4096,Z928,Z928⟩,Z1721,Z2414,Z3436⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3791,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1155 71),(R u70 Z1935 70),Z2663⟩,⟨⟨Z561,Z3937,Z561,Z561⟩,Z1410,(R (R Z2194 u41 41) u59 59),Z2849⟩,⟨⟨Z745,Z4041,Z745,Z745⟩,Z1572,Z2315,(R u126 Z3293 126)⟩,⟨⟨Z975,Z4115,Z975,Z975⟩,Z1751,Z2435,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3595,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1025 u5 5),Z4140,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1798,Z2487⟩,⟨⟨(R u65 Z412 65),Z3882,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u121 Z1261 121),(R u71 Z2000 71),Z2692⟩,⟨⟨Z616,Z3970,Z616,Z616⟩,Z1462,Z2234,(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨(R u65 Z834 65),Z4066,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1609,(R u126 Z2367 126),Z3320⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3658,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u6 Z1069 6),Z4159,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1839,(R (R Z2588 u118 118) u122 122)⟩,⟨⟨Z484,Z3906,Z484,Z484⟩,Z1360,Z2060,(R (R Z2750 u118 118) u125 125)⟩,⟨⟨(R u70 Z668 70),Z4002,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1505 u62 62),Z2258,(R Z3104 u122 122)⟩,⟨⟨Z902,Z4083,Z902,Z902⟩,Z1640,Z2394,Z3384⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3742,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u7 Z1122 7),Z1890,(R Z2641 u123 123)⟩,⟨⟨Z526,Z3922,Z526,Z526⟩,Z1385,Z2148,Z2835⟩,⟨⟨(R u71 Z714 71),Z4025,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1544,Z2285,Z3257⟩,⟨⟨Z935,Z4101,Z935,Z935⟩,Z1730,Z2419,Z3443⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3823,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1168,(R u70 Z1946 70),Z2676⟩,⟨⟨Z575,Z3944,Z575,Z575⟩,Z1421,(R Z2217 u123 123),Z2855⟩,⟨⟨Z752,(R Z4048 u90 90),Z752,Z752⟩,Z1578,(R Z2326 u125 125),Z3297⟩,⟨⟨Z979,(R Z4119 u56 56),Z979,Z979⟩,Z1760,Z2457,Z3522⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3614,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1035,Z4144,Z1035,Z1035⟩,Z1823,(R u121 Z2523 121)⟩,⟨⟨Z427,Z3886,Z427,Z427⟩,Z1328,Z2005,Z2697⟩,⟨⟨Z625,Z3974,Z625,Z625⟩,Z1471,Z2238,(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨Z845,Z4070,Z845,Z845⟩,Z1614,(R u126 Z2372 126),Z3331⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3708,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u54 (R u6 Z1077 6) 54),Z4166,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,Z1850,(R (R Z2593 u118 118) u122 122)⟩,⟨⟨Z503,Z3910,Z503,Z503⟩,(R Z1372 u123 123),(R u121 Z2096 121),(R (R (R u54 Z2779 54) u56 56) u62 62)⟩,⟨⟨(R u70 Z676 70),Z4009,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u126 Z1522 126),Z2262,(R u126 (R (R Z3207 u122 122) u125 125) 126)⟩,⟨⟨Z911,Z4087,Z911,Z911⟩,(R u65 Z1676 65),Z2399,Z3405⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3759,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u71 Z1139 71),(R Z1901 u69 69),(R Z2646 u123 123)⟩,⟨⟨Z533,Z3926,Z533,Z533⟩,Z1389,(R Z2164 u122 122),Z2839⟩,⟨⟨(R u71 Z723 71),Z4031,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1562,(R (R Z2299 u41 41) u61 61),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z945,Z4105,Z945,Z945⟩,Z1741,Z2424,Z3469⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3858,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1196,(R u7 Z1962 7),Z2680⟩,⟨⟨Z579,Z3950,Z579,Z579⟩,Z1428,(R Z2222 u123 123),Z2891⟩,⟨⟨Z786,(R Z4052 u90 90),Z786,Z786⟩,Z1583,Z2330,(R u126 Z3303 126)⟩,⟨⟨Z990,Z4124,Z990,Z990⟩,Z1774,Z2461,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3575,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1001,Z4129,Z1001,Z1001⟩,Z1783,Z2472⟩,⟨⟨(R u65 Z396 65),Z3863,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1213,Z1979,Z2685⟩,⟨⟨Z599,Z3958,Z599,Z599⟩,(R (R Z1451 u25 25) u61 61),Z2227,(R Z2908 u118 118)⟩,⟨⟨(R u1 Z795 1),(R Z4057 u90 90),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1589,(R u126 Z2358 126),Z3308⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3620,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1045,Z4150,Z1045,Z1045⟩,Z1828,(R u121 Z2532 121)⟩,⟨⟨(R Z468 u90 90),Z3899,(R Z468 u90 90),(R Z468 u90 90)⟩,(R (R Z1346 u25 25) u59 59),(R Z2035 u56 56),Z2716⟩,⟨⟨(R u6 Z635 6),Z3986,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1480 u125 125),Z2243,Z3095⟩,⟨⟨Z878,Z4076,Z878,Z878⟩,Z1620,Z2385,Z3341⟩⟩,⟨⟨⟨Z188,Z3722,Z188,Z188⟩,(R u70 Z1100 70),Z1869,(R Z2619 u59 59)⟩,⟨⟨Z512,Z3915,Z512,Z512⟩,Z1377,(R u121 Z2106 121),Z2820⟩,⟨⟨(R u7 Z691 7),Z4018,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1536,Z2268,(R (R Z3233 u59 59) u61 61)⟩,⟨⟨Z924,Z4093,Z924,Z924⟩,Z1687,Z2411,Z3432⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3786,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1150 71),(R u6 Z1920 6),Z2656⟩,⟨⟨Z552,(R Z3932 u56 56),Z552,Z552⟩,Z1406,Z2170,Z2845⟩,⟨⟨(R u71 Z732 71),Z4037,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1569,Z2306,Z3283⟩,⟨⟨Z951,Z4112,Z951,Z951⟩,Z1746,Z2431,Z3508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3589,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1013,(R Z4136 u56 56),Z1013,Z1013⟩,Z1794,Z2484⟩,⟨⟨(R u65 Z408 65),Z3875,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u121 Z1257 121),(R u71 Z1994 71),Z2689⟩,⟨⟨Z610,Z3965,Z610,Z610⟩,Z1457,Z2231,(R u121 Z2943 121)⟩,⟨⟨(R u65 Z828 65),(R Z4062 u90 90),(R u65 Z828 65),(R u65 Z828 65)⟩,Z1601,(R u126 Z2363 126),Z3317⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3653,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z1054 u69 69),Z4155,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1835,Z2571⟩,⟨⟨Z477,Z3903,Z477,Z477⟩,Z1350,Z2051,Z2745⟩,⟨⟨(R u70 Z661 70),Z3998,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1484,Z2253,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R Z896 u90 90),Z4080,(R Z896 u90 90),(R Z896 u90 90)⟩,Z1636,Z2390,Z3373⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3737,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u7 Z1116 7),Z1884,Z2627⟩,⟨⟨Z521,Z3919,Z521,Z521⟩,Z1381,(R Z2139 u41 41),(R Z2829 u56 56)⟩,⟨⟨(R u7 Z703 7),Z4022,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1540,Z2274,Z3245⟩,⟨⟨Z929,Z4097,Z929,Z929⟩,Z1724,Z2415,Z3437⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3792,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u71 Z1156 71),(R u70 Z1938 70),Z2667⟩,⟨⟨Z567,Z3938,Z567,Z567⟩,Z1411,(R Z2195 u59 59),Z2850⟩,⟨⟨Z746,(R Z4044 u56 56),Z746,Z746⟩,Z1573,Z2317,(R u126 Z3294 126)⟩,⟨⟨Z976,Z4116,Z976,Z976⟩,Z1752,Z2445,Z3514⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3596,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1027 u5 5),Z4141,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1799,(R u121 Z2516 121)⟩,⟨⟨Z417,Z3883,Z417,Z417⟩,(R Z1263 u90 90),(R u71 Z2002 71),Z2693⟩,⟨⟨Z618,(R Z3971 u56 56),Z618,Z618⟩,Z1465,Z2235,(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨(R u65 Z835 65),Z4067,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1610,Z2368,Z3322⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3686,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u54 (R u6 Z1073 6) 54),Z4161,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,Z1841,(R (R Z2589 u118 118) u122 122)⟩,⟨⟨Z490,(R Z3907 u90 90),Z490,Z490⟩,Z1362,Z2061,(R (R Z2751 u118 118) u125 125)⟩,⟨⟨(R u70 Z670 70),Z4003,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u126 Z1511 126),Z2259,(R u126 Z3200 126)⟩,⟨⟨Z903,Z4084,Z903,Z903⟩,(R u1 Z1644 1),Z2395,Z3385⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3756,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1127 7),Z1892,(R Z2642 u123 123)⟩,⟨⟨Z527,Z3923,Z527,Z527⟩,Z1386,Z2154,Z2836⟩,⟨⟨(R u71 Z717 71),Z4026,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1547,Z2291,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z937,Z4102,Z937,Z937⟩,Z1731,Z2420,Z3446⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3824,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1174,(R u70 Z1949 70),Z2677⟩,⟨⟨Z576,Z3946,Z576,Z576⟩,(R Z1422 u90 90),(R Z2219 u123 123),Z2856⟩,⟨⟨Z755,(R Z4049 u90 90),Z755,Z755⟩,Z1579,(R Z2327 u125 125),Z3299⟩,⟨⟨Z984,Z4120,Z984,Z984⟩,Z1763,Z2458,Z3545⟩⟩⟩,⟨⟨⟨⟨Z35,Z3615,Z35,Z35⟩,⟨Z1037,Z4146,Z1037,Z1037⟩,Z1824,(R u121 Z2525 121)⟩,⟨⟨Z433,Z3895,Z433,Z433⟩,Z1330,Z2011,Z2698⟩,⟨⟨(R Z627 u69 69),Z3978,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1476 u125 125),Z2239,(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨Z847,Z4071,Z847,Z847⟩,Z1615,(R u126 Z2374 126),Z3333⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3716,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u70 Z1089 70),Z1851,Z2594⟩,⟨⟨Z504,Z3911,Z504,Z504⟩,(R Z1373 u123 123),(R u121 Z2098 121),Z2806⟩,⟨⟨(R u70 Z677 70),Z4010,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u126 Z1523 126),Z2263,(R u126 (R (R (R Z3209 u118 118) u122 122) u125 125) 126)⟩,⟨⟨Z913,Z4089,Z913,Z913⟩,(R u65 Z1679 65),Z2401,Z3422⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3760,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u71 Z1142 71),Z1905,Z2647⟩,⟨⟨Z534,Z3927,Z534,Z534⟩,Z1390,(R Z2166 u122 122),Z2840⟩,⟨⟨(R u71 Z726 71),(R Z4032 u90 90),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1563,(R Z2300 u61 61),Z3264⟩,⟨⟨Z947,Z4106,Z947,Z947⟩,Z1742,Z2425,Z3500⟩⟩,⟨⟨⟨Z368,Z3859,Z368,Z368⟩,Z1202,(R u7 Z1965 7),Z2681⟩,⟨⟨Z580,Z3952,Z580,Z580⟩,Z1431,Z2223,Z2902⟩,⟨⟨Z789,(R Z4053 u90 90),Z789,Z789⟩,Z1584,Z2331,(R u126 Z3304 126)⟩,⟨⟨Z994,Z4125,Z994,Z994⟩,Z1775,Z2464,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3577,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1002,Z4131,Z1002,Z1002⟩,Z1784,Z2478⟩,⟨⟨(R u65 Z399 65),Z3864,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1214,(R u71 Z1988 71),Z2686⟩,⟨⟨(R Z601 u5 5),Z3960,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1453 u25 25) u61 61),Z2228,(R Z2909 u118 118)⟩,⟨⟨(R u65 Z821 65),(R Z4058 u90 90),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1590,Z2360,Z3309⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3645,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1048,Z4152,Z1048,Z1048⟩,Z1830,Z2537⟩,⟨⟨(R Z472 u90 90),Z3900,(R Z472 u90 90),(R Z472 u90 90)⟩,(R Z1347 u59 59),Z2045,(R (R Z2726 u49 49) u61 61)⟩,⟨⟨(R u6 Z642 6),Z3991,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1481,Z2250,Z3096⟩,⟨⟨Z884,Z4077,Z884,Z884⟩,Z1624,Z2387,Z3351⟩⟩,⟨⟨⟨Z189,Z3724,Z189,Z189⟩,(R Z1105 u118 118),Z1880,(R (R Z2620 u49 49) u59 59)⟩,⟨⟨Z513,Z3916,Z513,Z513⟩,Z1378,(R u121 Z2107 121),Z2821⟩,⟨⟨(R u7 Z695 7),Z4019,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1537,Z2269,(R (R Z3234 u59 59) u61 61)⟩,⟨⟨Z925,Z4094,Z925,Z925⟩,Z1693,Z2412,Z3433⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3787,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1152 71),(R u54 (R u6 Z1921 6) 54),Z2657⟩,⟨⟨Z553,Z3933,Z553,Z553⟩,Z1408,(R (R Z2191 u41 41) u59 59),Z2846⟩,⟨⟨Z735,Z4038,Z735,Z735⟩,Z1570,Z2311,(R u126 Z3291 126)⟩,⟨⟨Z958,Z4113,Z958,Z958⟩,Z1748,Z2432,Z3509⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3591,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1019,Z4137,Z1019,Z1019⟩,Z1795,Z2485⟩,⟨⟨(R u65 Z409 65),Z3880,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u121 Z1258 121),(R u71 Z1997 71),Z2690⟩,⟨⟨Z612,Z3966,Z612,Z612⟩,Z1459,Z2232,(R u121 Z2944 121)⟩,⟨⟨(R u65 Z830 65),Z4063,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1603,(R u126 Z2365 126),Z3318⟩⟩,⟨⟨⟨Z88,Z3654,Z88,Z88⟩,⟨Z1057,Z4157,Z1057,Z1057⟩,Z1836,Z2577⟩,⟨⟨Z480,Z3904,Z480,Z480⟩,Z1351,Z2054,(R (R Z2747 u118 118) u125 125)⟩,⟨⟨(R u70 Z664 70),Z4000,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1492,Z2255,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R Z897 u90 90),Z4081,(R Z897 u90 90),(R Z897 u90 90)⟩,Z1638,Z2392,Z3380⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3739,(R u6 Z260 6),(R u6 Z260 6)⟩,(R u7 Z1118 7),Z1886,Z2630⟩,⟨⟨Z522,Z3920,Z522,Z522⟩,Z1382,Z2144,Z2833⟩,⟨⟨(R u7 Z704 7),Z4023,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1541,Z2276,Z3246⟩,⟨⟨Z931,(R Z4098 u56 56),Z931,Z931⟩,Z1725,Z2416,Z3439⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3803,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1158,(R u70 Z1940 70),Z2674⟩,⟨⟨Z568,Z3941,Z568,Z568⟩,Z1419,Z2201,Z2853⟩,⟨⟨Z749,Z4045,Z749,Z749⟩,Z1575,(R Z2323 u125 125),Z3295⟩,⟨⟨Z977,Z4117,Z977,Z977⟩,Z1754,Z2449,Z3515⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3598,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1032,Z4142,Z1032,Z1032⟩,Z1805,(R u121 Z2519 121)⟩,⟨⟨Z421,Z3884,Z421,Z421⟩,(R Z1290 u25 25),(R u71 Z2003 71),Z2694⟩,⟨⟨Z619,(R Z3972 u56 56),Z619,Z619⟩,Z1466,Z2236,(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨(R u65 Z837 65),Z4068,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1612,(R u126 Z2369 126),Z3324⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3689,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u6 Z1074 6),(R Z4162 u56 56),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1848,(R Z2591 u122 122)⟩,⟨⟨Z493,(R Z3908 u90 90),Z493,Z493⟩,(R Z1370 u123 123),Z2063,(R Z2752 u125 125)⟩,⟨⟨(R u70 Z673 70),(R Z4007 u56 56),(R u70 Z673 70),(R u70 Z673 70)⟩,(R u126 Z1516 126),Z2260,(R u126 (R (R (R Z3205 u118 118) u122 122) u125 125) 126)⟩,⟨⟨Z905,Z4085,Z905,Z905⟩,(R u65 Z1670 65),Z2396,Z3388⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3757,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1129 7),Z1895,(R Z2644 u123 123)⟩,⟨⟨Z528,Z3924,Z528,Z528⟩,Z1387,Z2156,Z2837⟩,⟨⟨(R u71 Z720 71),(R Z4028 u56 56),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1553,(R (R Z2297 u41 41) u61 61),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z939,Z4103,Z939,Z939⟩,Z1733,Z2421,Z3458⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3830,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1186 u56 56),(R Z1952 u118 118),Z2678⟩,⟨⟨Z577,(R Z3947 u90 90),Z577,Z577⟩,(R Z1423 u90 90),(R Z2220 u123 123),Z2857⟩,⟨⟨Z758,(R Z4050 u90 90),Z758,Z758⟩,Z1581,(R Z2328 u125 125),(R u126 Z3301 126)⟩,⟨⟨Z987,Z4122,Z987,Z987⟩,Z1772,Z2459,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3616,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1039,Z4147,Z1039,Z1039⟩,Z1825,(R u121 Z2528 121)⟩,⟨⟨Z451,Z3896,Z451,Z451⟩,Z1339,Z2016,Z2700⟩,⟨⟨(R Z628 u69 69),Z3980,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1477 u125 125),Z2240,Z3052⟩,⟨⟨Z856,Z4072,Z856,Z856⟩,Z1616,Z2377,Z3335⟩⟩,⟨⟨⟨Z161,Z3718,Z161,Z161⟩,(R u70 Z1091 70),Z1852,(R (R Z2615 u49 49) u59 59)⟩,⟨⟨Z506,Z3912,Z506,Z506⟩,(R Z1374 u123 123),(R u121 Z2100 121),Z2817⟩,⟨⟨(R u70 Z679 70),Z4015,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1528 u90 90),Z2264,(R u126 (R (R Z3210 u118 118) u122 122) 126)⟩,⟨⟨Z916,Z4090,Z916,Z916⟩,(R u65 Z1681 65),Z2404,Z3424⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3762,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1144 71),(R u6 Z1909 6),Z2650⟩,⟨⟨Z537,Z3928,Z537,Z537⟩,Z1392,(R Z2167 u122 122),Z2841⟩,⟨⟨(R u71 Z727 71),Z4033,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1565,(R (R Z2301 u41 41) u61 61),Z3270⟩,⟨⟨Z948,Z4108,Z948,Z948⟩,Z1743,Z2427,Z3501⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3860,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1204,(R u7 Z1968 7),Z2682⟩,⟨⟨Z584,Z3954,Z584,Z584⟩,Z1436,Z2224,Z2903⟩,⟨⟨Z790,(R Z4054 u90 90),Z790,Z790⟩,Z1585,Z2333,(R u126 Z3305 126)⟩,⟨⟨Z998,Z4126,Z998,Z998⟩,Z1777,Z2466,Z3569⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2160723 ok2160723)
