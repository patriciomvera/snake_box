import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s2479041 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 141304224768237) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1400875) (lf 128655075131446) (lf 1400875) (lf 1400875)) (lf 106115691421857) (lf 1062977070778040516)) (node (node (lf 1319057) (lf 3350935) (lf 1319057) (lf 1319057)) (node (lf 106114751766697) (lf 139653681234026) (lf 106114751766697) (lf 106114751766697)) (lf 120410416455883) (lf 130307900137643)) (node (node (lf 4093878299) (lf 15301640197) (lf 4093878299) (lf 4093878299)) (lf 66524279136309) (lf 1810643) (lf 132507192090855)) (node (node (lf 88253503491431971867082756) (lf 14630920282) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 139101174472891) (lf 17114587355) (lf 4501537042519412064306))) (node (node (node (lf 1122437) (lf 4722938507100450308158) (lf 1122437) (lf 1122437)) (node (lf 1053944578930204834) (lf 12885491776) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 9445602264933595480224) (lf 131407277777063)) (node (node (lf 7748434236364146507923) (lf 3178789) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12148170915) (lf 5436448837) (lf 68726792478821)) (node (node (lf 1302559) (lf 1105944) (lf 1302559) (lf 1302559)) (lf 66524279021593) (lf 1794139) (lf 9372026984762366017742)) (node (node (lf 8412526040113757855876) (lf 12080021528) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 9298023808194401632412) (lf 17248805025) (lf 8121147479))) (node (node (node (lf 368657) (lf 1153061709118423230) (lf 368657) (lf 368657)) (node (lf 1433647) (lf 983112) (lf 1433647) (lf 1433647)) (lf 1613893) (lf 62129454243881)) (node (node (lf 47832446984211) (lf 3342667) (lf 47832446984211) (lf 47832446984211)) (lf 99517816152213) (lf 7449862223) (lf 139104127639757)) (node (node (lf 14966841503) (lf 14630838362) (lf 14966841503) (lf 14966841503)) (lf 105016045559963) (lf 9224371956933029609626) (lf 132507192107217)) (node (node (lf 127005338443943) (lf 102265856147496) (lf 127005338443943) (lf 127005338443943)) (lf 69823216672815) (lf 6913024067) (lf 576527280542384184))) (node (node (node (lf 9961593105864873607174) (lf 17249067261) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 16040583343) (lf 138553095848026) (lf 16040583343) (lf 16040583343)) (lf 56630687948871) (lf 132506789404841)) (node (node (lf 87421711769747) (lf 11274616837) (lf 87421711769747) (lf 87421711769747)) (lf 105015777091763) (lf 14027448525) (lf 62129856929895)) (node (node (lf 12013838499) (lf 1187864) (lf 12013838499) (lf 12013838499)) (lf 68723839311931) (lf 1810637) (lf 9445818464107209818288)) (node (node (lf 3837174995301750308872) (lf 12080300084) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 140200551866527) (lf 4280131071041755430980) (lf 17114816747)))) (node (node (node (node (lf 1204359) (lf 141304224653533) (lf 1204359) (lf 1204359)) (node (lf 102816082665643) (lf 139650191573046) (lf 102816082665643) (lf 102816082665643)) (lf 106115691323553) (lf 1062977070777794724)) (node (node (lf 1543675923) (lf 3260685) (lf 1543675923) (lf 1543675923)) (node (lf 7084346957107568115856) (lf 16912449656) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 129207314784459) (lf 129207851638955)) (node (node (lf 6241624093) (lf 15704342533) (lf 6241624093) (lf 6241624093)) (lf 31339772715033) (lf 14832787605) (lf 140203907735783)) (node (node (lf 125905424130211) (lf 15436226662) (lf 125905424130211) (lf 125905424130211)) (lf 139100906021037) (lf 140202699612367) (lf 1859795))) (node (node (node (lf 73735) (lf 141304358985967) (lf 73735) (lf 73735)) (node (lf 4094009381) (lf 126456722931776) (lf 4094009381) (lf 4094009381)) (lf 5033730115) (lf 1071984270166999238)) (node (node (lf 29139004465171) (lf 3227943) (lf 29139004465171) (lf 29139004465171)) (lf 12282388627) (lf 14832738507) (lf 62129722662957)) (node (node (lf 2080595991) (lf 12080701492) (lf 2080595991) (lf 2080595991)) (lf 106115288703145) (lf 122610379350219) (lf 9372026984762097385646)) (node (node (lf 30239724216359) (lf 589848) (lf 30239724216359) (lf 30239724216359)) (lf 35738356244535) (lf 17248788689) (lf 8523800631))) (node (node (node (lf 1417361) (lf 70927023841401) (lf 1417361) (lf 1417361)) (node (lf 4228243499) (lf 15301640278) (lf 4228243499) (lf 4228243499)) (lf 13758931139) (lf 66528037642341)) (node (node (lf 100065692762246) (lf 3318163) (lf 100065692762246) (lf 100065692762246)) (lf 103915996881045) (lf 16040730831) (lf 132507057823917)) (node (node (lf 10625612834976808796176) (lf 15436144742) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 105015911276715) (lf 68725718605901) (lf 132507192074417)) (node (node (lf 127005875298467) (lf 119858042454056) (lf 127005875298467) (lf 127005875298467)) (lf 106115691405487) (lf 15504023779) (lf 8389615707))) (node (node (node (lf 1302663) (lf 17249067201) (lf 1302663) (lf 1302663)) (node (lf 62126769446959) (lf 131956697071716) (lf 62126769446959) (lf 62126769446959)) (lf 126457663250566) (lf 128108541542568)) (node (node (lf 120407060603027) (lf 12214255621) (lf 120407060603027) (lf 120407060603027)) (lf 105015642841255) (lf 1080978823360118928) (lf 69826572574823)) (node (node (lf 15235080355) (lf 12080783412) (lf 15235080355) (lf 15235080355)) (lf 68723570860077) (lf 16980353181) (lf 1007733)) (node (node (lf 101716705222823) (lf 128654940913716) (lf 101716705222823) (lf 101716705222823)) (lf 9371810785588751548590) (lf 4280131069392286416932) (lf 16846250171)))) (node (node (node (node (lf 1597587) (lf 1153060609606910172) (lf 1597587) (lf 1597587)) (node (lf 129205167038635) (lf 119859250413626) (lf 129205167038635) (lf 129205167038635)) (lf 106115557171361) (lf 4353927054535982596166)) (node (node (lf 10134659219) (lf 3244303) (lf 10134659219) (lf 10134659219)) (lf 1466419) (lf 129207314768067) (lf 9224444023324234301610)) (node (node (lf 14832345243) (lf 983045) (lf 14832345243) (lf 14832345243)) (lf 35737953542169) (lf 14832672917) (lf 140203907735727)) (node (node (lf 99517413531813) (lf 16107315312) (lf 99517413531813) (lf 99517413531813)) (lf 139101174472885) (lf 14967087313) (lf 8389599349))) (node (node (node (lf 1122439) (lf 141304358887615) (lf 1122439) (lf 1122439)) (node (lf 15906218155) (lf 138551351017536) (lf 15906218155) (lf 15906218155)) (lf 13624713411) (lf 1071983720075411622)) (node (node (lf 10537312403) (lf 3309873) (lf 10537312403) (lf 10537312403)) (lf 1482805) (lf 15906513101) (lf 68726792429613)) (node (node (lf 10805829787) (lf 12483354682) (lf 10805829787) (lf 10805829787)) (lf 105565532881064) (lf 122610245066955) (lf 62129856946225)) (node (node (lf 56628540137507) (lf 15435874328) (lf 56628540137507) (lf 56628540137507)) (lf 35738356211743) (lf 2105505) (lf 70926621122665))) (node (node (node (lf 1679493) (lf 70927023808577) (lf 1679493) (lf 1679493)) (node (lf 11879702695) (lf 983126) (lf 11879702695) (lf 11879702695)) (lf 1026932878448541828) (lf 66527500738601)) (node (node (lf 252215324504653832) (lf 3187075) (lf 252215324504653832) (lf 252215324504653832)) (lf 846776247694688404) (lf 14966972615) (lf 139104127590573)) (node (node (lf 12953329821) (lf 16107233392) (lf 12953329821) (lf 12953329821)) (lf 7010609527555859234970) (lf 14832853197) (lf 132507057856689)) (node (node (lf 8486322021408760414342) (lf 131952670539816) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 106115691372703) (lf 15772475619) (lf 8523833403))) (node (node (node (lf 1695903) (lf 17248952513) (lf 1695903) (lf 1695903)) (node (lf 91882494649641645491191824) (lf 128658296356966) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 468418346611163144) (lf 61030076604459)) (node (node (lf 120409073901723) (lf 12885426181) (lf 120409073901723) (lf 120409073901723)) (lf 855785096552530070) (lf 5839151123) (lf 69826572574767)) (node (node (lf 1351717) (lf 12483436602) (lf 1351717) (lf 1351717)) (lf 68723839311917) (lf 52232909938767) (lf 1007735)) (node (node (lf 128105521160357) (lf 139650057355316) (lf 128105521160357) (lf 128105521160357)) (lf 9371806279240076607646) (lf 128108474425509) (lf 70926889558125)))) (node (node (node (node (lf 73733) (lf 1153060608667254972) (lf 73733) (lf 73733)) (node (lf 129205167022243) (lf 131953878499386) (lf 129205167022243) (lf 129205167022243)) (lf 106115288670369) (lf 4353927053985891008550)) (node (node (lf 12013723795) (lf 3195157) (lf 12013723795) (lf 12013723795)) (lf 3959873587) (lf 1053962173263995074) (lf 62129722712165)) (node (node (lf 12684861589) (lf 17046683653) (lf 12684861589) (lf 12684861589)) (lf 66524279119897) (lf 531476438915366934) (lf 140203773485263)) (node (node (lf 6641602578041397330052) (lf 16912621692) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 139100905971869) (lf 2105567) (lf 8389566517))) (node (node (node (lf 1122313) (lf 140204578693311) (lf 1122313) (lf 1122313)) (node (lf 12684992677) (lf 15301640264) (lf 12684992677) (lf 12684992677)) (lf 14161600707) (lf 57731273498697)) (node (node (lf 1237015) (lf 3350935) (lf 1237015) (lf 1237015)) (lf 4279896855820162596884) (lf 8707854109071898132676) (lf 132507057873069)) (node (node (lf 12819095707) (lf 1105992) (lf 12819095707) (lf 12819095707)) (lf 4501275802401721630746) (lf 138003407790235) (lf 4169459615997977296944)) (node (node (lf 96218610196643) (lf 16912449560) (lf 96218610196643) (lf 96218610196643)) (lf 34638576148511) (lf 7181475939) (lf 4722911483303528562744))) (node (node (node (lf 918828892453732484) (lf 70926889525313) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 12819226795) (lf 126458467762266) (lf 12819226795) (lf 12819226795)) (lf 47834058006599) (lf 62129453998121)) (node (node (lf 50031738724379) (lf 1106053) (lf 50031738724379) (lf 50031738724379)) (lf 4353710855362368126998) (lf 1712209) (lf 9298240007368015970476)) (node (node (lf 2886000675) (lf 16912539772) (lf 2886000675) (lf 2886000675)) (lf 9224218816401005428890) (lf 16980353243) (lf 132506789224625)) (node (node (lf 26940786663461) (lf 100067638165556) (lf 26940786663461) (lf 26940786663461)) (lf 105015911309487) (lf 15772442787) (lf 17114833147))) (node (node (node (lf 270353) (lf 3195139) (lf 270353) (lf 270353)) (node (lf 132503030849709) (lf 139653412798566) (lf 132503030849709) (lf 132503030849709)) (lf 58829979639883) (lf 138004750246123)) (node (node (lf 981886983952629915) (lf 704517) (lf 981886983952629915) (lf 981886983952629915)) (lf 1515577) (lf 1728707) (lf 69826438324303)) (node (node (lf 29140078370853) (lf 1187912) (lf 29140078370853) (lf 29140078370853)) (lf 95507501207548606221221916) (lf 69825364418639) (lf 1007667)) (node (node (lf 8560081976655523119240) (lf 12214517814) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 4722659250934043246624) (lf 130307766132933) (lf 4722929499901061333052))))) (node (node (node (node (node (lf 1204357) (lf 141304224768189) (lf 1204357) (lf 1204357)) (node (lf 58827831877675) (lf 131953610063926) (lf 58827831877675) (lf 58827831877675)) (lf 141300197744829) (lf 1062977070778040484)) (node (node (lf 1450129) (lf 3178765) (lf 1450129) (lf 1450129)) (node (lf 132503030833321) (lf 16107110512) (lf 132503030833321) (lf 132503030833321)) (lf 129206509478091) (lf 131407411962059)) (node (node (lf 2214830101) (lf 15301910628) (lf 2214830101) (lf 2214830101)) (lf 35737953558569) (lf 1728709) (lf 140203907735787)) (node (node (lf 88255274378863047984037892) (lf 15301640209) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 103916399665325) (lf 14967070879) (lf 2056419))) (node (node (node (lf 1220741) (lf 4722938507100450177086) (lf 1220741) (lf 1220741)) (node (lf 1053944579064422562) (lf 12885606464) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 9445602264933327044768) (lf 128108608413863)) (node (node (lf 1220629) (lf 3227941) (lf 1220629) (lf 1220629)) (lf 12148170899) (lf 7315628109) (lf 68726792478797)) (node (node (lf 2214846487) (lf 11274616839) (lf 2214846487) (lf 2214846487)) (lf 106115288719541) (lf 51133398212635) (lf 9372026984762366017710)) (node (node (lf 1368103) (lf 12214255640) (lf 1368103) (lf 1368103)) (lf 9298010295745849426076) (lf 1810641) (lf 8121147447))) (node (node (node (lf 630801) (lf 1153061708313116862) (lf 630801) (lf 630801)) (node (lf 3288719399) (lf 16912449608) (lf 3288719399) (lf 3288719399)) (lf 55530236715075) (lf 66527500755017)) (node (node (lf 47832447049751) (lf 3178833) (lf 47832447049751) (lf 47832447049751)) (lf 103916265447589) (lf 14027448523) (lf 139104127639725)) (node (node (lf 8191210140627843104918) (lf 15301640199) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 103916399648939) (lf 9224362949183415074970) (lf 132507192107185)) (node (node (lf 127005875314855) (lf 105564391079976) (lf 127005875314855) (lf 127005875314855)) (lf 69823216672799) (lf 6913024035) (lf 2056315))) (node (node (node (lf 1302673) (lf 141304359002305) (lf 1302673) (lf 1302673)) (node (lf 8781505959783715651750) (lf 139652607492186) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 127007486173379) (lf 132506789388457)) (node (node (lf 102815008792731) (lf 11275378728) (lf 102815008792731) (lf 102815008792731)) (lf 105015777091751) (lf 132505178595533) (lf 69826572574827)) (node (node (lf 15235063971) (lf 11274616849) (lf 15235063971) (lf 15235063971)) (lf 33539064504365) (lf 2072797) (lf 9445818464106941382832)) (node (node (lf 97318121824421) (lf 119858847760436) (lf 97318121824421) (lf 97318121824421)) (lf 140200551833775) (lf 4280131071041755430948) (lf 17114816731)))) (node (node (node (node (lf 1335431) (lf 141304224653501) (lf 1335431) (lf 1335431)) (node (lf 129204361732267) (lf 105565599039546) (lf 129204361732267) (lf 129204361732267)) (lf 141300197744817) (lf 1892455)) (node (node (lf 3422724115) (lf 3293453) (lf 3422724115) (lf 3422724115)) (node (lf 8855234388183685070992) (lf 17046683768) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 120410416439491) (lf 9224444023324234498250)) (node (node (lf 10805813403) (lf 15704563818) (lf 10805813403) (lf 10805813403)) (lf 66524279136297) (lf 14161584277) (lf 132507192058063)) (node (node (lf 99517413499043) (lf 15704342545) (lf 99517413499043) (lf 99517413499043)) (lf 139100906021021) (lf 140202699612319) (lf 1859763))) (node (node (node (lf 188423) (lf 141304358985951) (lf 188423) (lf 188423)) (node (lf 11879686315) (lf 128655746220096) (lf 11879686315) (lf 11879686315)) (lf 5570601027) (lf 1071984270166999206)) (node (node (lf 29139004497941) (lf 3309863) (lf 29139004497941) (lf 29139004497941)) (lf 12550824099) (lf 15906480331) (lf 68727060930637)) (node (node (lf 6375596055) (lf 12214255623) (lf 6375596055) (lf 6375596055)) (lf 105565532897460) (lf 138003676373211) (lf 9372022478413690945710)) (node (node (lf 56628003282983) (lf 704536) (lf 56628003282983) (lf 56628003282983)) (lf 35738356244527) (lf 14832771233) (lf 7986798679))) (node (node (node (lf 1679505) (lf 70927023841393) (lf 1679505) (lf 1679505)) (node (lf 4228243495) (lf 15435874390) (lf 4228243495) (lf 4228243495)) (lf 125907840311491) (lf 62129454227529)) (node (node (lf 100066162565254) (lf 3342687) (lf 100066162565254) (lf 100066162565254)) (lf 846777897163571364) (lf 13893198023) (lf 139104396091597)) (node (node (lf 106113677910173) (lf 15704342535) (lf 106113677910173) (lf 106113677910173)) (lf 105015911276699) (lf 68725718605853) (lf 132507191877809)) (node (node (lf 127005875364007) (lf 125355600674856) (lf 127005875364007) (lf 127005875364007)) (lf 106115691405471) (lf 15772459235) (lf 8389615675))) (node (node (node (lf 1433735) (lf 17249050865) (lf 1433735) (lf 1433735)) (node (lf 62126769446953) (lf 15301804132) (lf 62126769446953) (lf 62126769446953)) (lf 44535120453701) (lf 131957033582760)) (node (node (lf 120409073885339) (lf 12214902838) (lf 120409073885339) (lf 120409073885339)) (lf 105015642841239) (lf 1728595) (lf 62129856897103)) (node (node (lf 12013887651) (lf 12214255633) (lf 12013887651) (lf 12013887651)) (lf 68723570860061) (lf 16980353229) (lf 958563)) (node (node (lf 128104984289447) (lf 131953475846196) (lf 128104984289447) (lf 128104984289447)) (lf 9371810785588751548574) (lf 4280131071041755185188) (lf 16846119099)))) (node (node (node (node (lf 1597603) (lf 1153060609606910140) (lf 1597603) (lf 1597603)) (node (lf 102816082649251) (lf 125356808634426) (lf 102816082649251) (lf 102816082649251)) (lf 141300197728441) (lf 4353927054535982596134)) (node (node (lf 10403094675) (lf 3260687) (lf 10403094675) (lf 10403094675)) (lf 3691421747) (lf 981897982156300482) (lf 9224435015574619766954)) (node (node (lf 10805813397) (lf 1089656) (lf 10805813397) (lf 10805813397)) (lf 66524816023605) (lf 120960373522580) (lf 140203773485287)) (node (node (lf 125905692598437) (lf 983057) (lf 125905692598437) (lf 125905692598437)) (lf 139101174472877) (lf 17248805085) (lf 8121131109))) (node (node (node (lf 1237127) (lf 141304358756543) (lf 1237127) (lf 1237127)) (node (lf 11879686309) (lf 139650862661696) (lf 11879686309) (lf 11879686309)) (lf 14161584323) (lf 1908841)) (node (node (lf 12147925139) (lf 3326257) (lf 12147925139) (lf 12147925139)) (lf 2213861519564692815892) (lf 14832738501) (lf 132507057873125)) (node (node (lf 10805829783) (lf 12885426183) (lf 10805829783) (lf 10805829783)) (lf 1531963) (lf 122610245001371) (lf 70926083956785)) (node (node (lf 56628540203047) (lf 15704342552) (lf 56628540203047) (lf 56628540203047)) (lf 69823350956087) (lf 1153043565163184288) (lf 70926621122617))) (node (node (node (lf 1417373) (lf 70927023743041) (lf 1417373) (lf 1417373)) (node (lf 12819243183) (lf 16912449622) (lf 12819243183) (lf 12819243183)) (lf 1630279) (lf 57731139051561)) (node (node (lf 252219172996694024) (lf 3219847) (lf 252219172996694024) (lf 252219172996694024)) (lf 846777897163456660) (lf 16040714439) (lf 9298240007368016167116)) (node (node (lf 864779649745649808) (lf 983047) (lf 864779649745649808) (lf 864779649745649808)) (lf 9224227824150620029098) (lf 16980353243) (lf 132507057660081)) (node (node (lf 8486322024707362447494) (lf 11275272232) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 140200686117047) (lf 15504007363) (lf 8255266907))) (node (node (node (lf 1695919) (lf 1157564759124345024) (lf 1695919) (lf 1695919)) (node (lf 91882494649641645356941328) (lf 131956831289446) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 468418346611146760) (lf 4501501009324950700106)) (node (node (lf 120409073868947) (lf 12885991488) (lf 120409073868947) (lf 120409073868947)) (lf 828762948696850582) (lf 6107586627) (lf 69826438324327)) (node (node (lf 29139809902627) (lf 12885426193) (lf 29139809902627) (lf 29139809902627)) (lf 68723839311901) (lf 69825364451415) (lf 974947)) (node (node (lf 128105521225897) (lf 102266795671606) (lf 128105521225897) (lf 128105521225897)) (lf 1581121) (lf 130307497681093) (lf 70926889558077)))) (node (node (node (node (lf 172037) (lf 2089087) (lf 172037) (lf 172037)) (node (lf 837765199746654370) (lf 12483231802) (lf 837765199746654370) (lf 837765199746654370)) (lf 7121298999747529801888) (lf 131407277777123)) (node (node (lf 14161207443) (lf 3277083) (lf 14161207443) (lf 14161207443)) (lf 3691405347) (lf 1053962173398212802) (lf 68727060930667)) (node (node (lf 14832345237) (lf 17046741118) (lf 14832345237) (lf 14832345237)) (lf 35737953443865) (lf 531472590289027094) (lf 140203773485231)) (node (node (lf 8412490009117514285188) (lf 17046683665) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 7084401006900703232156) (lf 1826977) (lf 7852564533))) (node (node (node (lf 40134926082057) (lf 140203773386943) (lf 40134926082057) (lf 40134926082057)) (node (lf 15906218149) (lf 15435874376) (lf 15906218149) (lf 15906218149)) (lf 15235342531) (lf 57731273498665)) (node (node (lf 47830433718291) (lf 3195205) (lf 47830433718291) (lf 47830433718291)) (lf 4279914871868140847124) (lf 5302214727) (lf 139104127639781)) (node (node (lf 14966579355) (lf 704519) (lf 14966579355) (lf 14966579355)) (lf 4501284809600976371738) (lf 9224371956933029675210) (lf 4722875450107657584688)) (node (node (lf 100616656707747) (lf 17046683672) (lf 100616656707747) (lf 100616656707747)) (lf 69823216705591) (lf 6778806339) (lf 576527280676700216))) (node (node (node (lf 253969) (lf 70926621089857) (lf 253969) (lf 253969)) (node (lf 16040452267) (lf 128657491050586) (lf 16040452267) (lf 16040452267)) (lf 56630151028807) (lf 66527500509225)) (node (node (lf 50031738740763) (lf 1187845) (lf 50031738740763) (lf 50031738740763)) (lf 4353683833214512447510) (lf 62127843418185) (lf 9298226494919463764140)) (node (node (lf 3422871587) (lf 17046683655) (lf 3422871587) (lf 3422871587)) (lf 9224227823600260169882) (lf 14832853149) (lf 9445818464107210014928)) (node (node (lf 3837174995301750325284) (lf 102266661453876) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 105015911309471) (lf 8634112179769926238370) (lf 16980599019))) (node (node (node (lf 401425) (lf 3219847) (lf 401425) (lf 401425)) (node (lf 106114751783081) (lf 131957099724906) (lf 106114751783081) (lf 106114751783081)) (lf 58829979607107) (lf 131407546245323)) (node (node (lf 981886983818403986) (lf 1089622) (lf 981886983818403986) (lf 981886983818403986)) (lf 35737953558581) (lf 1728659) (lf 69826438324271)) (node (node (lf 55528357437477) (lf 704529) (lf 55528357437477) (lf 55528357437477)) (lf 106115557187765) (lf 69825364418591) (lf 811091)) (node (node (lf 8560118005452542083208) (lf 119858981978166) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 4722659249834531618848) (lf 130307766132901) (lf 4722929499901061201980))))) (node (node (node (node (node (lf 1335429) (lf 139105067180253) (lf 1335429) (lf 1335429)) (node (lf 58827831894059) (lf 12214796342) (lf 58827831894059) (lf 58827831894059)) (lf 106115691389105) (lf 1044961022799544484)) (node (node (lf 1712273) (lf 3195149) (lf 1712273) (lf 1712273)) (node (lf 132504104607917) (lf 138554572243056) (lf 132504104607917) (lf 132504104607917)) (lf 120410282221763) (lf 131407411962027)) (node (node (lf 6241394717) (lf 15435874309) (lf 6241394717) (lf 6241394717)) (lf 35737953558553) (lf 1728661) (lf 132507192090831)) (node (node (lf 95119098552483) (lf 15302008932) (lf 95119098552483) (lf 95119098552483)) (lf 103916399665309) (lf 17114587343) (lf 2056403))) (node (node (node (lf 1351813) (lf 4722938504900890050622) (lf 1351813) (lf 1351813)) (node (lf 1417261) (lf 119859653066816) (lf 1417261) (lf 1417261)) (lf 9445602263833815416992) (lf 131407143526567)) (node (node (lf 15944596496403) (lf 3309861) (lf 15944596496403) (lf 15944596496403)) (lf 12550856883) (lf 14027432139) (lf 68726792478765)) (node (node (lf 4228128799) (lf 11275395112) (lf 4228128799) (lf 4228128799)) (lf 101717107974313) (lf 52232909840411) (lf 8855513644349823500462)) (node (node (lf 30239321546787) (lf 12482723864) (lf 30239321546787) (lf 30239321546787)) (lf 9298023808193998979228) (lf 2105565) (lf 8523800679))) (node (node (node (lf 630829) (lf 1148555359906676926) (lf 630829) (lf 630829)) (node (lf 4228259887) (lf 17046683720) (lf 4228259887) (lf 4228259887)) (lf 11953832472922519257092) (lf 66527500754985)) (node (node (lf 100615985488019) (lf 3342673) (lf 100615985488019) (lf 100615985488019)) (lf 103916265447573) (lf 14027448519) (lf 139104396091621)) (node (node (lf 1318945) (lf 15301927012) (lf 1318945) (lf 1318945)) (lf 103916399648923) (lf 9224371956382669815962) (lf 141303419363561)) (node (node (lf 100617059360931) (lf 11274879016) (lf 100617059360931) (lf 100617059360931)) (lf 96114251527134608588390430) (lf 7181459523) (lf 8523849851))) (node (node (node (lf 1433745) (lf 17249067249) (lf 1433745) (lf 1433745)) (node (lf 1450033) (lf 126459138850916) (lf 1450033) (lf 1450033)) (lf 113263053914246) (lf 131957033582820)) (node (node (lf 120407194837147) (lf 12080021509) (lf 120407194837147) (lf 120407194837147)) (lf 105015777091735) (lf 16174948559) (lf 62129856929871)) (node (node (lf 11476983971) (lf 11275477032) (lf 11476983971) (lf 11476983971)) (lf 33539064504349) (lf 1810589) (lf 9445818463007429755056)) (node (node (lf 101716168335525) (lf 125356405981236) (lf 101716168335525) (lf 101716168335525)) (lf 140200551833759) (lf 3984965149814424109092) (lf 17114816699)))) (node (node (node (node (lf 1597575) (lf 141304224522429) (lf 1597575) (lf 1597575)) (node (lf 102815948431523) (lf 12482838586) (lf 102815948431523) (lf 102815948431523)) (lf 141300197744801) (lf 57731273252903)) (node (node (lf 1812127763) (lf 3162383) (lf 1812127763) (lf 1812127763)) (node (lf 8855301943827497320592) (lf 139654889193596) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 129206509461699) (lf 9224444023324234498218)) (node (node (lf 10537361557) (lf 16107044869) (lf 10537361557) (lf 10537361557)) (lf 66524279136281) (lf 1810629) (lf 132507192058031)) (node (node (lf 125905692565667) (lf 15704662122) (lf 125905692565667) (lf 125905692565667)) (lf 106115557138605) (lf 1144036915530023070) (lf 1728691))) (node (node (node (lf 319495) (lf 141304358985919) (lf 319495) (lf 319495)) (node (lf 11611234469) (lf 131954281152576) (lf 11611234469) (lf 11611234469)) (lf 5033746499) (lf 1044962122311188646)) (node (node (lf 10182836931262867980292) (lf 3178801) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 12550824083) (lf 14027432133) (lf 68727060930605)) (node (node (lf 6375858207) (lf 12214919222) (lf 6375858207) (lf 6375858207)) (lf 101717040857256) (lf 122610379350171) (lf 1974385)) (node (node (lf 56628540153895) (lf 14630469656) (lf 56628540153895) (lf 56628540153895)) (lf 35738356244511) (lf 2105553) (lf 7986798647))) (node (node (node (lf 1286277) (lf 70927023841345) (lf 1286277) (lf 1286277)) (node (lf 7449600047) (lf 15704342614) (lf 7449600047) (lf 7449600047)) (lf 15369543875) (lf 62129454227497)) (node (node (lf 18143619768329) (lf 3285391) (lf 18143619768329) (lf 18143619768329)) (lf 846777897163571348) (lf 14966972619) (lf 139104396091565)) (node (node (lf 10805829789) (lf 15704580202) (lf 10805829789) (lf 10805829789)) (lf 105015911211163) (lf 1567303803656044572) (lf 141303419347177)) (node (node (lf 6715398561535624495238) (lf 126455112319016) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 140200686117051) (lf 15369789635) (lf 8523833451))) (node (node (node (lf 1695879) (lf 141304224686273) (lf 1695879) (lf 1695879)) (node (lf 91880723694654925561987088) (lf 138553766936676) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 57729259986953) (lf 131957033566376)) (node (node (lf 102815008776339) (lf 12482723845) (lf 102815008776339) (lf 102815008776339)) (lf 105015642742935) (lf 6107619411) (lf 62129856897071)) (node (node (lf 15235113123) (lf 12215001142) (lf 15235113123) (lf 15235113123)) (lf 35738221977645) (lf 16980353181) (lf 958547)) (node (node (lf 128105521160359) (lf 12080578612) (lf 128105521160359) (lf 128105521160359)) (lf 9371810785588751483038) (lf 130307766132963) (lf 9372081034554964132026)))) (node (node (node (node (lf 873787397950718084) (lf 1153060609606779068) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 129204361715875) (lf 126456320278586) (lf 129204361715875) (lf 129204361715875)) (lf 106115557105825) (lf 4353900032388126785574)) (node (node (lf 12013707411) (lf 3293455) (lf 12013707411) (lf 12013707411)) (lf 3959857203) (lf 1053955576194228418) (lf 9224444022773874507946)) (node (node (lf 12684894365) (lf 16912449541) (lf 12684894365) (lf 12684894365)) (lf 31339638497305) (lf 52232641470487) (lf 131407411994831)) (node (node (lf 125906229469349) (lf 1187960) (lf 125906229469349) (lf 125906229469349)) (lf 139101174472861) (lf 14967087265) (lf 8121131061))) (node (node (node (lf 1368199) (lf 140204578824415) (lf 1368199) (lf 1368199)) (node (lf 12685025453) (lf 704584) (lf 12685025453) (lf 12685025453)) (lf 15235326147) (lf 62129454243941)) (node (node (lf 12147990677) (lf 3277117) (lf 12147990677) (lf 12147990677)) (lf 4279914871868140961828) (lf 15906480325) (lf 139104396091627)) (node (node (lf 12819112095) (lf 12886007872) (lf 12819112095) (lf 12819112095)) (lf 4501284810151336230954) (lf 138003676356763) (lf 4722875450107926216784)) (node (node (lf 88858040197222780681601030) (lf 16107044888) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 69823350956063) (lf 1859683) (lf 66528306077753))) (node (node (node (lf 1679517) (lf 70926889590897) (lf 1679517) (lf 1679517)) (node (lf 16040468655) (lf 17046683734) (lf 16040468655) (lf 16040468655)) (lf 47833655337027) (lf 66528037642313)) (node (node (lf 252219172996677640) (lf 3211649) (lf 252219172996677640) (lf 252219172996677640)) (lf 1499191) (lf 16040845519) (lf 9298240007368016167084)) (node (node (lf 1335331) (lf 1106040) (lf 1335331) (lf 1335331)) (lf 9224227824150620029082) (lf 14832853149) (lf 141303419314385)) (node (node (lf 8486322024707295297670) (lf 138549740404776) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 140200686117039) (lf 15504007331) (lf 8255266875))) (node (node (node (lf 927837191354318982) (lf 3162371) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 97318524526761) (lf 15436021862) (lf 97318524526761) (lf 97318524526761)) (lf 1663051) (lf 4501501009324950700074)) (node (node (lf 837756402579759250) (lf 589829) (lf 837756402579759250) (lf 837756402579759250)) (lf 855785096552431766) (lf 6107586579) (lf 61030076833871)) (node (node (lf 55528088969251) (lf 12886089792) (lf 55528088969251) (lf 55528088969251)) (lf 68723570810925) (lf 52232909938719) (lf 1007715)) (node (node (lf 6789194545579406164104) (lf 105565330604086) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 4722659250934311747632) (lf 130307497681061) (lf 68727329235005)))) (node (node (node (node (lf 303109) (lf 70927023726687) (lf 303109) (lf 303109)) (node (lf 1053937981860438178) (lf 138550948364346) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 9445602264933595545776) (lf 128108608643239)) (node (node (lf 12013756563) (lf 3178785) (lf 12013756563) (lf 12013756563)) (lf 12282405043) (lf 1679437) (lf 62129722712141)) (node (node (lf 14832607389) (lf 1187975) (lf 14832607389) (lf 14832607389)) (lf 66524816023593) (lf 531476438915268630) (lf 140203773452495)) (node (node (lf 8412526037914533249156) (lf 17046839422) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 9298023808194401697964) (lf 17248805073) (lf 8523817079))) (node (node (node (lf 79174032212100) (lf 1153061709118554334) (lf 79174032212100) (lf 79174032212100)) (node (lf 15906349229) (lf 15704342600) (lf 15906349229) (lf 15906349229)) (lf 15235375299) (lf 66528037642343)) (node (node (lf 47830836387863) (lf 3162443) (lf 47830836387863) (lf 47830836387863)) (lf 103916265447603) (lf 6375989323) (lf 130307900350669)) (node (node (lf 12819095703) (lf 1106006) (lf 12819095703) (lf 12819095703)) (lf 105016045559987) (lf 8191345281055680184474) (lf 132507192107241)) (node (node (lf 127004935774371) (lf 98967321215016) (lf 127004935774371) (lf 127004935774371)) (lf 69823216705583) (lf 6778806307) (lf 545000433883349048))) (node (node (node (lf 385041) (lf 14167680482238152966208) (lf 385041) (lf 385041)) (node (lf 12819226791) (lf 131956025983066) (lf 12819226791) (lf 12819226791)) (lf 56630687899719) (lf 132506789404901)) (node (node (lf 50031738707987) (lf 1187973) (lf 50031738707987) (lf 50031738707987)) (lf 4353710855362368028694) (lf 12396576851988690042896) (lf 9298240007367613317292)) (node (node (lf 11208532131) (lf 17046757502) (lf 11208532131) (lf 11208532131)) (lf 1548349) (lf 139103053766861) (lf 9445818464107210014896)) (node (node (lf 3837174991453258285064) (lf 105565196386356) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 140200551866551) (lf 1876069) (lf 16980599003))) (node (node (node (lf 663569) (lf 3227907) (lf 663569) (lf 663569)) (node (lf 132503030849705) (lf 15704457322) (lf 132503030849705) (lf 132503030849705)) (lf 12175256455500821782594) (lf 131407546245291)) (node (node (lf 981886983952621714) (lf 14630469637) (lf 981886983952621714) (lf 981886983952621714)) (lf 31339772813353) (lf 14698569923) (lf 69826438291535)) (node (node (lf 55528894308389) (lf 1187926) (lf 55528894308389) (lf 55528894308389)) (lf 106115557187757) (lf 12913148743045081579550) (lf 811059)) (node (node (lf 8560118009301034123400) (lf 125356540198966) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 106115691421881) (lf 128108474179749) (lf 4722929499900524331068))))) (node (node (node (node (node (lf 1597573) (lf 139105067180221) (lf 1597573) (lf 1597573)) (node (lf 58827831861283) (lf 138550679928886) (lf 58827831861283) (lf 58827831861283)) (lf 106115691389089) (lf 1062975421309026468)) (node (node (lf 1204243) (lf 3244301) (lf 1204243) (lf 1204243)) (node (lf 132504104607913) (lf 139654083887216) (lf 132504104607913) (lf 132504104607913)) (lf 129206375243971) (lf 131407411765419)) (node (node (lf 6241361941) (lf 15436128358) (lf 6241361941) (lf 6241361941)) (lf 66524816023607) (lf 14832787653) (lf 132507192090799)) (node (node (lf 99517145063587) (lf 15435874321) (lf 99517145063587) (lf 99517145063587)) (lf 139100906021045) (lf 17114587295) (lf 2056371))) (node (node (node (lf 1613957) (lf 4686022498755334094910) (lf 1613957) (lf 1613957)) (node (lf 3288703013) (lf 125357211287616) (lf 3288703013) (lf 3288703013)) (lf 1597507) (lf 131407143297191)) (node (node (lf 29138736029715) (lf 3162407) (lf 29138736029715) (lf 29138736029715)) (lf 12282388643) (lf 13758980293) (lf 68727060930661)) (node (node (lf 6375612447) (lf 12080021511) (lf 6375612447) (lf 6375612447)) (lf 106115288719529) (lf 122610379350227) (lf 9372026984762365821102)) (node (node (lf 56627600613411) (lf 12885426200) (lf 56627600613411) (lf 56627600613411)) (lf 1564735) (lf 1810593) (lf 8523800663))) (node (node (node (lf 9887797121271134814212) (lf 2105473) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 7449485359) (lf 14630469718) (lf 7449485359) (lf 7449485359)) (lf 11953940561512599404548) (lf 57731273269289)) (node (node (lf 86871553228934) (lf 3277149) (lf 86871553228934) (lf 86871553228934)) (lf 101716973625493) (lf 14966989007) (lf 132507057823949)) (node (node (lf 35736342749209) (lf 15435874311) (lf 35736342749209) (lf 35736342749209)) (lf 103916399583387) (lf 1810525) (lf 132507192074449)) (node (node (lf 127005338427555) (lf 11274993704) (lf 127005338427555) (lf 127005338427555)) (lf 106115691405495) (lf 7181459491) (lf 8389615723))) (node (node (node (lf 1695889) (lf 141304358904001) (lf 1695889) (lf 1695889)) (node (lf 62125695688745) (lf 128658162139236) (lf 62125695688745) (lf 62125695688745)) (lf 126457193447558) (lf 1080992019110461608)) (node (node (lf 102814874558611) (lf 12080685108) (lf 102814874558611) (lf 102814874558611)) (lf 101717107859607) (lf 16174948557) (lf 62129856929839)) (node (node (lf 12013854883) (lf 12080021521) (lf 12013854883) (lf 12013854883)) (lf 68723570860085) (lf 16980353229) (lf 974965)) (node (node (lf 128104447402149) (lf 126455917625396) (lf 128104447402149) (lf 128104447402149)) (lf 7084410014100092207262) (lf 4280113054993776934948) (lf 16846250203)))) (node (node (node (node (lf 1335443) (lf 139104127525053) (lf 1335443) (lf 1335443)) (node (lf 129204227498147) (lf 12482953274) (lf 129204227498147) (lf 129204227498147)) (lf 106115557171377) (lf 61029808365607)) (node (node (lf 3025491222364862709779) (lf 3211535) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 8855301943827497287824) (lf 129207314800843) (lf 8781713157805590528170)) (node (node (lf 12684861595) (lf 16107217008) (lf 12684861595) (lf 12684861595)) (lf 35737953542185) (lf 1613973) (lf 140203907735759)) (node (node (lf 125906229436579) (lf 16107044881) (lf 125906229436579) (lf 125906229436579)) (lf 106115557138589) (lf 1827037) (lf 137454121795762))) (node (node (node (lf 581639) (lf 141304358887647) (lf 581639) (lf 581639)) (node (lf 12684992683) (lf 12885884992) (lf 12684992683) (lf 12684992683)) (lf 13356277955) (lf 1071984270166769830)) (node (node (lf 99516339626131) (lf 3211569) (lf 99516339626131) (lf 99516339626131)) (lf 6863008549520194945170) (lf 14832771277) (lf 68726792429645)) (node (node (lf 3468267126628559306774) (lf 12482723847) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 105565532897448) (lf 121510733373595) (lf 70926084202605)) (node (node (lf 56628003266595) (lf 15301640216) (lf 56628003266595) (lf 56628003266595)) (lf 69823350956091) (lf 1712289) (lf 7986667575))) (node (node (node (lf 1417349) (lf 70927023808625) (lf 1417349) (lf 1417349)) (node (lf 11879702699) (lf 16107044950) (lf 11879702699) (lf 11879702699)) (lf 15369609413) (lf 66527500738633)) (node (node (lf 31337759301641) (lf 3252619) (lf 31337759301641) (lf 31337759301641)) (lf 828761849185206420) (lf 16040714443) (lf 139104127590605)) (node (node (lf 12953329823) (lf 16107044871) (lf 12953329823) (lf 12953329823)) (lf 102816351084699) (lf 1810651) (lf 132507057856721)) (node (node (lf 8486285992611741450374) (lf 128654135607336) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 106115691372719) (lf 15369789603) (lf 8523833435))) (node (node (node (lf 1433759) (lf 17249050817) (lf 1433759) (lf 1433759)) (node (lf 91882494582086001678942224) (lf 139653278580836) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 468414498119122952) (lf 1925227)) (node (node (lf 120407194820755) (lf 12483338298) (lf 120407194820755) (lf 120407194820755)) (lf 855785096552530086) (lf 5839151171) (lf 69826572574799)) (node (node (lf 8338730055520019054755) (lf 12482723857) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 68723839311925) (lf 1826911) (lf 958515)) (node (node (lf 128104984289445) (lf 138550545711156) (lf 128104984289445) (lf 128104984289445)) (lf 9371810785588483047582) (lf 128108474425541) (lf 2072701)))) (node (node (node (node (lf 1089541) (lf 1139548160517701820) (lf 1089541) (lf 1089541)) (node (lf 129205167055019) (lf 128655343566906) (lf 129205167055019) (lf 129205167055019)) (lf 141300197728433) (lf 4353927054535982366758)) (node (node (lf 10403111059) (lf 3326223) (lf 10403111059) (lf 10403111059)) (lf 3557187603) (lf 1053962173398221003) (lf 1941613)) (node (node (lf 14832378013) (lf 16912523388) (lf 14832378013) (lf 14832378013)) (lf 66524279119913) (lf 531476438915366982) (lf 131407411994799)) (node (node (lf 125906229502117) (lf 16912449553) (lf 125906229502117) (lf 125906229502117)) (lf 139100905971885) (lf 1827025) (lf 8389566565))) (node (node (node (lf 1630343) (lf 140204578824383) (lf 1630343) (lf 1630343)) (node (lf 15906250925) (lf 14630469704) (lf 15906250925) (lf 15906250925)) (lf 13624729795) (lf 66527500755045)) (node (node (lf 810733704834072708) (lf 3309887) (lf 810733704834072708) (lf 810733704834072708)) (lf 4279914871868140961812) (lf 15906611405) (lf 132507057873101)) (node (node (lf 10671579287) (lf 589831) (lf 10671579287) (lf 10671579287)) (lf 4501284810151336230938) (lf 120410684874907) (lf 4722875450107926216752)) (node (node (lf 88859811084653856798556166) (lf 983064) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 34638576148527) (lf 6913040483) (lf 576527280676700264))) (node (node (node (lf 1679533) (lf 70926889590849) (lf 1679533) (lf 1679533)) (node (lf 11745452199) (lf 125358956118106) (lf 11745452199) (lf 11745452199)) (lf 56629748359235) (lf 66528037642281)) (node (node (lf 1269787) (lf 1105925) (lf 1269787) (lf 1269787)) (lf 4353710855362368127014) (lf 8781650092566125297862) (lf 8855504637150434525356)) (node (node (lf 2617548835) (lf 16912449543) (lf 2617548835) (lf 2617548835)) (lf 9224227824150619963546) (lf 14832853197) (lf 141303419314353)) (node (node (lf 1384489) (lf 139649252048936) (lf 1384489) (lf 1384489)) (lf 140200686117023) (lf 15772442819) (lf 8255135803))) (node (node (node (lf 139273) (lf 3187075) (lf 139273) (lf 139273)) (node (lf 106114751783085) (lf 138553901154406) (lf 106114751783085) (lf 106114751783085)) (lf 58829979623499) (lf 4501492001575335968810)) (node (node (lf 981871590655615122) (lf 1089608) (lf 981871590655615122) (lf 981871590655615122)) (lf 855784546461073558) (lf 1794259) (lf 61030076833839)) (node (node (lf 55528894275619) (lf 589841) (lf 55528894275619) (lf 55528894275619)) (lf 68723570810909) (lf 69825364451359) (lf 1007699)) (node (node (lf 8560118009301034123428) (lf 12214403126) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 4722659250934311747616) (lf 125909316706469) (lf 4722929499901061333084)))) (node (node (node (node (lf 565253) (lf 4722938507100450308190) (lf 565253) (lf 565253)) (node (lf 1053944579064430763) (lf 139650460008506) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 9445602264933595545760) (lf 131407277777095)) (node (node (lf 14161240211) (lf 3277089) (lf 14161240211) (lf 14161240211)) (lf 12550840499) (lf 5167996997) (lf 62129722712109)) (node (node (lf 8117414157133615939732) (lf 196615) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 66524816023577) (lf 4353854987594686316566) (lf 140203773452463)) (node (node (lf 8412526040113556504708) (lf 11274616856) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 9298023808194401697948) (lf 14966988961) (lf 8121147495))) (node (node (node (lf 237585) (lf 1153061709118554302) (lf 237585) (lf 237585)) (node (lf 8707709976289488486564) (lf 16107044936) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 8338874188302428700867) (lf 62129454243913)) (node (node (lf 47832447000599) (lf 3195211) (lf 47832447000599) (lf 47832447000599)) (lf 103915996995733) (lf 6375989319) (lf 130307900350637)) (node (node (lf 14966579351) (lf 14630469639) (lf 14966579351) (lf 14966579351)) (lf 105016045559979) (lf 9224371956933029675162) (lf 141303419363565)) (node (node (lf 100617059377319) (lf 100066832859176) (lf 100617059377319) (lf 100617059377319)) (lf 69823216705567) (lf 7181492323) (lf 576527280676601912))) (node (node (node (lf 647185) (lf 141304359002353) (lf 647185) (lf 647185)) (node (lf 16040452263) (lf 14630715482) (lf 16040452263) (lf 16040452263)) (lf 56630687883331) (lf 128108608659625)) (node (node (lf 10404368998033204142098) (lf 1089560) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 4353710854812276670486) (lf 12396716465226540220432) (lf 1957999)) (node (node (lf 11476967587) (lf 196625) (lf 11476967587) (lf 11476967587)) (lf 35738222026805) (lf 139103053766813) (lf 8892402629997261095088)) (node (node (lf 3837174995301750325256) (lf 12080185396) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 140200551866543) (lf 57731139264549) (lf 16980598971))) (node (node (node (lf 1187977) (lf 3293443) (lf 1187977) (lf 1187977)) (node (lf 132504104607919) (lf 138554169589866) (lf 132504104607919) (lf 132504104607919)) (lf 113813212455107) (lf 138004616011947)) (node (node (lf 1286173) (lf 14630821978) (lf 1286173) (lf 1286173)) (lf 31339772813337) (lf 14698569875) (lf 69826438291503)) (node (node (lf 55528894341157) (lf 14630469649) (lf 55528894341157) (lf 55528894341157)) (lf 106115557187741) (lf 14967070927) (lf 679987)) (node (node (lf 8560118009301034107016) (lf 126456051843126) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 106115691421873) (lf 130307497435301) (lf 4612235521360850026556))))))
set_option maxRecDepth 524288 in
private def p2479041 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xecc16b44e18f520ecc41140178172244447c80bf11d2005c1908319063e238447288f105f20a745d284e1108e2e8a270cb4916362cbc0e1890511ea2f1200bc8f9017e23a448880b9003a006c00b87690ef22cb43df89190f861da45b084e1173623c2270c84710b6215c27047bf8f861de43b4801d00362cb43d087bb108e213c42484e1921a2f4448a4019832a198c301401791f202fc47489110f4202e446d88d70f7e23c400b891907a62d24472879516c21ef44238019122a1f64420883f0b0e161403a87110e3e243431e8904803323a4478891907a62d24472879516c2211c46d88d710aa24342708841107e161c00c44e191d223c448c83d30fca2d5c47640198b0a2cca00bc8f111b6235c00b80190f261e543c8890111ca245414e8b4906460e441e783d105e60b341658075016a02cc0ae8197002a016422586cf0ad611fc27084b8803323c45b08847109e212448689150032239448a8b6f0fbe2d1c47640198036006457e8b488f7f23e405f88e9122202e45e587930f2a1e445a2890111ca24544708b590f42236c00b85630f7e2cfc42887a10fba1f7c47e88ed0ae60ebc41147bf90d61efc32b890c979723e44888bcb12322d84423885710b6245448687d916df2f44472801d0036158c5b7881497a3236c00b8bd10ace15a402c86cd072e204a5e8c8db002e20544088bbf87320e5c5df4bcf8f4216fc31e8bcd88ba18425e5cbc112212f2618c8b72978f0c643ca8bc0978b1e743db4bc3832a198c2e586b30c052bf606a814515f91efe18f88470f7d2f063ce8b3c96cf0ca45b34b4386522d0a5dfc6cb00b12d665ac8918977b0a7c1bd82ca977719543e04bb9861a232e3d187ba912f232c440c0611102225a5dbc367066d2c363cc8b0c976b1e2c3464bb3874e208a5d4c7a517512ec61c38816904b15bc4124baf8d8e01625d6c6450f712eae1c8881497531bf440f4ba78dd2207a5d2c7930f22240448a819507220b2a5d1c29d11b6235c00b8b4516922cbc1e783d307a2070c48c8075120a23d45d0884f1092243448a828707222bf427282cb02a2079c0c880590d961d925d0c7a10f6d2e7e3638764973b1b2c5c34b9b87a62d225ccc5b70c212e5e22e85eb8b6e18522f2c5e50ed617aa5b1c3c716c52e560e1862a96eb0a941ee8b7497271e9c4114b9184d607825c7c4d30ec52e3638e883c968f007400d8795168d23d632188f49717070c5974b8984ba01d25c3c6cd00b12e1637488208c331bcc30c4b8385320b5a5c0c7a316ff215c5bb4b7d8f462dda5bdc14107dd2de641184c110412dde3c887ba96eb1f941aa4b738f2a1eea5b8c79116d52bf643788db11ae0f3c1e88075002e0e4414e8323084a0b2c179823302ba078c0cd828b039e1b14272865d15fa1d6a5b7c35d05652db6377881e96d721243dd4b578f2223c400e8b4916ad2da61c88323083d2d9e143842296cb0e1c1aa4b63854a0bc25b0c7a10f752d7e2b9882296bb1c3c272876096b70d843fd4b5991b6005c3c987950f22240447289150ac61f644308b3f902a20441cb8399167d2d5e58688e496ab1b4402c4b5382be08725a8c709107d2d3e2b58810969b1f941e68aba96971f7429f4b49853a0c8c1784b47852a0ae25a2c8db11ae005c3c987950f2224044728915053a0c94597819503760b2c1678397073202cc02c8015089e1b3c2e6860696870a1c2124b418dbe18aa59ac7d916692cfe3678058967313dc59c4b3d90a21eea59dc4910a892ce62a7853e966f0a1c0fe4b358e1220f2599c71100e92cc61c98058965f0a7419282f2965b0ae44724b2b90a21f02594c84f0f812c9e3c987bc9153116c30842bb919e22a2159c2b30ede0aea592c32305e52c8e384862e9643218c4084b1f908e109258ec6bb0fb6204a58dc3d312312c6622e846e962f1eac276857108c2145a58ac32316212c4e384876296230e442124b0f8f2a1ef2586c29506ce0ad2585c8490f712c262598058960f16dc2f14b05889e143c168838f071a0162577c4a915dd2c0e3028603096a1b2402c4af589a62bd2580c71f09a601d257fc2190d292bf6130870b00e92bee3ce882095f316e4350867295ef1a845794af584c201d2579c79906de21343fc4af1835a184a577c4ab10212bb63c683450a7d2bae2ea878e95d3173c3c74ae78e1e217c41e4ae5836206cc43cc87900012b8e18387b895c305c4303409981321e3a56fc4fb0f1d2b761aa81410a7d2b6e079853e95b302fc16c4ad7835a0b5a56ac0bf0a312b4e1a4878e95a317443c74acf8aba0162566c38b157d2b2e3468695047a12ac02c488f84ba05ba442c88f10f7011c43d888495931b84309487590ea0002563c5d709221a4a562c001008e21d44688882958719242f14ac1860e2a7a55fc6c30d82016255ec48f0b1214ea55dc29f06f60d5255cc79505692ade31e87b6956b1ea41dd882095671a9c558c36f0ff12abe3d5861090f3018443c88d3111d2ab6447806095570c1c42b87b895530a643c04aa7886a10c434547c18f821d9c3df4aa5837a18b2551c63d0f3e1ee2550c1c30c592a7e3c986490f712a764f3863d13d52a6e18989f4953327d454bc31d137d2a5654989f506262762549c301060e2772548ca9114d629d431a8a8295232a44532863d14d12a4631b864914e52a3e07a800300b1) (q (ReplayFast.packedGroup 6 0x32c60de862a995f172c3f4878e995b1f6441e4cab853e1e3a404c80912f932a62e481950cbe1812651c3af10412026404899498f70a5415b4b118b72178a448c89100c120264c088090ae62c444ce4bd58c662f5261ac45d0a352ece32a87b69013328c4c08b11133a1f3c5d98b6119461e842d2884f10a221244c889751332202431987bc9013021404180810eca202440786df08420e9c4134c178cba18025d9cb11133a1e842b18bb2962b0c7c186831912ea25b458a896897670be42d2899910922ecc61a4b118b4a2c444b0831f180e25d2588cb1119462d82588c5a5010a020c5888ca90c66158c4cc8855132225e45eac7630c862f52588c5a505f2305c4b48cab162225b463d8c35986a25d2655c5a51332215c4ba8c0712c132a66518ca78f421ef2652c3d31085328e3c885631331315e04280830c66315a650c4ed0a31327e379881e993b0eec4114c9b8f26178a589c6330c8619544c48b1313212dbe4318b6e99331c0c4224bfb8f8e2fea64bc78d09222b1c1a78544992b180430f843e99270c045514c9182e2178a647c4ed15a932363e487f6981b1f2c6064c8b89ee1e3a5c0c30717012d6e3e58b5a99131e443db4c878f222d82642c17d03b9320e01d81dc99030a7c1aa4bb38f8a020c0408bb3084531fe1b78c7d8f321fea63dc0830102218c5ff4c798dc231de2df861098eb0a4c15a4c73854a0d4a638c0b305a1316e62d878e98df1e6c0be8b0698db05f43cd82b498d705f42f346858d0a0d6a404c08501061d8c404875e98a31f346284c698d2e1782633c2930f0131960be82b498c709ac1fa45e582fa1792630c5b70f01317e2e8868a9623020c04082f9060e2c444ba4b158106020458a4c5d98b225d2604c7ab1811316e00780110bb531665b0885110ae26744cc87a1010a020c3de8b610c66216c4c88c578ec61d9438486c5131218dc4c24c078106020417c830d180d2b563d78ad498ab09ac39b4c538d42178a628c6e3103d313e27f80f4989b16e434c85e298970c7c624c6490f81311e2c7883c988b1e0c621c1c90c6131060e4862c987f1f742a9881495871e4c5614c3d8fb2217c4094c3b8fb2217c4084c398fb22042618c5db0f1d307622e8c058de61842600c7e5107d2c7e14c82d8809301244ca404b86360342024c171131a16e42ee804b00922c7c4ba8c0113321b6c42b8c37131230143ce8c31183a2672602c793180a1edc3288964986f1e4c619c79f0c6e1eda600cb1f12ea1e4c0b88c331802262431b87bd186b0c7c4b04c018f2630d43de82f9060e0c74600896c986b1e4c041807f0c6619443248965132207fc58982f9167a2672619c7a112f930763e086330c923072618c7a312da1e7c4c482f9063a30064b2808300fe070c0fa4b1f82e22634041808118022c7c4b28c310f3a1e8c4ce896d10c60c9c5ff4c318f2616e4041808100fe30c417c8329064e1ef43dd896912da18cc31b8649108e0a4c0fc89891322068c58982d7133a0e9c1dd8421070225c2618c083010201fc0fa81ff034618cc3de87b7108e10941c889690602305c4b6899d03862624617c6f30c252c7e3c98083010205f43288969072230bc3de87b705f22c7a617c391010602043ce87a3133a25b44318c2d86461092600c171131a16e42ee804b0092266436d8c0112f9302e19087c0980b1e4c041807f185a18cc60281ff108e0be43dd4c018f26020c03f87a1180225946168633180a07fc4238c0a985b0214041807f0f7a1edc17c884710aa07d40ff8991034619843b089890dbe184a600c7930106020432887bd0f6e0be4185884710923002615c1c902dd30a6221845508dd309e1d482d8984b1a843fc4c1d983a2642611c7d51551308605f80d2983f1e4c2dc86990c921782442c88500c130760428083009601243848b130db61d7a60dc29305b130663e686f307662bea60bc08301020c4c1808c0712e9305605582b698271e7c3de4c1186260a541af8ab896270214041885f1625220e4418046980b021404186330c923012607c56f0b6530361b387fa98170be45b04877874e0d4a43ac87710e9302622e8516980f2ffc4b64c058eca2642601c649132130064b6899d17ff0f4c2114bfd862e2c3a5fdc69b0fed2fe62dc88bd8d4217821cfc8d111790e761cf805307392fde27b853e969f21b45fa8b310d962d3a5fac815102615b45ce4b9f89ce2e7a5f9c327038607f2598c39516612fc625884ad0c012fbe38681c70c552fb619382ee97d32fa45f5c5670d9e20425f4cb5517cf2044409856916612f96577849297c720f442083d715e92f86072853c978b2f145efcbdf138a193451c4bdf8cb2192c4e54bdd8e1a1d8a5eac70913112f165e28a6897a32f4436786d117a92f6e483890317b317243024bd797a21b343658bd5959e01645e9c39510292f46408881307262b3a5e5c315007603525e2ca3f0ca627425d2cba51476194c4e64ba58c7218ec4e24acf8abe2b3a5d1c3d5170f1c444214b6f87a61f644204b5987220b325abc65b168f0c743e04b45822e12dc5c34b3f850e1072599c28103fd2cb60dc81fa96371e7c32187b695fb1f44411490d8c661eda47ec7950f7123d631987b891e31b7c40f48ed8f461ee2474c7a10f71239632d87c091c3068c16b48db8472016246bc6510f711efe32b87b88ef3) (ReplayFast.packedGroup 6 0x11246324d99855e00cc01a82f49b07009401182d29a6700dc01a863098cb1a2c4ae86dc984b181c4aac15f12a923a632b88e897d305f45864bd7859e0b3411c819a96cb0a541878c6496530ea418183f49617124421f495d8d1608c434a49598f5a25424aac22d0331254614c83a906062b5a4a6c86d1b0525264378be8928b18f459449418fba2f5a49ec859156524d63e38c248c331e9430c49318f222c2a00ac90f002924b647d8934925323cc498492591d624b248bc917125124864898924923b246c49048ff92162472469c8f711a5234647388d0919f237c46748cd920e2332464c903119122fe47188be917323bc45c48b391fe22ca49cc7df16c901d646e8074914f23744534031804200c246cc0251a6500f6010803c80eb236403a400d801a01d2005c00b00e900260048074802b254400a4935927a0052498c935002924b649680149253256400a492592aa0052490c95d002924764a6801491a724e400a48d192520052467c921002923364a480149193251400a48bf924a005245cc931002922ce4a08014914f247400a406b80d60052034c069002900de01b8014806b00d400a403180620052036c06d002900ce0198014914722e4459406191920182000c8c90001221e466888690ff233443f487d919e21f244cc8cf1145225646988be9127234c44c488991a2229a030c89500c1221e4498060808f221c023487f9112011a000c87f000121f643e80009b2f18f43218a3e95ff17643f48afe9b2b1f9c6454b05804e2c125d7c7e9175d34d63d58d34992b174c64a4ae5805a2b926c9c7d90f1d2d160408b449a2700dc6894c5b813a316a6c8c855153d2f8e01b8be297af21b45eb4ab38f2e2aca57bc7c715ed2ed63f48bb49abf1e646af43c38f520f0a6b8c5cb1ae1345e3ce8d169a2b1ebc68a4bbf8d8a2efa612c797184930664288c18979f1b845e746198b7e1862585c79d1615363e3ef88149a5f1f6440a4d1f8c6a34ba688c0371a2131be1538d1e981b1e646064b65853e2d9262bc63b18dd2fbe42f8c569603219c5d144458baa2fba139c037160109c603d827084df01ec137414980f609ca056c0790291006e00d80ac84db01ec1364181803a06020c1c01d030506de01681b6836b00b40da401f803e1112223c01f088d137603e84dc95cf1f645734abd8fce2af226fc07d09bd2bb63c38aec9a8f1f845684af38f8a2bca57cc7c715f134ce1168d469a0b0ca46994465806e1192233c03708cd11a601b846889d3021427440b7804602da145c08305150a260418288851f020c14741538102054a01ec03100792bd601b8af4818f00cc06340cb8066032a064c0330191074e01a81d2839b00d40e6428d81060a320d0c0250341074601a81d083ab00d40ea41cf806a073a563c7e7158d11460138450833f00940cf419b804a066a0cec02503390666012819899c3129c6704d039a0a340a6c6c2a51a59362e02b83a49b13123c29d4d87874e2082668c45d0ae613b46684d858d6a204a6c1c7df07022d142124d8189aa131c3b14d7f8eba13243b24d7d8f2a2a8a6bdc48f0ba21c543454d798f8a20826bbc19303fd35d62b9881e9ae71a5c3fc4d718d7a1a2c25386009adf04ec1aa4d6d89ce16ca5a2c813168a20526b5c6b70d7201626b4c21106a5223644680609acf08c410e4d658b0a210a6b1c45d18ed35861bb87fa9abf02ac1bb82b6820f041c15b4d5d82be0d4a445c0471192222a6adc5731ab313b428b4d578f1a0d526aac7c71aa71a6c3fc4d518eba12c43b14d4f82a210826a6c7c50ff12ed65da83529a97085c1a948bb91a622ea6a4c3811025351e0af819e9a8b059c0b283529a871e0c3c585cb0b9e08741a94d4186ba1fe269fc22d06a534f60d182da8b43168420d4d3b8f5a06c42e186129a7308641a94ab982e22ae269bc3010f7134d6308877b0a3534ce0ca8bbc975f0d6c1a9810f15951b563648bae8da71b4c02b86d498b7027c62d4d318fce1a32697c5b70f4a1ba43094d2d83860bba695c64d18a934a655a88211a4f0ebc4fa4d259a4a1ea43d78a549a4b27e43d38a089a471e843d189f89a4329e43d38a4a9a3f072417b4d1d80aa014c36b4d1b97ee14ec11e810f15de01621f5c76d0ece34521f4c3eb00de0fa21e1c3c31a3315ec4114c418baa310268bc84f0f71345605f851a9a27119426284d30ebd34461ed8af49a1f096c10e4d0d8ace15a402c4d0b80aa015c1cd4d0982820fb2683c69b0e6934163f187eb143d340e53187e5142134063d68cff8b7e1e0267ec0270c0933ee2df861299f30a6467bc3a905ad33d60c4860299e71eb456b4cf1807611ba677c7ad0c212e2601a8b8899db1c441ef883e99d709f4388876299d30a5414989f299cf13b43c04ce58b6e16e45384c238f5e308a446c8d11119338e14a878099c310c424a4cdf804604645ce4bbf92062efc4f24cdd8146034266dc1391081336601180270a25335e3c987b699ab0a5415a4cd387ba0bda668c7ab0a2d333e1498ad899831f1c6604ccd8f8a1fda665c2a50f1d33261b087fc998f07943164cc58dc219ca661c7d11569330635087f6997f02cc1664cbd8f9a2082344c68906b532ee04e80f4992f1f7435d8c969973172465a4cb78e2620f265ac29d0f1d20262a788089967154c4044b3590be2cd2630c4ed18c1))) (q (q (ReplayFast.packedGroup 6 0x92c16d4e1b89de115428d4297814e0a5c15b4ac98b7e2b226e9c5fb0bfa12e2606c7870f16374a1b1ce1b06ce3b146068df706c626da60ac00b001a00ca606cc0d136e26bc18b8e3a981b0c545f48df714d50d8e1b18a5089471c043154363862a30546068367161a05c43e887f906c6264c4a989110fa21a5c2518e3f1c22397c53a4e1b9d8a3b4c70d835d075e37dc4898995145e2cc43658995122621ac3e883331c1a2d3c71a8a51136e1e0c52f83150ae6327c53a8ed71c7629aa76bc44f182d3b5603e807708e625da769ce1b075e37dc517886b0ac6383452088190d2e1b14535817d0b72194c2f14e9988823a62768c57314913b3e14284209d9b0a143b04ecb8d8a295a764c86b10293b165d9899f1792274a734c319133d388e3748ec297672ecc7628e231cea3b247638e689d9315cc5284e698fa2264c4888e69136d3b165d987d11c463b144114ec7862a26da762ce750fa22db44c989530fa239bc4c9891106ce26dc74686ab0ff13aee32d893084d309a41fa4eb7847a0e6a44bc42f08a115f644b857c99df16fc3798cee9d6310dc757c4cb08c938762b48814963b05f462648098fb62c7435d880910212ece70e89d313a22ecc4e24e1d9c3a3ac47118eaf06663aec73a8eb714a13216014802d190a250a761c07d00f61cea760c7d1077a3aaa5aac6cf16a93afe726817d13053af658e8a5b12162f4275dcc511cea383275ccc5114f92c7658e85cb0d76009401386069c472a0c51f83171c4530162df8c049d6f265448985731c6a297a71cc7db1c713ad6017802b0a352f463ee8bd084e307840ee824304e12c763ed8b1d072a2522759cb3110293ac67588e1d9d660c3c3df8a2f075e3872759c30f1506388c51f430f862e0c3c5174c6386be318a70eca2f06be3872758c86f1d5f2a2473a8a849d5b1174308877b0a2d3aae37888209d530da4753c6ad0ff13a9674889dc9d4706b45c141a78b86069c3094ea188623a7e25384509d3b37ec3dc4e9b9ce6144a74cc0a30a253a5e2e4866a86cb1f6c1b24e95888211ba749c4a70a853a461d78afc9d1f16d43c04e8d862a30541b1887a9d170ebc70cc35f1c313a26229843e9cf339e429d4e878d661802742c60712aa1a4a741c2a90f1d3a0632e85c90d8a180a73fca7d0b7229aa34ec0b905b1136e26d869d0e6939f615385d90f1d39ee73985429cf304ec2a14e77839618c273ac3170f7d39ce0868093016d041e14a810686cb1aec40b410786ca041a738c35f066d305614a8365182939be1df83bd1559385e14c8e169cdb02c408f4e6b8c8a24c2094c9690012003400588d081bf18cc301408d8252023406f4e69852a0d9c60687f909460d8c6af887f8a9a21fc4634e67801622fa732c00b1241398e05c80d29cc31bcc53a417382e62b1272fc579175138d63ee85591022205427b8e351a3539764f486e313d5396e36f8cc29cb31f7440a88130da22b3a72bc5cb0c0539560b2821a83b7068c0ed4e5394660ea45044e5196222a02727c2a705522472726c07700f60782725ca690dc6299a724c5b914990d8e1b1817919a9391e2ec820f1a6139160068009006938f62e486b31c79390e2e586bf0c0d390601d84729c7f172471ec65d0c0538ee0be8cd49c6b0e545988aef096a150c71a85129a371f7440a8d1b102138e655f88129c6f13346704e3581263702719c239033138c638086289c5f1b8c661487d8dd2330a27ac4f510f938b62b68abe9c5737e43dc4e29930e251c4424e278cb628e2712c3170f71388e32d87b89c4305c46084e1f8c0a180411d81989c3b274c70c8a8297cb1f6c35d8be51a1a2042617c1ad185d2f9636885cb0fb6204c11c822f0c0e1a34349844d099e2f9270dcdf715113866135830f07e9385e1dd82d89c2b134c2324e1389f2113421f4e11877e0ef44424e0f8f160bc2706c913132a2f9c53e4e0b81ba2b12704c91b133a2a045f38a329c0f16e43c04be78fb638042b6856b157e2f9a4c0c981001a002400588b29c0b16dc2dc8a590e26296a701c7d10fae298a700c7db102220541ca8abe9bff29343898a4a9bfb0d7466a4dfb9bf60c7418989bc9bf7270c18b89dc9bf337e4185831713b137e64de8301137d37de18b87ba96cb0d7c5b24dbd8fa21f3c5084d279a4e36f26fac20b0d2137ce1d4836107e937c610c8bae9bdf02d41c782cc9bdb02fc28e4deb9bd626fc19089a29bd70c34185899e9bd3280435089fc9bcf1edc3ce87a314113796537865113ad378e36a80591bc3113c3034ddf84b6097c0b74ddd838e18c26edca6b126a29f26ecc2191ad61a326ebcd6b0d15375603984cd1ba71a544ae821a9ba31f2c3e38a169b9f348c3db4dcd89a2133421f4dcb827e032a6e4c7c90f8e296a617c5bf0f4a30ba6e3c3af077627d2693c823193a349a6dfcdbf1b8b2a043508a6e9b8732745018c511401370609d80f49b7f2a046dc8a6e917b339445e4dbd941613844f94dbb91fe23246dcc5b90bc1368e6d18a7b0d4229a267ec02519f932763d48c9c9b6f009401182ce9b6b17646d9c2a10f1d36c63a2874d0d1536be3e587c5143d36b627c85d70f1d36ae09f80c69b53174c3144da785421e3c0b182ca9b4b0b3416982a10335368e34d86a714cd36860018005055d2b7e1518ade9b3f1f243e58a109b3b08ac3464d9b8862) (ReplayFast.packedGroup 6 0x1c00180050e3e233438d890b0e22013c0138051004a1e0c3ec86d90c0e240c7868a8e804323ac0278027000a014401280750e1e1354267871d0e32075410e88291a9200843c187d91e2100860038005000600544668f3d12161b7c02780511e563c8c01086d91e6e3cec4684f3d800e0014001863f11a53cee0038003000a23343d68007000a000c4908f33161d3cc63d681ad1e620b5a79cc3cd07020d4a79bc2bd0046009479ac39105a13cce15e82f906023cba798c2bd05f20bf4797cdb711cd00863d685bf004e008400380050006009430486331e5a245c409884107fe0ff40fa8af1117d3cb62df87c712261eb43c887809e47001c002800305323c8c1e688b89e571eb448585bf000e001400188631062245c4908f230f221f1c3c04d4990d23c3402680031a913c661e688409e231b6430348299052244a6a4c8411e220f3407a4a8f8f5a16fc003800500061f0c3ec87e5122e23bc3cb8aa8905301d438c890b000e0014001870f12061c744668051009e1b5c475821d09aa2a3c78c88291a921f0c3f288ef053234026a4c8eb000e00140018f231a021f1c3ea89171a9222e2791c2bd000e00140018f2290530af400380050006218c41489170f8e3404791c299052622e44738f1d86f60d4a78ccf0d10d22102786c007000a000c3f18f0c951f01d438c8051009e1c7400380051206242c00188cd099e135447588dd009a20dc1e688ef151e0a643ea8d011e2313ac003800500061514786c8b309da24b2680c7931a010af678682bc9e17218c5f14d8390c232b2170c34304350af6003800500060af400a8921122e215417088b9053e0a9446888eb0f460c046c14b6d8af22db2782c1c11e0309ec1314da18f0e0f344348cfd8b022102170c7cb05c2001c002800312420af400a88550f221e343fb854719b1311e437881496e306fc1e782f485c3001c0028003057a00543c58027004a3c1215ec2bd10e223cc5b882e1108e3c04003800500061eec4904b71800e0014001892106260c1c7854ad7842e1a32170c2bd000e001400189210f3a219448d42bd800e001400189210f0e311c15e8ad70f3a1e8c48d892505c220fa56bc2bd16e223cc62382f91e02001c002800312421e1c3c58cfd123620f441f814115ae240c6d08f1110ae18cc31b8651122e241c4718ae70c56070403a4f11800e001400187bd12412b5e62382bd0f0e33f448d883f05c223ac1d382f9000e001400182910f16009c01286050cc6197445f8ad7119933f65b888f3000e0014001892110a2368215ecb7111e6311c17c8007000a000c49082bd12361e744288d8299471f4465142bd988e0be47808007000a000c490878b004e009438488cd0f3e33f430389030c6e1ee45b888f3188e001c00280031242013c0268857122e30f479182bd067a0e6a67ec0070006001438488cd12421e7c780878b0e7a33f448186370f793c060038005000624843c58027004a1e443c9891712061b143034b71988e2dc448d8f010e221c3c03a83d71e453c063c38007000a000c41f83a705c223ac4678f1111f52dc662382f9000e001400189210f3a3c045b889169e033c6400380050006248462387871756204440a88d10d2e1b1435a8f011206242c19388bf0ca23caa78cc007000a000c4908f191092158c48b4f19800e001400189210f3a368662382f91b07001c002800312421e2c3dd87c10f2618cc67e8902988f001c00280031242360c4688795188e246c3ce8da112523c64786891710921eda6d0c007000a000c490879d0f2a0c4c59e4c479b061e1c7918f1d1b42009c011878d0a261e1c3878c469e571e540be8b109e5300840128f169e33001c002800312421e2c01080250c6633f448186511e313c9e3ca88d69e4b050409d83569b4301d467683e31b412b9e2c28ae69e471e1c41f88411e431c443878f1f8b0e01d278ec3e107ca3682465c30711953c6e2b185129e33238c78bc28703fd3c562a387fa9b0723ec6c1829d11d63c4446f4f138e221c3c03a4f11800e001400189210f460a4405f830d05b1360e14e88eb053e23bc6c18007000a000c4908787074e0ea41dd892912360e4441f8841122e1c24388870f0e061e4446680751216162c2df88fb116613b461145bd8f5a0b5a2ddc5bb0b7a21d2787c1ad0f5a184a594c26b16513c363c6856319b13bde22e85bf1ded3c2e492829d11cd3c261d48efc9e0f18e42db8aaf88ba2aba782c6970d4e181c4814f03899a150a780c00500060e441c082ae9dff0c1477ec7af15b13bee0a9859b026a210277cc397102a20643c3823b05953bde3708aae9deb1afc35e80589de7015402986da95631e645584ef18f56146a774c7ab1dd13bbe22e8d149ddb117c23088789dd70e5c1cc80589613204c408839707322c2246dc8131022180c08e88da9dd31174773c6470c293b9622e83ea9dc70e241c58d0d00b212d44084ee186de0ad276fc355045e0d6a76ec1950c052c763cd8b1c9db7178c3be82b49db31f941ee8352803f127c00f4ec3832a1afc35e82cb059e046402c4e318ba238c239ac5b70c6a1e9437486110f8a212c37487a5103e12fc76d802f10423b6409686350b6e1a9c3cb8ec30e6a223446185e1097e128426e4edb8dd218d42db884b0d4e1e5c39a846b0bc13b661258d1e9da71c744224e3b85b2)) (q (ReplayFast.packedGroup 6 0x248445f86510f81340668086129ea71e6c5b24f518e6a005279ec1cf04be3cf27a7c4ed1e9d01d603a80209e9f15cc28c4f4d89ca1d6a7a4c6330f813c7e01082bd07ba1f9460082ef1082097c78f4f3b87ba30025afc7cf16bd36de0038003000a24840038003000a36dc79d892c9e871f6442f88409e77009448180050006001c468879b16c2237e17c8007000a000c4908db711a20c6446f4f3188ba3bc26dbc2bd1b6d2efe1e98d2c96ff070c696824303e92de629d84c989aa1a2a125c125024e208a121c253051901461b387f8804f21143a28840804b009c00380050006009412589210486245c42a890f16f2001c00280031242092c121891710aa243c42b892916fe22fc26480510f22304c4664243800e001400189210496009c0128f2f121e090c36288bf0c0e38fc02884c9119a1e7c5df8f3112512efe797890f108e0084428891b15ce2efc03ac3e307ca01d2798c023161e2342797c84700420af400380050006216c427892912361f645b783d31e3e161c41f825f018e0bda125c24b12253ca612e81ce9e2711943184d0183460bda125c007000a000c12588bf099201443e04bbf8f06008415e8005107e21047898711027e242e0e782f691df23f446848eb90ce23ba011c021057a008c0128323059d132615e82f9062e3cba125c007000a000c26488cd04961e7c468879511d624a45bf801512161eda5bfc021064e198c79448ef87a620fa475c0050006001c12588d10f2a1324466879f11c70c4c3dd48dd86262a8c00a424b80420af40118025064a0b3a121c6c51e75056e125824282af056c0ab82b48487090c1fa44c9804e00946804021857a23740118007000a000c01288eb004223cc26488e71e8624843d18f4d121e3d3c48182d111de238c79d8bbf16fe245a477c007000600147a7890312423d0c02888ef0f812de632e8bd891df001c0028003124213244738f4f12063d344878b79004223cc475802510ae245c7a486c511de38fc14c8f309e9f23ac0018005000e24843c987a31e8623dc32787bc9e9b001c002800312420084479885b1e86242c3e04b79800e001400189210992239c01088f311d60ea445c8f4916f13d2e2b784e09e930af401180251e8f0e1c1684f458fca211278fc5851e3d3cc679888cc9e87132447382bd05f236da1b6c29305f62382113c36d056a089c1fa4f418cc218aa79fc21706b53cf612b868c8d3b0a4c17d869c9e5b09841f74f2b842e0f7c1ad4cd986de21341fa4179843a0d620b9c17902e5145e2bc84590a2d31fe3718cbc96f32e0448b44c98992237a2efc5df0f7113260018007000a008447589210992151c63f8cd88afb208c5bc857c99b31e8c5e44c7f856223cc027804d000e0014001884710b6214442b890f1236245c697839b0fb22b9c676807507c2176a264c007000a000c49088eb0f46008447984c911663cac48b8857179113264758f2d000e0014001856f0992246c2b9892c8993001c002800312420ac401088f30992245c42b87c918fd1326027804d0ac621843ec8cd9102a3c441cd8efb108216cc1ef83e1099201d2010c02112253a3e3cc87f880433a3c15e8023004a0084473837b05a11be637c888c80a3009c01286330c8a01425edc651161d23ee26586308043008448d8bdb109223ac18088fa9d4f0dd47534f3b804e0094331860897b723ac74780211236001c0028003122e1f7c1c08bdb121e21b479cc56310292f6e18087950f52213c5ed4f2b804e008c791c5591e3713dc2894b3f90da2cfa747c8eb004223bc46f8007000a000c490891b07760a643d4830d1e35340632f8bd8963b0eec483c2991df923ee3c887a90f75008647582bd0046001c0028003004a008458e8d01122e3cac1d38839079a0f541eb807511f6239c1fec2cf07fa0b4247dc003000e00142c488b311f613b43d784d111de1f2c14c87991e46241c47f8e8f1ba9241e14c878105ae16d42df81a30c62241a799c42908f93cae0018005000e340448b88eb12421e8c79987911e56211c4338bdb00293cae0108f2b107d3cb664788fa9e571e1458e80270046163c2894d0180422c7443187d9107e0f541eb858500e92c7601088eb000a000c0038b1d11a23404791c301122534066808843074e00140018007163a234449088df0f460a4c78dcad911f53c463c2883c9a0300140018007163a2344423886310ce245c49080150f321e8c7998bdb92161ee258ec2bd0046009416782d1163a0ff44214b1d857a008c01282cf08260b42485c633004e0094324863d17b501465ec890680430084028882987ae21a42edc587108103ee3268b1c80a31f8c02680030fca03ec41a802107ae053c0648142804323ac010871104b61c6c38f88290bb601440038003000a233400a88eb12423ccc31e876d18250146485800700060014466804f004e008c0288f2b1a021e247888f1b0db13c467918007000600144668f2d122e158c4084f0d90aa1e443dc4d01800e000c00288cd12163c34791804f004e01440128d011e21352642a8aa29a03001c00280031e6e234448987ad0f2a33fa2edc8eb0042096c38f80070e36242c00288290bb635247868f231a013c3615e8007000a000c3e387d5122e3ce445c4d019206001c0018005119a23ac68089129a930af4275878e951f1eb418587be9053) (ReplayFast.packedGroup 6 0xe544874f7f870e3df614f83529ec71f847b14f7b8d3219ca7bcc84f103d3a7e5538e9e9e530bcc79482f09eef1e9465e4f758fd208643494f6d859e0b2c08c8f6c9ee70a7c1658f7187060e1402c4f6f8542173c16782cb0c06181408c84b51edb08f402c488f8bb219ec11d888f175d3dae15582ad12493da61ef871b10893aae1228eaa9ecf216439b4f658b9e181a27ac4b7023a0162279c4f309e93d6629d853d0fd604c408580f49eab3cdc3ef856917a22c941c488129e6f1f7c40a881107162c92797c7db121e0e6440a4f21902a20643c287870a2617fc1684f1f8cc23c0e0e0862a9df3218c3ec8ef78e3e0f5441f4ef592da002c004800d12493bae43682870ec93b8e7618a3110a22a32761c84910ae28ca67bca31143a33dc5034eb3854617441508bf5053a0a7c60684ab086210dc3148631039a32a472cc6610db9391627b8f0317ed38e604d8daa919f2584005800d0012233a601c29305f60b5a5f7c78d05de0bcc09e80c696132fbc601400380062c2271ac0031dc538b60018eea982b000c60a4b5580062d52700c0031de937c60018e3897cf000c5f34de380063b0a46dc00311b5346e0018d1a9bb3000c72c4dd7800639126dbc0031c6936960018de297cb000c5f24d99800637626b5c0031be101ae001806a9a67000c6eb4069800601a2019c003006534360018d9880db000c0364035800600d201bc003006d2fd60018d32968b000c5a246d580061b525e8c0031a192ebe0018bae973b000c5e84b4f800635aa598c00317e92c960018b9c9607000c5a7494980062522567c003166125060018940959b000c5674acb80062c0a02cc00300b12afe0018aca921f000c55f48a780062b32011c92100061e1c2b1890f102a211c0118035006e1e2c453862d119a30dc464490f8f1a158c48780231649229e3c38563114e2054011890f0f1a2c966c6851302322c926c6c4b508a130e62288512914f24843198847114d008e0118920958b18fc77b40238ac6243c36786c5002a2b14423802297b71f3c6ba4b25857e02da487c5630f0e2044423890f002a2484562c175114d2536253849285c308bc1704939846a0a320bac0030f1600d401b86330c7a05d248dc10f01e9244e2278512921f1e1c47bc56311bf21ac40848a78f82229c3db87910f2a245c46880fd053a24a41838924914f1e8449648058cae192445f819511910af6116821a82eb18b446640fd90de000c07e839100d6237c0ba8329051608dc40241758006237c07e839100d6229c15e88f70f0e204c0ba8237096e0a2c02c86d70236065416948f78006229c16582331a190af600188df01fa0e4403588a71032380440a8ef90f0e1f6414582cb123a065449088c90f260af246fc003072201a401a803300d6237c2b188150f0e2c9420cc7d90831101e1c88407022e044c40a88f38f0e0b3246fc391084224840a8800301fa0e444538e39100a2d544648793057a24743ec8bab0b2a210207ec39110da03f436688058ac6206207ec00311be0c8c19480fd10da0e44034806b114e201440c8815173a1b143c387d90fbe066c1f882d1101f044c21048058006229c68644198fbe0fc207ec00311be2484453894110da0e440348405050a106407e87df12722eac08880f681fb000c03488a701fa23cc5ce8743100a02d408f4805900a203c41f891c91e7000c45388f691bf000c453886d072201a401a803300d6237c143828511e623de686881891e7000c5ce86c503363694165811b0f0e205246fc00310da0e444a6841d084a237c5a28b9d0f0e044c16648df987a204c3c382f307e121de18088ec857b00542ee86490da6345c00188ff0f9a1b8c4278afb074e1e7401a803305f20bd449283bb07660c0445c892911a20a7c1c087df0579203e0ba880f053e0a7445c8925077615a4001879d11fe229c5ce80150dc6213c65e480f8006203c25b88a70ad22d545ce80591192005411d87930c920b2c17c8d1682eb000c45386c302ea343447b417580061aec46489210f261ad400a8035006e237c0ba8877125223cc55188cd12071744389863091ef248435d86b5002a21dc49488f302ea232448e879d153d23ce18f88ce91bf000c4538e2c90ef229c02744bf8ba218c2027c003009d0af6001806b11fe359c43b8cbc82b305640db417b90c230e20bac847109e215442d891d122e24a43ec8baa80eb146c25f8518809f21bc5f3402582f605d456240238006229c427885510b6247448b89290fb23aca010c327078e3632003c3d3000b0c9c17a4003800623cc011891280070014001800700423cdc46888cf12420c640038003000a009448180211e6e23446db88f70f42193c587404d85f21ef2011c8df00423cbc487884710a2246c3ec8ae700ea3d0c790883e8043237c00380050006245c01088f310ae244a010c003000a001c48b88df0042246c4248912804300840018005000e36dc01289030046234449087a1009a0be41938bdb117d013601083d311be211c15e804f009a000c1788f1f0746107c09980c69b6f001c00280031259239e3f485d10e2e2b5a46fc0211b6e237c0128903000e00140018f5911ce0c947aa4f638e2620fa7b0c85f107d3d7e09b80c69ebb15cc6284f5b8e8216ca7acc02512061e6c46f8007000a000c4908b6112593d5e3308b949eab)))) (q (q (ReplayFast.packedGroup 6 0x3f4602482f30c5a3f4431550518caa2b62827c69b16112ade3cf8ab6a09b215442b8a2ca0971f941ef835304b621126b7c1411add31ae3cd8c6aa093097c0e65047809215842b28058a08b155c2a15043a08213fc27e89170f8a2472820d03f151a1f24531503f8f8a1f3c530503d950a1f14543503b82e2326a81cc6930d16096c10d50378092002c004800d117140d634586910bb240ce12c821a9e5f01247978810a06328ac4288a7ca05f3b8c544502d8092211c4248be713dd3b9e0d68ee6a057132c21b8492a053004c246821ca04f012424480590aaa039429f5025855a0aac468502380de01cc810c465203f0044063501d8e3e21127f1c1371fc5044e0898152a033050480c501b8cba18aa80cc1391695405e0758358a02b0c344ec48a190e23e0a444c88911411e8e3d18ae2a0271614808c70f1079403e13c8760a01b0f5c1ea8128a0170a1421250098ae6209a803c1410b654016024875d0eb60a142738bd1159e2062801c54719990b7e1dd829905bd400613082ee9fff04fc0a082f09ffb01242cf8151169e1d827fdc3af13b93fe60df8bec9fef080433a4ff58a8e33027f9c1cb0c553c061dd88268343057478081a09fe308e41a94fef88ba1bcc5cc488f8092124424480eb01e60164447806a930b1bcc4c24fed8ade31427f5c7c5103d3fa622e8b989fcf276c14c89d89fcb12a424a4fe3812e03d27f0c049001230527efc1bf05dd3f7608c83a49fb70f8c7eb4fd98e3220f27ebc71b107d3f5613087249fa70124005800d0012245a7e8c13d15e93eae12f8dd78092375a7c3c7911f0d2ece0eb8bb2993f1e9464f4f278bae3c9a4b8c30512e122f633788bc999f0bfc6674c058f4a3012391c049021a0162390c72100e61c8a1b1c1d706c53e1e42a87ba804b00740124eed805e3bb264fc7cd193d370e3e88dc29e4f11fc7c349718f4e25c276dc79b1db53ab63d58eac9c530c5c793407f886a01fa482c9051c5134a63e88d289f1b21647d54f798f3a3de27bdc5b91ef532ce3d38cb28ef31ea43bc4ccf8f5e333a28bc7a70a2d3a9e3cc8ea690ef1e5443b4ed78d8e3b5a754c7cb1d51375626a8dd49bdb1ebc6f64cc18f2e33027bbc6f31eed3c7e3868f1e9e571fa47954b5f8f4e2d7a7bfc7a71e9d37762ea8ddc993b1f4464e4ced8fca33b27bac7df1efd35ee2ec8f7496e31f9c6bd4429864e2dc200fc429003d3b661528ed89c2717347094e5584ae3952170c5f31f1905ae0b582e0857b057c15e4fcf8092002c004800d11993f363538fcb90b22c227e4c0490016002400689289ebf025c7af4fc780920024006800b17e93f164e981c314e92e260248b889baf002c6eb4fc38332181a6c7c3811b1d3f0614c82da9f7f0c8c1e982ee9f7b0eec5c14fbb83462e0a7dcc79906de31d617d8c749f6f0aac3c74fb5835a16fc7744fb38f2a04a26fbc7951bed3ec615283dd05dd3ebe00780b696431f645904fad8fd61e3a028c7cb00a13eae1b08b28954b119455240518f3201427d4c32905953e9e3f2878e9f4b0a946574f7d82ce07325a0c1a31681366e0af819a9a6b08643464c4d83760bba58fc3a9163d09161fb83fb048a09ba603c7d910c62eaa5eac0bf16c11df63be85e296c30a4c16d4af18fc620f256cc31f0f8126761e98bec933319243c98c4c932b028c06a49918b6e184a4c4c15d0335235e18e88d6930b1ea42db863b15e1235e3c988d692fb1fac7be49798dc634aa4bac1ff03fa05740cf496d8d6a20424b2c7a915b1258634d8c54810b0dbc14982b6810715cc604407f889a366a033c45d1a6901963948d3080c7003c07a404980ca01244cc899512fa25e43c887a100ce018c4ba4067809226644be89950f222584032831f16c101960248999108e26544b0897d12f21e4442488570f4221544ce89751322301c3de808501062f52031c08300fe019403180670f6e2ddc31986430c9e196c17c8989130a25945f981ff12da065418081289f471f144114fa1860e0b727cfc3d310813e6e182829312e132ce05e857b0a31329e1938d2c98b313fc07987eb0a7d2e460c782d0962b196401d831b17212c263e583610ff126363718ca2809301244ca884710d63e6a4b8c3b315b10206248853a8093265458a8081009225f2040c995161226743ce8f9f010a020465985b30ade1b1435d8991131a25a64278c50809302140408cb30b662c2403380630b1a1f7440a8995130a1e4c4b48995130a02140408cb30b662c2403380630b1a1f7440a899d0f3a3e7c3c9835d0f7a3164324897513220e0435a897100923352589c6491a2d2c2665987d9102a25f44ca8b1316122c5658a8960961326145848793194d2c4e7cf897d00c6019403389950f421b144c8896112f22c545898c5d12ea0e44587812898bb216c3e04aa18cbe2a824b4c969072231727cfcf9f196605ea7cfccb3010a02042d9806300ce20443ee858c9f3721bc4ba89911f3625827cec5990a7d3e6e18f87c10caa25e27ccc86110293e5e17b81ed05e13e5607983589f271e2c19382f0917b1e5c45e4f9181e6150a7b3c26b1ecd3e3e21a84509f1b10d46c64f8b8f3e3e2632187bc8133026c04c4f878d7a112c34584d3087d2d4e1e3832300a63e14086811315760d4420d87e9049e2d4c1654f8586460b327c1c2870eb9396632f8e589f03) (q (ReplayFast.packedGroup 6 0x141e84489e11822288c40585df149e141c52490b309f613e4496878d0f122c4c52a886317ce29345518a4b1df2318c0b781bd01f6271a631c785043e0e4c118881296272c4c5274c118a0e29242ef8a4f0c922c4661587c0901742245078171101627845888c1114452c462b1880b0a0e29242ef8a4f0c9242cc8448a0f0f0a2c44631881510c642fa631c9e102e237f2588c80b13c213ec27c892d02ba05c42838a490bbe293c32490b30f1a1e1418b8301138e27e45f68c47080620445f3869716222932405c4fb09f224b40c5818717a2271c4058a23180e29546318e75864226aa631c5071492177c52786492166345a405c4fb09f224b40c389c70a0e29242ef8a4f0c922d1a2efc78518c61b2c592856d0bbe27847168ec88bbf141c5248c630d6a1b343c28b03144642cc27b8a472112283c3eb84fb09f224b473a90910ca2177c40589c69ceb283c1898e751c42177e507878d09d61e240b7821f1bbe09647858a550f3a177a785c7851ec1318e2b18c629ceb1ee43cf8d230392292a631c78511bd30ae18f89aa8bbf0a541898c110bbe1e02405c171030e30444f04507a112283c27d84f9125a141c0c789e10312271c18b817121661e140c68bd10f121e344058dfd102d202e0c789e10312271c18b815d0d8a17ec5278aa3149618ac316880b0f3a348c52a827307ca31bc177813f1e160cc2405c9c71cea293a283d0b309ee291c8448a0f0fae13ac85889e1052a202c28386bb149a30ac525879f19fd30ae40585070d8a293c36890b12166422427d84f9125a1e343c48c2b02de06f40e489c71bf2348c3df4c2b82ca30ac10f45078f0a1e2440b85070c0d30ae0398ddf1e25202e8448a0f2162278485984fb09f224b43c687850f124264029811d072a288c18990b5149e427485c86bb101630ac8398a4b18c605bc10f8259217a42fe68b8a54a17b1e1485dc71f107d318e18981bd18c6271a615ca0f074e0ebc1d48a5513f220fc4208ddf09aa087c6158724a1731e1485990b113c2426408e90b5149e42741ca8a230626345c85c50b58d8a237a84cd0b113c242cc3c2878916aa426430386030726141c511881110d618cc85a90b982f6295285bc1c9037619aa85aca4f0626345a859c4fb09f224b43c98795149227840c790b1a1620e5c1cc9098a1631e343c282d1215214245aa8816a11313ec27c892d216242243c887930f2a294c52489e1070e063c8548b55214942c642390b1149e216c42a8a2314a6158c6c750b1978e295442384fb09f224b43c290b1212e294a858c84719da215c51183cd1802210438790af8b0e002a856c359027203da855c2f307dd42a63c680b505a1429e1bf837d00b142963c287890c0e113c28390a3902e42861c5838900b1427e40a881107162d5284ec6551469426e23b8884a1331e2402c8de196aa378284bd093166242561c48bd0a127217c79b508d865e0b2a7aac86b1ea94226844908d1a461eea848d08f149613ec27c892d037a271c32d8a34a11b423431984fb09f224b48478a4b18821e240e48e150c55423e3218a34a11b42243e0508b8f0a1e2438e884509a218c2769c7850b0a3b4a844d08919c627e2844c2f909f613e4496878d2112278418b8313138e288c0dd83c705dd422617c84fb09f224b45f782f902ba06ec5de89c7063a288a671c30d13552f1e3c28849109e21445298a4f1606288a59ec4eb0f1213942cb874f0e8211947888629167a287c5068a15141e020c5084b3d967a279451389af178e29ba59ece030f263394844879d167a338c4d050898f2627c453c8295210f1e7c3c04b3d8f261e7459e8ce313c12cf659e8a251442020c5144b3d8f3a0c7c59e5085875e2d7a841c303053606943bc508185f21ee283fc7970f32279283ec7050e0e002283dd07b0bae176445f507b8fce4194349825b0e0a399a7c0cf81139619145324f818c6e19444e6404980923e0227ac04909e93db60248f6c9ee701247b94f5580923d5279bc0491e6d3dbe0248f6e9e170124785404f8092013a001c049000538d60248e349c5b01247164c15809230525aac04916a93af60248ebc9c0301247004df1809237c25f3c04917cd378e0248de291b7012446d4d1b8092346a6ecc0491bb136de0248db69b4b01246d24be580922f926ccc0491b3135ae0248d6a9a670124699400b8092002a004c04900110036024800c8dab012436a4d11809234425e8c04917a12ebe0248bae973b01245ce4b4f80922d3a66fc04919bd2cc60248b30964b01245924b0380922c0a4a4c04912912f8e0248be2959f0124567494180922502566c04915992c160248b0484e701241394acb80922b2a01ec04900792bd60248af480b3012402c4abf80922afa487c049121d229e02488a6975b1e7c5d650798092375c004800d001600dc31750778b6e18dc2f050758092156c2ab8058a0e7216c3ca8313154541c63ec87dd14c5314e2dc8c52a0df08e40cf506d8baa174c490506b8b9a173c490506984760b42732c049001a3992833c4d109aa3112832c7e70d15418e41f90619f560bda82fc04917a21b6282ec78920b712d425b8512a0b301240ca8edd0c0a12d47b65057950e0ecc5164b858ece1da45c250558f323b12476c30710b21e444764f7180923dc2829c23d04760b4a7adc73f1eb5399e024800d1ccd) (ReplayFast.packedGroup 6 0x70c49e878b1e82293c51a8655217e26ac18c87c0927b1e843ce910f217e070c4ce8a23062624f42e48a49146a193c3e04d838b0a360a49ec79d221e1e842838d9314a6070c7a08a4f217e1e7c3b3877106de24f45ca8d531bfd24f632f893d1491443e4b087a113c142fe423910f07c60f4c1f28a2321a6215c38e8585217d443e42381c3221e293c3848f410f0620fa887c8470386215442d8a5314461f645b78007107e161c8574f418e123d02886c49120c9442e34d80508f3b1e743d08a54a1e743bc87951099f5618b2550c5c91541441e32f862ca20b0c9c8445103878e0d5287fc1c3064e198487f4e9580763a52880cacf103143fe7e88ca6a1fb215454350fb8076034287cc2530ec125863ce87a112c2295287bc32111c943d634c8d2aa1e7050426a826121e30024006891ca1df13540a08261001543b6140821ea1d70f445c4829d06460f3c7f082f2a1d31c5c38a8fe0a1cf1c2c3868fe0a1cb28cc42d8a86a1c7302c4dd50df8ec61d6c11b8288a1bb22640234b1190ca210a4b0cb1107ca1e844b08a530b0e1f64430884092c32c441f287a10f3e292c827829d12c2288c5a48323027e04cc17790dd071a437c870c70910ce210a86fc6fb10d2108a86ec41f0836219c37d8233059525863d08b1107ca1e7c525904f138e25842c390dc92c3215c3d0879f14961b7c3848dff149e195c4b050dd8f422c441f28843108a3d143f08a4d0f42283c1b090dd10ca293a86ec85721b71d9c3b88d52a1b3354c527504f853a0c946964b118f3e1e845888b9b209e0e9c1ee83e31356292c5118a0f21a62e2c18f871d0b0a271c8608d8314a60d841fa871d063e09941358a4f10ca13947a48762a1af1a6c7b350d5822a054a869c00d0012002c496504f96220a743cf87a105ee413c4238d651495432642b8a769acb072c6eb871d1ac9413e14e8b1105ee2e6c3d0876721a2072c6eb871d0b0a3d1442190c9141e21844328a4d1446294c8278a4ea1a31e7c3d08a4aa19f1c3c7d550cd8cae1f02865c1fd03f608cc14650c98fc21c6442250c7853a0c947ef4b119622431c1f190c8a18f1e8458880c700221e7c52590af21960b9c2c2859908ca431c41f50cb853a42d4864c5851fc142e6119828a96231e843cf8a4b215e43245888a2307a642e2864ca350c660a74327865b1492271c2e4832520b12c463d0879f149642bc8608b10a18f1e0c31850c5898a1192861c2891a2543064238857217f32b452950bd831e0b3a85cc869108542d60e590b387c60bba857c71d0e3e3f8284ec1971eda181a84cc361066d3d161ee8f44a04f160c813509182ce05840fc508f85460a8448e46fb84a20a2a37cc6fb0df142260e182f2a10f1d5c3a6823e9f330e3c1c680589e1b13dc444cbf70a7603ac113c48900b107661b7815b07ea1e6415a822703b206dc44481828c1f21343e283b30f52183c4104f0b8f0a1e2434a895d1ca93abe27e84ff119935a63f483891ad139d62b187d91f313856192829d1ed937f66b989a7060e268a6b9c31f061a27d2671c9b3063e28aa631c7d50fa62842571cb3115c6311e4098811182315ac7164bef845e087a5e3c18705952df640a881115c71b2c716480b8c5638543164509831e181a283c50914aa141c529880b12622b8c527908f14961e2484886330c561c2c27c84650c592b8e2848a550a0e294c3c8909d1a2e202e17c8ce313f2202c27d8bee9017338c4fc84fb09f22df449645098a0e294c27d84f9125a202c571850896fb06ec73a89c695c721545e3450990162df42848a4f19c627e41e98ae28a13202c27d84f90a1224b25bec80b09f613e44968b7d178f293c284c8670f0a1424388870f00160f5c2ed4b7d9016141c529879109f613e44968b7d07aa0f5c00588690a121c745518a4a96fb42742838a5315c6348c7864ae39016141c5299089141e13ec27c892d0f0a2b8c02889e110d22e6c6d5884095c71a6c526878510d214244208fdb09aa42ba405c50714a61e4451188571856202c4328a4f1546141c5298a2310162194527909d11da27e427d84f9125a292c0e4880b10ca293c2838a531446215c8448a0f06c21e4427b8a470fae1e143c487f91aa61a5c5268dff0d163abc25f480b9446141c52988572112283c1b0879109ee291c3eb8d730a0e294c8448a0f09ee291c3eb84fb09f224b4511880b149a1e145e38a4f15c6210441e82610e1e2df40054ae390ae1e442c2858700161c4441f825307c61d744fc8d230c662b8a5e3ca2310ae0d843c88d5296fb215c1f289f9060e2df2405c7850cde202c38d87030e3237fc0058a4f0c7a161c42083e511da27e2405c7850f123c4434685850b0e085610a800a8a0f141c4238bc714aa202c5f38a2310b6293c59ec6b51627158c0bd480b8a0e2f1c52a8847216613dc5239089141e1f5c27d84f9125a1e142758789149a202c5278b031662288c2b18ae702f61b143658b25149238b408a85b913c20a5459e85b316ca161c4e3800b1e3e421c525480b8a0e2f1c52a8847216613ec27c892d0f1a1e143c4885b1446158c0bd88150d2e0e545678b55096229242dc86490a12202c42084d50b0e002c6488dde9017100441d85b28a131e14788883f028216141ea800a8a0f1e343c2880b1822288c283839105a21424623450793c2141c2efc3191355))) (q (q (ReplayFast.packedGroup 6 0x4c007845100aa12b407a91070a7a15bc3e1825304c20e9c31986650ec2211c8c985db1046176c66b8a6ea37343b4130801308ca37728d3cda3234e29b28dbc6e3156946d641191b38bb61ea450251af8fc646bc8d8c5d9233d46be3f1806f0026003c88380f500aa11428d6c2ab04ba46ae109816ea3530f7c1f0800aa34f29fc34c8a84a34b37f43dc4ac19516176c5378a33150e2b0450451978bb6468c5374dbf9b7e2a3289fd13f232d468e4eb88d7146546866d787d11439467e13082590d1946765d989eca337275c54589f1062e275c53c8bad151546666d79197a2c62a328cac8710ec1464e8b08a8aa2db45b48c8c141027214f629e87850a8145b60058b8922da09648c1c78702dd45b6007800b171203d412c85430f1a05ba89cc2a722ea02d40c58058a263043407a50eda26244e48b685fd0afe13dc87687e71b1143b627b807100e60fc42e7917f07da003c8c190eca30f461c4f550ed807a43b28c1c07300e20fb427288710b663d6420484cf0ec143b6153866b216e0c9c0b790ed03e946062ed87b6a2ff0a9c0398071001e2dc40e4878f02de419c10f805301ea14f426584cf188545b6038913109ee004c007845100aa129c07a916ca27313dc898807300e2003c3f18589157a14ec72284810996133c07a810f102e44e25dbc295176d179635085e4a2731f8c27b801308a2173c8bf91810c661e3c153883d108e460c89c9179231f29d48c6ca41231729f48c4cac514a1461e4f3918593c227a456289dea3072a0c8bc8a84a30318c40b3878ea2ff173c3c782a7107a219c1f3517d8dc2435a8bdc69b0e6d45c62ed917114a145e63c88dcea2ef1f745678816a2eb3e648b9c323059525164a28a84a2e3176c3d58a748807205c2018810a2df1f8c2c48540a2db15fc29e516b95022a3445e8a6ea2d31174602514ba0fe36fa690d14b1a4229528b3c7b722cb1e443c98a6ca2c71f143e68a7ea05f29f45358a8918a71e5c6294ec39d8640ba8b0ca7d22bf3ddc53a4e619cc229f28aeca670de629928adcdfb0f8145665218c0914a5455e3c88de6a2ab176c66b515394fa22f4535515194862a14529914f94fe2b1453b514d94e6117451f4d218f4a3482672cce514ce16fc532513f8f8a1f1c540513185561fac89f91309f5b0aac7d6514b8f563482898c0132262452a714ca6d13de27542ed8e28a2971fac27b9146a29329fc4cc8a6ca28f15fc29d514582d21e3a8a1c5d51f6d45065428a8914fe307c536513f8b9e322a89ed13d0f5e1eb4525513d93f21eac4ff513b8682205a89cca8914a6290c53b8bcf14fd44de528845d18f144d62ed8a050f5e294254fca9f13d944ce27b853aa26312042284a9f8bb627644f589e515262a7a897c38b00b144b617c830105e63bd2895cae505ad44a642488229ea33d44464512780b2122469950179ee2405a348c13d026e0d6a16fc7a905bd1a3e34887830d1d449602a8057074536663f48d98a247176c31b899081031f9c27e808095b713fc56d5121876e0ee45564e1d832a0ca4169494990de38744a44f898bb60c647c4511f83561bdc30950f1801643c288ec6a71935446e13d9119879e108a88bc2870cc207f27a3c29f1e8d44563c98c12a20f13dc7228ce10a85436654583010f2a43643ddc5db0f75436e2ac84f71bb2204435d8b55021e0464722854319c2144a86cc84710b621545198b9d151943463b0875b049e08ac33182889d873b0c517884d151525863898960a1831e3c15082a3006d382e3c582ce9a4717240de9106987b172431486310cbe07324e3cdf90f8122de0c882d2878b018445b83c492c31f84422493d8c6218bc2e4866c9057172432f862a8f43036470545db8bb6348a3cfc25d03991e763ec885f15c5176e3d089610f3a24f486889e1138e20ac3cf8709218223ac51185db187a219441f4c3d8e120f741f183e5141e434c26886290cba3d4c52445db8f4225844f0893d138e43442e48a4902fa19442e88a4d21821e743cf87091056176c18b87730ece178c34b86a114a6217c61e883f06ba0e9c1f183e507ea434c13284c70ec14306868879d0f3e1c244159110926b0aa415380228f3f1e7c3d0893d138e293c3ce90d11056176c4b089e10ee220e449a858521a6072c1f1883f10c221a45298a2315621a5c34d8a4d0ba2240c3458dff886e119249ac83d108a3d1443483a7141e3864511483987ca161c422479f8f4224f44e38a4f0cae20ac868879d0f3e1b7c38e871f1bfe434c1f28839108221844348a5321ae288a41cc79d0f42434438f871d0b0e434a416c13b054a0d6c6b7822f0439176e423882d0e3a1c7c86983e50bb520b6423883f107a0f8c1f2858521a520ae868879d0f421e0c3c3882d107220ac41a85850b0e434c6b28631106f408c17b482d8f421e743f08a4d0fca283c3ec8a5312c22784868882d0e12293c34d885500a120b6416879d1086211c3ce87a110ca293c3d0896113c21e743f28a0f0fb2294c1b387e121b62932416c7a112c227843ce87e5141e1f6452983670fc229343c1893d21a21d9c3b883e307a60f9441b882d1446434c86089350c52131486f90d8926b0d9c3b38771126a354c524865d149d444e381911190ca20f2887c2a700d13d863ec87111ec124f63cf87a1127a292a85fc03d03e924f63ce910f0f42) (ReplayFast.packedGroup 6 0x34846e883e9232225141d383cf242a15bc8ef88230afe43c28bac29d22e9485629a8b930cba348427b83e9232217f42f78945074e18cc8768787242a46ec913922b245a212453b8a43245f27bc7c489b8a45b29f45208a7514a230762df8c1ca4572a2c914ca4513e229e47c489baa44f46ec90d522594fe281c53b8c2f13a948866929220a447287c54689f1241a0142910ce2b2339487e8dd8d251c56464a8efc57f21e2003400491df1fa548763938fc6a33b286c545919d13a5486e8c09192a433176c64451f1a1fa2a34544884f15093b168dd91f1143a2a3476289ee9cbb39744f852179a421edc50d8a7d22172a0c88589eca42b45d419184a7240244c429e520f943a2a3454489d513de176c5d951f1a3e21edc50d8a8b20aa27b28f8c5db23e2426653e869b150514d627b87e3172617bc4a285349d073e6416845358b0243b21f4d191172617bc4a2909907d20fb403991c519c214d43ee88170a86043c74180f48a6b483c8c8909907da01cc4a291c504a6096412e826107d22e4c2fe85ef089a113c035921308ca0aa43c7853501420b94318803d233207d43355213816602c41ce823f00b148462ed87b8a41f464484c83ed00e633844a291c504ba09841f48b930bde0e9c319853b0a7a1e1c3ee844d00d63b0c04b82f305f247d431887c123254836540869b150d42665c985ef128a0e9c3f1844d09ee441c06b920d1066436c3c78dd1052202744948917213222e2906c7e321d946460388ce1232139c614a8e70a40f13a42d951fd9a421eda8f5c07307cd43b63c7853f0a7602748ee4b93928a0e9c27b91af21da1fac88380f30682205c8ee853b17260f241e383cd1a4a44fc2b7857f21e2481c7e94b9389ee43b43f58945220e03cc8ee853b0682205c1a591af08822e4c8f583ef00d610d464551fb835a3ba28f5c7eb0c660f7c8eb800d23d52e4e2b783a707b20f7489f857f21e23f4c7e490d3109a2e4a8eecce1086201b2876c4f721da1f744088ea12297166429d50eda35e25141d391e9229647ec8ee83f121da11042b78d25239637448a090fd104547768d78441079e47748fe5201853a0b3a83fd07f240147f68d784f70cda3a8429d853d0f0e47cc8828664a3f747a48d791fd23f60fc27f7ca6b14fa29045288fef14e94826504830113e147f68a591e91ba246bc1d383cf23fa15bc2bf90f100123f4c8e49207a25239928fed14b079e21c48f491af09ee0e9c22086331d4214ec29e87872392481c3348287064e47f490485b3232a3d6436f809705e6068c905915314da264453b520b94de29545228fe914f1482625684e5001a1142903c53b10e2481c2d98f59081200243859194a40f1e0c3a384e51f8d48161918bd6a4071bcc413520194da1e6c4f751ff8bb62dda8fed1672325452e8f491af128a0e9c1f683e904c20974876856f23fa01cc8fa8dd108823b0c8e491410cca110431986310f06174c8a5910700d6025c5c5866ca3fb46bc8f483ed23f743b412982612333165c8cc51f78f0647da8fcce9114dd46be03891aea1db13dc039826104ba338429d853d0f0643b433291f78c6247d62178464a3e7025c06351f18bb647be50d805113d943b6037878304a6097413091e9074e110431990ed079e465443891c9095a16bc2288011085e03d4318810f0cd210945a182f9237647bc6df915313de2c3c54451539092454a8f7d1bb1bce464a876c78304ba09848f48945074e18cc1f48ec3239243b48dd91f1085e47ba8f8d1bb23923b0c039846523df18c43db9192a3db29fc3798a76a1db01bc3c190ed002210bc0638631165e19a2876c06f226213dc0358c3901d2015c56090eca3d316048f451eb9fa623fc46486a10f2e36e28f4c7e323cf13dc8f2cea10a7547762bf91dca3c7002400a51e186961e3a6ddcdbb1241477e4248920a3bb00340048e651b7723fc4648c1f00292a6e47f88c90d4236ea549ca93140a0bec5174a9395262a6a8edc7b9183628128ecc29d16b1475e2c4853b23ab13f427f806ca3a715fc00651d190da1d828e7c91b102d47368e687d10f9a285a8e6ca1f0faa2a028e5ca6f15022a1c60f8a8aa393176c8e48a8aa1fb43f4545884b150544c60499130a3931e9c52851c7886a1e3a6e8cdd1143a1f5453f51c589fa13fc03551c39b461fe28e0c7dd0fc636fa39ac735150546d68c991b18bb63a728d6c4ad0ec143b63c380f51fc6024c597819b05a12b0602a80570741251687691af001625143f591ad23622b028d6c5cf0bfa46b28a5c823229545b62ed8ec322da29b43c991a4a2db176c8b64ac1928a43b48d7800b07be1fac8838341102e13dc670853b0ade0f641e4825304c2004c1d38451095a2b048ccc5990ec12b06761913f236a2b028b6c7912349335e4118a8a928b43b48d7800b04b209845c484f719ae173c2fe8d3123063384883853b22da043c08588171712002c12c85cf02de098400984651bba0a9c1508d3104a616041f49199108e109417c8597232a46fc4a290fd909243f28dfd18f150546668dd91990c6646fa4a2ca8d128a29da8dfd18114ea286c5458a7d140a1bcc55a51bba37646f63c8879913d946ee544879513dd46e65218a7f14ee294c5e78a84a35f050409c8bf70a7a1f9c6704cd799ae17643f3919ea3071e0c8c14cd7a37243b467091af00de)) (q (ReplayFast.packedGroup 6 0x85469842218a9e08843f3928b2492015402b84a724d2150c73c8dc1001e41f4347821b04fa4662947c7e71cf21224723928d8b062fda723c0e501de391c02c528ba5060882944c53b18b6150a941cea10cd21c042e890649c8f391c034525ba2620b427f3cce91fcd088627b8220a3471e3471c82f69a4f0bc41778033038a3f8262dc13b2261088611085591fd215bc3ee925b239a0d2c75084510a86015440b8b031b823f8c4088d0b0126027442391531a4e198462d4d279a4a349c6928a6f23462a2a8a9d1530cd20c9490d81e705e9454e3c7861d05ed3fa63ee91e68443496c7f491c90a9e0d2c220863308a2015402b84ad04424a0c3308ce524e24a1c4238ec3050e1d8436f915324f14a1e45e92859bce4972941d1c90afe160c2b786330cd249c493f8ec32502002c8ef52818e1a09fc8ca527fa4fe37ac93e527f94363274502527d917a1ee2110d1c90afe33842c1856f239a1104319927d0cd249fc2a18dc11fc64954007842904fa06fc1108ec304c61b7c40f920aa4ff472445e86330f0e49bc7f081bf17da0bbc76182f923821ee4931527da4f6150c7f18cbb24aa072c17b527b8f0e49ec60ac009182a375c17b527b8e1a072c8fb52779fc6150a939c8f10ec149be3c38f96a4d728741dd8a069fd349a42a7926f24b60d2c220863308a249ac2568d2524e249cc93b8661050e33948ca86df24f221245358a4114a23fa453a5279948629dc5e68a52a4ef22f45fc9275943a2a245038a5313720a641dd8deb1df92fe64248bf8a4e718cc45e92731bce2a22939cde717f329ac5fc8a7ca4e322f46df526fa4b60d2c2a791e70a9e22f422086330f0e47049358ec3117a18cc2288ac10a1e2d943308dcf24c52d9645e832f059a373c50d8a6b13a628bc5b289eca4db284c1d78a26a1034204178526b8f0e3a84228853d00aa12b47f182f705e207b43348c6f0c4618840e5803509ae03bc00452699d421144259853aa4cf14f47f18f96a4cb28741d78a30a4c73b0c930ca1b145e0ebc8c9525f942e0ebc515525d943628141dd9192a4b70d2c3f192598b02009a92bc27f0ec12a6e2c4858b117a2a6a92ac00901e9494e1d48a26a4a32084927d24f0dd21b8c538524f94e61bcc53d5243853e490a0bcc3d9054a05e2926ca8510b628c2817c1710f6e40ba925c2110d2549263318450a48f1edc4904e499c922922922c5ef0f1d490e155819c976f0a7c5db52418fd6467c108923f9a621a4c2478728a2fb45f4544523d869a15126eccacd071237628beca7d13a629d4541917d145d489e91389f0a47717bc5b8865f1a8e1c4c8fa8f7d0c6148e63c78db5054601a291bc851109e28b291ad1bb0f6d483e8f8920ea46727545fe89eea463046c08e82d0a44f27ac5c289e6972701c45c9521b864a480290bca0f017e269270ecf991c3948160b7806aa35f46bc8f2d04d1506216451751af94622a2442d8a84a2ef294450289ed199e26da86bc9d31506435c51750f9946229dc542907313dd40ce14e92049d3f04f409c8069055202821a5c54f06953a4e7cc82cc9beb098487c4b9380e60fc254dcfd3001a002c0048a9a928b0a9c154806c917b45945358797151120c65358a7d117a2a221f4c28523a10d2e1d3894507d21f9c4188b930bde467c6ea844d235e2b4c1a58ec500da245c48e87c51b112b4e27b87e7069620ec5698d30869713dc3f38bf7069632ba6eac36507120e2c19f8059094e1a4a5dbcf7105a12e4e41883e90fce13dc5c9881707120e2c1a08e9300b12e4e74f8831176e37541f491af0ade13dc3f383a71d422e4c2a186df09aa43cc1a68fd30f8a1a4c2e88fcf0f4a209a6eac83107d209847508b92976f13dc1f487e723c92e4e3f390650d1e1e241a6854290630fa43f38945172617bc2fe919f089a46bc22788311bea2e4c2268945235e0fa43f385ef233e17f422788311baa002481b83a7122e1f2c5db8d89801239942ed910a976f46bc1f48b930bde25142fe844d089e1604418c4f70fce467c1d38bf70a76362406b80f5091e22e4029810f021640cc40b8d31122e1f2c41883ed07e245d45db812890631f9c29d848f10621c0c9034df5902245dc6fa4d898fce13fc6c48008a3c304e403484ff0a7d37d641983ec97272e4c1f491af0fce479c8f08011001213546fa51e1928a0fa48d784f70fce3a842a180f500aa014c7c790389d3f0fa43f3858123cd37d674f8df508a12e4e1f487e704c23a7c5c951dd94362a2c7488a2ea3231e543c989e48e6b29ac5458a890e6a29d281ac9fd061a26ba6fac05720692e4e1308df520690fa65c983e90fd617bc27b91e1220d442e48e856f23be208a7dac82312393e463f58adb23ba14ea762c009099a0ff2201c65d24390ff63f584ff1f2107660ab81d887d30fa41fe87dd080514d650d8a7d22162a221fecb930bfa0fa42278945089a14d48c883fd1f6a0fc40358c71237634948f886331d8a197c90b91509f6b17f42279175237647c41d386331f6a486a90aca81148a2a1c53c8bcf14a93ed62fe844f22ea47c4319865f23923b121fecb930a6a0fa48c885fd0c66198c32e921507e20984129919907f931c67cc82a318e10ff68c883f100e6338469084f7074e14ec287878707fa46ec90f922b245a212453f8a0714a629dc4ea8fb51485485629a8b930cba) (ReplayFast.packedGroup 6 0x13dc73c878723e22c1497c4c4580e2338427b8e7922ea46ec335878700e201bc39391f10c6647248fa919d188a0314840520d844244cc04a807119c2113c2748e46a183287c5468a33241a2c2283ed215151539ae09b853c9cb70d746a94e4790e609d62c182750a792f8673c87870a7a2f84077813100b201a4210822b02dd2dae2c1853c8417314450c4095a26608842fe85ef06961f9c04a865d0cc613dc5bc8b6b1cb6391c7358d312516082c5fb8871218139ae383907d1dea002c7e790f11fa6399c490830b1cd5391e72d82210bde44cc04a865d1a4217f47234e5b8442113c471809496d708842f7844f2266025432e8d210cc617f41a58e5b09ee2de43f38e4710e245d45b58d312516082c5fb90c1a1823b341178285221f167c21050c1843609fc8cc4b6ba3761c1c83e800b21e23f4c733812912420c5c5b54e4789ee2de43f390c11a624a2c1058bf70b32165c723420ba5aa36941059254a1833b0c36f87071f9240dc65190f09cb708842f784f70fce443c3c74e47a1a234c26caca8b0f222a32471c7e70b062fdc72381310e8a1d1c2d94095a26608842fe85ef2522238c04a844f257e3654319865f16e2483c27b91f10fce4be46388db5211e430496788b91cb6249295fc633044217bc89988e3012a197c27b91f10fce48e497c520f89ee47c43f392f925e24232885d2a9143509d609885b2812b44cc4719291044217f42f7834b0c6619ac22784f716f209d495f91f10fce4bcc5fb878f012a13dc3f3878f16f2349488591bb055e4a2c00586df04aa483c02c815108360be43dc92eea21734943f38db52216423a979c4f716f247c43f391311c3a46ec3c7809d055e4a2c36f8de725df286c54592a9998628125bcc7e716f109d695f84f70fce451c27492a90f1e4bc49778095812a00242cd8274a5df0abc97181672516095497752bf89ee4afa5bcc48f16f1483e105827784ee08fa885d1a1117201ac49283bb2215238e89982210bfa17bc1a5920f11c613dc227866b228e4afc97b92e1054e42dc10a816ea5c300cc01a8004a41f44cc8f887e7044217bc32f84f719721e3c8dd92e1241d13263f3848f099134364f883131465238e3f382210bde0d2c471865f09ee32e43c782a705520cc468648e3a2664a448f887e7044217f42f78d210cd613dc2279147257e13a496991bb0a1e4aa42cd82751f92002c004812911c6248213ac7e7256e14cc08f8059041609d411f52a990e62fdc2d9810b25514b4e14e832505954a4689982210c664b4c97992910cbe47c42278f9925f346ec9105291a5e64b4c89982210bde18cc2278f99237613dc8f887e7257e1e3c97c8bf70ade379c94852fba3e2379a97cc10f19754bd65948a04a5e30a84151923925e14bce1ce92d30fce08842f7863309ee365415082a3247201b497848ed946623b450452f180d64b8a969c7e7226608842f7834b25e24b4c32f92f31f320a7419184a705de188434552f3a3e246ec90784f70f1e4b8615382a925e6176c49052d3a5e21f9c89982210bfa17bc1a5866b25ea449427b9147257e4bdc96982a725c14bde1938009037e09ec85f52bfa28e1f9c2c192bf0a7d4bd63f38f99071a0a742538693207205945f652f39c9e0a9c15488b920aa23428a3c7e7091e451a969d205042a08bc96952059a623eac9028728a5e31f9c110839d25e213dc65c52f1873a08842fe866b0a1e486a977c03d065607d2899c17b22654bb65258ad513614bae56a89b2a5d326d4501914d1a2944ce27b92e90b161f8c1a58221226625842f786330f1e210491c8291221e211c8dd917110d24bac8d28a88a5d745e450d8a51145e28144f689b707522a4c77e51338b1601c43f18ce122654ba611085ef069613dc2c092e912c245c497552bd801203a495e8058a5d713dc55e87e317ee18cc3c78841108a0274423871b25be3992974c7e3255b160495652e78b02219486e92e58e06210a971ce6500163f4c7e48ef511da0052970ccb505520c9c68652df99123f4a96ec31316e7176c5b952db88ba3b9a96cc9f7181227fa96bca771636290a407c119101d4b5602980e925a701ac10d50dd99c24a842c48842830343740c052d185322812967cfc71bba2fd2966c79b056d3fa60488032844308842ac8fe90fba4b2e2cc8810844313dc11051e986520b3a110c22123d2199295bc68b04b61a4a8f4d2b723d14b26180831913454b1e54a87b89ea300247e98fcf00163d4487852c5841601ac0dc816ea58700247e98fcf0016232400a86a720ed4b060c2816ea57f01bc3948e46a57b1c6c1058d30a57703bc034510f8552443a95cc6a700a14ade3f38b710ba23a84228926920ca411402a87170276495295ac9610ba22dc47b1858b105e240c69882571f8d472e47891ca982b3054959c1bf23e60bda956c845254214ea8f4c22123d24ab2958c19105954ab68d388bd088218cc8e492ad255f29ac6dc8a7ca55b47c4955c63322cd4aa643985b30262054a953d27d24c52a7e5498a9ea54b493c40f52a3a4de1e1c19282ef03ce06ec01a8091243547a62a791e895d70a8457552a1899e3382622c783188a2fd294fcdf924f94a762bf800aa53729bc3c98a8aa5331564435896ca52f29ac3cd89eca52b282c1d989f2844313dc1105293862e24c2948ca1b140a3274545528b8bb2))))) (q (q (q (ReplayFast.packedGroup 6 0x415e035806d00d24872757ca850dc62a32496d057140506e60dc892111a624b475741b98f1a1e240dc4d3f84320d6a66bc0950fd60d2c14f8cd70966144483a8f711a7e2eda66bc4f7012a1fac287921524d2114425680571d4239e41fe8bb1053e0d2c2208633226615fc8a9920d0b0244d49078661250649c466b819b17ae0b441bd832e99af160489f857f0ade002c9408ec322da28bc50283b319ad487e51386a11455483e89a88bd0c6619b48f8920f248d48361a584f7012a1fac2879215053e3a841fe913322a649a473c8bb1117a110431991710cca19a492c920d030e35ec16791e924e20be476187b9232548562fe9213889e2eda683c6e11a0d483e14f85d5030e06f48d5520d9242234c03588cd23be2c6a496c015125a2f3c47f41b9801606e48d551dd801607148d551c1924201ac0368069258545865179161076628128cbcec3232e2a2a8d5d1ab0015464e5028a2f0766464a8dbc7eb1af601b48ad517fa49e44fc40f515ba0ca4adc39451339cd6031a4b2c29912c93d46035806d00d23d42876c1cb05dd43663f38a6f151a1e5c8e0508187763bf2826c6e90c2d2596184896492a325445034db18f2e2c22638c951140931166388e8305422482594cdaf0ff5271e53b8a531486358c53f40958a9e0252474d04d2499088603492e2812b0884594865f0cba44cc47491cd012a1f74408881706ba211c2f7863310de13dc2279107126a38b406b8fe71b62271c50d8dc7066d2ca689988e9012a1f744088b2918893fee6518a2e988b2a2c423886f24c12ca68998d21044202543ee8811102e211c319886b10de113c7168c450f6e1e549138ffb13b523a611080950bde23a432e865f1652274c541804f14361f7440b835d1022211c51784f7126a4bd2594c8e90442197c32e80950bde18cc3ee881706ba2044423886f09ee113c716893523621e544f589db13ba26f459489d8926b24d43c74db189ee1f7454389f121b22824727878e91d3088489980950fba204440b88470c6634844748663089e2b3c6d88a1b14ea2a2c5418a2f1bcf1ba46514db18fba204440b8acf1c5a34844238c451bce36c43ca89dd075e489a6f3ca151432276c8398a0a9b631f744088d21108e1eda677cd21258d31164f88d0d11f923a669087dd1022205c42385fd0bde18cc33589410e8a36c469884a7045e38b427b8da5021e2d2c2b7915b23b9074e65189dc812b44cc1108633012a074c32e866311d2304c6228a7d148229d45028a5108ba33ba622cc131a4231143b587911b9f29dc53f86f324f131166098de7109249d2609ca8b14f2275c5048d950616304a4a2ca7d13a629d46178a0491d344cc11081d3012a113c32e86630bfa18cc4a288e9188a2a2c53e8a7514a245a45204c459a4231146e1c849183b29dc5298a43183a29fa622d1bb1a42275c5c2c9f1062e1ef2474c6330bfa1974331844f128a46ec6908b8511d218cc32e85fd089e25145f0d1bb23f92e166908a8b13ae27c418b88fc928b34848ba8ec3128a49843db879116d728c456c89b8931b28341d78a20928b3b0c72348e99436274c8c9836313d9082e411820b24bd14e66eb8fe105e9082e3798dce83a70254899822103a6082a13ac2cf081e0b42105d1f10c6614e413a91f11ba217f42f786330416286c53e8a8b150646dc502420b9a4a47c44748945041646ea4a2cd2523e22634105c20b128926368f89220928b13dc5828787054243b2474d1f1150e275c5048a551b2a0c2c474420b8ade370c1058a1684eb18cc13a45398cbe41f492e853911db1e445428a7724d62e1229cd1f1250a41f213ac2751a4a47c450d8a7d15162a0c4c68a2e84eb34948f8827525f61e4450e8a851462263453f4275950e23b454641d3a26647c40e98095044217f41a58633239209d432f844f0a7245d48dd87b70a6914e683e91c923e218cc9308539254624f68dd890c8a7347248f891072262486c91a4275a26647c48e482210bfa113c13a9175237624348ce428f812e00ca13ad13304420d2c2f785fd012a074c27b866b239247c43198275051e15fc8bf806d1fd2025c29e92a1099618c417392012376456c8ce428f8cd647248f88dd119c247d490e81cb127a1b7c8f980c70a7a0aa42b782ef05f2207c5b5427584420d2c2f785fd226602540e9844f09ee19ac8f884410c6631bc13a828f243a088c2bf894500da43b417882f724260be43118621014214e426b84d90f8229044e98b779c8226da5b5d1f115162ddc546427598de072c03582a905ed074e04a9133044217f42f7834b00e201bc6708c450cba198c227908103a62dac27b858310e2053c13a8be10eb23e64196842296d7088462286630cba44cc04a807119c218cc2f785fd210213dc73c878716d63b0c03781d31a4203bc034816f17de42348dd921f1ca63a7492e4e539ca6287a840c07119c213dc73c8787089e197473585fd069618cc17882f9210245d48dd8d2124561ef4916508180e23384735834b09ee39e43c382f105f219747618d210c66391c3e0922c9c8f34845458d950f6d09d643882749b9f28541d78a28988b02540388ce11cd644cc11085fd069618cc8f884f7089e39e42748787188a197c937907d1c8e497458291bb1b9d39ae09f8e6a988b02541a582212266113c2fe920d188a17f4319807119c2) (q (ReplayFast.packedGroup 6 0x49c4333823f00b212b47f787b911e22a52333c8bd0c6607c420e92c722c10e2607587eb09fa17f422580590afe00341048279047e0d14922416b89fa39e45bc92b70019025627b80950fd60d2c4e3816b0712199c5768889225a0df48d74aed908e1fac40886898b0247c2333c8470fd6206467e91f0871305ac4e384f7012a1fac1a583890cce2224896837d19323b0a333c34b012a13dc4e3816b0712211c3f58e2b0cce0ff42a18e7900d60d1c34788110e06477a333c8470fd6129c71a90a70b023b0a1c4c8470fd6237440c838915b6248448b8849193224721c4c7eb11ba0e241fe8e7900d617be2c091de87131fac46e88470a660d541ab82ad042e1a1c0348c0123bd05ae4e3838909ee025466b834b0c66199c0b58e2b0bde2bb45da868907fa248446888cd002a31ac6be4bb588822ed425390a11c5646ec1a1874923812bb61c4816b0bde0d2c04a89c70cce38ac3f58cd708822bb4344881707fa46ec8e04aed871205ac2f7834b012a271c3338e2b09ee1fac66b844116f22bb41fe915b20ca2484468882f0f2a20648e04aed938e0e240b585ef069602543338e2b0fd6335c2208533102e0d548dd82ad238117be1a58095138e199c7158cd70c6617bc92484a707fa248446885db18d623f22f7c5ef069602544e386671c560e2427b8cd70c662bb2715c7eb1af614cc4944aed95da1e2c34483fd1242234401a803305ee34e643b89248d131e2c3f585330d112bb65da84a7214246ec57687030e9234c48b8916d04220dfc02c4aeda3762ed429987eb1a4238ac1ad8211042e1a1c02c837f22da4a3c76245ef938e02543f58cd7069618cc46e85ef2492129c1fe8817124223448dd85db15d923761558d388bdf0e24334816b8cce271c1c484f719ae02541a586330bde17f45bc816b0cc63d445da84a7214216041a1c7eb176a14cc4948b7900ca0d6c108821700b204641a188dd1d890d0e69091bb12422bb44684065855a0d0c03580649ea31fac1b28f510b0234fe8dd87eb1a42456c2998355055a40944908aed98d61ee20b5c5fd0bde199c4e3838909ee02543f58cd7069618cc0b5836515da34fc7a8c2ab043235140b74d3fa376160469087eb1ea214cc69f83549ea346ec3f583fd1cf241ec4908e2511a105ae2f78667138e0e2427b80950fd6335c1a5863315da05ac6908bb5094e14cc49490a1195e38ae8dd8d3f855a0a947154bb58fd6150c1a3869282d713dc2f78b79012a1c0c2c587491a624a2c035816b195d2bb61c4866a92530aac69f48dd827e02823a4c58b055a03cc7958ec48ccf271c1c484f7012a1fac66b834b08822b6c29d853f111244b4253848f01e208448dd88dd0cce49243a483530556248403592c28e93084407887eb15b62bb411c8749240a17647a84749a37603c43f58f6925863992333c8dd19ae271c89691bb012a1fac27b8889042214fc078853b091e0e241a586330cce3264690892906a62ed49218749047d24a63f58adb15da0df411c916d0bb235ac6ef800a91bb335c4e3912d237602543f584f71112084456d8389069617bc2fe920b0cc623741a9823f05560a941408921119a005454a8aa291bb1fac29d848f0a7e03c444482111a623eac56d8aed06fa4b1496089291cca3f3c46e8128a41702544e387eb09ee222410885ef1a6217f466b912d23762b6c1c4834b24160d4c11f82ab054a1d2449088cd117e24945478014a417271c04a84f715da32ba8b6ce9d1241271e04a87eb246a211c40889c69b770a243b049c7812a1fac27b924d1c6e150c0758e79246a211c91d838922da34846dd82ab24420d2c3198ec30afe002c109827f06a60df402c84ad0ec21b7c9058fef1092271a91ad23b012a3d5491a52579a1a1ee291ac4f7012a1fac9268e371cf236ec155834b246a48ec92b9249095a015c910916d19ae02543f584f7249a38dc2a180eb0ade0e242208633074a0a1c8b5913f1a4223c292bd221071219a2478c8f12329493604a922109ee1fac934507fa0fe3a72923cc9f14f948ee1c492210cc948d61a9922b84264a72913c71110ce495a8b6c09509ee0d2c8b6522189ee02543f585ef1f6e36ea8bece9d22f9415e53e8a831aaa2a226ddc4f7012a1fac66b834b0c663e4471b83fd1cf22484468806b0f2a31ac2ed85810f72211c40891de98d700cc01a82f906020bd44924389812a1fac1a58c6b16e2239c1c490571b760aac10c800b241f03c41ad50578cc24a0a6ddcc6b0ba213dc04a87eb1b76415c011878ea0af1fac82b512d89ee02543f5920f111136ee6358dbb0712025447385d116e213dc3f58cd70c6641fc8f88ea108a241141fe8e790d262484468803500660d3c2ed912d0f71415e156878e9b772dc41a5846525690e2663584f7012a0e241558cae871331ac04a8dbb06ca0e241c58fad889e01626ddc4f718d6025447387eb0ba2332c91d865f0cba335c31991f12376349465782ad1c5531ae27b9057012a36ec750863319ae19841fe8fad0882234446488ff117e16e46354dbba0ae13dc04a87eb220e03cc8a18dbaa43b134426a86309f5b17547d64dbb888236ea90ac2ab0baa46ac0e3800aa0af13dc04a87eb069617bc32e910701e645b482b520f8712205a906c20d02dd45b63f592aca0af1e3c15590569c5738ac490515383ce098a67ec84719f9) (ReplayFast.packedGroup 6 0x370e27b86631a420254319854f16722b6c29d85131ce645ac6e1916d93ae36544dd83210f79370e69086331b86454a8b5d06b0c0e065c0c7872322c3121449051538cc618cc8a08c0b8f22275460589b8a2833484486512d891601b2872c48b0019436668790d0a10f15142548f7120ff32041ac8259043941ee4249224a05f3b3402c502584720e92807c23906ad3f7e27e800d01e215127beca2f06de27b26e3cdc71ca5306650b8a1f142a282c60c89f29d9f3b3c02c4f598b5610827a8ccfb0c2e117451e4dbf8e42119c26b90f100163f3c869924f1b7d16865db829f045a16826dfc8d31ac623fa032c7eb24960844297848f1b7e3b7c03283569c5708bc3494ddba14e0d5a6e7c7ab1ac53706388900e812b153c04a4dbf855608341ad4c998afe160c0064bf99a424a923b9c353049e10722f2c27f08410d2e3f3816a84ef1f74408420b8fce4ada04ac095041609dc21884fd0a760204226863308821f743f191f10ee6469c45e9167255d09de04a843109fa082c29d87dd0fc602040088f59069611043198277108e3b0c2d985e5095a1d647cc842323760be48e4844d1b7e46ec3de8bf915112d963c3832505991a26143832708350d1648d925a84ef082c04a8011086213f47ac853b0fba0d1429e87e3002602047c8834b0d1201bc0728223239222f4319844900b209dc1ae87b7125b376c5444277917a18cc81782768d1314f429d87dd0fc61e1c7c88f59088218cc48d913101ea179402990d922661a24330819b16ca0b4419882f08d13472445e86330f6e498a13bc23f210e09da2f2c871084209de3ac85b28417025421884fd002209dc10587dd0a8639e48e7420b84ee02541058c990d121f8c3f3844d1d86160c2bf800d04fe4724423834b088218cc6e08661250249ec38684ad0b3e49c48fb892d0846068c7cc82f91b9e212453e8a6b13a617944f64dcf9fce49ac16b8a069b8322f48e486331b7e33947f788491b9d3266105868904ee025421884fd00220d2c2a18e791b82246c2c0810b125a3b0a105c095041632647154773a34e22f43b985db0bc229aa715c7e32392160c2bf800d089a1f9c3e1856f086a10bc22086650cda07048e586309933082c3f1809504ee1e1c3f3844d086a10bc1a584410c6638ac86c857f0b0600343198f510cc232627a8d1c90c6619a4953928705f23f7a715c095041609dc226834b0afe160c00687e70fc610d421784410c6638ac3308c9924e138ae319866919ae4a1c9384cd78f0e3fe2105c581041509e69298a1284170254218843502d611341058441117a18cc8e487b704f1082e1a5809504ee13f42188e79086a05ac2a1801112363704085844d125a10bc319820b0cc2465c64cc56f0afe00348e4870d1cee49fa105cdd10ade11043198d21041645aa54fc5db24f924b6438857f084209fc00647b983da098a105c20b103d1d5e2708a8b0ccf2a0c4298a2e89c348dc872427784ee025421a87eb086213f42a18c99102d09e653e8a6b15061a649574277812a10c43f584fd0a8603ac73c8013069609e442386890b023b0c8ef827f04ee4a04256859f214e108213bc4e1002616048ef86891d8609fc423834b089219a402c90a704ee07c420e44e18b02004c2fe844b00b209de76191df214e09da13cc581012a10c421a87eb02d613f42a18e7904f213822d0cf7106a51386220844d117a469c31984e10bb64aba270c44d0882450445e91a7227e3504075844900b211343368441117a469c1a5863309c24abc3f5857f001a08241a982a50f720a7c54f44e1850215fc006827703e2168420e438990461384628892c84ef082413b4345889a025213cc095086210d43f5816b09fa39e42a18279071210c427e87eb0a860d148e343898712198432e874501d61fac21a842f00260d2c3198757053e0d4c3338057043a095c3184aed940a0ecc51747578fd610d427e8ccb0eae27b45448a7d14d6271e4e9883182fa314a3abcd25253d0e260758389068a0d1c4e3875708923dc23abc63308821d5c3a2834b1062112485348319062348483f8aed0afe00340df8262938f1fac27e92448ccf199c02c43898eae1d141a583890afe00344e3844900b1271e1049153047d0e261c486688ccf08248e943898bfa112c2bf8059001a08248434279812a10c421a87eb02d613f42a180eb1cf210bc1a586670cc209e414f83891ee20e0c1bd84ad19ae271a54cca99176b0c1c18589c2938f003414488f0871310d41a98389049e271a1c4c013176a087213cc667012a13f421887eb1cf2150c0758435071219841a5827919330d143c742798026067421a842f04f201642568ccb1932335e386876104a218c264cc013001a073490e4279886a2ed413c89c7047d2ed600688f104560d4c1528f7d2439199e04a843109fa1fac2a18e79086a05ac1c480eb0cce0a7c690913f0fd615bc1a584410c6619a42bf800d04fa271c1a98f7122d612b493948f1898e13543b04667812a10c427e87eb0a8639e41c4856f0afe003469088bd012a10c421a87eb02d644fc27e854301d600441a584410c6619a413e8667138e0d4c418916b176a2bb447884ad214d2ed631981bf0f720be489982f495db20c469088bd258d138651584e11401271e104825b235a0162333c66904fa348445e913f088218cc1a282a5069e))) (q (q (ReplayFast.packedGroup 6 0x14c47b8837b058623d43aa84b903a2472c1ad41d19ee212041bd818f01e603c41a38537196a074247ac06511ea0d6c10e90d9238a12942a148f581e603c41a388d103a233b429c41d18cc618cc0e888ef0e2201ac13184850eb2374a477d13d1fa63bd47328fc90f222aaa298c29f23960d4a1a7c0950c0e0cf4331806512aa23bc0cc834f10ca066400789550a620f7c1ee83cd0682046c144916f0e1e130c3b0453182ba0aac1ad80eb01e2409447a800b0b1214c247ac71104fe098a1a7c2ab012a0d3c1ac875501d61e3c02c8537097123be331895500ca08e40c684c91db2234492c811b87be0f341f0811a91a344b48eb411ba3763bd47e78e651cce3f4c7e4830b0235138e2c49010867b0194432833c8687290c22e8a52867b0254303833d09c60d0a299c70f0ec10d0e1a190748a631c3c42143438cc625540328233047206345ae834309920f7c1f08e64867b0254303833d09c7065c83a433d80ca46ec19e434f85560d641a980eb07be0f348d4805905121c3c2718760868730942968026867b198c4aa858120ea08cc11c84c91db237e401383df079a0f845ae8fd31cce3f3c7e4811b90ae2eb2032c09502360cf42e58607069e149c298834300ca2b341b2838b00b212241fe91b680cb172c11c924100ca0d92298c5cb0cc61d144aa8d308a4f3764408433d867a149c83e433d8a4e046c690833d0a622a0c53e906b0aa6204456d88471fd914c619e87890236154c4088bb1102e14c41a08f9c8a63211c690863311ea173c2e688d118d623ba19ec11b012a181c19e85310312064c5668811102e0e2c02c8533124223d62cc8ada904b0f6c1ec800a867b149c08d833d108e2e7491b433d82360254303834f0a4e493c69086330a6206240c981e703e22b34408881710de0e2c02c853311ea0e9c19e882515b647840358033215523d647a82ad179f13fc3c748f580da01a403588d10a7234e2299c4fd1e2a12142ce8dd28a63149c33545298aa6205a293cf55023513261568f94869f2ec40cb8acc823702543198527069e172c298852902350d0e27e8bce8237046c264915b091214cc2488921055a23d41a18f7106a923d68cf814123a514c62e582ab1af6086447a8489091e34c40c680590e5203ac8cf89288237046c27e84ff1241046e5e7811b124114a61a78dc3053e13dc65743438992456c24885330a6214a424491f112520d0c69f4dc3a376149c6c3d1f12281046e15680f3201e2b6c2a29241233e12242478059023600225e7c491087e4194269915a91eb35ec10c816f091e34c412f8728869f149c8f8834f23812336690890d151517c66c38606869f44fc29391f11a420d3c72d9127053e493c5e785f10b9e17343c4908711ea0be47b980571b862332843c791232e245a72dc34f012a181c2938d869c4b41d42894dc3853e03cc8438ada9b0f0654335434fa27e149c8f88d21069e449c3c5924f227e47c46908d87179f2f3c8354d878f16493c89f88cd179f361c80748cd8b9e173403688cd11fe01a403588d3179e00521a7c527249e44fc8f88d211c4a361c6e18527012a396c3c682ab055a181c0c981ef03ce0d3c49090751e290d3e3c6834f20ea14fa1a7c2ad05561e3439080eb01e20d3c02c82632336121483a853a9fef13f478ac53f0a7603ac24280589cb73c5453a8a7d0b7e149c5418a890d3646ec927913f23e23fdc72d83529e2b370c8dd913f0a4e47c4319917f158e06248e5835b06a603cc075835d204a01648ef84fd1e2a46e28efc8d125c234e28e5c21d238a1e3a8cdc8d300da005446688ff179f2f3c8694f15890a3c528bfcdc3012a064c3034f159e2a14ea893c56f2549403e079916b15b538962b791f11a4245fa6e1c5270cd52b1e04a86068a4f02543318dc30a4e172c8ac91c721e247dc2e59159238e43c40788ac712523892563cd9507963b0c8cd45279b86172c8e391590cc602548e58ac723a603c40a08929201e0a7c6408edf0a4d403e0a08e258c0e30964aa900f03312b1e8e58dc30b96198c04a8633158e0a7c3038197031e30946b78527870a3dc489384890e8e12e4293878e984b172c8e391591a423f4c8ef8c88958f172c8e391591a42309456385832376002c004812923be389445f51cb9b86172c8e391590cc602548e591d3241647de14f8607031e47da08dc13d0235482e2e59159238e474c30380f10b96255456386932416122478689552416066402c82ab023a0d62905c239031a0d641568920a3a7002473251cb9b86172c04a86332396181c0cb818f23a6212483a8adb240b020448b51d3853e34848e991f7995e13f427f8068a3a7172c8e3915925bd046e08d80a0a397370c2e591c722b246b44248fd301e22ce27b5c2a51ed5471e38382171a61352e8cf8d4a9fe33fc40cc5159891e1c148324dc38cc602543198dc30ade45648e388471d8615fc2c190f118260f6413f82a5239613ac2a785130b364664210825b06f6473e739835aa39729e45228c0914a9471e8ac91c18c66391a8accdc31a4218cc8e0922d22b2211c76188490afe160c1bd8fd30b3617961e485e4a2b315bc6909159191229da8acc7b70eda1e448ac51c18cc63484319922d0c6634848d68849246546b63198be09817302c3db5197853e13dc00780f315b602cc8438557032e2eda8b5cedf20e9) (ReplayFast.packedGroup 6 0x89e03287eb0256286c3ee87e70f0e1e0c3e18cef0c66198c4a28227127a0c8c3db8def20ea199c02c8da5031e3ca44908485226524f63f387eb24c1089e4e98a7514fa1bcc69091bb13da0d8c410412b80ca1f743f587e70f0e1e0c3e18cef1a4218cc113893d133e04ac19481950f6e181c16782cb0db213d408c84ab156a1fac3f387870f86309495283a70ade499a55ad24f22ae287455a8a06933f19ac49ec0650fba454a476c8710646139c3ac84e51f3243ac20e48dfa1d60bc23dbc05721391ab670a8ac125a514a618e831f133d089e03286330fba1fac3f391fd0f2229dc6a08a7e825701943ee91ac80cb04ac46f8065025633bc4768227032a14a45aa86d115c114a629486071c5a17342e7855d123a199e0598f1a844f01945198227150e2a2c53c907313e101960958065108e2e740dc84e10ccd0196677812b0d5a1aec2e5860700ca23b40c4819320722b34244836515da0162356c12b11be1ab40328a1b044e493c6908ffa8d5b1ab4032812b19de1edc14e88ed064a065416792d3073238b45aa855d0c0e1e242e685cf25123fa42408f97165e40645c448ed844e19aa3dbc2270c6634843db8795230d074e0e989da8d5b089c92780652216089c927806502561ab446fc86f17391ab66908d29183101960958cef00ca2d543688ae1025601945aa838b0abe03ac11386bb0da218cc35682a506b20d5412c83db02f2391400546ad9a421ab44a491928d5b237c3b486ac91bf1ab43e689e91a6e2802356cc25254a15bc1d38d571695089e09581b98d8a154c46f412b837204ac5438d95151629e48f88ab6837333bc49e8ab9179e06e414e83251add06e64768bcf14ea3484677812b23e22a240dc8a1b15061ba455c91bb13da29444c98953122246844108e5f1cde089c1b38d4c844f172c34b86ad0d56181c43d8189032603fc1139038979f24f455c85cb11da04ac8f88a891a4206e450d905513da0a7453a8a830dd246844108ca3074e28bc1918c1d179e0bba55cc8ed14ea04ac8c68a82927b23b453a812b15061ba40dc8a1b23e24aa2476c1b9025647c46778633127a23b455c879109ee34fc0ca921b016626e43e0831f146245d42ab92890956121430385cf122d35be0ca85cb1bc6181a69fc12b0cd523b609591f1037223b455c4c1d8bf61af47b645c18b8218425e7cf3d183a071491f4ab98256361a49ecd21025647c449e44a18a7615142aa8fe2825706e467784a10b961acc0958ab90c0e065c0c790390922423c5e7891c95732a343318a8b0d6633bc4eb89f1143e0d9c14a85cb0c0e0c5c55c412b99de04ac25086b30b96181c0cb81b9031e40e45fec48915c201625f0c3bb06163a8a570c4f7016a3892095c1b909421acc2e5866319de04ac54489d313da286c7638ae0961b2204462846e95c32b84586412b8942198c690863317c23b0c816884917fa2752093c12b024d30760b28f3c95770c5c19089a08943198c69086331a7e2aec8b68a8a824f049c069446f88de11c425084de957718cc60e8633157534fe3198e471a4218cc69f8c1c9a8349947bb4d3f9a4218cc9168c898c663222677c5f901292bce55d923315112aee424922c8ea3358c52841b99a4218cc03285fb0ea247c40dc86bd1c021afc69f8abb01d635041528d2123e234fc34b907519de2a2c5448af313d933be69091f11a7e46ec67792569a83429c6354cefa37621cc87c80eb23e21a5c69087c519de15bc6a08d3986b21a0469c4cef81d614f4677848f022a481a69fc0eb053e3dc4918835919de1a042b78d38957701940dc8e010d7e1af43a891bb01d647c434b8d2115762a2c54489ed200634fc8538cef0ade34e4340848f1bb63c941e491d29a7f2a2c579caf3145d2aee07591f11a4218cc55d90a720ea33bc2b78d390d02123c2488ddb06b23c941d383c905563f4c6c487c521e134e61fe85430f1a13f41ac835504320e9c8218fb499df222429e878d0d020d620dcc1b900ca17b414f8c8a984b493c57d472186fa08c41a941b98ea206e439088f58ade47c46908a831d722a2a390d1bb1b0d06e63a8866b0e4201942fd88f50db212ac25b84b107fa14f429d80f109fa119c26b81b897f314ec23a867291eb23d41be80650462132402985f909ee153c05b851291eb44fc3a891f100ca348431988f5184a41f469c86d900aa12ac25b84b1074a33bc69f856f17f134fe1fe82a50a7a14ec07884fd069a4acc6df4d39846208f46774c258ea218cc6124cefa27e47c469082a506a641f41d39250984b46ec89f91f115762a0c5448a7d1efa354a55dd1bb23e233ba47ad1bb23e23484319917c8ea301942fd85f90bda1acc33186c90d8e1b543a6875101d623d4853853118d6309414f8abb20fe35bc1e4929c98d70a948814c25a14e03ac5ae8141079213dc83a85431c8a003424a4b5d865a107247ac0eb0c6614c447a829f1ee241fc6b7922b06b123d607588f5054a2d741aa8d6f02f2477483a8e4496bb13d4576c1191e3523d68dd8ec31a4223d474e8aab95da2a2a47ad1bb1d8646d23aac1150b6514c6075834fa0ea2fda19ed2db14a1046e3319259067a0f841ee83df0012046a19ec86509c5074619e8065012a18cc303834f031e07441ef83dd079a0f842988ec515b514c646888ee83a30254303834f031e065c14f833d00ca)) (q (ReplayFast.packedGroup 6 0x24744f84adb863226ea48eca8b1a422f244dd4277809a2a344628065053e0dec2a782771b8a29bc53c85b7151618cc334832920760b2a462c1850fba23142a9891d108e2ae4408491d9a420134032929b151618cc92b893d030923164628184919b20543a68816918b21ac61f47b98556483213bc7eb15b6020448e8219055623741ac813901d62d3c73241859d860194026929b119903361558358809b3484066804d14ea061413b89410ade1f744238a2f0aa6231450d87d1075e25b4901903084ef1ee40c280cd108e154c13b8ab98e9e1d5459242778aa609da462c5531e6d1ee60c280cd108e30fa3a8c25906a90616032804d019a211c69086331d8623140c286691fde153c27b85830afe474c13f8a510fce1d443838bcf1f3227b44db9199169e043c2a1868115721ee42114ab9874e0f3c5fc4185809a019469086331fde03347618065030a23160668ec300ca013453a88470c662ae45288669148200f4462916914f923162c1857f23a609fc4db8a51118a2f3c4f6842508420c9c1d38bf9999e28125e7c27f0e0e3ff255cc0cd009a3b0c0328d210c6619a455c8fee9663153c27b8a6b14ea16dc5fc4ab9807a153c27b87e7228e0204462853f24d2238e7398f1a8a8314ec6278540918b0a1c3a88bfd1cbe391c5c48151069a0162026c0cd108e0134458c7dd0a2b1564598846f92da20445928cdf021e441c78d404d819a21240328d210c6622f47618a7714860134529846f14fe47b46b1446f94861d447cc922e841f031c9378b38830b1f9c3a88b39214e3e6408783a3169e083a026c0cd1d862124690884700ca22f45368669050e29dc2db8633030a15fc2c18fd3009a109420e826124f23ff48f64185819a212476180651a4222f45368669030a47b453b85b70c6649e20c2c8491372290c53b854f09ee1f9c0408b3924d20614471846e830b1f9c1438adb030a1452444c6cd0726206228ac7eb15b61d44040888900b2429c48b878d01d608641ac446f9f1227ba0c2c053169e0614902434d865206440fa40cd819a0d3428a8a7d14ea34842378a1b0de6328c6cd4515869a03343ee80651a4214548ae8f5514262c0c6518a268a2b1e4c8a0446f819a154c4358f36869b2ae4066cd210a2a03347338d87151109161538c4c819b31a47338d210a2a2a243e280cd1436207c4118e91193a1b7c1d38d6a819b31a47338a4114ea019452887510c66348428a8a6b069a27b422e8a890f8a2ea44c9895303ae1cb440f88230dbe1bfc1d38bcf136e28bc7be8311076a220403088c5116211bc28e80cd048a1ac47474dd99d4a276a1a6caed069934e68538b9c979f0a1c43890a7084216bc0a88bce869b41d43f38d211a6e37e402c834d15c234e404a4d6b945e281419382870ea221c4211841d02a2053c02c8bcf007a08e427281f5037e375a5fec751170b0a1c19488711f3210723a8c4e7170914563198e670a2a29f453a86f3148234843a845159cce2a240328a6b14ea16dc2b788bd18d234843f384f717fa27b428a8a1b1ad641d41a780810a76122402c80e501d22484732869700a135ae032856f1e1914564f68a890f8a15bc3198d3f0d720a0c6b58e251d8a28141be829315562a4c8ed87810a2a29425fec4f70fce15bc0328dd920ea020429d926917f93766634856f1bb20194786c6b9041d376669f8aed8d723762471c54f15da3c6c89880b5169e238a762c2110fce13240c289209d470e0c0c8829f0595353635883691a993a7603684949ccf019469092aa9ccb17648ac800b0e0e4a2a72fc8711685083e27b80570fce153c59c808111c644c461c4185830a083c11f4e5b8bae12444ae4e4790e2053c5a14e45891235ea69fc7e71a7d38963f385d7092245648e38fde9bf30a7c80b805895db139c5764dd987060a0c1088191047d370e71688149b7f2c245174d398fd60a7c7b88d389b3725045174d8794ea29f43798fea9ad70a9427b87e71ad6355c6c387050e0e474c6c4c0f11dbe0d3a6c3cd691242175c8864d6b8fce0f6c1ec91d3091e1c1491e868e9ad317641558d6a9aaf0ab48074d538dfa11843084d4187b60f648e94d3fa0ea3c3269bc29f1ee22e72634c0650cd130960048e6698332e746b4912e982738b440b4b9d8fce2e725e7cb4f205d2e761aa835301d62bca5c2c6b7012a2bb25bec6b106e23532585c5d716152bce108805895db1adc2448acd8aa212e255cc7e725312ad624484b8933f18cc2208c69012925161168d9a927b1f742a9886b16f923d61c08818844f21ac40c412b8262042c0a9406580ca1f0c3c387e70fd61f740958a8d1b2a2a0411391f1150e488c47a81951aa643041ae8fa891eb19ac113c06502561f743c3878319de18cc33182271d8623d4609832311da1edc83a86671bde1b5402c8da50972063c242891c91eb01943ee812b0cc6275c6ca8a8b1a4218cc5c242278256198c4eb8a8b0c66438a095c0650fba1f9c3c3878319de18cc09591f11d86198c11388f5128a23b419187b720ea37bc33386d500b2369425c818f22c123d63318cef0c66212483d832311da1edc83a8def0cce1b5402c8da50972063c2428916844f3484579412b80ca1f7409587e7044e1fac3c3878319de19ac29a88f5032a181c92e832525a6486c3568e150f6e0e3c27a84ab0a7a3f8c89883d11f2d) (ReplayFast.packedGroup 6 0x25e27cecd1513713cf653486e914dd3cde25b86dc9b67173c6d94e0b832e382c82986069d8b493c3708a809ccf002c8f14d57898612942744d27846608d41684d1b81723bc22a0c7e700aa015c24485511ed2150267ec0091e6d25961dd896499ab0c5466a4951853a43ac693491b909a328a1a7ca1d13aa25445184027809a1f8c1a78847004e246c7da85530cca1aec4084af1846608e4210491b809a1f8c1a7891b235e009c4238af11a36415467e4d1b809a0d3c423802712362bc43f1833da35e33f41ea83d7067a002c004800d10aa0052578c7e31fb1246e013834f108e2bc402648ef8e0620f2271c4f70ab2346a013c027009a246c026834f108e3b14013c04d069e23bc801802709c6211c3348cef0fc62e8c3a38fec804f211c7338857004d138e8018663009a0d3c42384f70fc6153c29d8ea109c63c345d187110e8e3fea5d1c7e31f3a210a271c54f09ee1f8c5d18f3d0e8e1c3c7fd40278fc63e7c6ab802709c60f947e44f2989ce3e626cdca1910aa28726b1d0111ac52cc6539885514ed23be6e88a7514fa16fc8018b3111de274a5e6c6df179923be026834f108e29448b88a750fc6290422e8fa91e5223ba598c04d069e211c544866314d61a8427b87e30a9e2ce4598853b0dbe3a846cd5003869e211c02687e30cca33bc7ce90032022210a6dfc8691b7d41ee2a7853aa0e7064c11f506b94ea45c489b5065943636fc544505587aa0f5c8e950438da206343034fd5832e181a788c4cf092930fe0ca921a92371f8c43085531e22404482a84ff187e210448d90431fa941562a988611a35410e267853ca07701c48f55031863e2682816c365169608e47fec10f00b13c462a988611e22346a28ac19125a50d3e02687e30a2a33bc08d834f1ffa40448015019899e1c9280bc4d3099e10fc036501180e201bc392500f90d23e7a801c54f1ed93ff628a8cef009a1f8c4228f9d8a9e3faa7b4d075204e14ea1a7c515023633bc02687e30cd613dc7b49075069e3c6c29d84890e453da60c98e429d274a2c95e806a9ccb0ca46b74cc58b7e3312712c48f12b9361e42082611cc9322655f822f07412436194818705a5149e1948e928a2b046c332433d87aa0f5c7e941d1a3ce3db208dc04d0b02013428a833d0a4e046c3f18d87121a07443f185cb0e061acc7b48e250d1a474c10c8530867b01342c0833c8e7b322453a433d823629d4026851519de1cf453e85bf1482198c4e987e3121a3ca489e833d14093ca66ab802707ca474a6abc3e3004d322689e8c70921b01343f18f9c91df3b9c502473d8fc61c0c4868b10823701342c0811a8a4f1f8c36285268237145408d8c8883a323bc0e8873d107923be6ab804d0fc63ca431985cd0b9e49646768531079a23ba6abc04d0fc63ca4319874d10ce07442e685cf24b214c41ef88ef801223ba298c7e307c2355c034411b809a1f8c298811b0a4f217c293411b809a1f8c2988ffd1e5218cc0e8811b24b2400c8cb83cd07be0f8447745318d9214c436a5003809a3ff43f185cd0b9e046c8cb806c9ffb1f8c2e587030d661a341088d3e991301342c08515009a1f8c0dc804d0fc632240134ffb8a7e16cc7f7c131021649527f6c54f16723c6c2d981312261243638186b3121932260268d870bb614543318cef0fc63fac2ad86d51fda322453b8a7f13aa290c529845d0b7e399c7738a069ccf1f8c7334c898bb632227f6c70312193fae5fb8f1b027244c27b6cf6d17ed24362e5919f0d1a0af43034515809a160402687e3004e243402687e30a2a0f7c1f091d31f3b361c271446f891e11ba28ac04d1f3a217c3f185149f6b217c3818cac9f531f8c2714aa9955228127cec04d10ca16044868a1b15121f2c53587e309ee153c59c8af10a7629f475086a116621b7c6cdc8430272366a7cac7e307ca0f8c27191d29edb44c478d4f3d9ac6366a79bc00b001a2322794c3dd004d3c56296916a921b01346c3890d0b023b162a98ec49e1b01c4039870f07ce210a762ccad0e7a30ea733c4e31ccd243645e85db12193a961f1883e9ccf20f401387111ccb0f947e94df98b0215546f3c1510b6536de1ef8d6900d5366e27b87e30a7e44c42894af18e062bc26c3c865009905ae2eb849102d535ae698878b06b52b860298ae09ac70f5c2c58842961713f45854c918e061f8c032c58122210136032804d0cc931a60b88998989f211c2708c4d8aa6363c6db4bfd8ab213dc3ee881510220e1c71684b509562fe69448f1a979f03cc036499f847208d40fa491d921e205a462cca31435199e4378c3e88df257469f4277843205ba107c5d902dd061618989a081eb2a145188de71439013602687dd0ab2233443585590fba11ba026c04d18d203d4032929b1516348431981850f7a083c2a7857f0b0643c44dd830d14120f3c2148cd717fa36ac8f991070ccd03d64628941009a09dc462806525362a2c690866901ea083e4f889bb0c660c643de40f590e2153c27b8a8d0c6626ec48e8f99071e139c2d9814f08021ef41868a0901ea004433392a324d103d607a820e923b0ca47238e5f02a2153c5378a790b6e18cc4cf866701ea2ce43c387e7059637146484277809a2314032929b15161fac13b88470a9e13dc5fb853b0cd23a84143922901e20dec194841d1e363a8c1e48723090243c213bc04d04ee)))) (q (q (ReplayFast.packedGroup 6 0x13243f1853b18b249e2264d07909ee41d48a1806d01e6151426184cb0c5e0734141875f047a132282fc5d324913fde2c087e31fee417a6c4c7e3203a0b547a283dd054a1c746c48cd2a0bf1f8c80e84f70a9e2ce429d8c5901e211d48729279235241e424a88ff0dbe2be44308aee95f333f457c8fd29fef13dc2e48fb70c02475c3c7905f1fee49ee156921ca4f3481c2ea88d0a4eb29f453586a1151149ce3278651138949c60e0882aa4df429c1a94fdf8ba649247ef40958aae15647c786d3012a482a933cfeb1081498e14f8bb7070608b41ac4fe58fc6211409c8fe50a8a10dc6d44fed8e3a3fb2930c3e32175497e7af82f6a4bb0f8c4224ae9854e2ba25e7c4f70fc6162438c848f08de15142eb8bcea4b70e9c601525987520cd292bcea105c21a5292ac9b11496285477f89fea4a71f8c2c48b8ca4a3203c05b524da3f611743bd8d149e071c5c781524b88ca482a906c7170d293776009800b08ca1c7c6ee51a98baa0aac00591a90e3e483280ec3df2039492638e84630c5149160378069055a4632921c4450015490651883b3140d48fe26884d50c5146368c6835aa47b0954128862aa477095c12d862aa46f29244fe8ccf135d362e02a8d8aa46b123c38a8afea467133c2658c42a45f08341ac522d89fa13fc90e5229a4162e2457a862aa44b098439352238f9a19ca910c6e30f9a3dea90ec035006e18b2907c9e5052627f2884d109259d48363f5862b038e05949079078a41718b47d58628a40f133c2658628a3ef18ac269862c9e5b3cb48fb83ee899308c42644fa989ca15fc3b18285081241d42d94ba5974a3ea451c52059a9e1b527d4cfa914c947f67af835aa3bb295450491dd13e147de1298762a3e7004c70f51eb8b36047a8f3c84d193d478e62c821304123fdc03551e18b9608447008692a3bf28fc4298a20a3bb333c4dd51db807a07fa8ecd1d70c0212ac02c50fb817e43ea1fbc84b1af1092e12583f6a3af181411d8600a11f294c8478a76a3ab065c16851cb950e1a9c53751c780aa014c36e490984be1a52442c9091296262c44249019202250c4c18884a38b12dc36c453987da14e28e0c27d037e07f27dbc5cf1f6d1d463a88358a3731d943ad8255051146de37985bf0c8e3c3a8dac6a113d146b613e81fc98af315c4e04fe58a8a3f9429f51ab8076034a60dc2fb1835469611e83a49a9708e46a551a1891e47542a145319b6e002c8d48530a337015402986d8a333172c14f818f04ed465e02981971595454e2df9152a327181c04a860299a7375c0068fe11dea3dac669518d9dbe08722e0c7ab08be1702307c29305f6183c6335187805e00ac778517f87c214c26dbcdb7055a03cc795453181e224a4037858b0a6212447ef4db78fd61c6c10b8db70bae124434a517d9046207c1d386df1ad1319e3e28c66a2df1f2c3e88a8ca0d718fc835516d83fe07ec12881d4a2d73bfc4db4e878b963a1a8b4c2a100d5459e9758a009bb337644f85161935e2b544fe515d85ea456e17791598552031a8abc34f14a51de6438827f0d661c1c3ae460f8c1e1de28a9c63f155d3f5e1ea8fd6a2830e9c5c148d38012003400588d2855f004400982ae9f2b1f8c7ca88408d531aa40bf8b069bab1b8c6ea48d98d7623620d0c1a1033d2ae63a68ab8905b0504416513790a63a2a5bec84d16f93fde3f58ff69f131e547c44ec58e5a3b121a5c49106953f6e3f08fda9e5f1f6c79748d7870a235a5f2d0db17c92fae4358ae2929321bc4a48beb159d44ae3d582d901860304895434f8f560d3a6eac85919450e2640d838895a7172c5694ba78f4e2e9a07ac7a501e923663f48dd4834323640d04b6d8f4e2db24a8c32312a12ae627a8ab89ea31eac7a84c0b8bb6302a3b9c3c90ee541fe14f907ea267176c8d24f9b80de4aca47ec5db11f92d6e4268b5a905b01bc416488f8d02223a7c3c5db1f0d3c563d78f9a8a5714ac78a4d4d8f2e35326a9c7a71aa52df63cb8b7c9a971fa46a54fdf8fd63f7a2d0c0570b4144be2ed9166a25b0aac8d5511f8b7e447a88ec6492239409e3f39026a00b21c48024c358bb630d23dfc5db0f7d36462ed8d909bf321a46fc4e258fce38926dbc71b1b6d0d36140834c9d8b182c76247498e9231621a5c5d70695446e3f4924a91a31f8c46843e98d9a0fa24b6c7db12d9310e2ea8c42a22b0c9c88d50778c6e445282fc4b720bd411627b90449c2f1e4c83b4b538f52385a46bc29d16a510362ed88d6880f10342034e358fbe38d275ec86f1d7937de2ed8df69b3317646cc4bc98bb62f22587c5db161d449e2ed87bc9b8f0ccc6e3488990da2222821c5cf2085335e1e78cd683731f740dc44c98fd6132246ec7e911b924a63f4892895270ac4549510d86464762885c4d108c9436e3ee90daa17b0a8485e502980e640a25d8c7df17613cce24f8f329daf172476b480990de2022879c81b234120ee41d90f2929b10c44a644f5847a13d2881c07900f60fea72bc6bb1cad06be0d78612a1f31bac55650e3a5da27fa86cc4ab0dad43060ca92d29edf063c7b750ab8776333a847ca43211e281a84ec2330ec9423e77789b8a10f05c463a5003a56e0af434941df835a077a7f6d03b10893ed605f830905b13bfe1d482991dfd18ee31d8c52895f12dc25787649f53191c4e54ab58fba2ad460949798d32) (q (ReplayFast.packedGroup 6 0x9c11080d709ee1f8c1a280ef044201945288a4114ea29ac2988748868b035c2c084f7067a15042a78abd09d208842378a890fc62ce40408a1b23a61c6c3a485cb1eda3a4c1a286971c0246ec5848df9145d1d2611084f701ae153c3f1858108de2a240408a83067a286c53588bd24d21a9c6df8ba281df020429d853f0912039407780591c023a7449045318dbe3c1a271c13910890cf611080d71b6e2f3c8bf91d28443160406b87e30442211c47785810442211c27180d709ee1f8c2a78abd067908862c080d70fc6444c06b85810a9e02043f18b3900ca13dc6d085310e92009c60a854f0e9213dc3f180d70b9632d42c0853b0912020455e8b391eda088438d8344844313dc06b854f157a1f8c2c0853b091213a4040846f00ca00240058fcf1ff6365c4348220868b172c7498e010bfe03a48b483448e93035c3f184f70b0214ec2448d3f1a6e1afc56945319b42035c2c0854f01021f8c59c806509ee14c40138749182b3da407786bf1d3a01a23a4c0d709ee153c55e87490e3604a45e488ce8e931f8c27b85810a9e019423791bb01ae2af43758c1524ba3f3a298c58108de46ec06b854f010213dc55e87e3167201946db874901e214c46698fcf0252324c00a4da180ca2a442c0846f225d358e327918099b7065c7214bcf8e32123c57f8bce982b28ec53989e713fe195443b4be790c62f9a5c3c76d1811238e32187c0876318f443b40d78b02035c4238065170e0ec43f184f70a9e14ec59c8b01182a009c4714c159602153c3f184f70a762ce41e68da101e2210c97390e50e1e3c440058f1b00ae087478e8e72876316042a780d7108e2e1c3f184f707612e1e3f184f70b02153c29d8b3901ae211c27191af1f222e1c27384e5092a33845d1871119b6439208dd0c91451035e06b88690fc613dc2c0854f0a762ce40328c1502362c046b188e39f2a1c3c9508fef1ff63db4273874b01ca0f5c02c8421071a238a7cac8690fc613dc2a7853b1746210c7d48ce09ac721a43f18f18982b1f8c2c080d710d213dc2a783b18a7601946b183b11eda4a8441e46eb9b2e46021d8c8690fc613dc2a7853b16720f340798da11086437426787250a26478c12a835306f6494206bc7e30b022ce406b846f00ca0ec45208a7d14ea2a245288a2f0f8e2b145418865170e3e5450d8a0506c20a641d4833687631f8c27b85810a9e14ec2378065182a0ec44328f9109ca338493343b1a2a21bac51083b113511bae8a88791163628a44d883b1863e47fa033c45d017e345470d80670ef61dfc27886eb0c2a3bf41d88ae4982b01942c0846f170e30548a8829f0fc613dc2a7853b1fca0e0c7ef8f45209640627f2c0650b0211bc5c38c1522a21f8c59c8f5f053e03ac07884f70a9e14ec02c84811fbe3d141ee90609fbf1e4457c4b878fc62ce407884f70a9e14ec4328f9109ce139424a90e507be2e1a7c8c8650fc62ce42a7812b825616ca60ac4f70b02153c3f18b390a7603c460a8fdf1f2130561528f4507ba133c7d582ef182a0cc27efca9523fd3f1e32192109f23160423791bb00ca4b5a6bbc2811aed3ade141819103fd238e27b87e311c614fa74ec5cf031a180a6eec6371ba3190c51c4da996aa016440b82390c05362614181ff04761d7a468c3130f75162e408881517fa0f9e68e8eb6816f38d440a4095958a29d2032c4f70fc601942a7858116722af40408961027211945c4890280cb019427b87e30b02025405b85c90f1e0f9c2a7846f0b1614ea1f3c7e30e1220f442288d10c56219c17483e68b1717249038ce10c02466c8ec40b7812a160403284f70fc6153c59c846f0a763a847f58841108a211c43288690dbe1c748d38f6d01de22f405b8bc5225e162205bc0b70b1610dc31681c320ca2be66fe87ba954b195451c43e7908a3fb41f385d3245123ee6fd87ba87cf21141f38fed04ba119431748d180e23f92325c64b14d5162e05b8aa500d10ff6542864914d902de2e985d500d102562a7809519de1f8c27b85c90f1e197c32e86330b02019429d853f013a3fac7b68f1b1082211407288470dbe0ff4034848500b211bc41480b7032e181c34b8c0b0b132a0c264c9d318aa28ba1fec01302c23c442558606812b16043f180950e12444204ac54f012907468a48a84812b18cc2c0806509ee1f8c29d853f08ea3a842378dd1117a02540e8884707fa1b7c8c08a7d15063dec53543fd8fc60ff2237c86109c50ff67f5884483a319b43f19253107a210430d81390012132204ac7e300de0742032c7e300ca17443898db7012a11bc4b083e11f8d02562c4858b1f8d019604a87e30e12019204ac4f70fc6160404a85c91f6e153c3f184f70f1e0a7c1568f910a7e3c6c07580b6812b025433685811b121f8c80e863309ee153c59c853b18b203c487283fd099217548368015122e21548bc44c9a1ca11d42648ddd037a1c7447d44c991a223fc5fa86df15f10ff61fe8fa70baa186c74e8845095644ea1fec2ab0045025627b87e309922a6c75083fd0b12162c04a924323ea1c2490590791b523e3c03580f320892a6e2e4844d1f6e49ec3c743fd8fc640749348ea11fbd025626484410fc616242c58e37235247d490585d30b920b8404a83fd00d60054464892120f2192441788111535132627b87e30b0240746c48ff70e1221141f0907920be) (ReplayFast.packedGroup 6 0x1cac7408726966f002c006800923a600dc6eb87c10c6618bc7e7864311a514e68e980071f92214440d8fe1001a002c6eb8009124a2cdc29c8f6b05e52cde8e982f9064a3ecc3dd48ff8fb22c0a003c00721a522e618691268063474c006800b00121e443ca891701fa04a2003d1d3001a002c0048fe11bae00c487880071dea22e400a88ff02520c045878b23a3a6002c0068009006e375c31986490c7a33f47e789418b9218b247fc00b0012003400a91d301fa3f4c467c85502e922e601890f1004e26042768fe11bae001c77a88b90cc2234c7e7845d1ef122e601890f1004e26042768fe11bae001c77a91d3001600340048037119e02fc4698c3516463f3a459c84f156d00c6005800d00122cdc0188941116500c68e9800b001a002401b80311bae13b494f884f1092399c48b8661050e38c47aa80fd0c5a2fcc47f88b9025216d477a879518454a7e2b987cf001a002c00492a7122e013c47f91d30bb6002c0068009006e314494f86611ccd4a9e0ba91d2966f234c7e78b371283474c4a0858b254b05d47e94941a3a600340058009109e21247338941122d1b0e3ec8948828f229c361412f81b6051c1d68575017a04ba951c7cf21bd4a861e982f49ef334544674b3799a2260217dc56312d902163cc82fb0109254673a8563047a05ea45fc7691ef1201642b921082eb1e448ff817525423f220bad1810c660be4006800b001200c46eb81751f9e2adc3228e67166e22fa0bac63305f20034005800900623f846eb8951117e445c0fd8015100a05d40948301211224924a8c00d001600246fb830b0252254449252a1801a002c00491ff17020c74597c313165e249294fcdd7193e207c7e786df0c5d4a76034806d00d6214442b90f1122e30ee3628c3a9b0b21b46c2529993de21544f54357895a12cc2d9435186ae1e1c1a85295853a416267bccf7143a0a645035049a09218b2948ca0b10b6215c50c8beb14394a3e19089ba9c5738ac02c528b89f2113428984f50c0d4a1e3289126a50b0ca4751497f92fe009c4cd528390de363c5e88191177949fe3e48a09004e27ea78cc7e51e31437e2b98ba698bf1f8462f4cab8ba21fa46554e5388ca431403990de9b8f394c6e392949bd337a45034dc59b8a2a3293eca5714c21a8452d527b89ce46e286fc70b21bd2f7691e8bdca4f31ea44104e9f8a06143c74f5269837e26727eecedf1fba0d525fbc7eb17ed34a669492951041499e3e687cf14b548be155922ea4bb4ac402c525590b63122361c8150d862f42033c7ad00cd494e0cb8058a4a31e0c009845b82ba202a22bc45708b621e284ac7df102642544085243a40e1252484ce55121148de0fe81fb0502067a8f1c5c9172a2a841e88af4a3b31e2c3c6843e95932a0c53a8ac914f946a61a68058809b009c02651a7838209ec0fe517f94da2a145448649225d075612f81d4916f3e6445b8058a2f31e1c3c18d2d03863f422f3c171200616d42f3516b9dc62fac2705169a08e144a8a8c289049e094c1a940678c7e019a8a4c29f059a3dcc05a823b00b1450e2b98a0ea27739d40bd811916a92ad6287810d1ce6243c55a4e7b8b921e3a627c30d189102de01380b723e2313c5458a8310a6162c5174c4f804e02dc62791f0989b27c43248b0e8247049409182d8816f15bc0138d25016e2a3453f8c51150902de05b858b90de31321c4c7a3146502de2b780271a4a02dc546913f071102de05b859921b502de05b8e7b0b3215643ee858a816f02dc73dca89140e28c445e83fd0f4502de2a787eb09ee16645fe80b7102a3c8c8508aef1cf5444e18289b69b3b1ae46ce875ca223065c3014e67801a399a597cfe11bae2cba872c65f1db9183605f82db0c1a146a86ec6451e1d43266fe9076a0db1a8c3528046a0d70f7442048ff801a002400588fea0d3270c19089a6a0cb29f46aa8a82a0c3176c308504b86161914893501d8e223a9280dc6c90ebd40662e4865d0c5140560de8f409ff7232c50349918dda26427fbc86725c93fbe0b281cc9fdb176c53f8a850c7a33ea7f5c5d517ad08b6116821c932306cc4c84fe5838620aa7ddca051f530ea47dd4f958caa195c4e24f918c962a0c552ca690c9e28fa325caa50c9629027b6c6370f453da62e4901a954b19245524f6599c24762703cacb0326016254bc307152d1f563ea8e069e2317247894b2f82522cbc6124ac78d762b1c72b4e93883a108c8538f99047a04541d14e6d9bba28ec721c64f14c9386656a89b69bf316e461147af85321ebc3c04dbf87523862554d135155136de1d48c0287cf20541f388109b4347d470f4d3fa0d629d269bcd97147619545394cd381d239b2649cc3713c9324610e8ed8982b3e0490841c587c6071415382f697ab259c75f8962979f49545144ba389ea41a2569ca6d173229da54aca53137227bc503831917a92a4e5498a9513d92af65b989e692434b2480a89a091df27b450d805115111f8e50287c7a2d62942271d01109c51d260c78f648b031f1c339453193de21dc503452b8eda1e4452989b915aa281a237c5c91f4d0d1614f852a867b304c716906884f305b43c7422193fa09e491b40ef93d619244f240d78f2601963249180804f035c648833d0b02035c27b87e30a82153c2378abd09d2009c42391af1ff60f5438d8842804f153c0328581067a))) (q (q (ReplayFast.packedGroup 6 0xf4599414b8ba23c0c3c6805709563acc21f8627007a07ea024c5d107e21384781804920b6052a293c329059a149c27a86dd896a144a270c78d09f613e48f481872439052e19490531c3a149c36e87011d6501261f8832920a617443ed86bb121e01243608bd116b20b4c48691490f1a0a8c01182bd0a2610bc92b862d0e2a078c7d5814b023e04e420d43f18652414c44b88cb09c22f9c48780490d822f4488682d3023e45240f7841b02720fc2270c8970cbe198419490530ba23cdc36e84e1096a1c5433c8513000e2b7c3c684f923d2061c03448978cbe198419490530ba201cc38b81c1112e3cdc36e84b50a2613e47894897a0a617443608bd116b21e3431888970a25232e0a78329000e1c5427087db121e01242038b590216243464082a30046123460644e18cbe198419490530ba23cdc36e8eb3096a47a4289818709f613e45fa4389951613841c4886b1b2a232a6f9c7e701ca150a465c8711f9e28244658a328d7322f43dd43898e0219842e8862b1f9e28245458389050e28cc183828304ca198438084e10ba21ae46f986b517a21a34345875b1032395425290a09be72a2c5048a3317022a3235cca3314121f6c3f48a8d1be6287a1c4cfcf0cc21c042708a8b0eba35443b186970d661ad45a784e514de22f45468f0b000e05341c48fc9034606f435c87c30fd2287c3fc8db106ba3f8451946b98d721c042e886951fa638c21c4c6610e021d8c272875d169e1acc5378f0b000e291435c8d511f9e28242e8862b029a193c0de909507113c2e2e88f1e89c3174427091f10e021984785862aa12b01bc7ec821a9e1713848f88ec30e022a2c42386611f062d3c0a882870ec613946a88fcf034607040038fd9143e3f8438086611f062d3c08c84f5037a1ae41438d5102a21d8c27281c1000e3f642e886291fa63c2c8fa85129fc3282414385db1c8e108490491409fa71744815922d1fa53f6685383cb08413f4e813902a89c3211c2e887db09c21c043308d9d17a225b2270ca8b009e13827e7c1c31f931984251470d8e1a1c2c0034fb390de2b3c20f44a38ba2128a7bcc8691ded3b8e115828a9bf302d402c4dc78f2248420f4c1e9144534f6327921083d307a469e879114621f7c3ee87d91b8e28945af8a329a7b2be40f4c9a714423b8c3f28a0b0fb246bc0138a250fc207a44ee879513ea0a4c6fe87830bb6288c6fc80bf09da30d45138a290cba1c2469e862a9dc7269c0f489dd13ea13847718f551b8e333c5114df9804e289451184ed1bf228aa0f4c1e909c23b8c7aa8dc7134e3d5450589f5053237f477e8a229ed705740e641e99442211c6fe87d9146246bc3c881e913863bd632d912683d328843c387831dea18cc3278643144e28a465490590e123d040f486290ec610bc8624ef58fb228c43c88e679bfa449a6f8c2391c7d375e513879305c3193c89340038fb2000c1708cb499fb2f445d84bf9a0ea2fe25b0c02b005a2d84495424d903e09344114c25800e16147ec4be18fbe2c8e84a8b550ad20e2c40a49178b961aec3ed88110c0212ce25988da91a71cbc39883fa919f0f9400348c98fb620542b48df08a731a3c55f8761087a13942494403a2c229220bad03b107e13544204129874e2d7a018c0b5121d005614f83870fbe42b47ba4009901610e431640078012002c00691d3006243c429c8007002a00dc7e4885b17c100de01b8cfd0016003400480fd122e00c436190f081fb0034004800b000e005446791d2806f00c4878800b001200340038015164614e407e91d2800f00c4878800b001a002401b81751f9e14e40038c2523a61c2446990190cb6232407ec793224d00c60038c2523a6002c00680091036375c4248851122e3f2401880fd02520c5c7338403250e2322733d1d31bae213c73381751f9e002c0068009006e174438092ce880705d47e785c900160034004803708064422742c6511061375e8e992a5000e30948e9800d001600246eb8fc901fa37dc0944dd7800e30948e9831d17c3001c61291d311ca234a0bad1d3000e309459b8fc9063a19140ba8b2b21e12cde0038c2523a61914006800b001200c459b891701fa04a45a3c317224d2cde018817521e2001c61291d30c8a21248c04b2f8bb62f8229cc007184a474c7f0800d0016375c004831d0a723f22492c86102f6304440948e38d76172c742417582ea474c9528175000e30948e9864511c62d1c7e448e3801a002400580230fb2001c61291d31fc200c443188ff002a2a3c49283d320c505d60038c2523a619147f0800d0016375c00481751f9200c4893853985f20c2c950892482eb001c61291d3001a002c00483f3063a215c48b87d9166e2c3c0944007a3a6002c0068009000e3f240ba8cfd0a72215c42d89170ac64a7473345399bae002c0068009006e05d467e89411f9e14e48e988e311a5250632f89408a73001c7e481d723a600340058009060e2cba0bac0071f92474c0ba91d30f26002c0068009000e3f2429c801510b62c8c8c0428d846e0a3229cc53921e21f6442f8ae30252001c7e491d30626474c4698c238c9e2c3a59bcfc923a60034005800910ae216c48b8beb1ccd05d60ba8fd2828f051c84a417590ae05d229cd1d3000e3f24428881b001a002c0048175122e14e418387bb0f822cdc3c987950c6633f409481951cae) (ReplayFast.packedGroup 6 0x96c76c835b0716025c07b525da4ce2a043e98a629e1708643c6878902de17ec78542b386220aca92dc7d314c1495e38c871b000d48e6933881ea13f1f7c84f509b88f2426a7b0cc0913c136ae3ec8f608b4f0bc41778dab001e073a1c9c5a7072548de2b38ace968b2d14212522d8ef613b451b89c913f647ec52c522393f213b44fd4539845e08d429c4c8f949227f44d78c8f14ad1f5627687d4a43b01c4037872a9ec32b9c7a1901d119d028605080689e873d848298f42995b20fc0a08cac98af315c4ed520b87ae1082062ca1f052a27c2019c0c50065318e6318a170fae296a901c3bb240547ce7688a5698db27644fe8c6d137d12ce2598810a3d3097c128875c802b0a7c1c387df1e8e0d64049810d0029476614e83d305de4764829884321c21c3c7d581cf029e057421191750e9615842d951d99602166c87551d3a03a3e7a8dcc23717a1446613f83d50845105e3af84170eb5402e4e786a113951c8625b84f50e410e4e1c98bd09af31b7c6bc4e699cd226f21c9c393201543ae13f91189f3f3e7c41490eaa29327444e089cf0dc6439a4c6ca3f147a263463f42278ac6089a48ec7db1239450614e9172a09341243145111872244264378818a1e309ac18d83f49bcf0e646f350eb8b0a001a873c853194543561198288982f172460b42a385420a8c034469f8ed61da434f82030ce942b686a839707322d5485650d58fb2218484a50d390d62f448dc881909ce38b2856cbd102f5425640988150da22f42057c0af00d142263689110a0a71614829505b81723dfa829c587000d404e3b58aaea00f1dbc3b483369fc31dac91142ad855a01a25c7c465218a2e3a7e9c4d1027e001a727cfd31c9e3f846968a8b05f229bc6c4c9f10f360b845224d2d838619846969089027a3f4487385d50c5e431401e8d89033e07ea7f0c1c30cc20c948bc8a8b13763f8401e91169fc328cc18f8beb22d647fc5464fd3838619842e98fd3064a0a747e8904e9fa729140098a6f13e23f845198a8b0c9e3f4a7f0c1c30cc20c9c01e92369fa71e6c18991269f93004c2ea880a9f5b2534267868c9e7f47dc316880b23ea47ca382c7050e0e001a79bd0271cf13c5e14f83589e2713d47ad4f0b8f0a1e2434684cf0d253c0e34686950956124a759c32716c539663f483d91e7d3946038807307d930467978c11119126463d6899082f305e41aa4e4986b20d4c09c83ee9c8f0ecc5af4de79a3a204a6e6c3e107be001a390c3550e42044402c4c59816201a2040c08118b201a259dc4fd167503363f482190199356e4388de6966f0f5c1ea8b3697eb21943c2901296b7100486a4b3382de0d4c0d1925a96172a245458a2f16b6286a552c6030c02065c7d6490d8476066a44ed23f2415012632f804880d701ac52b4897837a05ba360c3cb06a519fe38a86678e2e001a325c3cb000d188e31591f70e4d187e4dd830d141113fe27f84fd00d1149e501848d861a26d221fcdbd103d01ae3248a5c8093172482c402386521a5c0118031096a12ac25884b7195201ac02486cb180e1b041c882cb030e01a42e984f9087e00f4231807f091a469c003886f029e401c20f448d88a60ca41c882cb02e218cc0f792830cce21bc20e83a7091a29bc94d8e50891b12345248a511c92326a246cd25091a356c52f884f14b9125e3718a82891b232c5af8a5714b607de4cc8a5c8093008c01884b5096e01ac6548329009206f40c385d5059e05bc0fb86d30cfe14143c741f78cc20a1c0fb406b816613ec289404980d60dec0118031096a32a425b84ab065201a42e984f9087e149c23182c9007a01fc02486611e2d01263698d47009211463f3928880ff43ac8274049a3e20124465406b804600c425a8ca909560ca416682cb0166061c03485d309f210fc03f84630c6619840f7878f0da61fa43f087e723e21144003814f08360f440354451a3e2335c035d12f119501a6034806a80ff008c27c8031096a32a419484ab0ba610fc01e91a708c6001c723807e87e302fc7bf4049809244ba0a5c89d015901fe3698d4723e222f43c787e922f21f9c465806da30201263258aa480630ca46f78f9924b9008e194878b05420a8c011921d029600c4024844d096a3bcc45b82c1112d0126018802302961e341948ca90da60a1c02484b70a260b048ed40498062008c0a58ca90da63bcc1948059007a3ada018c02302960a8c150878b243a1e1c1948b03006232a403686d704760122036c4b7091901261f886d680630ca422684b51a3a1b5c11d889680471e1c19486610cbe008c25a806d0062347428788b6806300c4024406d8cbe12d422886610da6396403f8621007a0d32011c65f0cc20a8c15087870f1a1e2c0118057095612dc28982c1007a1234369849723b248e4035c06d00d6001a24bc65f0cc21b4c19486230c3e07d413d8eb2891b1e1c01ac86f1755008e32f866105460a7414f82a106523e6401a86d30dae008c140803d069a188c31091d9091a24342c58496921b2e4c437841c891b1e343c5802710c6125c6e68cac806b197c330863305460a843c38049016a243c02c803d117a0d340e08623006a2c2c8ec848d000e20a414e91f1053e4604465ca8b14be281450d84e194a215cc64e414b80920b0415080b5121e02cc2e88329243a225c0a584e0912f12d4270c05907e3)) (q (ReplayFast.packedGroup 6 0x18d622e84ed0f56146c58b80bd1619165650d89c111fe28643ec894914262e3477c8a1510c20f540378073142e1a6431a88b913e63a947d58c0f0b2a2054208915b2541303e88a8b6918ad22e64e08b8d1df222e231ac7d9138225245c68ef911fe2864807863513e52e363ec89c110c23e7c4f98b8d143622e647f8a190fb2252431ac9a514261e4c50a863511712e368298b8d105240da563c655242127065068a1b1416158c0bd8ac713b61e541898c0f0d8a284c32789c12301303e5058ab514312d2e2748c0e958f286c3ec8beb252242b450c80d714252ad642d87ba88a31504228896da482318a2a0ca1d038e009c6cf44518ac61f0c2288a1f10c215044084451943625b4435845092db15043e18dbd0aa620422a0c04f14361f0c2a09225143e1ad422845418d76284c50d89f325621ad450c9255141514e601386b50e0625b42b48bd10ace14e446444518fa22864427881b239a36f487987c309ee15646258811156a11442e58ac7089e166481644518ab220440b5804f141613dc50986490a821144959848906262d2a2a0c55909ee30e42cc8540a567114447e84891697304c4ed4ab58ab213dc79185990b5a2ad45a54c4b809e282c0058a1318962692958c307009e282a260c4c1048e2232955c2a305a14a1e1e983270839485e5cf86c5159e38fc40c819317a142c6858818f01ed27060138a11108e26941f9831f1b5627cc2b1817b0d8a284c507921709da2c9c50689c1186a438c50a4d19876a3462922c65f23c6329a920c027239948964308b2d1fb6477e8298840a1c71f6459a86610e122d440ba8cad20a64a745c48ceb0ba6431431741b7915606da7b0d191236132562e985d51fd1225e7008aa48f5f1e1c3c18189112d19e60a785b28a6b1ebc33c8a8b0fb21f848718333192a29d47b08534a2df274c32c8a409dbb008c76e4f618c662a0c520865922de274a64aca8311df18fc52047af94a22a0c33c8a8b0fb22a243f08a7d0d3618cc871833314d62a445ef88bd0b721ebc5029179064a23ba3d7c02714be13b487187c30f5d19e640d863315061e1c3c2878314823e4431f865914ea274c8ef8b951f8a3d84269880b23ea10dc64a8679106f188c9128836a3bf206c8e490e3150628141dd91df240729443f38b5f14bd477e63f8a7ca2df1e1c3c1819519523b74287844f05a2201c11e86d8a2db00cc07080a0a2770c9c8bc50e39506286c3f287e90fd62a2c53e8a5f212333245284f6194ea1e0c31986591f8a18b230ec61d039203dc3c74ee18f323b82633cf6113cd183e3d6860e860b1e646334097804e025a033c30500cd26368ef898c956b156455a4a958bb62a52813c7cd24053d763c8928689c704ec271497990ae23f2429c85312f130be3228c2e99931e9c7ae47cb8f96332272cc0ed24891aa631a86a8992f325c1284adf85422b7a5edc7a717b538162b1913a932318d44c84c5f854a396227dc71318bd0aa60138e0481ef13e415440b3854e03da034c0b300d1039e073806881c3038403440ed81da01a2079c0f300d1027604e8068813f027c03442a989f601a2049c09300d103de15480688137026c0344087810e01a2008c01101ed003e00780f6818f003c0634fa19372275487b8a429e6f0c7c4dc4e1d8bb63e8255bc6bb0d662a2453b8a5313722adc4748db3140e1aec0058a6109da02fc6124ab78d761acc5428a771c021af454489b90c7a2b6455b8c0b146246ec05a8e1c99a71f844348cd29b67211c8f88fdb0fc23e7a669cfdb1f3d309661a8a4297f3045408580cc8193490454640998132032259cd13d21c64b6428c8c09017e26a2596c7e11fb60f946124adf831e05ba55ecadf1b5a01a2074c5650a2502c621292ab083d002e35d8027202e1acc34b91f11b6623bc35f907509ee451c79b80070d7636cc8dd86b31c021f9c80b800b17f2409c01e804d004e47c4596806901d202c459c85130b32166c2ff8cd3073a2af455d9091222a39a2848c2f922da37aa55ecab715792cb635f907509ee451c79b80071b661acc35d800b204e013401392b302c200f48f882a722de2cb4195827b212145be7ca8c0a9e6f41d43f38f369b671afc80b8bf909ee1f9c2e58adf1b65409e01391f1150a2a0c53986eb8f221baa6d9cdb300d136be0748068838f45bc6d78a1c80174ad435f90750fce38042e584f7228e071c6f992b10015071e35f907509ee451c95a8013204e19ec00581c71e214af62fd816ea56b1afc83a90170fce38042e584f7228e2fe403480e90162150c78d902719de492a5fcc4f70fce12442268bf8a5671f9c2e58c8aa563085490652af925243bc57f50179c0203ac3f386bf09ee41d42a18491055b32bc128c2ab0559045e1e387df0702363c08b881281234abc7cc838d05de2e6c20a82510df6414c7cf904f048a078c42183570f061e143f090111f56405c04882cea55f0bbc20e82510596078c85c4117896e107c20e8117046e0162593c5db0ca22c9a61ecd2318794ab61c8802310254aae12990b8a553008c872503d950a1f2481e802714b94a9e3f48ccaa54b1f7c0a3529d828248a265fc78b197e4a7294fc70d0c5d4a762e985d500d14a2602a8d1d18254a0e08c823905920e6a933c3e1000d496e6e4925b14fd0e2e1ef9052812f0a941ee906b107e1354808872520c6) (ReplayFast.packedGroup 6 0x30dc997d32b132530de4c78c37132543a62e8863121d20bca995c32112bd447603b807d08e130de472884710aa2f944cb46499d5609b21a5ca8b0696172c2e88a6f186e29e22f3c5130882179a1c4c3890c922a1a1a5c34b13e22a2c52a89bb0632321a645c17122390d2e99587e70a9e0d2c1518c8a9f0b0a747c2532d854600c2995d32b001629bc54583890fde44ba995ca8b001629bc54393298c924862993d07515b94c961088358a5ef175c24892f706954c8e1948bbca6430c7c9084f13850201626c0c4e51afe1d8c6c08f129faf1c1434648358b96464a07ec8691fae03f21abc8690e3e20d438e8007029e16cc1ab84e8a63f21a477b93150e3a415298ec7e110d21c4c98a40fd8fc221a498a88290e3203f298dd27123d14c5e98b8952a4531394914487992a6244443c531994be215c512531790ae24ca98ac83f107a0f548295313a57e3d32988c78310814c3e3318f82a5733164289529da47e4a72425c84b25714c363308f82a617180c984c633161d4c1e6d68068a60b190c6e35303807a35da980c8e7000d4bfe32e804c9e43206479092fd816a2d526f9c4ff023a04646f9849101414a363f5854f01e24a32975c0130bb24baa97dc23902320162791c7dd1b5e31648838f229f5b172c72b86bb12aa18047d68692a5f31fa4128878ea5ef446c83a52f5829e3f62979c139001d4bc614f8abd04324bbe55f80cca5db05f47dc52eb8d1a1a4c26784928e53377c39452e986a60f6c1ec8006a5cf01cc037858ca5cb1ea465e52e38cb231526dcc4411b7102f605e80bb10f14b8603991f49fd71e2c2ea85d300d23faa96fc5d30baa01a268cc7a71a313b167628a78a5b729dc54286e114fd379605780a0871317746f28637071229e256ecadd0ea214fc2a184cd000d2b760788adca5b3196c96c4ef790d23bdc8ef52d98642449a96bc44d05454b0616792c105a54b563c887930f2a28c451392b313b94b263f58c8a8ccf24a46b4923501e2199a5d3c63f109e46043b48ba6a58b11746f6528b8b9a4a2a960c78b25160a8a959d2b320872f441cb9042a56742c495992b596aa02d41cc85130bfe113495552b3a566269c95a88b90c0e065416489c3103228bc42390f7144122e62e788b8a56b4acc05a844f089a304c716805905461e0c40c819721120b2c423863305f21f0451752b3a162144c227844d182638b451082a311e6206416882f9108e065451788e51385410e2b68bd116aa065c82182d10f160a8c948c44d0c0d410e5e881970ada2d542888607208622e26dbc7670f2a28145178db714353f0e02b86cf1f8549f63f2835aa4cf1b14589524190ae44ca350d0530d4143e60c981f88ddb1bb487c522780220942618c09f18613f363cb8fcc87171f94600838b10793a9641e8ea520a5487e3ec8d83195a3a9400351fd829e001a8ecd1f517b146d69748a4ea19f1f9415291fd20c537a62178e1e9b8b3fcc8f44da3829e107c211838d051528f685d91de8d43499c4204635807618d228cc6a114790ed62768575017a1462125c3b504951a865a887ef24ea390c350921f0fe3215c89746a18fde49d43508ddd0fde1fc48974d618a963582350cb510d411fc63f7927516a2368c7c092910fe2449a6d1c7ef24ea21246e2802724fa211c6d18697219e489c580856f0b3e4acc88a84ed1bd22b5492050cf8d2e368c3f792751092371414385330fe2211c5a880fd029e0f5c21182f9147a390c893453389ca14ca5ffc329050e0f4c8e98cd7053a2ffc8f482ef029e433a805c32323b12d463f78b5124e93bd643287e519da414c41e4b519dea2d4490f87ef170237a277ac7ef1b464ad43848dc51092402c77a8b511bd21a5c438814f25820a1c3b284e723fe0be418084251f3246d2960c7ef256a368c3848dc510924a448ff52b59dea4ad295fc587257d402e77a8da30d2e3d3277acda30fde198494886331d771e448934b519b461a5c3f78a3d25822d446e28ef51d7619847ab8287259e174c6894ebba0164a4475d4ef5a5922d463f78b5107a6487c93a8857258a47fa5a8cda31dea21945a84ef5947a1fbc93a88bd2582368c3c18f571de94b3e33081c30c5d3aee75d9274a5831fbc6d187091b8a4b0493a52c9a43e1fbc93a92c51b8a4b1e42691fea58b0c7c92052c38e1a2e2431752c190921fbc8ff929103861fbc94882f91b46490401e831f222e487a721cddd1c8514ce433853294e31d746bf872a8d4329943508a70a56b1fbc34b8da324ea28f445e88711f063bd69488ef520153d36438870d1e9a4ad295fc3d721c14ad638680fd04fe1d72959ca4d0d42292251eca3d0d4228e2958c3cf07a2001a46fc29d11bd4a86039870f23d14a4695092412522402a8dad1b513c94a864ea89b925230c8493a524193661a844d7520b90e23e6420f841d02a20a1402c51e9a0a6210a8e6c30b164d456e4338709079a300288fc7090cba38fc4338f6923d23daa879c37b053e235c19183c716c60bbc81b835104ae05941168bbca06f40dc09b800ea06f0a3c09b801097ff21a45ff502d829e482a17dc86b05f53e7e3ed8b029df31e548c04c639fa20bba62bc661114115de2bb83b51045312e42b91fe981f04f40634b8d9b6a01a258bc15d0331285e151878e8c6b447c31a451f8172147a4e0d295187e3dbc45cc5cd00d1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24040ce896700f62c3c3278976833b257c06a896300f601dc03c819d1306265461f419d92be01ec03b80791cc603544b1807b00be017402d8043007e01045c59077120901ee03d896b061a257a03dc2f912be0c6418f896712e606741fc807a80fb1b3c888407b931e0a7406a896300be017402d8043007e010403d81c3248a0bf4480899b109e035a03dc98f06160a7406a896300be017402d8043007e0104482807b133621a466983d3110a01f4048928680fb01f41c8899710aa341a03dc98f00f601f4427873a91db1c2c03f46b58cc62e7a1fcc87101aa258c5ff899b0d6a265c4248791050e25dc01e918101aa23b44b1419d81aa258c1fc898f050e25dc01e819d11db18cc3218bf3130d067606a896307f2263c35a89970f221b7c0ce91808d6b21c414381df0722064461684a597a205445929110833b03544b18287053a11c44cd819d109205444cb8b25200a23b48e843f981aa258c14e86df08e2266c18583f888e321a41e9926923d10fe636f80d512c601dc03e86e30dd2262c4c381c30ba218c4229847112ed0c2e32a8976833b325c4b9884701aa258c5a18bff07224cd20b0c7db244903564c9932b02c2016c02e804100be00fc02180d5120a264c322830b033a24c44cb430b82c2016c02e804100be00fc02180d5120a264c322898f109e388a0cec1611326176c02d805d0082017c01f804301aa24140ce896717d63d543ed896f110a1bcc185897310a2328a185c1610082017c021805d007e016c0ce896717d61f6c442899301aa2414617896b0c8a36740efc29d072245ca0cec9930f2a0ac40b0805b00ba010402f803f00860354482864503ae484442889731c9a2f540b889490d8a1e0c985416193260c2c4b3899b033a263c0ef899710be016c02e804100be00fc02180d5120a19146d581608617266c0ce898f03be1e744cb41df80b60174020805f007e010c06a8905132619143c881df168e259a0efc9931832215c4b98847033a263c4cd805b00ba010402f803f00860354482864503ae01ec03b900b12d60c2c0ef42fd853a3efa0cec19d132e264c995899310aa1e4402d805d0082017c01f804301aa2a8c482419d9336016c02e804100be00fc0218993033a42b448082fd0d6a25ca17ec99b033a09d62b18c06833b016c02e804100be00fc02180d5120a264c32281d712ce0c5c0ce827517a906764c98795062e2eca0b0c96b00b60174020805f007e010c06a890500f601dc17e81de81ab264c5b8897307f2259c0eb879501aa263c32b885b236103561fc896716e225cc71880d5186e058206ac3f912ce2dc44b98e3101aa05864cb836f10ae440a06ac3f903ae03540b0819d0cba1e2c70f85ff0f0e21ac259419d87f2259c06a804100be010c02e803f00b6129444281d703392dc61fc896701aa010402f804300ba00fc02d84a5110a075c4c9902b131e2dc40cec9011d0a265c67e816103392dc64c98b712056263c1fc896713261e5471880d50f0e3b5436289971d7e484276ad02b131e19741fc896713261e5471880d50f0e1e2c0eb8e3f02c206649088057108e3afc46d89969d7f211c42a88491daa263a1fcc0d5053a25ac14f896f0082017c021805d007e016c25288851f5a211c75f89971326176c1fc897310c621b44cd898f077631fa1fcc0d5053e25bc14e896b1f5a211c718807b00f20ea41fc4ebf9f5a211c75f4fad9f5a263c815c99316e238c459387c104ea260a7d6c0d50f0e3eb457189969f5b264c06a87871d7e215c42489731dab266c38493149d7f264c3c88b71242238c606a8993062e0c2c4b3829d12d5035606a89929b3b05c472640d592ee196c06a8171265639326c2cb691a632bc40cc48d98bb6207a13ac85510b6213c13a899681ab010402f804300ba00fc02d84a5110a03544b389931a62265c7428983132603544b383170f2a34c44cb88d9131e19745ec8b7108823b52698c0d512ce264c61bcc37131e33f618b804100be010c02e803f00b63a04480817d0ca2393261bc795062e195c75f87bf10b6213c13ac9730d86266a06ac99304ea028c4af807700f20c8406a427592be0c8413a8c3704ea257c19091fe84eb325c4b982751e6a265a13acc9712e6211c4af83210082017c021805d007e016c42488551336263c95f870d1d0609d46a8865d164e240264bc857132e214442d899b0f3a263a61bc99705a20d741c8910312e525fe28c87f6894b12944cb897f1833306490c899298332dc44c94bb3a4222dc632d897692ff265c4bf897310ae264a4bfc99310924cca251c1a309451c5e35987171d0d236642a87be8e2f17443808d310d1e129c8158e308c9b1e5468b44a5894a260c2e88c370d7619348448cfd1cae422435d86010fb6400c2538bd1182519360eb8c37094a260c4c985db122e211c2e886bb0c02395c3ed89671f5a25543ca852116e21a34349897f0e021c5c2538bb3000e25bc2a98583192e236460c44a5894a263c326804f12e6216c4c9464d932612944c7864d0f264cac90846b5863a4952252cc3703ae264c3c98651094a211c4368973063a4842252c5d10e021f6c35a868d0d161d743ad8d9d049e12941448acf1b0930de99789930082010c02d805d00be00fc61b89010f264cde3199126a66b266c4248996a6674c744cd5331862e2c3a61bc9770cba) (q (ReplayFast.packedGroup 6 0x260e43a888290f348b422e8879249a3b9c2df89b290f333fc4e740bda14e107201fc03f10f100a6014803f017915f6014803f0af918d6014803f0c691bb6014803f0dd925ee01f80292135130601f8029098105ce01f802902e5115e014803f08ad019e01f8066830300fc0c04977807e41b24b7c03f225525ae01f802916190f1601f80290789257e01f802922411e86014803f0f4116ee01485ba8df300a401f86f889e700a42794025805200fc012495b807e3bb24abc03f1d19254e014803f1cdd253e01f80291c2121fe01f887e800300a40004875805221d24a5c029007e2ab2448c029007e2242446c03f00522232440c029007e2202443c029007e221a030c029007e0182445c03f1115011e01f804690f700fc43d4883807e220a4a3c03f15c9250e3828d32927f11346d78aa49277191c557440d946227542068a6c926f49cc71389ca92672d443fb492f8fd235ec25492ea923f01cc38784e51b7524063b08df5051118ee2588efb0b65141e2f18a6e8317211c0b1818b02ba063c0c382a1208e18ec60889010eae39d45898e2d07320b0c258866d0fb2364c2758efb123e16cc7e4856f237e2ce4283491f85e6247c1774901908e18ec5fe818b208e05740c781870542004c3ce8beb0f0a1dcc365881905862404495c2f3181e0bba480c1e91202297c491ca51140a26dc1f88a8a920321445048a6f239a275a0f4c1e9145d1dce8238df9187118ee8d78ec30316411c423816302ba063c0c382a1002618ec384863108ca431403880730b0a2fd414485b31a8e1d8477981528c7746bc0c788bd1d86211c0c38171174a1dcc31d890110ae248c5034901a2e229d402e89008c77061c0b8818f108e3b0c8d78773125e249c4958a7d0c7629d2495c8471d8646bc493818702e2063c3b9892f0236215c4958a7e925f274c42b89d49257063c0c38ba5117a05c449591270c7729ac31d8a8892570c6c18e89b68ee72e9445e8a2f1462248c4fa8773124f1c0c7ed8b2d23d1248e5da9126923f0f940634901943628bc63889d28faf4b4450d47739452289c4e1863b1455150634a84cd1e050cee3eb854085bf219c88c424f86f61dca080c24f1dc502368938bdf13a22c9c534402f866a0cec080808c80571f1493f402992a600ac4ab879112be24cc0178947126e00a416f89270046248c32d912712a600bc4a3802912be24cc16f89270046248c190891e85bf0b7c480894f12be24cc4958923050e00bc4a3866112a6176c01e8bf316c10b7e16f8952925724dc4a9802b12ae1e4432d8b46920324dc4a9802b12ae1e444804029926e254c01589570f2200a4480c8550caa25aa2c5c1970a1a181a0eec6551a2d00a64a780291286254c01589570f22257c49985db005e251c43881dd1092162c4ad8661004e017498e8923127e367c497894b127613b42dc91cd0f0224ac14a900b124d077649b802912a6250c327802b225d00a601789470cba162c0ee85c90c02113471f8ed7126e00ac4ab895f1266254c7a6814f12de0164014802d1f32247c5e48926805305c40c4818f124600a4493402d98b2038408f402992a600b4014865b120125be4af8933029e01c4438802f128e19742e482850472465c0c98af1084a4ac4196458b8056255c4af893312a600bc4a388492626256a0eec02f128e172432e850d0c0100ae0ee895f12661b0c4ad858b127e00ac7bf893a83bb07744a189530c9e24da0eec1dd124e254c4a1879312a6449c16fc319123d07760ee89230ac6257c499802f128e008c88841dd92be24cc43785631b1e24bc4a18953005a00a40158651123e0c844b789270722301c4ad81dd02e2450416f496f92a60c844a189530ca232124afc95312be24ac183896f12ae176c016802b16c2387458f8927076624bc4ad8973870e39d24b7c95312be24ac18383f3262e25bc4a98c870a0d25be1f9931712a6257c49583070bb600bc4a3802d0056387416d8b1f07660a44497895b08de01744a18c49129d257e4af895b004e24fc49d84ed12a6176c75a495f92be248c4a98851126e2d5c4a9495f923e25bc4a98851063e254c5e4895f124d25be4a18953126e193c4288ad9123d25ae5d0893a92cf0a1c330921685bf0b7c49540af8c0a18243c585cf0b9a1b5405782d092c70ca43318195050e476a4afc029005630fc05180d1123d00be017893a920b113405941b9957e0864644402f920a254c4b1895712ce009c4ad87ab005a00bc0dc904d129d06e64a9896312ae259c3d5802d005e06e44af49678c7a18dc4a781b91285258e4a9802712b61e444248b1b126d257e2f58942920b24fc276918692030c5c0ee4885853a070c827832517163f4464a82cc8faf367c3eb8a608d43086410880ed01c6121c02c43f980de01c49748e48807f00fc4c9430b90e210843b1814f00f100fe01f895e833b1b14567822681ab03ac5fb407b8e3a360a03cc4e5000d01de3c4800880bf410c289844f089a38b4955405d8fca219477a8ced0e1e1a8202dc8b90a2500fe01f897a8087039c02c403f807e25ac03d807700f2308201fc07b033a259c3ca87bb007e25cc423885110ae216c4cd89971b56263a01fc97b007e03544b1832712ee00f4021898703862a8488b8453131e0c2c88e40438c86117488e404190921eea01fc0410086016c02e805f007e) (ReplayFast.packedGroup 6 0x323c3b68ea51df616cc51c883b20a6302485d8a648b17162c292c793068a4644458852514ce3cbc4238a130ece1da44118c9d24da44344fe45258da62204581852491031e4c3b3888091631e4c8c88767016a243c592888114cd1b4e3c98a49068a46443b387db14ce1b4c05a8b25110325a45344835840a081c01446d38f2646441a287850f0e201c3ed87830eda144c36982d1096a08ec36b8a391b1a3024009842f14ca24343308cc68e4708ec009819a8da71e4c3ec8a6f0f0e46445ac8524868b00e42908793068a1f6453791f323222ec488885258f26284c513876710a23a421a2d191176200e440b835d07220d14292879314261dbc3b48b130da629ba2c5c86125350d163c99191102e0e445138811108e2ec4509876723f2218440843418bb21a4a01cc47500720d142c583408da749b419b458b89ee15643ee92cb0a75156e609844f09790d061a280390f2a1e4c23a89e314ae410c25e844f068238b44238818897b42c48218513016a22e430381970592016440c84a18b5a12e21a0c0390f2a278c1a2879314ae410c227844d1c5a304c15187830682016455281970c660b2c17c87c086831e4c52b80390f2a278c821844f1c5a0d146098a37016a0d04479819505f223944e4434580721e543c9834513c6295c21ad04321624ad21a2c79108ea13dc3ee85590a76150c1a28b5500161b1408680b71e3617cc2268934868b464423a8bfd09ee15643ee914a81ab22c476540398f261e4423a91bb14da2984013803901aa47c476186d515c211342ff824985462c1206ac79123761e4c536847501aa00e40138d950ed22bec0058a7f004e1dbc3b48eaf0ce21b5436380b515c211342ff82a3176e0b4450e835d0669082e3c588b9174500e62a7803901aa009c6ca84f70f221e4c53691bb0ece14ec29e87830fce464c53f818f0416180497f91f11d5e32f2105ccef127d00e606a87910f2629b48dd856f0a9e082c01c8249086a02d445c8344886b009c6ca87910f2629b48dd87670ed23c6c227844d00b20a8c6f78ec3104509260c782c705863c6c227844d00b236bc8f5403989ee46ec41a8435232600e402687830f1617342e788b90c12150c1688b051b5e0e82105c0d50ade009c6ca87910f2629b48dd87670ed2065c41a843523da209a06ac0271b2a1e443c98a6d23760e9c25e80d50492082c932926b064637bc250855720ea065c8ba44a189ee0d143c192771c1d0d168c98aa5032e33bc02c85970971082e27b8039251a0d142e5820b16f2001a124c3a709ee09243f5853b20ea065c2d088b92325092625e83a724ca49ac1918def04921e0c8c98b49032e3f8c83a853c849313dc29d84a120ea383c2c540d58f2246ec0138d95097a035412444bd853e0a749354249804e1e443c98a6d001629fc8dd8d9504921b5475788bf1509092602a80b515c211342ff82a3176e12f206ac0271b2a1e443c98a6d237615bc12480550ab602d457080d50bfe12f67419264849315bc0138d9509ee1e448dd907b074e1fac932926b16923f8c2a7853c825b1e543c987910ece314425e8c7f074e04b439182491102252c460847d1992294c52488f916aa03fc369887a8e471a5c371876b0ed219d2369c2010406450c7ba89e0888f127c22344bb8976331221ac5c923250d0685480b500bd09e6152899b000d093e36386088073093c14f87eb004e15bc3918997220e03cc01c8f7106f60d1c2278279086a0d0414f925e886b22f4761835d227e10d40b785d50da510d669288bd1d86061c21a8a990f7509e64cb824f0fd61c8c88380f3053e13dc8a240398fd6093c4cb8723220e03cc9468039245625f201cc24f132e1fac391910701e600e42bf882482c7061c99140398072093c4cb87eb0e46441c079829f251a13dc3c7816d12fa0f242bf80068073093c4cb87eb0e46441c0798027053e4a3427b8ec304f201cc109897d1712094c3c78fb71b4e058c2ea88bd05f20cbc168804d03f2028c01c8af9136e294450289cb817e034213cc29f09ee1fac01382791c91265e4cb84f7049e1c8c28988b9117a01a42ea8169004e44fc14f928d018e272c1ae837b058a3b0c17986d2939715fc12784f70e46144c034899702da25f487785d511720a7c94687eb000e4ba41e48b0c8e471fac83a85570a5a0e0c3914997853e4b22391d263245e01a2127c29f09ee1fac127878e8bdf3dc43a844359d86265c545424f939615bc009928d0ba6173421a824f0bde32641ec90c7155917be53e872314e9093e14f87eb004e211c2f78ec30646093a391c027193e2a2a21ac5cd117a174c013913f086a0d741bd8ec30da728ac28c87f8886b10d42a7843d0b9a174c4e58ae5193213dc28987eb0a861c8c026829f251a009c2cc85970b362b3436985e516363cb4578825b12f92c6e13e915095cb17342e989cb15ca25f464c83c904c22c361298af1804e3b0c45e804d0b32165c3b18a9122661cd2572c2091931272e3f589cb09ee41ea556cf81181528ae45e8a891462281c53689cf9eda29da4e5c29f09ee1fac21e878e93370f6c8c6499795122aac7d149958422376a1d2c0f100de1fac76f8355231a37cc1d24497892e29f2156cfb7055a3962107c219041d264e3f584ff01e6150a4c7c8671949262e35286a31105261e0038b8904b22b7a307c7990c1d))) (q (q (ReplayFast.packedGroup 6 0x14ae45e87b10c6646f44c1834f0f6246f44c1829d0c6600e44e98a410cb2191c5418a751dae17248cb8059016a06948238513089a202c0e481cb22da492c38684e5247e40646ad82891a2617fc96082d1021e14aa0d2c0f7039201da060c76f0ece0b5c16c81a503520304061803e930700e43d891bd0c66260c4e98a410cb2191c5418a751dae17248cb8059016a1ecc5ec92c1089a311419747b3a37a063c4c385ff0f65261e07b8ed70b92465c02c80b501d1260e3d891bd032a00e44db8a050c66260c2e48ca91dba113c2268a2f14a226344c387b5176e265e77f8a1a930f1ec401c91af0a6a261a4c6c58f01ed261e8de82a31cf5260e01c8a41140a29d47728a508f6b02d445c8aca849f113c12747b38b921804301844d031e202c82492e11ed51ec601c8a88846f08dc87c458f837a3f22295c0b305ce0282096c053203608cc56540398ece1e443c9812d237629b452180390c661ec43da865b0caa190c4ea8a8514ee06542398ed71c7e32a450386d50046113405a8a3105462edc168803d143a0d741d483f504ca07e40d18cf688e7198c1a7c325138107569299174815f113c2268f9900b20a8c8ea4039825a1e443c98a6d131a1ecc05781d50072143c8dd844d0546113c5038a430ede1db43b38a53069e3a0c2fe85f713723bbc05f8a7705b6068c405434f889a211c8dd876d235e0cbc84790bd0b9219747299048807302bc3d988470f2204b41a78a53007204b43c88a0713aa290c23a899723761e443c98a6d208e065c2b08e0b0b1e0cbc2958e830ae61e1c1518d9517c6384a1a7c791025a281c05789d50f661e4c53691bb08ea260c4ce878501ee0d14284818f08e61e34363865d133629dc5db8e83069d11ce42391bb23e246bc23985c91dee4c54414871d130d267609689830f22281c5218513132f26e43dbc0a321f511ce4ea8a430ed647ec53b41d5931a211c0968791148646ec3b6829d03aa47c48d7832317360bf41e980b90122108c0a78d6513063cc453b41d5825a46ec14e8791131a02bc4ea879314da11d423981d5064637bc02c86c9889e265a0eac4750f2204b43c98a6d131a02bc4ea847303aa211c8dd876b1d861b2436f87090f6e29da364d0471d4a1e14364883b9336144a364c9b913aa11043648a770df7197472990188d93290c1a18cf088e746ec14e88471486015c0cb86c922ea38fc4dc8ec314ee00ec37d8441107611cc3b0850f1a4d11ce52184d908e5233e1f188ce90771dac36f87b7948624ec52946fb9336181c1a285130f06163c752870f1b0d07568dd829d09f2173422681d51336144c8238ba31fa9075622685cd23760a7442391f1235e0c8c5cd82fd07a61edc37d8423029e407a057c7910f2604b453691bb032a02bc14e83252436270432f866323e246bc6d98b9b133a11c485b9011203e01a2057c12d23761e443c98a6d148611d450381d510760a8c4dc8a0f015e113c02c932d016a28c451c8a52941f1e443c98a6d23762a148d780310652113c6b78ca9229e260a41dc7910f2629b43b68e1308a63e744c141d5a3760654423805703aa1734709844d0c0e02bc11b91f1235e206c01883290f0e3a4c5f1883b26290756029805723760654423932d235e00f433186d5050638fc74e81f903aa1d724c6c12d0f221e4c53691bb131a283c227844d265a2daa4cfc1bb133d28e60ca8c3f176e281c77f8a1c941f04b48dd87910f2629b44c6819514861db46548a77141e181c45c8c3f130626e45038a2b817e30d2507c12d0f2211d48dd879314da26340578a85195229dc5218ab714fe2b144c140af832a198c4cd86090a1202bc27a8512932f1b1c2b08996933702d445c86d50c0e065c8238059132f139c25c498d825a302a4c1c79114a525f63038e970c1125a6227844d00b2021c07f8982927f02d474145098f1203dc0c78604897b02d445c8fd500b10d163c4850901ed074e21a84bc825b0d1423a812d086a12f42278e2d117e211c1a2812d086a410c888812d068a11d421a84bd089e38b4821855b0fb24acc0e98a45044e26ec8288a8683a704b41a28475086a12f42278e2d0072089c0e948b18a521f04472865513a1074e82184350ab64acc3ed878317621d9c4c681d3249e43948a4852911c9074e3b38bdb2566328c8218bb1141d04b61a287950ece158c45883651cea27c409688171032089c3ef884710de39740e9412d80721e541a2856311620d944f4847708f639d44f886c513d6213c09648b18f2a26844ef834511622d54362839513d6277432a885b15b122c63ca834500722c4c4f8893f0f061e143ef896912fa277442888b092fb158c3b68acf072a113c30085131f5e319c32f8fc291632c4c68588b092d315cc4f0493f8f2a2c4c4d08345129223dc4ee89eb0eae414247cd2830c0d22fe8218f2091631e543b390a11bb122063ec8863164248dc40946d38caa277a31dc5cb0d15162e22786cf0971149622784b8868b158c1a29191007214843c985250ade47cc94d87d9180e39d44308e2d073218ea292c52523220e1c23a858b1cea4a6a2c5c58b0fbe46441c38815108e1e4c524876d0ece1da44d78ad513fa207c40d86df1e7a392c57f8a650ba203dc665458b8fbe2fac8c84525a322149494d8c070fb20d1401c858b18222b8c6e18de709621e4c94d8a490a42) (ReplayFast.packedGroup 6 0xe452880cb25be1e3c14e82bf0a15032e01c847504020fac53582b3053a4434568878f145e29f42ea85d3067a0acc14e82010072294423a8325209e2e2c16683a71ebe158c71685430a2612d406542b3840200e452889b70ac600d42858513056638b425a8b12840300e452889b700122a2445e865f0cba29044e98201197228143aa867d21fa4c7c8d7475586121eda33ec8bd040232e4004865f007219f49608e7b065e0a7c151931f119611342a78f1a8cfb065c2fe9168840300e400488bd0cba2a0c32f89d30b922a240e9876b0ed21e3407b84f909ee140c2808505031e42f41a282d105f21a5c4b4861d06462b7c517820104d61d5433e833f2332468c53e8f450dbe19d233ed1af145e0d7411e84f9117a2b0436c867d1e221f8c7694755a35e28bc54185c9151621cc62a86df092e310c8cc8c89221643143aa4969865e4c7c1bd90fd119524f6289844d142d214e5f5866c8a13174428447e3874e0fd23cdc3091395142638a8694815f01cc037924a813b27f43cd89d8801300e43b3800923764a5c2e480af145e027430091d70c0a1b3c35d86c517a214243f1851319964bec50d8815108e38142598a8a8fc70694284c03900124a5c2e4809d0c0a142400491bb00724a5c2e4809d23ae2f440578513136e294470282b2813b00e400492970b9246ec226809d0a57069449a409d8072002494b844f0b9246ec0578a2f13da1d9c502809d0f1a03dc03b81a302ca05746db90a11665027601c852b00124a5c22685c90f1e02740b3880a813b00e450280af145e002494b8a9b14360ea44f6835f0b921e3c22791bb1b52014c226891108ea1dbc3b4809d0a86297c4298e570fc5214e01c8a05015e28bc50d83a9001227b41af9297089e17248dd8da900a6244423a876f0ed217fc81c87e394fa25a423b89868a570024288c563237502be01c8009252e25248dd401594be33245454009807202bc00485d50ba601a45288015072244342854015807200242e88a7d0baa174c034878b08ea02bc1f58a6b145e0054288833d93a614ac0348e2d05a2066c2b1833c8a5741746238beb10c22a0c4298a8a8a2311d40578009007229442ea85d300d222148278b8b1c5a0e9c7af905d208a032e6238a5f108e2d7c4308a8a802b00e45028a2f14a217442ea85d300d21e2c3c489b7002a0284065813d1cb2265a00ac039145e17542e98069002a286c1c380e71e8e32fc197819117a2016482e8816802b00e43f14009815e0024288829d05461e3401c856b0892144c15f89b714a239d400a4511815e38b401c8a5100120a74057850b8072158c73a80350a55005601a82b28013142c01c878f09ee03dc0578009034605940e48015143600e450287670a0a3cd41678a2f05f233e2004c0090f1d142e3c7850989f2116c07b40af80721d9c45e85c9015e28bc288878f01ee1424285818f1ede113c5db82f9034a3f247dd8a1a8a2317243c682a3089a475c30282c122d102be45e85c90a221e34151844d0c0a0b0405785128a231e3c07b85090a16063c2278e82815f411c2b291d70a2202ba2adc2c90a2514ae4db82b380720aca1f5d043086a156a159ca8b140a1dbc4b88a2e83a700e449e852b03a61b145418a410cb2274c15988ef14ea18cc2c742b38a560fac43080390a5624f40e986bb01ee0fac42386c50ece2a2c24b899d145e231401c893d0a56074c36283eb0d762a2c24b8801108e2d542b682b30ed2332c5028aab24f12676295886f07d525a653e856d084e11ec7918a5e87d724f40e9852b16aa15b415980390d8a2a0c35d8a7d0da21b3c34b89110c661dac3b490db213e297c50d847b08ee0fac2268a410c7e196453a89d30b1e03dc4b4899d1516125c33a499da13e286c3b787690fb2205449a835d159e281492c8a2e900728bc3b38a8b0eae12ce24b8ca287d700e449e852b03a62d542b682b30d8a2a0c31984750c0a12cc08c8815136e1f6429a87571482294431f865914ea274c928913b18b22814709845307d512ce49e81d30a562d542b682b30c66181401c86c51506144c07b818922dd0ace3c485cd0b9e17cc95c41d3927a14ac01c82b31006074c3c188f683a714ac2b180390a5618cc49e82b30c0212cc3ec8a8b089a290430190db14be074c3b68819047226dc528857315aa28144ce89c1981229d24ced2511016070c0cc48038c662a0c4018601089e12cc3ec85350eae158c88048038b9223bc53a42b38a56158c01c81d313da24f4295863310061f7c40b835d21420e042278a2f0c0218243c481710a26028c15989b6900724f4295863308ea200c2e587db2006395a401c039127a200c2e48a750a56290431f886b1505200e295803914fa200c40b8847127a18cc300844f1b52043c8838a5f162621ac5458a5119922a0a4c3c33512d3080c1038968900700e4423852b1006261a0e9c039127a14ac23a9043086a074c2ad844f1c5a22fc4238987844e14d249ec039252e14ac01c893d15161e747c8493d807224f4535898393a6194c520493d807214ac53589831c5a3e4401c89b70a5615ac528863308ea1db4365893d17d6139c52f8783148212e42b9863908922b5453a8a050386202a4c1c03914d63e4401c8a510a5618cc3b689b7148218e453a8885140a2b542b9893d14bd1ec61c88023255a20643c3856b0061)) (q (ReplayFast.packedGroup 6 0x1a6c8dd8a510e5a19bc00481d30eda1f943f58a8b23e2297c37180831efe29d405c80bf140a2e2c87984c8802b29443ee87d9002906be567910882eb22f48dd8039151200243c387831dae19740188f99232e016405a8e831f0a1eca065c039019628bc54181af044a46ec01c8a5100121e1c4b182a702ea0c8c6f781d4854f11d436442258072032c51781af1482294454180090eda1f743ec8a5f1516082c0418a7484173b5c0ce4201872222fa0d7c03914a22a0c0048787117a4a5c3ee87d910da297c1c88a8b0ae606bc018856b0d9620620d7c039252e22f41c889b714a21db456a8563044e281444486cb1f0a44e40cd81de82eb00e450289b7117a46ec54480090f0e1db45208eef14ea3b5c32e87b30f6a3a0a065c039150600240e980cb14361f7c3f288bd1516294452081af0cba05d453a41af8072294400487eb14be1f9454587df117a46ec3c387850f0611d48cb90471076113c22680591ee202d4168818f01ce416c05040cb8072290401c80cb075e2a2c0138a5f08f20eb41d5888d118611dc54183a909be11ec00487d915121e5c4a588bb088e46ec50288bd08e6274c0e98b76819700e400480cb1516009c3ec8a5f15120d8409940cb87e600e400487671036032c3ee8a891d860d84651876f0ed219c419a40cb90360ccc01c8a830cde002452f87ed019604ce01c89110ede1da419b833501b2036c1028113840625ea065c0090f0e1e1401c876d06ba0d7c11389ed0d8a1b343658b250ee602d452889b700260b442b98ad503362d9450240a98f0e044c09a813305e1023e153892a801300e410092972376032c52f800914ea24440e984750ed6140450d808f041615b45e88b55044a06bc054420b8072140450d80cb14be023c1058201252e46ec0048a751222141453e81af18762a0c370869e8a0300e41009297041646ec4308b228153140453e408f8072082c10091bb0152218c5178a1b13da4a5c0658a5f001229d4282808f14f9141601c8201252e46ec35d803904024a5c0048a7503a611d43b585018b961a2c52086df05672abc52840a98072286c105820113da4a5c8dd80cb14be002453a8be514fa02a40478a2e815322045aa856d17a5023e23c847b007224440e984750ede1db43b587670ed20d7c7388339074e0eb41d483ab040e080c3388a0512f600fc30886130152023c22981a30172384c05982f6835f11dc23d81d30ed61d9c06d87a101b225ec37b81ae841700e45458201252e002453a81d308ea2904159803904024a5c8dd800914ea074c35d820a8567141436f86f30c7629f2105c6c5249e1412100c039040222f4159820a861f03dc28942b38a02080445e8039001229d42b18e7510c22c4c18782b28a0300e40048a7503a62a2c37485010a0b404c528450180722902187c56300690ace716839909623bec1878a4084172fac5414201807200241008a05148229d43b682bf14a10806105800908ea08040ca818f01ee1404159833c8a0317dc65a433d8a2620ec45c866b0c010ace100818f01ee17d465a4201853a11d401c8a4104020acc61f832525a611cc05a833d14fa35bc6f1844f1c550cf601c8a831482002469f42b380722904100829d0416002453a847513a60acc30386050cd6266c36a874f0e9a0b4408a830f8b6629442b78b86856700e452089b70076002453a81d308822c645284201807226dc10587891172144c61f844113a60804528420b8072002453a81d30ed61d9c28682b3053a0c3c9188561208e290419e88b9041630fc693897d0b4a168c5288bcd0ec10cf630386050daa385433542b380720acc520430f832e411a159c039140a002453a876d05660afe22e8d15136d0ace01c8a50840300e40048a7503a6117467841758de6404a065c54f0072002427b8a7508ea14ec2b78a41170e2942060c5cb112d02de9238a74801300e423a8009019646ec8de92970b92197c32e80c114be13dc2ac8cef1cf2150c29d88e31e3644c466580b6818300e400480cb252e46ec15f80c101ee05d41878b1282eb030407b82bf056600e400480cb252e1974541865f13a627b48dd81d308ea2a2c24b8949067a28bc135873b18aa136434b858b0402205a060c0130072032c94b85c9237605d449a82bf001219744a480c1067b2524423875710220c3e70285f90a2505d615f82b3001200e406592970cba27b48dd876d0f1a294419e8501108e2c8c408881516aa1b3c1ca81150eae26dc0ba861d061d05d6502817516962b52280c03901964a5c8dd89490012032c8dd8039252e27b415f833d0f1a0acc060861d061e00e400480cb252e1974541865f13a628bc13582bf056646ec0e984751516200c24b873b1436315426c86970b16428a187c5c910c249845898b23043e4af2060c039056629f423c847b0012032c94b865d1506197c4e989ed237628142808a1b164628141878a510182218455545019b7e28ba19ec78d0b92015c368818d102e4294567822f02de068c30e8db6857f032c28842b38072002406592970cba2a0c32f89d313da46ec23a86bb17ca238c27d8847089e2a2c100856306c9080656790a1145e3a2c50d40cb801211d410083eb019603dc28282b310a6061c90d42b38196141428080f708ea08041f5803914a226dc0048a0517d600d43368a2f030e3d1c4cb40cb8402) (ReplayFast.packedGroup 6 0xca4337479ba35e46ec7be90568f2f172476e8dfc8e2f42c402f850f1172181a0e9c287083a2d0c7c181350e1902760e98a01013a1e5c3968027244627e44d189f713f6281438b89ff0c8611747c486f70dea27643ce8a070f22449c6048ef10aea033e067896a8f2f02740e98a0113f227dc50287170e9e27fa38bc865134627dc50287090f2e281c3c892d9137e19843cd93151f061c5c0118921224d1e6e502879113ea215c57c479780ba21945028b131cea1bb43ce88ff0d8a0d7449090e318d91d3e3218dce8e2f1e0c43289f7140a18cc321865b13fe26fc38492bf050e3c7c3148b8f2492001a04ec9f7140a280c32a871713ee281432a87d910c2158c3a7885b13ea1b0c5d58921013a449a3a7ca050e9e1b0c06b89fc8e9f281432a89a315b227d2376c7d90f3a217c84b8fe68d930a8c55e41d38d9226fc50289f70dda19543218a0313fe198443281d28ddb268c50286ed1ae61d3c5038b1310c21aec6088755a322449a3a7ca050dda27d43c892408ddb1f845f380fd140d1b2636489fd0dda1cc638187e10b961acc3468865262a20f42cb90d08ddb1b244fe8a051406195c37686bb0e2f281c377c79110aa4602376ca03140a075c5898deb1f0e281a0e9c5d10fc2074a364c9a313ee28143c992d88d3f029c15c467d9512281c5dc89b88a530a7456843fba16a417c00343f58a5241a2092c7310dda0fd409283fa866f1fbc8208dc910ca1c0c19b46739ebe0d42338c4e509ce21c45c28f99168604d40a88b89235119be0ca905925ae181231dcbff201511b63c39314829711b40a545f98646139c27292b124150fa61f48bd08beb21c43318287240a3e0a280c5010d1d16963f491e08b170ecc13342d9a40e37fa044c08905b115de02b927a851b0a340ff4559804a178a291c5d1254d14465d4824c8a17347c53b424d8aee09344a5420f8376083a282c6f124f11406247800689bf416c63744d384ae3fba264c3dd1ad111ee3f2806f07c2463223cc5cd08621802150c2a1172111de087903688b71f94835444780123f820dbc76b001219ca000c001036d10b67018dbd143d0f168c8929686d328844288a44867b15242a5887a8673211c52f8a25263221445308dab14c50cde1c59040837317640dc4335a32a139427392f5000d0aee377894a854f35a407b42678f52300a120c9551fe1089605c91aa83a732dc94e8f62836b0a7c78e41758fb2009c6ed835309c6489a099c891057606d2089ccfb1ea2293201cc0730e3e3c4200dc5c908b6180a00ac65d0e2d002601c8009002a29f43f48a1b0fc22a2c00d8a2f075e1f6c761920281bb2d7c52840958f8e28ba041ceff14a1006e01c89b70012005453e87e914361f8454587db117a46ec3c3876f0106274c04a8a7501ba28141dd801a81bb025400487870072005453e87db237622f4041878508ea0c8c6f78e0103aa113c2b0833c812b00243c38039002a29f43ed91bb117a020c3c2878308ea05d404a83231bde225c70081d5089e158430385131ba60b24065c5ad0b5e02c204ac0090072005453e87e10fb605d48f887e70fd2232a041ce65089e00c200dc30919e5005601c8a5101961cb433780090f0e1e0c3b689b700361f743ef87d914be286c545801513a629040418a75012a4a5c4f6865f215628147f28fc51542134c41b409580721db4528800900361f7452f87d9151629040418a75002a274c06587df0e5a025442387b10ead02565458a5f14a2232c7bf80b91715005601c8a410072002400d87d9151629443ee8a5f1efe00e404a92970036158c065872d00121f6400a875703ae03640d78697136e2a2c3718a510fba297c23d84790fbe286c488876b0ed220d433a40d98f0a1e0c052c055089e3f0c7d78512802b00e40658009002a006a04ac0390012006c3ec8a8b136e29443b687dd14be15cc56a8a0503ae032c66480390eda294400487dd14be1f64545808314ea158c065872d108e1d5c888820103be19b411d92510335006e01c89b701961cb454491bb117a1e6452082251436025408991af0fe6216405289d3066e006a052c03914a2032c004878303a64aa453a86e12025006e01c802714be11e452880cb0e5a1db40eb803b0266006c5028241173629d405c8f30803704cc23c803914a21dbc3b480bf0612257c1db8893014a0ce406e80d900360342052c47b08f200e452889110406081c4bd803f014a1e6a089c039004e297c065891100121e0c0e9876f0ed20a9c53a8113145e4aa44e98267066a152c3fa8523066e25ec1018338866f00e40138a5f14a21d9c1da43358072009c52f8a510ece0ed40e980cb0072274c133802714be11dc23c8911066a252c1b5836910f5099e373826722f50cd6065869b0ed21ff20a5c0d101a62234081814a84830e9c5178869103628141e2832305fa09046d18d648227032c34d87cb06c2152c291803912221dbc3b4813306720eb41d58112854f00e48c480ca812b00e45208a51019602543378009007226dc11287ed0a9e1484065872d23e2290452887690eda2a2c5b68a1b117a46ec3c181d30ece0a9c51792a913a63b044b28a05066a3e6424e8cb312962254799847d085a33c219ac8bd237611d48a083231f0a063c0348e1308c6237c735901e854f032c01c822514362a243b38dd4844b00e452080cb1512)))) (q (q (ReplayFast.packedGroup 6 0x101420b83ff0b3e1d4c2104417880a068452e887103ba297c1f48819164a054420f842105f20a1c59389c8880b068452e887114be07dc4f18acf09ce1b2c20b87610c660a1c99889c887af21c41eb8acf0ace139c36585b3082a1d821ebc87107ae0ffc59287531a9d0ffe2738871200a06bc3ac8f5887af21c41f488191ab62c92180c1f712c9010e10b82110d42001c2419029008506860d08a610602298c4b483d68603297c0d08a6103ba07dc4f1879510d247a416bca5f10aa25a43968aa307fe1efc52c81c1139106860fb89e3034227ec52f8301146e09ee32a8b0e834321bc52f81f713c61e544d683190342272432b921f03eb345c53141a1935a21bc0ee81f7007a06848f482d714c50686193840500ae335c13d81bf129206840fa440590de2b3c7d9841d02a23c4a16bca5f109e07dc4f18319177628da0eeca5f03ee278c49582d714c6077453083d794be0cde42491fe83bb0cdc0fb89e314be21bc0ee83d714ba4c243b143d785ae298c1c9c64d14bd077616b8a63074e297c0fb89e303ba4ac44fd8393159e139c2028a5c872707dc4f1886f14be0f5c1c98a5d146e06746118a5687af159c258881887ab0f24325439394be213c1c986e325c90e4e52f8ebd1892295a0eeca5f03ee278c3ca84e514ba077451b42d7866e0e9c0fb89e307a60f341eb83d520a633a400382d70fb2013c3288a5b14b20e4c52e86e10fb2194452c8a470d86295c7838a3687271f6443484e50a661d8c1f48ab911990b5e4fd886914be07dc4f187950bb6298416b81a307260ffc99b876287ff297c52e88550f7e2a8c90889c914b220ac035439394be139452e8a3710aa2b1a19bca5f03ee278c3ca840b04a60ffc19b839307ae001c2728a5d146e19544018a6110aa4842401c7d9100634ba1c9ca6314be0cdc1c98a5d0c9b07dc4f18405907619321c9c1f713c6297c14387590ea6272451b90050cb64a4c530433787fe102c52f833714ba0e4c52b806b080a36445304405880a41c440a8803a372204a202ca5d14be07dc32689e287270cdc52e83a714be0e4c530880912923af4361925d20e21b8c4278afa87270cdc52e8f8714bd0cde1ff825308160e9c52f85db050e272419b856f20a6298c1c983c7085a101452b84a522522982252c3e90d8a2062202cb2714bd0e4e19b825320a605042c6856f074e2e4c5318a5f0bb63d54530904122510cde14389c9081210142058a5f03ee278c2d9839314c20cdc53188491bed0cde1d38a5f131e0f344fd8ce9100633cc59381a314b23da452b41f794be07dc4b484a514ba21c419b884914c618ec4998a590e1211b449883d5130e0a1c20283ff13920b2c7b58f6912f9261e4998a5914be07dc19b884914c6129452e8709130d24c62528a5d10e2297c0fb83371092298c4998a590e1224c2499c4a514ba21c452f81f7066e2124531863b13f624cc36f87110e061c3c52d8b37000e16fc0a78b6721ba2722499c4a514ba21c452f81f7066e2124531863b13f625a44998803094a297452f81f7066e212453188710c7627ec0d689c9050e261e4cb8a5f03ee25a475d4933894a29744388a5f03ee0cdc4248a63126325a43c891e904fe265c893433783ee25a452f8791130e272419b8bad14b1200e52f85db074e0f345c18a10866f261c2528a5d10e2200c531863b03ee0cdc52f8791263a1c2495f846d133a24c413f905323d210141ff8409059616cc7b585471ed224ca498c4a514ba200c531870903ee265c498499d90e2139427380071f322c041ea827f221d261e4018a63094a29744388287130e296438492bf0ca219846a887830ec648a45c24987946e07dc4b4930514bd24c652f88ed8f2225a4908480383ee25a452f898713f624c452f899d094a297452f8287132e23b452c89631005266e4cd8a5e930f129452e887103ee0cdc52f89a30dbe2bec66183a714220dec4fc89cb130d27e614383290839272e4ce8a5e934707dc4b48a5f134624c24dfc6af10f5268e2528a5d14be265c143899d9392266e32d8a36932f18cc2528a5d10e2297c3b18a370cb600f433889c8930f297c0fb8969126102b609180ac8ca321a47bc88290ca24c52236c8690f0e11b47bc88290ca31c7400344a583ee297c42a897a83ef29841c881f71cea298a0fbc4a514be213c2528a6103ee077c4fd898714ae297c62789ac894b29840fb81df13f6261c52b839114ba2fac3c382cb065227248e68a5e83ef29844c3817114ae013c52d8a5f03ee05c40278a5b130e295c2dc839114be12944e486510f26178c34b8226894b0e4472f81910949261e437820080fb01645e8807c92fb3d7452b4971a3fe25a64b88a5d12d2297c4bdc791148e238c51b497192ca25a452f8791135a0c3419089fb139211cc52b8d63146d25a64b28a5f108e2154424931914ba298c31d89fb061a26b24b2c9e314be24ae18c89ac91c719545d048cb94be47fc44bc7e314bd224e52f88571eaa2982448c84723d1220623b8352812f1f7c43092250716025c420871f20a5214e908883b8caa28da41bd2dd14bd09be456826e866f0cdc6cf48038c6e295a3f9c7f314bd1fd60138a5f0f22216c3f9d2110fc70c7c4d647cb94be215432b831d1b8d1f1e52b802714dd1ede15582768f6b1eec8f747b38e1a3da23d0d23b04390bb61768fd08cdf) (q (ReplayFast.packedGroup 6 0x389223bc053021e3242235d011027e3d1221fc7e502ca351423b927c886b17643db442d92aa40941a843eb909a2f6a1cfc07100de09e21c9c7a50a210ce6141823e80bf144c02f844f0bfe304a045c5d91a6902260458088863b22e42fb921280b71e24821844f00b50c3e2ea9014855317349484159879a2582017c159005d05d63ef8b0307022f9c43183cd1b1e204c5e8856b0ada08c40ba426786f60a7c16882cd0652066a0fbc10f001d068609d847a81ab1f84596884080d7068451281f713c601ac5309319106d01ae0fb89e30342289452f806b14ba216c41b406b84ce035453188611cea2544589856314be07dc4f18795146e01ac0d085db212636ac59a8c3b0dda0bec5928ab913f629644b68115148e16cc01e832b10f21d4c4ba41f784ce035453181a1144a297c0fb885710b629843ce8a5c83ef099c15481f714b90aa613380d514c6297c3ce82a886033dc42278607031e0b2418740d58342289452f885101aa07de51b8bbb14bd07d630b85c3026503560d08a2514ba07d452b80d513f607dc4e4847313c6297c4288836855347fc53041f78342289452f885111ca28da0faca3714be193c3c981a103ee289206aca3714be035432a81a1144a0c1c59540d594be0684512830710a228dc52e81f514c221ac41b89e317d61e0c3dd87c10f2618cc1548a5701aa180a16bc2d1059a065419742a994be193c4cd8a57032a27220faca5f0f22068451283071781051e034833080d7051c4b48a5f0342289403592c714c5051e53081a1144a297c0358a6310a2051c2b785db1eaa07d2035c1470342289452f886500d627ec18382a913c61e5451b91270f762e0432d864314c2272452c889321c50aa652f81a1144a01ac4fd8307028e1e74154406b828e2194829806b034228946d5833914c220dc4f190c7139225a452f8791133648420a3c2d7063a298c52f81a1144a297442d814707262184180439394c6297c0d08a2510b6487c180c97114c10b5e52f89fb063a298c8298a5d028e0c04530879105ad0c0652f81a1144a0c1c18e8a6314ba216c180431d94ba291c2b78a5f063a29645d38a36863b0684512806b063a0e4c5308a5f14ba216c1cf87930f2a295c4f184350b9243944588a36863b297c183831d062627ec4e4904f13c50e7e52f81a1156a28921c9ca5f0342289452e885b12f509b63ae859d0ebd097615292e903bb11dc1ad406b828201ac039858d14be0684512825d14ba01ac0a383e313f60c1c1c989c904da297c0d08a2510b649c40ee8a5914c218f43fa439394be06845128a5d10b60c1c3e58a6106030774136d25514ad097651b8a5f028e01ac136883304ba295c3c983e313f60684512830705c1097652f81a1144a0f8c4fd830707be284412e82531ed229644ac89c90cc61d7436282a994c24c648ff426d8ade06845128a5f0bb6298c42881f514be06845128a6310a215bc7aa85db074e40fc41141f59d222842035c1410342414c4c08d0914c60fbc266806b03ea29720fbc8510fe507d60d08a2514be21447aa88cb14c101ae0fb8a5f028e1cb413381f50cae01ac31e89c91fca2962133c1a1112e28920fbca5f0f221e4c3ca8a6114ae278c3ef83ea83eb07d452f41478342289452f814714c6414c388871f14ba296442d863d03ee23b453041f794ba297c31e81a1144a216c0ee8a570f261fca0eec1a1144a42b441b89e2828f06845128a5f10a21b7c2b785db028e10fa0ecc36f04ce0a4c0ec41478342289452f88510dbe15bc2ed830103ba1f7c0a381a1144a297c42886df0ade176c91c41dd8342289452f87e3105e0774820886b0ed2211c52e885314bd07764178a63108e1b7c2b788d914bd068652f85db03421b7c0ee8a5d04da15bc0fb8a63109e0aa44378301a07e207a01bc4d504c2050401b42a983ba297452f81f714c6213c0d0826d09aa15bc36f85db25ce1c9c40f87c3085a051c82041f784da077452e81a114be07dc4f1879520a61c7c52c863d0602449a136c1f712ca14cc1c98a6310d2077452e81a114be192c42a8a610ace495c2b481a10726298c0ee853314be2974325885514c2159c92b8a5b0d86295c15481f713c62dbc4fd8a590dbe0fcc34c8a5f0c7a176c4c88b991e1e12ec34c863d0f2a1aa460f8cc51e66127c460839f1146230c136873908d61372325c1dd14ba297c2998a5903ee35f44f145699e3225b22b3c04f202114ce1c98a6303ba29740d08a5f03ee278c32887130f8641c46818a5b14c20d9c34d88551d1d0e4e52f81f713c624ac0ee839314b912963a0874310e21b2c5928acf0ad2054421085b304c2105e0a084d5000d077651b81f713c6297c49581dd14be295c32781f7161e278a105c8711ada06ba0eec8710342297c0fb89e30f2a077432d864313922964384896714c6298442489690f75077652f81f713c60774530820b14b23e244d64405850e1ad20eec96903ee07744f143ff851e0bda0d0c3ff14c207dc4f18a5f146e101432781a114ad10164b481dd961e297a0d0c1f713c60ffc53081a114ba28dc43881dd14be190c32d8a59139226b45e488492636298a1ffc1a114ba21c40ee83d7080a295c4a48ebd0d8a1e1c802930f0cba0ffc56784e70ec2103c13f907114b2272452f8c2f0b4e27ea1ffc6c510e20ffc252440583ba068452e83d710e2) (ReplayFast.packedGroup 6 0x36006800b067641042cc838a801b002c3e1800d108a4102006c7c300160cec820806b0f923d145038a89079a28c4183800d14da20f4423806b0f922a248208c4910ca40f2006c00b001a1f0c01b85cb0d160cec040843104a20442040c7c3001600dc2e5833b0d1a02041a4800d022303dc6574081801601ac3e4811114622a24820833b01023d1450380370b961da442188470c0218cc3d141118102002c03587c920820cec3e180370b961a2c346800d0086334c5038b4d13de0f34544884302b23fdc4238a77076240f2040c00b067641043e180370b961a3410b9052806f002c03587c920821f0c01b8ab70ca2002c03587c9006e1acc81e8081151219545214081801601ac3e480370d662a245188f37235e1da4908403780160cec8208037009b3d142cc8f3a806f002c03587c9009a281c0408a8907fa0cec82087691802211c43480368193414c4224081801601ac3e48a8907fa0cec8208769079a28c48d787a2809b002c19d805d208100de3d18a30801b002c03587c915120cec82087c30ed2004c10c85d909922bfc0458d690a823c0c50384c309560f345188037019a12ec55f8f71022a00340268a6d238e38a418789ce809b002c009833b04321f0c2ec8f0315fe41046b483cd006e033403587c9011612ac7b889ef1462132c1d384c9140e1dc455b836d120500de005806b0f920cec82084c9140e2a246b483cd14620c1c57f87c3002608642ec8f0309960f7c261854101161da4979811117f2003401b86b3156e40f461e87bf13a900de261800b20820cec979811117f2471c015c8650b65003642385b280171f0c01381c7001603c4006825101e608642ec802b0d2a2ebc045888f091e0f5441283ee805700dc01381c7001603c4382903d009a1484006825101e6032401584f7010217643ba9147000e322c6ef40c981e203ac2a780c8809b002c01381c7001a03cc12880f101d6013408e80c9a02e35ec29b80c8823b002c0268027038e03c4382903d0102003407985d904a203ac29087c30eea00ac27b80c90d2e19ec29d90ef09aa199c3948171158503262ec8e4516f201640038d4b1bbd020654587c5151100de01381c7001603c438291f1009a1f141a5400d801a009c01b8a8b0a421f0c0e3800b0d5200ac1c480eb0ed214b40b58b4f23e2460201bc7c50f86009c0e3800b0d522a24075804d02d62d3c1fe91f10ed24602015ca6d0f8a1f1a006c7c3092213f483d400b801a009c0e387c304a2002c1ac80cd042213fc993400b823a009c0e387c3019206e401381c7023a00dc3e280c91d862a2c3e189f10102022c1a0800b005629bc1c488768103009c0e3811d006e03246c5825304a21f0c2a7808123420cfc62f8007028204fc1d2433f8f86468404084ff004e1f144f88a3304a21dc4015833f00b2046405080b9027e001c10b835b074e306a19fc7c3004e1f144f88a331516084411e868d0b9629bc1c4897884a7009c01b87c5151604740e387c304a64824686834106fa41d42ab4253804e04740e387c306f606e201bca89067e28c479b8027067e3b0c08e81c70f8600dc0dcc3831ee20e1424481b904a50cfe08e8027038e03261be90a709122bfc1294037823a009c0e382510f86032462f834109fe00dc05081191fba469419f83db0a0100de01381c7023a0d0462f87c30066001c01b91a086832bfc494848f1049032651889ef06ba047401381c704a21da40648a070682105c57f848f210e009c0e38929086a4a345c44417804e071c128877109fe1a74050434193de2a243e181191fba23f48d2833f0d1a17442e58ddd14ed047601381c704a21f0c08e848f0d061a1c33d835b233e4a34003411d804e071c3e1811d0a8a14f427f8219068213d4066411d8f86009c0e38251023a4abc129d075132504761088edf06b2098411e86930f12105c2a2400d804e071c3e1849109fa2cec2a190751cb613542eb8211223608f41a88f2504c20032026c027038e1f0c075852f009a03cc2eb86a0809b14bc01381c701e203ac54687c3055608642ec8aff06821c1425b84f500162a1402c8b9d14da08ec3dc81a3171248d428540378d6a009c0e3803701e614bc57f40378aaa009c0e387c3006e08642ec92ee806f1f0c27f8685006e28c4013804d23e2071c3b48a89000e317c7fd404d804e071c35a82510f8604746cc8b4f01e61a6c003821711ce35ac02682530eba16a43af411d838e1f0c08e81110ea2033434d80068d6b009c0e387c30bae124435a80eb0d4303c44a187c3004e071c35a86a90d411ad63e18b3b004e071c35a8e5b20e91ad683a8c9925ee084411e826106a11aa607880eb09fa12442eb901723c24adc02c8f27000d1a868f8917e8aaf13fc8d0854307aa122424882511a7100de01381c70f861a8483a80370aae2652350c4ff004e071c3e187691512150c244849104a22b748538f7114623b0c46889ee8d372a348b190410f8613fc342c48f0afe1512326ca890c9626e4518831f10ca185c53b8f8b1485192e8dd847322c9185e3848661172a1e0c752459da5aa28ba2b4c5690adb40c44ee456986262f244d3456796e627c2299c02700d514461609306845b057c11644dd8fd2094434292f88977086427a892e893f129c289403789ee1fa41ea91a1091e155c83a8545214e084401b83590f16))) (q (q (ReplayFast.packedGroup 6 0x377489341b39bba068645e912682db05b45038a0513ea37743f8416d917a002c89a802700d605b41838a0b144e288c14c8c6082db009c03588bd001644d40b5c7d714a2318453541699bfa28148898a2e82bf057c0b48dd114d505a60af912714d5057e86487d714a2047677e89b68223281470c8a50813f1c0c3f088650b0a20f204cc8650e061f8498a40879bd6449a040c00b0ff501364328926806f414c807400d801a0f7415287e5004e00dc037804d05ee071412b81cb06a60d6c618810f0021013601b80270fca01cc1ee804d04b900de01b905308b500de15287e507ba021c1aa835d001a211c49682a5004e0f7401b87e5010210fc7d8808706aa104c42382f9022205b43c78099001a47fc2064087854a009c1ee80370fca020421f8fb105f204440b6878f0132057c09b9037225a0154086908b176e021c00688bd09aa1c3c22d8847182a2a24434879a8133027c04c8b74813f0f741228e3908b6211c17c82a5004e10fc5f6800d06ba24b48ff864d07fa2a7a04cc3dd054a009c21f925e8103463408e8880806f00341ee82a50fca009c17b8037038606ec8c6805d09c630c423b8010806f0a941ee82f70fca00dc3c78169039e18940434037854a0f7417882f905ee00343f28027006e073c0b28d4501020d6c1ae813b08b6211c49688bd182900de1ee8c6f01ed00361ee82a50fca026417b80371a8a3b645ba82571ace08b400681cf0b923e9c3038433013d003604c82a507ba0bdc3f280371a8a3b6412b8d67043a015c029822b02d60bc417c800d064a3acc8d791ff0f3505ae15283dd05ee1f940b58f971c0e1e242e682ad000e1c3c7a284c70ebd00de15283dd01320bdc3f2803702ca095c1a3918c806f0a941ee809905e20bdc3f2805d006e08f436c84b5036631bc0e181c703422f620d9c0270fca0a941ee805d06b6138c040810f0022027c0dc80370d2e0d74006800b0f1e06cc8d787f883671f941528037004e0f74040835b021e004404f81dd01320bc417b8f93082606cc86741dd8bda1e3a0dcc037047a017436c84b5238a0a941ee87e506b60264178800d004e46f416182c520ba144c30280f7038e138c0404037813200dc0dc81c7854a0f7417b87e50c42072c06441b98132017415283dd006e3e5c335403780ba0a941ee835d01320bc417c800d006e0c9475991bb235e47fc832403780ba0a941ee87e506b6026417b81b30372138c7d5803720c506e615283dd01321f941788c6f0b92068430141b387ba0a943f2802700e201cc04081cf0e3a172491f8f4483430b0c120416b8fca073c38490190cba3d14268882d20f102661ee82a50fca009c04c81dd06a5026604c80270fca0a941ee811d009b096c0264159a1ae29f208ed18d043a014c81b409987ba0a943f280270222084c04c41118d22020204cc2a5004e0f7421f8fb105f2173c00687e5041a01748298f4508b6403c36f884701320c94063813708d60d5482383011f921a5c31991ff0b11026602e87e520a6403c7a280992022031a04cc2a5004e0f7421f8fb10662004c38e84651281021e8298f44801b003402640378b323d12006c00d07ba0a943f28037010e02648c6825b24f90266013903700a6043c6878ed8810f1b7c54483dd054a0bdc0d18fab0e1e1c747f68a76806f00341ee82a50fca009c0408165006e0bda040c35303ee0d6a01bc0c7001b0f7415287e5004e01c4037800d027e04dc12e8f451b0e09e4116816d108e004c21f8fb1006e404404084651a45020654282f9151243344ea40378e7e1d14301400d87ba0a943f282f7001a3d14416813b02ca49f2006c2a507ba0bdc0d18a890bb629fc3f286df001a39640dd8c6f13aa29dc3228cfa801b0a941ee82f700de1f9400985cd08f6038c00686270c4211343008d6706a608f402c84ab1c25003603887e5054a004c0d08d8707ba0bdc0378725039e219c326400b8016496c013913e80171dd43b8800b00d6410419d87c91512003436f92570e261c0c1f08a77207a18f401b82a51a02002c03587c9208200343898a8914ee1ddc05c8c2514a500de043800b00d61f24820800d0e260cec92b83e1010200dc5368ab70e0640f453b871b15121f0c3b48a070132044414f8c8106a6038c098821100b2112c303819513aa0a2c5478847084223a2088c00b0221026604384f900160264088c00d2082495c3e18829001601ac3e489ef208200343898a0714ee2a24381903d0c7a46bc43b4099810e002c03587c906760034820925707c2020401b8a6d0e2629dc5448703207a18f436f87751ee2112c2438e8920c1021e005806b0f92410400687130676495c1f08081006e29b455b871b022224a404c811d010e281a08ec25105ee0bc40e781ed03ca180a043c00b00d61f24529833b2082003492b83e1022224a4043871314ee2a24381903d0c7a048436f89150eea1dc430986111a7606cc4ad409980160cec3e19041001a495c1f081111252020401980988223002c19d82512082003492b813b026e03b40059041001a1c6419d806b0f921c4c92b83e1010200dc5368ab71af6253453b8a890e0640f431e87c31082211c303815d031e0bdc29840818f1217642eb80ed09b900de2ee800b00d61f24820800d0e2629dc5448703207a18f436f877115a6002c820800d0e2601ac3e4834314ed) (ReplayFast.packedGroup 6 0x8b41a880ed01ce1c3492580592032131409645cf8b9e33d22e6c5cd089a18022a2ccd114a1150627b8cca8313065400c831d0c1105762a28540813705740c483310135199e63f8a828c9b0a4c50d800d140919267488a1a8c7714142b6455b8f0a1e0c227855b1b4915062a080588c4b01bc11683f88c27261450243d9854a3c7c1ec81cb06620bba2d4c86d11e91636282881310221504567457f8f0e20422b6c53b18b601aa295c86523d110e67ca89d10cb628fa1d2ca7d15061a64535433990c228f20b7cbef02dd026e047809b05e50abe07789dd13da40c44f689df01ae27ac32a82530f81035e0b680d70ba603bc4ee89ed0bb6017443289db055e185c7a08a931f522762157c16d0e12094c06b85d3002627b44de89df0cb60ce432e8de92031094e0b680d70ba6004c07789dd13da216c42b89eb13de1c2402e87d91e860c3c25b82af0f3e1e3c21c863081af05b407789dd13da035c4f5870900ba2194129885713de2b9c7a1830f074a12dc549857f078a13d649b912684a7035c4f5886502da1c2407789ed13be094c4de865b0df60ce60778f6113d9094e0b680d713d601744ed8865009a03bc4ee89ed096e185c4f78a9313b23f9c1d4825313ca0a3628c8db084a7176c470834881af27b407789dd10b6035c4ef86552376460206bc0ef02da1cb406b89e504a61f6432f88610b922f8484a8d0b11b613d45aa81190cbe17244c6852b0a260cac01e80af0bfe0a32129c0ef13ba26f44f686571bf6317206bc9ed01de277442d80d6804f1c4c4308d83004e3d8a0b6c0ef13ba27b4818816d13ca27b483b89e682db279c07789dd13da05b4129926713de15b442b8fc713bd0a0e2df86f51151088e33182831d3a1d7411181930671088e12d822284a7499c8dd416d8b5227bc12980ef13ba27b42c6816c81ab03547ed90528b5327ac4f3918510c22f922c6c0ef0ada27b2077c5a513da16a41e9858d13d603bc16c861308da329c4de865715764842077c58d0b521b0c07746138b1a094c2d2918113d9163630988690b520f4c1c4858d0bda26f42d289ed1576449a309c8690b520f4c1c4858d0bda26f430989ec8bdb0c9c1438cd723fa108a2d4c86913da18942d489210bda18ec4de89df0c9e190c4f289e70e124c6a31dc9ed1242184c2f645a98b5227ac36989ec8c4b27b449085ed0c4a18d636989ea8c4b18cc806886913da1c3c2728763050e26f4309c65b13bd16a62d485ed8b4a449c4f645a9924227b2077c0ef0b4a27b41e99181224e0b6417c87d9068200dc414825f22b916968dd86c3078916361e9886725411626387898e86072a5c502830313a5160e89a8a051706286a2bfcb890f65157e2ea81c918c515762828bea8aaf14cc761850522d5155610b840c829319240a444e38f56138a261c7e925e10246191809083a719840e943578e120d5a25bc30f09850bae32f84b681b303641e2405fa162017a172c2e505d510de9388436812f0f7404b455380a61692290c5210b19150e29087ec801f148400740118a42004224cc5210931124e29084928937148424d40f98a4203e2035c54300d514ee29d806a8a7f14fc0354551a57601aa079c0f300d5153e6d7806a8917122c03545458abe01aa072c0e500d503ae075806a81e303c403545378a6e01aa242c48500d515062ae806a8a7b160c03545398afe01aa298c55500d514be2a9806a8a5b1544035450b8a9e01aa247c48f00d51206240806a892312440354489891201aa27fc4ff00d513de27b806a8a0b1f7403545018fd601aa27ec7e700d513e642c87ef00162aca1b7c79906de02063f7808089c7191c31a4091853a024226ec5c91e7d04963978124849b1f3c12641d38652074a1e0c3c10a09006e009801a86af0d5c32844c780de368a261c86521c512ee729846687271f3c1c944b7869e1e5a06cc0d92375005e00b883488f7219448f44779f422a22235d1b31a51116e54a8a8883a3074454443058f520c1207ad1af01e910fe467906285db198c703405fa086017a175c2eb05d910ee059916c87f31b041fc4029802e00a221bcfe5187905ce3d69026803b00740b94181803a0602219c05724c50aae1e78ff8841f0aac10740979eaa025a218c5c92551105e3d48fbc81fb1f8407e441390ca18ea206c2a525d10ff6434902c87df0c8c46f43df8b923faa1d8c32525290e963ec8cac8713219c8e9436d865222da1b4c65f23c50d2e2e8920c81171fa404540438432010a1a4c7091ed10d1e1b48a408683218490f433f8b9e2b7a19dcdb3235d0c3e42f8daa860f172487242d9a53227b2077c0ef13d9046e08d8a74855b0ff4544428b9b36286a13ccb3114e909766868a8a84af338c53e4253953a27b209ac13516b5090673489d283ef277418c89a683671c340d941ed809a00320eec53d00d5071e2a2806a838b238c4ef41b38cc2070c967882b172a10ec3c58d2c82d72a1454488b314ed050601e81f8813f0b6431440998bb63182026c7030fc2219459e883f00ba027c04c8865009a1c0c81d80271452027c38188650132013481d802714ea27fc183809f013229d408d91ff14ed009e3f080270ba232dc0a0905317120964481920d086e3c0a04fc0990fc221940268731013e373429c816a82db215c6e3416b804e01ac45e800b226a05b40d9816a8373)) (q (ReplayFast.packedGroup 6 0x356c81740e190e2038400384e51ab601641428ecd083a1c2c1938a7502cb274c52081438b7e03e649d8a5081c321c4396814f08421a2420f85b30286274c3a582e714823da452884e314e9018e438806301f2053c07084210b662a2c3a5852a81f3001c07c84e51ab50386438814f084216cc142875900b229042e68a51218a03846688c4114e9018e4388063029e0394767406390e2001c2728d5b00b23f8c03182851d9a10743858327121503fe43881b10d2e0a941e385a924ea03fc28081650a1a31ac1a980eb044a01641428209041a0cd400384ff09aa133c29d4225878e0a94280816506a631ac438805709ce084c11241658a0216a400683c7054a429c0b2835b1ebe096a207c481000d096e273887105e20bdc207841107fe096c2d9444b948210162df893a82ab21c420240ff8d2e16a40d8927502aa03fa20aca5119a229020aac5a9001a0a944388155248a198c14382ab14e10ffe13f825f0ec1055685384e70b5200345458a5109da15cc0aa9281051f19e453a41558d6a27b44db89d3062a429c27385a9001a2a24438828f0b6605140a78411082a05540638b62851f429c1e382a510e2096c2078b630b4e04fc131c65d1e99096e2738b9f0ec223c432e872a82cb429c273837d078e0a944388213043a059404782f70822031c09f85b2842709fc12d876081ff06c434b85a924ea0f1c15289b714fa03fc635835304260a1413f8225843a351492f4213878e21c42108151029e003c11240ff83621a5c2d49275078e21c44db8a7d01fe10840a8814f044a003c1a8820d0426112a112c3c710e2107419389d305f210840a78151028a0554112919509ce0164104826303461d7432e8a75148216fc7748a50844b01cc1528fab04b60bdc1a88011051d05564e983c7054a21c419a80070e16073c17b8225148103fe0d886970b5249d435a8a89078e0a9453e8911050e0a1413f83ff01fe25dc0aa8199043a38fc1a881cf24bd05561ff815104fe1e0c1e3891102aa13cc371800701c60d4408f822d0a1e181a371c4e51ab615bc8338a7514a219e66048a4087ff1ad4143827f050a0f1c438805909ce0ffc2258351001e04ec33c444b8f0608b46d243ff8f060a940cc821d1c7e181c1a881cf08960ffa35ac3c7054a21c4191837b11ae2ef420f841d059a065c0c7814f04fe08740da83510a02024e00880928b7b139429c85b28a1b1404078853d06aa1e3429f44f1865a107a1dcc52f1761048684c88710a3229f448886970dbe398432e8f4d0eba1d6c090828509ce1be402c80ff13150e563318871050e053c5cf8fd885ff0bfc4db4223817e2c7a0d8ca050d2e1ad41ca8a2f077206c41118ed70cba38fc18385cd031e0c0c151806905ae294489a8f71136e02fc50d87d7184d088e0d883b90d6a2904502869714ea088c3eb818913a626dc9268a50844706c434b8a050d6a0e541dc8a2f0446286c1d489b702d21aa2111ca75145e28140c489d3060606b402e8a75140a2aac2de41898cc606220d8ca7d0d2e281435a8395077213ac54486a30d4a28bc2ee891113da2a4c2788a8b10ca017450d839d1f7205c471f8a75227a1cf467c89d30362198c1118183049e016445280ff111513c650282930d2e0ecc4268ee102e238fc8af44eb962623dc545869b0a090ee61ca8a7d0d2e42645418a8916262a2c6928aab0eae31fa1cac6b514821a5c1dc909915122c4c2b1894910de06bc40c858d07220e5454587830f0a113c300851314a23ebc6688fc30cbe29d21dcc6970d6a0ee460b8a41140a29f452889b70a1a089c54486a30e061b8c1138a890eda13ac3bf84ed09de13c4299850b0a26028c37684bd13d91bb617f8d5f057205c400e8e3f0dda274a286c9b714a21434276853315161b8c8538f99143642ac4f646e38ef629444388ed714ea47ec371450d936e29442868ed70e051b8e20289d28a1b26dc528819d214e3e645448a1b13da0bfc58e8d15151611743608a7487731ad45208a0512221a5c227819d1512294489a89b7017e14341ae90a71f32286c3eb89ed23760bfc58e8efd1f82386c54583b90a661b04276829714ea01d44a3450d940a26dc52891350a1e113c0ce800b089a290453e850d1c7e311453a89ed237616fc149924d0f02274c27685330dd914364db8a510a1a143c227819d151228142fe86fb050a01640a8811f0dc62a2c29986c109da1c0e7778a748dc717f450280bf089e067454486e31e9a3dfc07246fb90e235fc3b285af0842109482a83d505f22a2c58e8a1a8ddb21c43318287261e00f4538825f03f11b8e40d844f10e217f42fb86e3050e4c3c1768a7104c2353a371ca75140a29f48db89d28db313b477746c18cba4c4a35ac69724ea1a841d246a99dfa2942350c8f70a0a2c4c491469d940a1a6e528869987e226da348cce714a109ce2e4865f0b9e3f940e18aa10c021c742178273119e02cc343c03305ed12a60e3853f0952490a342c44b1f85188e0e1862282830a1c0a046839a4a2aac65e46098cc6173a262c6630a021d94538875d04c2096c1a8835301d61e2c5f882ec88173b5c32e85cd098a429c71f860907960f243868f6b253e4314689840b0eb5182632e85cd04a217243008e3f0c1247d434192511ab91a0e2e490488c1301cc3858f6b0c5513168538e3f0cba17241e380af0036) (ReplayFast.packedGroup 6 0x19a42bb41a789ca01cc19282ef034e29c447881e70415069e19284e503d6078c0d3820ba43602a42d941938b7e0aca0c6c1bf10d638b419284e71bea0bba0a3c1b124ea0c3c545869711ee1414016841514e903b634b801b016e1e140d880ed026e00b45458e610273049c27b4137908e204476140ed8f0a21945fa901d119e477a016c20b24ea0a3c016818d01ee006c1059275051e172432e869703620f5c076807123ea305a076c6970362006c05b820b24ea197414785c907ae00b402991970326063480c870900e2305c67080710b92173405980330f1e04dc07680a103ba051c2a18d4105e103b62a880ed0a8504de29e813b253a10b42a1402d851e1a5c0d8801b041649d42e4865d07ae01bc1168283016e0a243848c171dae069402c8137029a3104016413780e23384313842f01661e3c09c83db026e0d4209cc5430a7a07740728fe302720bda016c5cd00590a262e4865d07ae01bc7ab82890eba16b43af43d78e1a3d5c7f9800709ca43543af428f841649d434b8e3e826f04dc17b42838d2e06c400d820b015e49d211cc65d0b921c347ab90191fe647d423190c2815f19742e48ed70b9a069471f80b304724bec3c7805924a2202c057843b03860a24003870d09ca1d7a105c1b1016e006c34b830f10d6206407f857f1eaa23dc3c187850a0a082c716839709ce3b5c1198235058a144c22491f504c60c9412d857684c7001c3868e7684b719840378bef05121d8431091831d3e1a1a11ac2cf015216cc7ff852084670e5c16182330cc22624047819a846745e4869420b8d2e23dc28281b1003602dc435881901fe3d5452884ed061e47245458a1b04161974740828f182d082e4f6829514fa1f3473f83c50f010516282881081ff01cc272870b0ec21d6c11a8661051102de2b180b709ca006c0d8869724ea03fc039870b0b9219747f2875f025a0a2207fc0ff00363b0c5458e610a16049e5ed8a5081ff02dc2728073003606c434b853310ca0c3c829870f24ea47a43b0875b0cba198c480805704660aa4233849909ad02de00d869701fe164c2c88563208e49d409380b71b82414a05bc56f1d8602da093c65d213a38fa05bc0b7151504862d1876081ff006c0d886970a16158c2b2856124ea29f40538a5114821f4c4db80ff151647247618d7481ff1cb443288cf16224c4438482ed01b229d2053c6df014e398454580ab919e2c42053cc1723ea406200dc0ff0036411c14281b10ac649d42b2850b015629f434b8a5109da05145458573014e049c11c825b0b6a2b2a07fc01b0362290428580ab0b120a0c031c1ab1515006e05581b10d2e26dc07f801b029e04841e792b1080210242728227232a49d436f8af5099e384c059852500c5048600d814f10e202ac52081b10d2e048418783d71516163438681ab8a8a29d2090ca7d0d2e49d400d814f1512098c53a85bf015606c452881ab028a04820d5ca5114fa1a5c93a801b029e2a241318a750b7e02ac0d88589024306ac545401b815621c407f81b114fa1a5c2d9820b0bf2139493a8a89256229440a28a8b02420ffc12d85bf14ea197460b8e3f003647d45508d3087ff21c42d984e52562139c4db842104fe1d6403185cd0165049e43887651afe16ac09343e98a5a0e36298805886b700f46bb805885cf00f48e08a708507139443886970e160fa43ad865d24e9096e52880ab10e206c453e8697028a2a2c141825b072217e47cc838f071a49d42b08ed7089e156c52085b314ea0d140a7851319a244c429f425b8d2e29f40d880ab14a20514545825b0ac6411c93a8df10355096e141869714fa06c40558a51028a2a2c12d81af24ea06ac32e8c171c7e0a3e00d91f504722a840cc425ba56221c427391250b660f5c12d814f0e190a0e853856101fd096e958887107ae2b3c2b188f70e56139c105878707fe104417741ab9cc229d40d88a7d14821174557893b0c3218cc4e981a3064e0a1c01e81fc828b4ac4438872d0a660e2487089b70bda29d40a1ca4101b3138c4e940ab83621a5c055927501b22c0a093d2b10841036618787df143614143c38a6b10e2036495885ed0a42274c0a7813f16d20bc44f683c505f20a540be82b506ba089a06cc9b70fbe286c43884e511e2135414383e913a606bc888881901b227b41ae817d19a902ae0d88697015621c42c68a5109da25243c1830f0ade029c80281a70c02180c95885ed0a4247d40a7921d18823612055c72d14fa02ac32e866314ea274c52089b7024e14cc2718a50824f2a24055865d14ea198c4e98a8b024229040a18a7c81572a2443881b114fa1a5c0938a75034e4ac405586df0de609b4545827f0a5502ae0d8869710e2069c9588a7d1512049c53a86a30d4a002c2b78911028a001c13f87650eba26dc2fc85910b3e1c4452089ed237603fc88a90eb08422a2c6908a1b13a60be41ae86470506209c4a780ab18f5069e27284d50eb5051653a85870a7a1054545412790e217247a6929d029e04fc5a48c6f01c234c430140e183860012053c65d051d018e438896d14fa244403183a707a64ac454584e51ab616cc0ea8059028a10244f68ecd1afe1c2c319866314ea348467d8c0513a6290441381a703560c5401d8bcb024e029c22b406390e229f403180e103ba08940038495029e10842d9875908f1089643884e5099e))))) (q (q (q (ReplayFast.packedGroup 6 0xb3440c80b5164906362b18beb0f3a0bec2ae886b02d20a7417c805500ae139c36588190ab6063411a80ff034d0636435881917d61e7414e8233034e0634395825f200106363ad876103de19a2001c169053a0be44238c11048638b41cb856b04aa48040c580f70a26113c25a84ad0006066c4088757031a08cc0d3872b0eb607bc3b04255848638b42b58399108e05a414e82f904aa1d5c3ec8b13068212c477d85b30b0a161c8298fab2165095612182c91c5a15ac0dd8557108e05a414e82f90f3a1282121c169053a0be416680b508e906ee0b4829d05f228bc4db831b13a6145412182f902d228bc0dd89b70636274c2bb852f053a015423a843d240213343ce8d9306824b7c1798255127113360b482f9145e14bc0dd89b70636274c2bb805508ea10f49008563108e0a743ab855d09432fac27386cb0152143c2d98235099a12e223ac563108e206473a8b250ead10f62b18a511482211c1c392830a2612d400188110eae2a2c28282330ae613b44e041bb945e05a414e82f9136e0c6c4e985150376090e7168059016a0b320ddc2f902d228bc4db831b13a615dc28a8bd1053a06ec1668513070e12d450d8b1308e906ee0dd8169145e26dc18d89d30a5e148405c8b8b14ea0be452082431cea2a2c2a283b88487286c73a84748377090c28781ba84870e1c94182f902d228bc4db831b13a614bc29080b91716145414e8cdf01720bc412182f3807a19940ff41bb82d228bc4db831b13a614545e882f90a5e148405c829d0af21e0c1798811037601a421e84a08af30e1c50d82f902d228bc4db831b13a611d414e85771b2511d65178a8b075e29445458169145e14bc5af84748a5f26dc18d89d3187e065486088b9016a378471645218a4205a429789d30a66290452884ed0af23cc47e2457985f205a401e829d0aee364c3ce90b32196199430d83408aef03dc2a8c1bb011d14be517831b136d14862908a508a5712140344515872e1452290ca8b1efe11d65458a6b145e0be4282852f09ee148405a89b70636274c5f58a83077215b423a922114fa24742448e2c877302d427b852f0a0a0e1c75183b9102a016425585258b3214ea290c4f70a5e14140b4829d05f20b342898e2d1d4212d4965853a86070c0c54c8a2e85ff1e9c2bc82fe8a3f39847838a748a3b0724047450d89ee129c279ce7309c7166429f44a789ee144c2cc84a70a7513663ec8924899f281440d8d251e02286a07cca750ac6290437985bf03261b140d7815501f2274a0c9ca4114d618e437981928937275c5938a6e821b14bc27b891d06ca043424ccea10a2512562828811102a08f429d853f15de3ff223dc48f0a7508de05a83070cbe32a4227844d00b201a40de823688cf0a8c5e3806885a713f4801856d05a5115e27e84890d2504ee3c3806b0a7604ec65d442d8a020dec15988e707aa001c0788c80882b03ac2048d9901e510461dd8afc881313f424885d70d150ffe2ea8cb0842b0acc244903900d614ec09d821487d738bc50d43d7891e0f521bec28106fa084483943a58fd24adc6bd800709fe14f429d428f8fd2123c2a98d7b051d0aee37882ba8567174438a82b285ff116428e42b5856a248417f89ec842b001c10a834a862f212c50d42ef9512002c3fb42b592422812159c48f0d150a3e1f484ff0513123c139c5390a7509ae3ec8650836303ac03541658c8218f44e9414785620c5c12040b78bbe294200dcec5150d006634b81b100320e9484c8a8916262a2c00d80b714ea125c53e8a8314a2454c52040b7962625243ab8a2f0ac62a2c24b8a830b92182c54580b713a63f1432f91f701d902de520881703ae1964135802d01ee42c427b81a5002627b439d913709b2286c85290a11ba648cc24d402d8b9224d465c8ae91c660aa200dcb131516125c54187830f0a1f7c50d81472392006c039802d13a62c4c5458563016e27b489b8a2f014a06ba00dcb1323922a2c24b8563150603b44e980b713da44dc51781af00aa015c227801b0c0d02de5898a8b0ac602da0a3ca410a0a2c4c03140ed8b922a8432f91f50c01006e2e4886f2562006c03e857f162e066478882f70e4e01bc06340b7a222014e8738a2e805b1724139865f0c45006e00991110d0a06ba00cc6970362006c05b802d028e29f453a85bf14a245c400c856f148211740298a8b0a6621942c2905309da233c388901d0f0e03b44e986470c2a068c28f82f681db198c13e875c80a729d42b781e7151229f48f38a2e803300b48b88a7d0d2e06c400d80b701da051c0f38a750032211c4328a8b1cc205945458a89145e1a5c462866314a228bc1f585010a76173c23c8282803300b434b81b1003602dc076814703ce2a24517828914360d841478a8b04161e0c02986630032180c4f691bb02e20a5415a80a7862226da029c1b10d2e006c05b802d028e03b40f38a890512286c1478a8b13a6294453a8a7d14821014053807109ca11ec02985b2851f45c451781539cc2246a029c05302a50a268b881e714fa29d40068a8b1d8639845288a4108ba31dc3198a510b9a290432389d30b9e2f6c141c50101e614fa09ac8cf026a1394015420b90823a9438788ce83cf21ac408850517c225b41878a8b1cc20c3c5458a2f10d62f8450d83af1a42402452841a790d615fc40c830f17d62ec47168e51034e) (q (ReplayFast.packedGroup 6 0x42dc0b7405f8a2611342f980b31b2500b601682fb028a158c001805f0d8a089c47b80af0a0a079c0af856716e604364ef89e119a2279a02fc02d1eaa017c27b810d03f628ba02fc003005a3d542b1810d145e2a2c4f68a5114d6286c14a835f075e017c5af85131d4206120d5ca4505c229ba0c2cf550ac6000c282806b1d9223dc08786cd07350436001810d02bf07dc18f8184821b0f143dd405f93da028c4db83112599016e4f58bc9136900b68e481ab145e2a2c528802d09ee15cc3248a5109ee03dc2b987cf17b645f424b402d800606ac5458a2f239205142b1805b00be286c1d78a5116be286c28283af0fa22a0c8738823092e1ba42b786bb06ca29d423d80ed0059017e5178a1b075e29445af810d0469016e5288a8315161f7c02d822f14ea4a8c02f405b94a22a0c54591c900b64a8c2b98a750a463ae202dc7df0ac6016c11988171a3a057a0d5c0030ad206aa117c5c91995017e5f087df0ac6016c40b805f01d62d52086c7db0ac6000c08682f31a160e6c487822f102209cc279851285e7046408785131d4201aa086c7db0ac62324292810d09c508ce95287db0ac6016c119891c846b158c001850507ce166411a805e84c70c4c0fb417993c227c44f48cc913d5057e152815f00ae12d42898e731f5e05e20afc2a500b208c41ac840d07f239cc61c801103c905162b1814502be0bec89a8003056a098c51782c5858a2812131c14502be000c2b18c3b078a0bca0afd135028a158c0bd8e7500060ad41318a2f140a0e1c01386bb114e29d41e28a1b0752057a1c3ca2f0ac6000c162ca5110c226dc162909f1dfe1652162c53314fa1f4c27682af05261f641e28cff1dfa29d41d3833884e73a847c78692828b158c13982fb10d63d544b68145145e281454589231e960b120a2c003070e1db43ca83c513e227644d089e10d8a2b542b98144870f000c179c2b50f750b1627b849484e7098c555800322ed098e001825b856a06aa11ac53b1ce61262119c4f701d6138a0d5cb730c6a1f0207fc4f70232043c04ac2730a25017e27b84e280b713dc2828563214214345778e351d3601aa001c095000608cc73a400380be1d5c1a3855d00062a2c0d5809500b6017c3ab8beb0f0a069c7168003087a211c2738807072e1e0c2ae8f55053a158c60880ff046a0b14192851321a611248fa825b04c5000e02f834700b6000c1218dd6812b016c02f88471822000c179879d12e6165404e80951f220e1c2ce9126870f216c1d483b885e7016c02f80030eae0d1c5f5855d03d2090c491405b80be158c423805b117d090e4288a6f25360b820c8ca6f2536358c522405f80be0e1c0c882338fb20a74716856b0732218426c8341096a12c477d85b30b0a161c467843f1f56468c80f80c71fd2144a0c8c38700be38b42b5805b0322000c1218beb1c5a139c365855d10d60a7417987c1046603fc49b83250469100e22c85711ab10ee650c89b51406241c5274387870e1e74121438780be38b42b5805b0322090c2ae8af90eda1e4c94d8a490ae6100a121c05f1c5a15ac02d8242863748cc284427380d638dc29f405f8ac6017a121cf910322000c3e0418d8c6624dc6ee8325110a063451d405f80be064400181a70f8207c63198f91069e10e20f2c48b04e5017e02f87870f06064400181e5117e0b5c400824283cb017c3c287870f060644001831b044e2c9436586cd016a1dcc479851305a210bc19781e503e218b4179405f8322000c40b8beb00be0c6e7c887c080bf4bf402f42f38f761f043c98ddd14c9090e05a8f491549064651781910486304417983871c5a20340b08a1b0fb6304454583af05f62944541831b16be13da18dc52914ea4a8c244856d094d0bce0c889b704860a745178a4105f62a0c2b1891d016a0b441668171064a2c544e942438ac628bc0c8824305e60e1c50d83991c5a0a745208a51063614cc3ec886116260d0427684b11df616cc2b784d50b0e302421f90af14e90c6e5178a8b239212ca02dce2d070e42c4367844f00b623e428942f385e639d45458497239223145358e751516125c53e8a830fbe4a2418d83b3a1ea274a18dc7df1cea0a74192851525a6061c166846720fe189400883b885e739d454584971506006486089d304ab4b8c5204243945e1e747aa855d03f72a2c50d83af01b9069e5f5878510d60a7411388bf0d9a2c9436580b50ee60b445b287228323069c608886115562a2c2b187db032207ec05a891d070e38b45288b5f09ee12242b641fb90c22a2c2b18a5116be13dc28985991d4214ea0f7c4fb0e26027a0ddcdad171a0b420d3ca05034e2a2c4b980950b29069e53e8a05145e46cc1d98667140a1a6c2ae4191a08642b454581910fb60d9435d805f070e4a0c38b419194fa06445418a05145e46cc1d98c7e8323281436284ea831b18cc8bc8e4280ab26a418f8a208007063400181bb07ea01540ca81a71f220c7c8aa8a2680ab064402b82f902d206ec1fa803d00aa063414e8b7f03de1b3c38b41ef807a199417981fb037e24e20d3c1bb031a26d41fa89a90caa000c0ca9155135d01560c68563032201540dd8169053a0be4165891d02e2095c1fa8195034e0c7c4da8999135d069e5168999144d06460dd8169053a0be471682cd059602d402c819107e906362b18169053a0be4435818d1c5a) (ReplayFast.packedGroup 6 0xad42678b410b0500de52885050ae61f7c50d801700063e7c0b98a7c803f000c00b8b030f0e1e0c7cf90ff01f1005e001801b002e007c3618a8a803f206c00b801b14a200d453e8a41003e00dc502869904d100de00d8a75006a000c01e8190803f006c5628a82802f006c001801f002e2a2c3ec8036802f006c01a8003003e0c9c16a8a6b002e29d42db8a9114a2075c134857310de045c50d8a7d0f9a00645418a750dd231e433a882708c2081c10283bf02662b2200fc01b14d6005c53a85b7152229444888a830006281401a801914fa1b8402f8a8b0a661f4c0fb89ed056a0a4c1e28c79155e17840ba846108be286c4b78f7b12be22ec00f405f8036005c53a803514fa29443e6801b15061b84001886f0505005e00d8a411f2202c4001886f058a0c9c08b8a1b04d62a2c02f83c514d629444db8035003229f473f849704d213b42b985e10a2e19d46508443002d0b1600d800304d62a2c4378a51006a29f424b87cd050709a42b185731b1e133a13dc00310da198c48b86c5261e259c13d418d831a27a213dc003050e21b42528a711dd609842738acf1eb206ba07cc00301f229f213ac14f07a2108a0aec00310da14142c686cd164a05745e9427387aa1082046c1a3082d006e00d808d03ef09d4001408d8006006c361801b055e000c0fb81470b4a02320fbc00300361f640fb8037806e20a49349159085107de15a801b055e07dc00d826b0005096e226854e83230c9c2e4865f234e188a0c6c319136500be3e8887d082e2d4c14c83bb005d05e623d853f01e2001a06acabb048102c6001886f0f6101f6001886f0722077c19181970162054403e4035809e000a00dc003006a25243c3886f04020644134804f07e603549228d3704e605e47048a5514f2006c6e78a4482f334dc4278ef902190356001803510de0804134804f087203540bc89f1148a26ec4eb879525b105e6427825b0f2a05e206ac43913d61e540a39126806b00d40c680d515b627c206acf9101aa00d41e2825b909e46020c6cf91006a1d5206ac03513d63e445878319136900d60c882690006013c43785631b1e25b41f98035072244440ef869702e208ec0c6825b19ca09cc13d8e0901aa29ba13dc84f1936292486f8a6484e72a1c5278a3f19a229ca12dc29d00060c8c0ef87b10cda157c0cd419184d2000c43785631b1e09ec0c88201056a3f9c162825b109e282452a89bb14f229142768a2a832309ec5488191056a1d520c8c003009e09ec6728a9104d221bc2b18d8f006a0e4488887870d2e09cc14182f9059605c430f884f1936299c2ed819113323b44628428384e6176c3e0884f25361ef2139ca03091a09ca13dc00310de158c6c7828304020ad47f382c5056a096c42789f104f62912162ca87140628645279081136908061008002850709a4001886f0ac6363c0278283058a0f1415a87bb109e313453742c5878a3f9c2ed8a6914f628643ea8a4e8507000c43785631b1e1ec45e28deb04e61f04427849a84e72a1c5018a1907760ee2134c00310de158c6c7804f0a0a13dc2c689491e7208f486c8acf0c761b7212ec58520a6233c8634253853a0c940244093801e024a121c7011ed108860d18f6883df14f47eb417b81e214f429f413793a6059462a411595462a1a06ac5b9158502be0eb866a8137317c003407b8a7a001a02fc7d108a100b60d18940804f13fc1414003805a211c02f92a5000601ec06a8fe7056a009c1298be5013a026c5178a1b14a23c244db409b856a088203dc05f005a0bec3ab405f805a211c09b8be1000602bc12985631cea254461d8d0b0736045403d805f22e20ad404e83871a6e2c3a02fc0af1cea00b4423813717c2000c2b18c3b1c0a05ec1a0809b00bd01ee2b18c3b0fb238140bd8e75067201ec2e484e90b66161c829929d171217ec9458038826f02bc00181ef145e29ac520856314a204dc53a91710c721174121830f056a0b12121ca7d18f22a0a09bc02d0ac629ac517800304a61f644238339026e16541f38f53096e274a0f7c003005a02bc129826303de090c1878f550443088483b8bce848707bc057802d0006094c13181f795222c3a0f7c0af0fb200b442385630006094c1318339026e0f9c25b81e7926e2c3a09bcdcd0e3a0e2a057c02d0eae0d1c2b181ef0d8a089c09b84eb140a02bc0f34137805a158c3ab86c5026e089c00182430b3a07dc0f480af1f1628a2121c003005a21444f8825d0f2a090c7c58a78848700b43ab8f5510a2287c00189f11c423a020f7c1ef0486064e53e8a8b032629d2121c24303de000c01681f7068e390c3aa4243805a0d1c0f78e4300060f14428825d224d07be00183c5005a1d5c7aa896d108e090c51789ed14d62a2c50d8e7f1ea60a541d789d303de23dc35087830a0a3d5c8e48a510dbe40220f7c661131a2c940f791c90d21090e00183c5005a0d1c12181f705c2289a121c02d00060d1c428825d048507be2b1850505e63ce2059c5cb0e261a3427d81ef1d62197c481895509a60aa4059861c80bf1b445e8805e846b197c2c74233875609a20fdc4cb0925056e0ad8000830b3d4c4e9416f891201ac0b0c41501e21c120a2c661012f06f4317402d8006158c0a2802d061e39d404b895102f60d040b08d0b00b21b5c08c805f013703dc009878d0f12140c04d86051bbe))) (q (q (ReplayFast.packedGroup 6 0xec4db41618e0221c41438661261a1d8c0ba8b4e806f27b41aa84111f4628141b1803682831c042e8887114d60d5434b816113a605f45f48a1b0fd2239c34583351d62099438081db097d023604789ed14d60d5426c8a1b06ce138c76d817102fa274c3308017011a0502271ca6b06aa058426a41078a9209ea028c08f14a227b453a810700a2286c22d84d98a16092a083c08f14ea2944083845b8ae6023c52884ed0cf1041e0478a6b06aa27b4285824b14360d9c35786b107f2116c4f68a1b1222041c43f44d597d2274a267c4ed01f1133627c8a8289973f3c25bc01907210d2e10b834b09224be2259c9ed00a301441aa41b7a3de0d52046c08d1409002e00581b685df002c348400380060bba257c00b1ac112b6001854283db000c0f6416b800605aa04cc00b01310036001800c894f000c32544a5800619f21e0c00b0781128600191c68937002c4bf434380060d0a0a4c00b02911266005857c892b000c96d448d8016346219dc003067511de001847688f7000c58542d980060b62235c00b08d511d60018e9288bf002c554445b801631f222cc0031b15046e001811a83a3000c0e844518006455a224c00b24f10ab600182ac8887000c8cd443f801645f2145c003051509e6001827881eb000c07a443d800646ba20cc0030d5910560018c0a880f000c8f643f9800622f21f3c00323e10f5e0018734878b000c93543c38016470a1dec003225d0ee600192648757000c56043a3800646ea1d0c0031d850e760018cf68737002c755439980163a9a1cbc00b16d90e460058ab08717000c632438780160f0a1c0c00b103d0dfe005882086eb000c4394365801619da1afc00314fd0d660018a0686ab000c5444347800628c21a0c00313dd0ce600189b88627000c542430f800629da17dc00315190bce0018a4285ab000c1d142cb80060e72162c00307410ace00186da855f000c536428380161ff213dc00b0fed09ce00587f884d7002c3ff423b80062752113c0031439080635889be811f000c45e819d040229b4532808f1a9229a20bcc7e90a1609a40bc84910912085c113408f8006002c100823b009a0674672808f0a66176c45e8ce7149109a627b850b09fa14ea11dc201033a29946ee823a8497140427b807d04960f5c035424b8fd205bc03e90a71bb60d54108825100b21244298806a8477000c5368a6f10922a7a0b7c5010a5a1adc0b7422987ba3e6c7954201840206741578e6d161d089e128926e83cf002c35887f90452178a0d9c8710e0a1d6c3ae84e502b90676001819d108e06cc53689e51092215c42a8a6f144e29a403c81e6840b000c026931d235d06ce10082af033a211c0d98857040a081c7c88b0e840f1c24330861700f207a441e90530b2e33aa03cc6610e12194495f82870f061d8c78f8078840b08040f382ae8367000c45e81b28403067410088491b11080600182010c9e290a100c003161e27ba0fbc70910ce4c320efc00314a506ce00182e1148506c628082b3260106be04f81b082f714040bd41ab926e371a0d3c11f0b3614fa0d0c4910d29067e001845a82c319840b0419d80061ae20c8c937242105d6272817382a200a20b0c6970a321c04450415d84fe001a099c00b0495045e4188a7c82270be415a8bbf028d005e01e8016821b000c14a864c81f3002c3c040c586ea05fc76d40a580060682047c003055e483c14a800d142501f60758b4f02c1013e0018a0515124bb451740378036274a01ac53b0922009a014c37f04e5006e4388287064e09d40d94017850e19845f9400b8016000e00b801b0052000c0fb8d2500fa00da001c01b000600d436191c88053006c89a830f2391006e01b800310de08040018037129214143e1886f17c220243618563009e06740d7801b0d2e27b453e8a8b143629044db8a51092e13b428b81b70ae60a5467385c50b8e209c1de80291efd013e01b8563000625243c28783002e029201bc00310de005c01a803713a607dc54585631b1e26dc50d804f00bf28143eb83bb06121aa2027c0030ac6444400b81df064608ec0274037806a00dc00d404f921a2624047403797d61e1c3c280030722005c2b1822711122c9436580b50ee61c8c1684035800621bc00b83c5009e00dc4e989ed14d6383473f8035000621bc2b18d8f1436005c4e9817d009e00645818785136e0c5414a82b91d3217a201bc037002e03543aa4037802e24da01ac0fb1505007e7c087bc802f000c00b91c904d645c200bc003002e007c361827a803f005c01a801f007a045a00fc035002e000c00f88ff056a0f140d58a8a806b005c00f810d061e00d4672929b02ba017c52a801701f225b427680c50f01007e00b8f55006e005c01e8117056a007c0898a4913c2308c51a4117800621b41c88beb168627e42038671029e2c946fa84188227044c2b984ed006a25b401b83c51fce1e048b385b922c1044e0ae8016821b000c19382870cc244ec001886d021a2b3c36584af10210436001886d168903e6001832707020f1c59f403780060c9c00f8017050e2c0c7cf87830f0e141487f85631cda222402f83c5021a00dc4d880b18632449a02fc0030722069a01bc5511cda067c85f81a302261bcc0c69126803f005c0018f9f14fa1f34528886d16061e0c3ef8505143615cc00f8a05077600dc53a86610f62) (ReplayFast.packedGroup 6 0x58627b850b007a1c340a485010cba17240bf80071fe60cac0d3808502c2140429f853b01d63d920d3c1c1235905fe280865d0b92139429c853f1dae03ac096805882c306bc32e85c90daa48f4136414990e2140476b84f70a16052411790a702f60f5438680070bea09fc5ae40c5818a0bec52a81610742321a0b0c0c514aa287c02180290cba0e8c0a089bb148a4b644eb8017141202fc7e081a301ca15bc29e8ded08a64a7a062c02902c2031411381df07460bcc19c92d90476005c58e835881cb142c4388ed70b920bb40a885bd0b920bb432e8f1f000e03940ee9243013e3d6c23c41418cba00543598779057a38fa099c2a50a02172c359807d051e04cc6a080071dbe24a41f484ff02f504ce3838ad681bf21c4331828704ea041a062c3a3008100a602183a300520e840bf835515163df406281a7003209ca062c3551efa28bc0218a4114ea27b450d82cb052a0ebc770817119b204cc65182470932398422e85cb0d66031406f814083b70c3c17981df080e1d3c1af41b38c8a190c4e241a78a1613dc0bd85cb0d661c1420492f8830b0e843dd417f805205861d08050818b198c28584f70b961acc27e8e870c12173422782ed18b2153c0d34029808600a40b08a1b151629d45208a5108ba03144e98647180a29f40a0c4fd0d66172c4e98a410a1613dc4db8cf10882144c3038e7312aa07bc29f40c5828203120b0c3a302c205f618781779f160bca0b0c3a300a221240adca791f162912014c50b049600a4438850b09ee14040bd8149000e09fc0b983d50daa056c7db832d0846107485385af0b36113c25c8485004d056e43885010292142c27b817b000e09fc0b983c7054a21c436a815b09ce113c10991cf0a25056e8538059041210320a4c50b09ee139429c8d5b0a761b54240822480530a1c0aa8871214e131436a81510b7a00a20a0c2870cc605542858327022e05441ad411790e216f49588422820f1acc0d9409b9316041c441408f8a0203c41cf80130951021600a89551c7901461d187ba8087023c4f68a6b0086014402e8a1b22e20214517818522e2219430b9134810b21941aa807909a901468e48043811e010c02689ed1cfe043429983a305dd013e432838907a61e1c2f6870f08e1010e001808f151629ac0218051108e013c1d040518086000c319808f151627b45358051013602144c1409b86aa2a2c5178a05022e12da042c08f06aa27b402884cb145d01460478a6b10e2013e4c18017140a013c50d8161029226dc52880bf1e9d013e0478017140a014452840438006023c5358a750c722902001c08f13da29ac1aa8003145e133400183a1011e0d547be8a2f151627b4535891107f2026c3058043140a2aac02782930b1602144e98ee10cc205dc0448117003239fc2f083050856056a08bc4a30b15010e04d808f06aa29ac4f68a8b000628bc7be83a10e5a010c50d811713a605f41c886970032174438087e90d163ac452084bf0346320c4db4117811e000c1aa89ed145e0e84265809b811e000c5178a8b13da29ac1aa891114ea16dc528809b140a2aac149860f09de354c4b7409b811e2a2c00183a112220d5453589ed145e3df43968043022e294453a8a1b07f2026c2b983910102152c1008392813713dc285809a822f023c1aa8a2f13da045c535409b82f601f4046809a822f2bdc53e4043852a0ebc57e8cd906fe3b8409984c1048e05f40bf826e8007023c545800307ce010c34e808f1516000c1f3814103b6286c4f6801b078e274c08b87011ad203dc291411794d6045c1aa41db811e29440ed8a0500a3023c02841db811e0d544f68a6b003613520a0c08f14ea2a2c00183e70086116c5284043908e023c4f68a6b06aa010c53e8141138e05260478a510a1613dc4f68355050e198400b8a05023a286c0bd870d1e9a35443b182b309ca08c41ea8f05000d047614983bb02390506021808f1cc2023c53a8a511cfe2abc52040438a1613dc04789ed14d60d5426c808d14a2286c0218a7509aa023c00b80c5940a014658e89b68087023c535835513da286c26a808f14d616dc5288847148211747838615103a068c01b8a05258a26da01bc287064e4ac485f82f5083a09d4063906e80070fcc0478a8b13da29ac1aa8a510006006453e80c5006e2a0c24b8c51072e1cdc2bd839b111a22b407d8148806f023c4f68a6b06aa29f41fc80430ae62f6c36f8e61006e014450d4043811e27b4535835514fa006427b850b008612cc50d817b0e1a014602889c681c70f1c639405190e2023c4f682870cc2005c98689b71aa228141598ccf214e08c41d38f050615010e28f8a408007023c5288a8b13da29ac1aa891107f2014454183d70d4e03140a0817504ca274c0be8edb06ee010c50280030a92076a021c35514d62a0c353826513a605f476d835d0fd2174448883f9078e0a9463583530422010c4db8271093a0e2c02c80e30cfd09c63538edb06ee031444182710bc61a7c2dd42718d4e1df2132c35514d62a0c35380c512220fe40108a05000615242a581db90f62f6c1c382ba82eb1fa42e884f70a1605ec046834b000d0506047835514d627b45458051062e2a0a046c4fd051101460478a5107e627b4535835507f21cb4028808d0ae6050401b8a1b02c2274c520810706aa05f476d8377018a244443d88af04e2)) (q (ReplayFast.packedGroup 6 0x452784ed016219443f2828b033a11b42ed83a3224e10e49228a03136a00b605f8d151f82114c016405b80020f9c02d811d00020f9c05b411d80020f9c02840778cbe17240e18369154244ec405800500ee3ac47af901f0a7a071a05bc31900020e8c05b89b511c626a2083c5010b921502058c10700020c4c187863d06820e8c0588338820f0004083811d04f104b61d19126823b000416c8855136a3e2451f410780a2041c4f383191361016e02d89e10746071208dccd30019041e02d863d0746460206fc4911c25035e0bd808d000d016e000805a81ab15ec1df8afc817b3e9400640378aa6016200dcd3724210006000801b006e02144f640378002057c00dc03700020ad400d8241009f2aec76389ec806f000401b80d7009e098c042c0a7145d01e68b882ee809f00dc06b8001056a013c12081471d8d00de00082b505f201e44f689b7062a0c444e98a2f050e21c401b80df02aa198c17388710daa11d40a892b11b02109201bc07913da00044db8311145e0c544e98a5114ea2a2c6908a6b1482147c5358a5108ba18e44388001056a33442f584f70a16068c046803680f3000415a82f900f227c41a089e7109203540af828710e202f406f81550cc606340428f77074e108c20e815126060b5205ec07913e20d044248c9313cd01e60008319136226ec0008319028e098c4d582b505f201e406f818d0de61d3c4d44085878e02f203cc00106320ce442483a3186626ba021c36b0a962ca2000c043000201e404287090b9219741a49019226a3f944328dc507a60f9417182e907f612ea042d17100f300040218079010a28bc08d87090b9219741a490190346017450d8cf9020e281208dc0850002013453e80d7021a14cc1d18a750b7e0bba042c0790002010c04287090b9219741a490190346046c083819e8237000443287090086172432e80ed2032041c62581e8820f219438480ed0f0e185c6e2833109760f941fd40ed947a4a7441e40e78976417c4674085874605f403c800101ae014442b8141023501e600080d7009a010c042807914a2281408680e70692068c16d80bf136d039e299809f89da26dc3818a4080f302140008043074601e40bb830f0692068c0cf4079810a00044338043013e01e436092bf0daa054419682df20a6001c27285651ab5027e04283f30002035c29983a300ba3f9c04f8a4b13fe28ec4d884ed017e146c71d8075076a052c893409f87463f9c04f84ed146a3e244d5409fa24e190c51a89f70c1a26a2042c001009a00341f980d70a66206c39683a3010a0d54488801914360d9c139826b0a92217402788d513a6255c4db4085810a010c00083d30e12172432e834921c23f9480c923f03923682042c3a30002013c89381b3136228ec96c89cc8003472400040719092056a014c3b916be077a000c02900020e84083807113da28bc4db8a511e2a2812038c3a107462be2014c0010086027c32e85c900520a9404283db00e20cc42af82f11c3e1134019407180e23b5c32e85c905da2e540e180ed0aca053417b813f1eb502160008043013e172401483d90cba069429182a507423b5c38680070c563f9480c84e50392118c0968e1f0f42016411c80e718b21a5c05082e506a20d74042410785f647fc5454085874602141398354810b0e8c47d40298086027c000865d034a0e8476b85c9005202141768b9515423f3c2b2870b095a47d43c7851317b20a44051817107460ae43dd89ec810b197404284ad02c1000604f80431dae00a44388107029e04cc00083950796429c2784001808600a404f81070266248c0218029013e041c0998001074606bc3dd4001808600a404f8107026600044f6811d151500060eb8fe7013e182c1d1805102b6212448c89f114aa291450489bb143e477405f83b706ce0a5c7e08e1b02ae0002099c14f00e221c476b865d0b92006c09984dd010a12b40e48fd90816387c3a191f50c5104ce32e801b02c1041e4388043013e3b5c32e85c9020e05240b990a708161b542b281510bca04cc0038753247e356a0b9c1490086027c014865d020e12b40b08173124606be7f383a302b606664248a4513ae05fe96c89ba82b70bec1e2815a82e700a41d187bb1516286c5288a050ae610420b0c5c9034a2ba43c789051c3d0526021809f0e1a21c476b865d0b92005c4c6828705da4c343b185650d2e1394003817303823f9c94f91f50a26203c1d3814923ba056c4f6811d9436294408e8a0482b721240ef83391dfa0d620a4c3a30f6a12920a0c9a71f122882099c42508420f1c196409f813e00a4031c0631481023e04782fa81cb2cbc1ac40c5942a190c506409f80520e8c0ad8041011f0c3c0ef8cd105e500a602180290b92197406289ed1516027c0a4816114a228bc4db853d1e2a281409984f7011d027e01480c506aa27b450d8a8b136e027c5288b1d140a010c03882950cba172407283a1145e328c77086df02e2476431440e589ee14f432e85c910e20504072814f07a213740e48e1f1a621134287843b1595027e06283551436010c014865d0746027c2a385310daa3d3423d409f80521c340628a8b008619742e489b702fe28147f98007008619742e484e50a72294458e8a050c563f9404f862903920774231854f025a0664565417f8442105a062c04300520e8c06281490309) (ReplayFast.packedGroup 6 0xe8417d80fb021b0004239823b0c8a04161d087c081f72f0c203846a81cb01dc06ac791030901de06a82fb00ee03941f3830f06264a8c0ef40e581aa00e403b830f0162077c17983390db20d6203bc0d5061e01dc189863d01c30f9c3e04077807203541138001061e258c11d82fb00ee039206ac791066e29e407080d481df000414e83231bde02cc0ea40e180020cdc01c896301bf275c3c8817f148903561f381148167113c2e586bd016502f6000849105a502ce00085f1154902c60008871053a0c8c2fc8def0daa07542278561068a1d2428984b9117201a423f860725620b2420f841d029e0572057c001014e1b5404280130e92063c1244085800213dc28580a7010a1b540278513117202ba027c001089e11342fe804e815f000428584f70c0e144c25e806909ce12146e940a78002142c27b8151071e02d408f85130542096a042c0010daa2a943c588b90a2617dc58240798002142c27b85cb09fa36d404686c908d2037a03bc0010bf20c8c14e84f71bde142c36a81d5089e1d2425c852b0a2501860d98a3b0cb6273202dc48503b9014665a8000809f0a8c0348e82808f000427e84f70a1609a42488489171a30e201cc039055e00dc1874039a3fe21245378a79006f18dc052402f800213f427b852d091215b42f382ce805b00042fc8871064609d434b85190e0a1d8200ec001053a13f473e8dad00d240ca001c2b10003000c01689ed145e029c01689ed00020d540018a2f087a0e4400e802d00722a2c01b835500021a5c01790988073000c0168001087a011c01c8535003a00dc027863302c1011e01b85dd005a206c0008003145e27b41aa801d0c1610f41d18a051556076201cc3a3000600b440d8037009e011c00091c9087a467415287e9003a1724001810702c21e3c6d6861d01ee10d410c8f0b0bf6103401c8692809f00b440d91c9003a172432f8b950dbe013c50d82a503862a8468882f7017229447bf8106809f000c0168a2f000210f46514047805a0d540018001092e056201bc001005a2a0c1aa8003145e00dc4f6402d8006057c016800113d61b4c096403988b2124a017c7e1016500b60018263000210f4028401d81620e8c016816d003a44f41aa8003145e00045418a75140a0a4c2998a5109da13e45358f7d122210f41cc8391095e1a5c84c86ab0b96011c44c80f90b8631d40b88183015e180a00ec02d02da02c400e8003010900760588a7500022a0c477802d016200045418355000628bc0b6801d005e00de27c8a6a803b00b429980b114a20004541835500063df4517816d087a0e8c50d8233136e0a5c09780b114a245c453a800115060d540018f7d145e2444016816d0a6610f41d1839907220dbc25786ab003a21ec44185c1129621d423085c30c2100be1528003001a1f941ee85331b5a02f407b84c911ba24a438c8459021e124c01b402d81622a2c0008a8314ea1ba400183751a42294408e8001000610f41c08bdb0ade13dc28585010a7614fc6ab812a803b234c092810510f5000e02d8003056a0074016846d016e013c4e9402d803a000c15a805b15162944016804f13a60da403b905b01c100b602d80011516007400182b5150627b41aa8a6b009e274c0108316803b000c15a805b13da0e8c53a801d0a66334c53e810d0b7e01e200ec05b0006348402780ef13a5000e02d835513da000c01786510fca286c1b3931d000242641d1826b00b6000c01786510fca286c0008061074627b41aa8367003a44d43c2931d021a42642a381b7056e028c289844d06ae00e200ec00300b60004017835513da19443f28a1b06ce4c7484c83a304d6000c299805b000200bc0308a5109da29041aa89ed0ca21f9450d83670f0a4c7484c846d15060e8c2a3854b0a9226dc14b84b3005a274c32c803b18f6028c289844119e2390422a8733003a078201cc3d31122072c01c402da48a00b4502406180b627b4001802f263a043453e800108da14cc54183a314d639fc07d89d314a213b403080b787a6329a030d13501f100be02d8a7514a20004541802f14fa2b14520402f80b6000c07e835480074724017805b1516294400083e717b6000c0a0805b005e2a2c528857309da018400086df092e02dc0884061805e000c0a0800107ce016c54583a3233a286c528857317b6104436f8fe5140900be02d814100060004545802f092e01842808a7d07ce2a0c27b850b020e2814628856f0a7e03ac7398513089e1134853805904a2009c106811306a5018600083e700b62a2c1d1919d1436330c03b8a04805f05040ba805b14a2000c0a0800107ce2a2c54183a3233a286c0eb80d51d820e5c03088871156226c03b802f1409000e0008f910005051e29685cb0d7a122414783a48283016c5458001150629d43748a5101de274c0b28141089629f20a0c05b136e04745458001150629d437483e7148249349518ead140a13dc2b783c702f103be02d8a51023a00041eb8a8b150629d437483e7148218fc95184f70a161404756856f0a7e03ac7398ac50a2629f422780ef00b104ce5628a7c823b2a2c0008a8314ea1ba41f383a3233a286c0eb8cc3148218fc22e8aaf01aa3b041cb81f482270e9c22440ef8d7e0df205bc7e9078e0a9c117405b8162016c077846d0226000405b831307460bcc32a9126816f016c299805110aa)))) (q (q (ReplayFast.packedGroup 6 0x8c2e8811300620db429880bc805b006c016815d02d100b60ae801b1bd600040168661050e21c401e867100461d920b2cde5000105861ac830d0671057600d815d005a0fd40afc0010cc2413c5c58e51027a4084961415d805a006c00b80b1126e031408b8849082904b65a7812c822f08ec1908338805b006c0168169005a006c08b83f482970d1c18f8338822f0004016801b08e6045c0a5863702b726bc18f8a26829700b425383a12301045e4d8831f145100b600d82f9005a0ce4190830d04760d6418782fb05e6077c66880a580020a7401885610aee0a1c4388275022e166c0a58429000e12040ee91310149052e0638f5f203e3fa424f81dc805b00b43c8801b018a2124030918080f714e403d412393620c344ff40e780023e645c28e5f172609848fe402d8002258c00d802d0c3e2124073402d803600b40918a55000229e44b18a6f0bf20a7417c8def148a3c1c0008a7908ba26ec4b18a6f0c6e13b4143872d0bb61b7c8ca8b4f15021bd4067c6f7076a033c61a402d8002258c143802d0f22048c53c8a6f0002006c17c828710e209d414e850b0062045c2cd801b05f215dc31b8e17160e11040b88513217e44c40df840f03b9048e000884912c6039e3c88e6d2301031694789d6814b3e142008b4880e3269418689f28053000415184910f1613f41438c0d03421a2c4ae890904b21adc23a874d03f9006e2ed801b018a089c01480710a66077c052843d07e611b417980e702820d6414c804904760ce405f803b01a2034c0818075015b38ec09180ac80eb13b403a404980020ca4024414188da02dc0a040e787f20ab489340a580e2031400d8029108e176c38482f3014a039c2e483490cba40640d1839d023b1c2407687870c2e371425d83e505c60fea052c2f301aa08ec32d80a5069200e40e4814a80e300a4062822705f604741ac829900e1047601483e7018a0e8405882f301cf0fe417082ae80530314179802917760c4a014c0c50052006c07385db0692068c08e839d029700041a4814b0072447c0c781670daa1b1c49f411d80020474179415980020c1c011815880530314014831317760bca08ec25302b503fe27b811c8053031417d801b01ce03fc0ae80c500510576179814b02b7239411d40ff81ce000400d80c5023e0bcc32e80fb0b923b5c27b8059016a14c4289844d01420a8407f8445043e23943d7823a8277000408f865d01f6172476b84f700b202d42988513089a02840e482a1088a2fbc19f40e7818a0fe41578d3d05e50316000801b018a172409d91ff108e0e848f288570cba1c2480c80ed03d2094c0738dc482b3000412983071952110c25a844d007a01641518237047a0b5a050c0010546153c050924303ba48fc09f924a82af10c4000413b800204ec0628791003610c421c9126815b221c44f80ac828300044348140819700043a486010c0e0d1466d90470a2601a425e82c70592121c06541558002144c2fe844d0491032e0658dd282a3000427b84fd0ada12445c6414f800213dc66d84bd071a144a0a6c9d70cb6291209dc0010036031408f865d01f6172476b80851f32016405a82a101ee00e42569047127900e6000814b0cba17244338349007204ea0a5c0010cba1724337413b839a01bc4ce8bdc810b000476b8f990cba03ec02c80b50542021208fc65d01f6005472a8242818b04ec0628f91023d031606289371d75031609d80c518960522062c01b018a1e444328805040d050619183d305fa131c6b2413b82763e4475d413b818a1e4400d80d509e904561d3856f21c103962a580e481ab000401181f6818b03147c88114818b04ec1d080c50a321e440a080d516120526510864f144d050609d83a11b8d04ee3c88141033204ea0a0c00100361984143802323fe211c3b28f2903a504ee06285190f2209cc1ae81910002006c011887103a50356506864f142503163c8801b01aa0312092c001064a15dc65a40d5824a013406a412580361e4409280c59f2204bc908407f8002008c14e807f055600c438a805709061a3c062821a825f08141f34125803601343c881250332006c09281aa825b0004191829d1bde1c0443885f90a3a4a0476690330436016403484870d1d02f600082a3092202f41c7813a824b0004380802318ad047e8f28dc6823b000427e8528822b0f9c6e3411389ee13f42e880570a5a085200ec4f7003903ee00085c9232d01de1ae82728073000414e870911d60c8c5cd898f0f0642d409f8fd31139006e00d830f067200e403b83130c7a03ec187834303be14cc27681131a2a0d62089c0010a6613b468d8b9a81f710f43e040c580020c942a8401b8f2201dc00d82791b2e449a00dc791003601de01c8077044e031407d823b06720bcc01d830f0c8a0d1c026835f0e5a14cc0ef8343080a1bdc37a812f12d5043696c82f281f701dc1878039067200dc086835905e6190c0ef8ee5224d00de01b82ae818b000403b830f007201341af85bf08260d64062823b05e647ec0ef40c580020c3c4b183f9037101de01c807701f63aec0628061021a2f3c2ed8643135228844fb822314690436331800110ca0ec412e8783041503ee000807712c6018475d40f588260002072c36b04d501de7368eba807301dc072830f05f603d40728077061e00e40868451000200e403b80e5061e) (q (ReplayFast.packedGroup 6 0xfe40e581e187424c841a341cb806601b402682fb00361fa419c81e100de0d641f881de8067006c0f687e50066072c1de884723ca0f3451e420d8fca14cc0b985d101161c4c13484a11ad208841f0800e8397072c0f6c03307f20ef442483a107ce26ec0498a4525b2275a0f1c50102e61d4403d853e82570dd4095408d811a155406b41d382961fa427f8219019a237429b850907a906f62e88173013206f413b41bb928a19ca091c4f70a0201c404a8ccb041a14b40d940e3803605cc3f485d104d208640e4851d063610d4091840c819317443f4817302c609a2062c02304e9025627b850100a2092412585d301e60252036c01b00da0322049c01b0296008c43881d2806700cc00d80c507f2038c0dd800d1bd6215c04989c31eba289a049c033018a006c3f2853302e6052c10a83cd036a25140bc80b5039604041fe80928397017400d41bb90aa013419d827913a2412c501416f8fca05cc0e583dd11ba03dc0dd40c580660314071c0330829031642489d714de031459340c98fd205cc27b816f00fa06cc1038945037501be0a580e3128a08ba02ac7e90792085c0da403387f2006c03781e30066215c21e89a703da35cc893403383c601bc1fc801b00660034899403383c601bc1fc801b15f21f940b9807100aa04941ee82290bae0bc4064803324ad078e037818187420ef2037c01b02e6052c0488163046606740c0827103c6096429987e5042a0f3400881b500de08b212cc1e319ca006c119817104b20fe41de88490a0d078e00d8173029602440b1818104e21fa46d6400580360244119814b078e31ac7af800503c610742d8841a84b314641de885504ca013412c843c84cb21241d08265239509662998a4f09da006c08d91b48303060412c42658a32078600d81e10fd2058c119826504b101b6036801a81171f940b985d10e26022c134427f8a5a14c40e680b900b109760b9850109ee1e3a01ac5010069000612e800084a7094c00041898312000213ac42d000106ee0dd800084e74304000427188ce000211bc237000109be16b800084db1b240004269957a0002133ccab00010996288800084c72f0c0004261863a000212fc3010001096e4fc800084b3099c00041d383a6000212bc5f9000109464ce800082c7058c000424ba5be0002124caeb000107560ea8000836b06d400042479f0a0002122c2a10001090e23980008317062c0004241a65a000211ec773000108ce9918000845f4504000422791720002112d20b0001088e96080008443130c000421b87be000210acb4d00010306060800080d301a4000420f85460002106ccbf000108265528000840f3c5c000402380460002102c307000100c6018800083034a140004003800606020fecc3f000107de693800083eb2e8c00041f1886600020f7ceb7000107ae8cc800083d30d3400041e195da00020eecea30001076e60e800083b3168400041d7a06600020e8d2d30001073e90d8000839b2edc00041cba11a00020e2d0c7000106fe5c5800083733e6400041b7a09e00020d9cf71000106be46b800083573dcc000419f9ede00020cecdef000106666da8000832f2f5c00041959a0a00020c8ccb90001063e6408000831b32a40004187969200020c2c323000102d605a800083070b04000417f853a00020bec00306f105e6168800082ef0b340004173853e00020b6c3830001056e1c2800082970dec000412385860002067c2c7000102e60cb8000816f063c000409d832a000204cc18700010246194800080e30c94000402d87d200b2032c3a1242100b60008501053e01f4016806480db0004280829f15da01f401683e900cb13fc03580d7091217ba016c00100fa00b202ac001030e083a016c219019a17647b886b708ad006e000801b05f201941fa816902e6019402a802d087a01b202ac0650296006a016c02d009a006c032815b04ae1cb40b483f50a66176c02a864f2432211c42b8617134e28a451184ed1e0e100c22e80ce80cb0004016801b05f201946f583d305fa01c4434841302820244211866b1ede073c12f859b108501c6000802d00ca006c6f58117126e104c377816c80cb0004032801b00e20bac4b1812302c2149c6cb86ee80e30194016801b00e203540b08527206a2154994407187f20194016801b024601c481a809d005a14cc00d830d053202644d54065800200b400d82f907a6091417e8b9b00ca30fc1a7806903d6407c434827480cb000414e802d173602e405b853300ca0c3c0ef84ed06863bc2032c001005a0a7405b8413173602e4299806504f2215452784ed229a3bc2032c001053a02dc2098a91243100b600d806507ea000400d806502d20be40168173832a30fc8608419055202d401e8069133e0b12016c02d07ce01b61fc806c82db26d419089d082cf1c5427e848f12b90196032802d07ce006c08b879108724602077c0010a3a0a746f781d5089e03dc2898069090a384c23192b107de43b47af8fd303b9010e6a68ccd0086152443d40658002059c077802d07ce006c17583f9206a01942934167800203bc82783d1053a4414129802d07ce006c17c807f0aa2407c7f4921b1f2205c490c81d080e301c400d40ef81de00b41f3801b02461bac0b040ef8002059c01683e701de07c483e921903b5059e0168a9107f20f9c8c0415d8002) (ReplayFast.packedGroup 6 0xe840008a51005e421407f402f800a003c015c28d14d500a6002802913a6286c54589b700be00a4000817f030a067410d851d01ee075c0288069005604b4256402b84ae0004285802b079e4ac403d870b08c6122c26b402b830a061c1128f5f203e04fc02d4029800a286c4db802b145e00a4016c083140900ae0008661050e005c011887111421d9427380e68053057c000401d94a244d4267401b9c8e2942000c00500022814520801b0a66294427682bf14e900060028a7514a20004520801b0a66013453e872d048603644db4001800a29448b8801d145e26dc0008a0502d202fc58f8a1b00ba006a000c00f000a0fe400d801d145e013400c800d14360d841358005003601344db853314a229f453a872d0a8e050c002801b009a0034432801d14fa29d403880010416290401e802902e207440e78119026a02a41628b1100561d1c0f74029800a003c535863918a50076002801b01ea2814299809f14a1006e0028063003600b40028a8b1436007451783a11a42328c0028a8b14a2006c53a86df1cc2172c359826309fa1a2c4e984891482053c323845d088233c44db401d815e006e002801d003629d4690800514a22a2c1d08bdb000a0fe45358a8b074228bc0078b7d0dfa1bfc017827b01020dcc014402f801e00542a5854910f600145288573049900a6002800f002a2944100848d129500760028a51003a29d45358a8b003e39840028f0714810076002801b074228bc5458a1b075e29445af8005003628bc50d801d07422a2c6908e910ade011a00ec005001e2a2c690815280370014031800510e229ac5458a750036140400f816314fa274c03786128037006c002819280370014545801d140a294428584f714ea29ac2db84fd0332290401e863923f6274c048801b0f1600a405e86b701cd00760028a5114d6290428f8185014a007200dc005012229ac1fc80310d6e00ba00ac0051221003e1aa8005800a003c00a8313055a195c036823a802b005400780050036015411d865b05e500560078005055e193c179400f803605cc007807d000a005421c8ed7036618cc008824502ee0be43c880f708de01040a640878ba603ca03ec015126e001200ac06d002a3e44002406d803602740078205031a12d40e6803d046d005600d80550036017400a83a10f222be400a83a100da003c00281491c9e06dc1d38b5f185647fa036c0150036003c036812307423f7a030c50102e61d440c78b7b0a7d0056049800f800a34dc0078005003601540304011816a089c36a8208801f39b4002c07d06720054002801b02e6004423780f7006e0bcc11a800d0476003c0b3843d21ed01f63c88015000a006c0b9801108de03dc11a8037001a021a01bc17308de03dc05b808b0d7a00dc700401180fa0044058843d02d9004603e81df000a006c008805500fa0c3c00a800d06b208ec19c924d05e502c603e830f003600540028195016208ec070835f001a12542df8f0f06b101f600d8015002200343c8800f1ccd00460078015000a006c0b985cb009a004406f826f016a02cc0608e0100b202e4108807d047e07cc0b740df8fca05cc1ee80de802306cc0ad80b2801f001400d8195002a1f941e681b50162040410a814b0a6621a41fe84210216003c00880f700d20764823891300b103861e6814b0fca05cc2e580df91ba09a2058c01510ce013400d87e5079a06d410a8533000a02c408581310daa003c00882510426087403481d88163052c0b984210bca0a146a1822d02f202d46d2401581be038c0b0810501be038c0b080050162038400d8195029605cc32e8ed7002a03ec02c80b5081609140bc85ff01ee03a2071c0df000a02c41298117020a02c400280e30036041c0c283c702d63b5c11240b181be02c41d0816d868e2b6419c40b181be0c3c19c8005003605b41f380b106b20bcc0ef86d9005905b606f80050036065423b40df800a486442483a10036065406f416b82e601240a58185078e06bc123822f00fa2d8c87680b721723fa410e841b06a204c40084167803605cc32e80551dae03ec19781b300b202d40bb411b8fd2064427f81c903d500560b980490fd2172400a865d0d661c042698e8704ea1a2c3178d71154e07ea047c1b30fd205cc047410d8a0214b4242853a811f063c1a980eb15e5023627b87e9028e142c0d9808c80fb015c05c81aa80ab02743318189049e1b5401bc0b5039900b627b825d04c2089c13f8512803f00b40b6801e8067174402a87e902e6074c13a80d70e420fa40b383d4803f1fa40b9807d264a00b2002c033055e0ce40028313003e0d1c18f9254803f006c01b801f00cb1f94328401f806e00cc002831307f20f9c00f82af003603241198c6906bd00de00d8033061e019408d8161006d0196019800507f205ac17d401f8476045c3df4005803601740198339003e0014019833907f2024c086823a800b006c002805d030100de0198036803f0d1c18f83f900c9001601981cb07f2006c2ed814b000a00341e6886702c2096c00f4005800a00cc047400580660ce41fc853303c200cc00d82af000a211c0b1823b022e2c9a0b1c14b09ee142c0f1850102c6096c07981e507a9001601981cb0a660bec203801b0a020c3c1578005047601bc89181ad06b1001600d80330a020fe400281612421072e019804d0672))) (q (q (ReplayFast.packedGroup 6 0x20e40bf8a1b006228bc1b0801913a6174413489b7018e31bc1d380288063003c07e80278022003c0028a1b0032274c0138a0500623e345174031800a2a2c0138a050062001434d4031804613dc28580a7018205440aa4027801e001450d8017151628bc1d783610032274c01489b6802f004c000818502fe008c00c85d1002e14740ed804f0195008e0008013004e0834009800f000a004450d8027004629aa015c013034a099a013c001000a004c01580270fd205cc545812f0ba229448e48573087e09a2017c3e9006900ae0098175004f004c0088001000a009c545812f14a20e5c0028a5115162d7c0088005001e005450d8a8b14d61a9c1fc804312a5009e009800514362a2c07f8d250fae004c002801914a203fc50283bb13a63ed44db40198026174400c87e10e26009c32f818d086e0ffc217826c804f00040098019041a001450d8011001e00140098a6b0032008e98e80248033001400980230032094c49140238032004c27e82051c02055c0c682530cbe13dc22680b50a62083c137810f0a7e01ac6e5910b0cf6025c0b240198002004c0028a8b0032008c013812f14a203245558b5e804f00040098005025e06dc1d380dc8047004c000800514360064545812f004613845024023802605fc0df81b7038601c409e90e90046408c1f6402380fe004a00cc001000a004c0078019151604bc01680c51a4a2aac6bc80130032031401681bd09fe13f42e8850b004e035c10b81a08033003c0088005143629ac012801309ee0244011815d007a044c05a8031048201640c18409050207a431081fe80270014008801514a229d400c8a05002628bc4db8067148100660088005148229d48c58001000a00440158a75148218fc00c817f0fc2172c1348125016e29444e9866b08ba26dc74a8604805700040078011000a29d454586e9002628bc21e802b143600bc84c813700220014000801914ea2904545802b14361ba431f8013087a01c404e81fd04e6077409c81ab044e411c528825f0a8a3ab425884ab0a0215bc09581c6805f000400280110032004c21e8a7514a24a8c046402b8022001453a8a8b0dd234840098052805300040028011145e10f487840198002003c0088005002610f453a83f914d60f5c54886a70b6e290400c8a51158a29f42f181710052286c03b816e8053003c00880050026009200cc001000a0f5c00c80710cca290453a8a6b1522004c01e90cb034645c45cb8a50804b3f34517401f9f9a286a00cc3e30389004e0088005231e004c07e800e802700040028011002629d454586e907ce049a00bc18502fe06740604013800a29d4520801314a20014099801080270004002807907ad004600080051505001e22f8a1a8003001400080070b92197407d80110026411c528801709da0064384834900ba219480c80ed023a1e145028513136e2b548fa856f1e1900660028a51002e004c5178a8b0742006400dce471409006600b80070002197407d904700263b5c02c80110b9206940288513089a202c0e4843b04721acc2ff81cd0959005e00380010cba03ec82380131dae016400885c909ee005c00c8513089a02840cf858f065d00660008007003e047a00bc001000e172432e81a502fe1e3c280813a8027001400080071dae197400880850372091412380391245001e0028013140a001c4db8017145e05a402e8a1b0fae0ea43544017800a004c50280070a6626dc000915b01aa1f5c4e9830914a213b477e81150221004e003804d00021c2400680f50032004c0e48c43218a119403988651d4a005c0c59183043e08c411587608033001400780070a662944026800d143603d45178361003229f44db8a6b07f2000400b88470c2e274c52086530036109c01480a3005602ec017826b001e152c2a48024805f314c00740298036001c00b8001108e185c0bf87090052411c0fb81f50ec2164427280aa805700ec02540299d4a1e0c07b817f032e144c21786311cee0b8c8f4401b800e03d407b80170002211c30b804d001a05fc3848069003608f461c81f703ea048200dc0570756066c0bc4017800a003c00380f5145e0134006802b1435001e0028a8b002e28bc1d080070052006c5024029800a001c00b83a11516000452880290252137a014c005001e29ac0008017074200a407b852314fa3fd40028a6b151600a400b83a1000e29445208001005e274c32980f70a4629f400c803f084e26dc7bf80bb000a003c00c83f9191a1524002800f1cfe006453583f9191a152c2ac403f80d2001407b8a6b07f236e4289402f825206da003c005002e0e845178029151626dc5358001005a281469281691556294405f8a41007a001c4e9803b0ca6034416e908318520bfc2468089035200fa003c001005a13dc285817b0e1a140400380270132051490a8eb109a214ea013c0051556349427b83a11516009c0798060800f0004330850b09ee0794003827d0382069c0fc929f019e10bc2894027801e13dc0d98fa30ade04340134017800a00a454589b710e200bc528857309da005c56a8a04802f052c0008017030a0f1c117851d083a0a140cd402f800200a40a584f70a16078c28084f704ba0924043402d89ee140407f825d0492025412585d30a5a14c407981f100b100a600289b7143600a4517802d000a2a2c50d8029145e) (ReplayFast.packedGroup 5 0x9e03a8022800f008c2768006803f0014008800f0036286c0138a2f003e2fea013c01900223f2c007401f804200040098005001e00445288a1b028226dc5028ea9003d009605680d2803f004400d800f002a008c2a4854b0dce1b942768883000f009c4464003802e003c1fc849b0042005c0028023000e003489a8a5109da39fc1fc80f90002008400b8023000a006c00785490a96001c0068a051cfe3e4453583f90536007c0f3800318a5001e00b8005004639fc52884ed07f2001c00080210022003c0098005143629ac0a08024803f001400c8011005228bc00f8d2b14d500a601080650025007e00b80210022003c0028029145e29ac0159135001a007a015c011003600040078017004200140118015005228bc52886e70dca29ac1fc8fcd19820f0c50d854b0a920dc40068883140a22342ba80c3000a008c6508a50805300140088015001e008c00d802100261b9c3728a6b07f233042a586510fca286c754809b111a004c0108001000a008c4db8141140a294427680278aea2b52011c53300430004008801b000a2a2c0138001002e006c00280211516125c1f386830002005c002801900362a2c24b84470002006c008800500462a2c5288021140a0f9c1cb833307e63494628857b0782221c46388b50036003c0088d5517f604242a6804502f9008e00080050022006c0108a0515160f9c1f54021802e004c0028001003200440118a2f0042094c4e98a8b092e0f9c12a4023802e00040098029004205ac01140218002005c00980050022003c0108a2f005606dc1d38a8b092e47241fb402b802e0014000801b002229ac545849707ce0eca010c023002606145b183c7029600840dd822e8053004c016802380460004002801b00222a2c013c3e72121008e0118001002e004c0028011001e006412989d31516125c5208659004e3d9c5174027802605fc0c2819d03aa14b40774023801e00440028a6b1436009400b80050022004c00780010036006473f8a8b092e0f9c0c28a51239229047c883970a16147426d8c7f12a622542c0803f084e11f200dc017000a29f200cc017001e00040029098802f004c0118019006e00040028013025e2a2c00b8a2f14a2009c00d8013000200643f48173004617440158269216e07aa013c00500262a2c00b80190fd205cc011811b004e1af470081b3011e03ac3a880cd040e2dec27f8681038d009e00980050046006408d8a8b002e1fa40b981b111ce03c40a3807b03663924066821109fe00ba00bc005004e005c34e4027802600cc00cc005001e004400c89d3143600c451780271f1a2812013c0050026003c01387130fc2)) (q (ReplayFast.packedGroup 4 0x144db4009800a2942003c00514810006000800513a500060008009000e0124009400187f20002005c7670001000e0058003003e0032000c009000e00040028013001e004401180190016000c00680151482294489a89b7017e009c02489d300760c240728024802b005c00080050016008c73f801c8017002c00080050fad004600580051435002e00587e50041003600080051409002e00980070ca20082004c007004211b40094001800e004c00081410041000e001801110b2003a003c003000210f2001c01700020084002801300062904004800702e600343f2846f140a056407b8a5113a602dc3288303136e0cbc05f803b19ba088a004c0170002004400980051482000c32c815913a5001e00280190036286c52880070ed600240148a2f0056002c00d800f003200441b086e50dce252c01682830046003c00a833c805b006c00c820306c900ae007802306c2036c1d690068053005c010800500260004001815913a61dbc3b38a4107e6050450289b7017e00ec1848027003f034406981030159001e00d800f00222fec01180170032004400780210002004c002801f1436000c2a5854902b2274c7b38a2f028226dc3eb8013003200040108005001e004400a8a511ece28bc0a09135140a02fc01383091d52220c00381a905b5) (ReplayFast.packedGroup 1 0x4005800d000a001c0078002800f003c00580270011000600280010076001a006c00500020c24006400f800a002405f800c800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479041 : (runProg 6 (evenMask 217) (s2479041,get4 s2479041 0) p2479041).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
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
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h106 h108 h112 h122 h123 h173
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u173 := posOk (f:=f) (i:=173) ((endpointIff z 44 (by decide)).mpr h173)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u42 := (R u106 Z2117 106)
  have u44 := (R u108 Z2223 108)
  have u107 := (R u112 (R u108 (R u106 Z2250 106) 108) 112)
  have u100 := (R u112 (R u108 (R u106 Z2260 106) 108) 112)
  have u124 := (R u112 (R u108 (R u106 Z2261 106) 108) 112)
  have u76 := (R u112 (R u108 (R u106 Z2262 106) 108) 112)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u205 := (R u173 Z3733 173)
  have u207 := (R u173 Z3735 173)
  have u210 := (R u173 Z3737 173)
  have u213 := (R u173 Z3739 173)
  have u214 := (R u213 Z3763 213)
  have u178 := (R Z3782 u214 214)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u137 := (R Z3405 u209 209)
  have u140 := (R Z3432 u206 206)
  have u143 := (R Z3462 u208 208)
  have u148 := (R Z3508 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3574 u208 208)
  have u157 := (R Z3595 u214 214)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
  have u171 := (R Z3718 u208 208)
  have good : Claims4 f s2479041 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3186,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1004,Z4072,Z1004,Z1004⟩,Z1616,(R Z2588 u122 122)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3328,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1200,Z4161,Z1200,Z1200⟩,Z1880,Z2736⟩,⟨⟨(R u6 Z641 6),Z3925,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1379,(R u108 (R u106 Z2144 106) 108),Z2833⟩,⟨⟨Z866,Z3998,Z866,Z866⟩,Z1511,(R u112 Z2411 112),(R (R u57 Z2929 57) u185 185)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z3233 u191 191),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z1055 u69 69),(R Z4090 u100 100),(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1637,Z2627⟩,⟨⟨Z417,Z3488,Z417,Z417⟩,(R u121 Z1251 121),(R u6 Z1918 6),Z2758⟩,⟨⟨Z686,(R Z3944 u76 76),Z686,Z686⟩,Z1395,Z2276,Z2853⟩,⟨⟨Z897,(R Z4016 u76 76),Z897,Z897⟩,Z1531,(R u112 Z2471 112),(R u57 Z3002 57)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z3260 u123 123),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1110,(R (R Z4110 u100 100) u124 124),Z1110,Z1110⟩,Z1693,Z2654⟩,⟨⟨Z490,Z3670,Z490,Z490⟩,Z1303,(R u7 Z1978 7),Z2787⟩,⟨⟨(R u71 Z732 71),Z3962,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1457,Z2326,Z2888⟩,⟨⟨Z931,Z4034,Z931,Z931⟩,Z1552,(R u57 Z2502 57),(R (R Z3078 u44 44) u188 188)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R u112 Z3293 112),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u71 Z1156 71),Z4138,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1763,Z2680⟩,⟨⟨Z607,Z3905,Z607,Z607⟩,Z1349,(R u112 Z2039 112),Z2807⟩,⟨⟨(R u65 Z826 65),(R Z3980 u76 76),(R u65 Z826 65),(R u65 Z826 65)⟩,Z1485,(R u112 (R u106 Z2366 106) 112),Z2909⟩,⟨⟨(R Z977 u148 148),(R Z4053 u107 107),(R Z977 u148 148),(R Z977 u148 148)⟩,Z1576,(R Z2562 u178 178),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3198,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1032,Z4076,Z1032,Z1032⟩,Z1621,(R Z2593 u122 122)⟩,⟨⟨(R u1 Z370 1),Z3376,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1210,(R Z4165 u124 124),Z1210,Z1210⟩,Z1886,Z2745⟩,⟨⟨(R u6 Z653 6),Z3929,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1383,(R u106 Z2150 106),Z2837⟩,⟨⟨Z875,Z4004,Z875,Z875⟩,Z1516,Z2422,(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3239,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u6 Z1074 6),Z4096,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u1 Z1647 1),(R Z2641 u123 123)⟩,⟨⟨Z427,Z3501,Z427,Z427⟩,(R u121 Z1258 121),(R u70 Z1940 70),Z2766⟩,⟨⟨(R u7 Z697 7),Z3948,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1412,Z2304,Z2857⟩,⟨⟨Z903,(R (R Z4020 u76 76) u100 100),Z903,Z903⟩,Z1535,(R u112 Z2475 112),(R u57 Z3012 57)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3265,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u7 Z1124 7),(R Z4125 u107 107),(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u106 Z1724 106),Z2658⟩,⟨⟨(R (R Z524 u76 76) u107 107),Z3756,(R (R Z524 u76 76) u107 107),(R (R Z524 u76 76) u107 107)⟩,Z1312,(R u71 Z1994 71),Z2792⟩,⟨⟨(R Z763 u48 48),Z3968,(R Z763 u48 48),(R Z763 u48 48)⟩,Z1465,Z2337,Z2892⟩,⟨⟨Z939,Z4039,Z939,Z939⟩,Z1562,(R u121 Z2516 121),(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u71 Z308 71),(R u112 Z3300 112),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1172,Z4149,Z1172,Z1172⟩,(R (R Z1797 u100 100) u107 107),(R (R Z2697 u100 100) u124 124)⟩,⟨⟨Z613,Z3909,Z613,Z613⟩,Z1359,(R Z2060 u100 100),Z2811⟩,⟨⟨(R u65 Z834 65),Z3984,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1490,(R u112 Z2371 112),(R u57 Z2915 57)⟩,⟨⟨Z982,Z4058,Z982,Z982⟩,Z1582,(R Z2566 u178 178),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3205 u122 122),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1039,Z4081,Z1039,Z1039⟩,Z1625,(R Z2615 u179 179)⟩,⟨⟨(R u65 Z396 65),Z3385,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1216,Z1895,Z2750⟩,⟨⟨(R u70 Z668 70),(R Z3933 u124 124),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1387,(R u106 Z2161 106),Z2841⟩,⟨⟨Z882,Z4008,Z882,Z882⟩,Z1520,(R u112 Z2463 112),(R u57 Z2947 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3246,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u70 Z1093 70),Z4100,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u65 Z1673 65),(R Z2646 u123 123)⟩,⟨⟨(R u106 Z454 106),Z3550,(R u106 Z454 106),(R u106 Z454 106)⟩,Z1269,(R u70 Z1947 70),Z2771⟩,⟨⟨(R u71 Z714 71),Z3952,(R u71 Z714 71),(R u71 Z714 71)⟩,(R (R Z1427 u76 76) u124 124),Z2313,Z2863⟩,⟨⟨Z913,(R Z4026 u76 76),Z913,Z913⟩,Z1540,(R u112 (R u108 Z2480 108) 112),Z3063⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3271,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u71 Z1142 71),(R (R Z4129 u107 107) u124 124),(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1742 u100 100),Z2662⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3866,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R Z1320 u122 122),(R u71 Z2002 71),Z2797⟩,⟨⟨(R u112 Z781 112),Z3972,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1475,(R u112 Z2357 112),Z2898⟩,⟨⟨Z948,Z4044,Z948,Z948⟩,Z1566,(R u121 Z2525 121),(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u71 Z312 71),(R u112 Z3310 112),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1187,Z4153,Z1187,Z1187⟩,(R (R Z1824 u44 44) u164 164),Z2716⟩,⟨⟨Z622,Z3913,Z622,Z622⟩,(R Z1371 u123 123),(R u57 Z2080 57),Z2815⟩,⟨⟨Z845,Z3988,Z845,Z845⟩,Z1496,Z2393,(R u57 Z2919 57)⟩,⟨⟨Z992,Z4062,Z992,Z992⟩,Z1586,Z2571,Z3169⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z3210 u122 122),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1048,Z4086,Z1048,Z1048⟩,Z1630,(R Z2620 u179 179)⟩,⟨⟨(R u65 Z408 65),Z3413,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u57 Z1229 57),(R Z1903 u69 69),Z2754⟩,⟨⟨(R u70 Z676 70),Z3937,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1391,(R (R Z2193 u44 44) u171 171),Z2846⟩,⟨⟨Z892,Z4012,Z892,Z892⟩,Z1526,(R u112 (R u108 Z2467 108) 112),(R u57 Z2953 57)⟩⟩,⟨⟨⟨Z141,Z3253,Z141,Z141⟩,⟨(R u70 Z1100 70),(R Z4106 u100 100),(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u65 Z1681 65),Z2650⟩,⟨⟨Z474,Z3613,Z474,Z474⟩,(R Z1293 u154 154),Z1952,Z2783⟩,⟨⟨(R u71 Z726 71),(R Z3956 u100 100),(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1453 u157 157),Z2322,(R Z2882 u184 184)⟩,⟨⟨Z925,(R Z4030 u76 76),Z925,Z925⟩,Z1546,(R u57 Z2493 57),(R Z3074 u188 188)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3279,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u71 Z1150 71),Z4134,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1751,Z2666⟩,⟨⟨Z590,Z3898,Z590,Z590⟩,(R Z1345 u155 155),Z2011,Z2803⟩,⟨⟨(R u1 Z804 1),Z3976,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1479,(R u106 Z2361 106),Z2904⟩,⟨⟨Z952,Z4048,Z952,Z952⟩,Z1571,(R u121 Z2532 121),(R u121 Z3132 121)⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3319,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1193,Z4157,Z1193,Z1193⟩,Z1866,Z2728⟩,⟨⟨(R Z630 u69 69),(R Z3919 u107 107),(R Z630 u69 69),(R Z630 u69 69)⟩,Z1375,(R u121 (R u106 Z2098 106) 121),Z2820⟩,⟨⟨Z856,(R Z3992 u100 100),Z856,Z856⟩,Z1502,Z2399,(R u57 Z2925 57)⟩,⟨⟨Z1000,(R Z4067 u107 107),Z1000,Z1000⟩,(R Z1612 u160 160),Z2579,(R Z3180 u190 190)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3188,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1013,Z4073,Z1013,Z1013⟩,Z1617,(R Z2589 u122 122)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3372,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1202,(R Z4162 u124 124),Z1202,Z1202⟩,Z1881,Z2738⟩,⟨⟨(R u6 Z644 6),Z3926,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1380,(R u108 (R u106 Z2145 106) 108),Z2834⟩,⟨⟨Z868,Z4001,Z868,Z868⟩,Z1512,(R u112 Z2412 112),(R u121 Z2939 121)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z3234 u191 191),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z1056 u69 69),(R Z4092 u107 107),(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1638,Z2630⟩,⟨⟨Z421,Z3491,Z421,Z421⟩,(R u121 Z1252 121),(R u6 Z1925 6),Z2761⟩,⟨⟨(R u7 Z691 7),Z3945,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1402,Z2285,Z2854⟩,⟨⟨Z898,(R Z4017 u76 76),Z898,Z898⟩,Z1532,(R u112 (R u108 Z2472 108) 112),(R u57 Z3003 57)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z3262 u123 123),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u7 Z1116 7),(R Z4111 u100 100),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1696,Z2655⟩,⟨⟨Z493,Z3689,Z493,Z493⟩,Z1306,(R u71 Z1988 71),Z2788⟩,⟨⟨Z735,Z3965,Z735,Z735⟩,Z1459,Z2327,Z2889⟩,⟨⟨Z933,Z4035,Z933,Z933⟩,Z1553,(R u57 Z2503 57),Z3105⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3294,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1158,Z4139,Z1158,Z1158⟩,Z1784,Z2686⟩,⟨⟨Z609,Z3906,Z609,Z609⟩,Z1353,Z2040,Z2808⟩,⟨⟨(R u65 Z828 65),Z3981,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1486,(R u112 (R u106 Z2367 106) 112),Z2910⟩,⟨⟨Z978,Z4054,Z978,Z978⟩,Z1578,(R Z2563 u178 178),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3199,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1034,Z4077,Z1034,Z1034⟩,Z1622,Z2594⟩,⟨⟨(R u1 Z376 1),Z3378,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1212,(R Z4166 u124 124),Z1212,Z1212⟩,Z1889,Z2747⟩,⟨⟨(R u70 Z661 70),Z3930,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1384,(R u106 Z2152 106),Z2838⟩,⟨⟨Z876,Z4005,Z876,Z876⟩,Z1517,Z2424,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3240,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u70 Z1086 70),Z4097,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u1 Z1649 1),(R Z2642 u123 123)⟩,⟨⟨Z433,Z3505,Z433,Z433⟩,(R u121 Z1260 121),(R u70 Z1941 70),Z2767⟩,⟨⟨(R u7 Z704 7),Z3949,(R u7 Z704 7),(R u7 Z704 7)⟩,(R (R Z1424 u76 76) u124 124),Z2305,Z2858⟩,⟨⟨Z905,(R (R Z4022 u76 76) u107 107),Z905,Z905⟩,Z1536,(R u112 Z2476 112),(R u57 Z3013 57)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3266,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u7 Z1127 7),(R Z4126 u107 107),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1725,Z2659⟩,⟨⟨(R (R Z525 u76 76) u107 107),Z3757,(R (R Z525 u76 76) u107 107),(R (R Z525 u76 76) u107 107)⟩,(R Z1317 u122 122),(R u71 Z1997 71),Z2793⟩,⟨⟨Z768,Z3969,Z768,Z768⟩,Z1466,Z2339,Z2895⟩,⟨⟨Z942,Z4041,Z942,Z942⟩,Z1563,(R u121 Z2519 121),(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u71 Z309 71),(R u112 Z3304 112),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1181,(R Z4150 u124 124),Z1181,Z1181⟩,Z1800,(R (R Z2698 u100 100) u124 124)⟩,⟨⟨Z616,Z3910,Z616,Z616⟩,Z1360,Z2064,Z2812⟩,⟨⟨(R u65 Z835 65),Z3985,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1491,(R u106 Z2372 106),(R u57 Z2916 57)⟩,⟨⟨Z984,Z4059,Z984,Z984⟩,Z1583,(R Z2567 u178 178),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3206 u122 122),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1041,Z4083,Z1041,Z1041⟩,Z1626,(R Z2616 u179 179)⟩,⟨⟨(R u65 Z399 65),Z3386,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u57 Z1220 57),(R Z1900 u69 69),Z2751⟩,⟨⟨(R u70 Z670 70),(R Z3934 u124 124),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1388,(R (R u106 Z2168 106) u122 122),Z2843⟩,⟨⟨Z884,(R Z4009 u124 124),Z884,Z884⟩,Z1522,(R u112 Z2464 112),(R u57 Z2948 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3247,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u70 Z1095 70),Z4101,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u65 Z1675 65),Z2647⟩,⟨⟨(R u106 Z457 106),Z3551,(R u106 Z457 106),(R u106 Z457 106)⟩,(R Z1290 u154 154),(R u70 Z1949 70),Z2780⟩,⟨⟨(R u71 Z717 71),Z3953,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1428,Z2317,Z2879⟩,⟨⟨Z916,(R Z4027 u76 76),Z916,Z916⟩,Z1541,(R u112 Z2485 112),Z3065⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3273,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u71 Z1144 71),(R Z4130 u107 107),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1746,Z2663⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3868,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R Z1321 u122 122),(R u71 Z2003 71),Z2800⟩,⟨⟨(R Z786 u76 76),(R Z3973 u124 124),(R Z786 u76 76),(R Z786 u76 76)⟩,Z1476,(R u112 Z2358 112),Z2901⟩,⟨⟨Z949,(R Z4045 u124 124),Z949,Z949⟩,Z1567,(R u121 Z2528 121),(R u57 Z3122 57)⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z3312 u124 124),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1189,Z4154,Z1189,Z1189⟩,(R (R Z1825 u44 44) u164 164),(R Z2721 u181 181)⟩,⟨⟨Z625,Z3914,Z625,Z625⟩,(R Z1372 u123 123),(R u57 Z2081 57),Z2817⟩,⟨⟨Z847,Z3989,Z847,Z847⟩,Z1497,Z2394,(R u57 Z2920 57)⟩,⟨⟨Z995,Z4063,Z995,Z995⟩,Z1587,Z2573,Z3171⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3211,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z1051 u69 69),(R Z4087 u124 124),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1634,Z2621⟩,⟨⟨(R u65 Z409 65),Z3446,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u57 Z1231 57),(R Z1904 u69 69),Z2755⟩,⟨⟨(R u70 Z677 70),Z3938,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1392,(R (R Z2194 u44 44) u171 171),Z2847⟩,⟨⟨Z894,Z4013,Z894,Z894⟩,Z1528,(R u112 (R u108 Z2468 108) 112),(R u57 Z2955 57)⟩⟩,⟨⟨⟨Z161,Z3257,Z161,Z161⟩,⟨(R u70 Z1102 70),(R Z4107 u100 100),(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u65 Z1682 65),Z2651⟩,⟨⟨Z478,Z3633,Z478,Z478⟩,(R Z1295 u154 154),(R u7 Z1971 7),Z2784⟩,⟨⟨(R u71 Z727 71),(R Z3959 u107 107),(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1454 u157 157),Z2323,(R Z2884 u184 184)⟩,⟨⟨Z926,(R Z4031 u76 76),Z926,Z926⟩,Z1547,(R u57 Z2496 57),(R (R Z3075 u44 44) u188 188)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3282,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u71 Z1152 71),Z4135,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1752,Z2667⟩,⟨⟨Z596,Z3900,Z596,Z596⟩,(R Z1346 u155 155),Z2023,Z2804⟩,⟨⟨(R u1 Z806 1),Z3977,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1480,(R u106 Z2362 106),Z2906⟩,⟨⟨(R Z973 u148 148),Z4049,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1572,Z2537,(R u121 Z3136 121)⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3320,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1194,Z4158,Z1194,Z1194⟩,Z1869,Z2729⟩,⟨⟨(R Z631 u69 69),(R Z3920 u107 107),(R Z631 u69 69),(R Z631 u69 69)⟩,Z1376,(R u121 (R u106 Z2100 106) 121),Z2821⟩,⟨⟨Z858,(R Z3995 u107 107),Z858,Z858⟩,Z1508,Z2401,(R u57 Z2926 57)⟩,⟨⟨Z1001,Z4068,Z1001,Z1001⟩,(R Z1613 u160 160),Z2580,(R Z3181 u190 190)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3192,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1019,(R Z4074 u124 124),Z1019,Z1019⟩,Z1618,(R Z2591 u122 122)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3373,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1204,Z4163,Z1204,Z1204⟩,Z1883,Z2739⟩,⟨⟨(R u6 Z648 6),Z3927,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1381,(R u108 (R u106 Z2147 106) 108),Z2835⟩,⟨⟨Z872,Z4002,Z872,Z872⟩,Z1513,(R u112 Z2416 112),(R u121 Z2940 121)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z3236 u191 191),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1057,Z4093,Z1057,Z1057⟩,Z1639,Z2633⟩,⟨⟨Z422,Z3495,Z422,Z422⟩,(R u121 Z1255 121),(R u70 Z1935 70),Z2762⟩,⟨⟨(R u7 Z694 7),Z3946,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1403,Z2291,Z2855⟩,⟨⟨Z900,(R Z4018 u76 76),Z900,Z900⟩,Z1533,(R u112 (R u108 Z2473 108) 112),(R u57 Z3010 57)⟩⟩,⟨⟨⟨(R u6 Z263 6),(R Z3263 u123 123),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u7 Z1118 7),(R Z4112 u100 100),(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1715 u42 42),Z2656⟩,⟨⟨Z512,Z3696,Z512,Z512⟩,Z1307,(R u71 Z1991 71),Z2790⟩,⟨⟨Z739,Z3966,Z739,Z739⟩,Z1460,Z2328,Z2890⟩,⟨⟨Z935,(R Z4036 u100 100),Z935,Z935⟩,Z1559,(R u57 Z2505 57),(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u71 Z302 71),(R u112 Z3298 112),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1163,Z4147,Z1163,Z1163⟩,(R (R Z1794 u100 100) u107 107),(R (R Z2694 u100 100) u124 124)⟩,⟨⟨Z610,Z3907,Z610,Z610⟩,Z1354,(R u112 Z2045 112),Z2809⟩,⟨⟨(R u65 Z830 65),Z3982,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1487,(R u112 (R u106 Z2368 106) 112),Z2911⟩,⟨⟨Z979,Z4056,Z979,Z979⟩,Z1579,(R Z2564 u178 178),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3200,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1035,(R Z4078 u100 100),Z1035,Z1035⟩,Z1623,Z2604⟩,⟨⟨(R u1 Z379 1),Z3382,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1213,Z4167,Z1213,Z1213⟩,Z1890,Z2748⟩,⟨⟨(R u70 Z664 70),Z3931,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1385,(R u108 (R u106 Z2154 106) 108),Z2839⟩,⟨⟨Z878,Z4006,Z878,Z878⟩,Z1518,(R Z2434 u107 107),(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3241,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u70 Z1089 70),Z4098,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u1 Z1653 1),(R Z2644 u123 123)⟩,⟨⟨(R Z446 u42 42),Z3545,(R Z446 u42 42),(R Z446 u42 42)⟩,(R u121 Z1261 121),(R u70 Z1944 70),Z2768⟩,⟨⟨(R u7 Z706 7),Z3950,(R u7 Z706 7),(R u7 Z706 7)⟩,(R (R Z1425 u76 76) u124 124),Z2306,Z2859⟩,⟨⟨Z907,(R Z4023 u76 76),Z907,Z907⟩,Z1537,(R u112 (R u108 Z2478 108) 112),(R u57 Z3014 57)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3268,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u7 Z1130 7),(R Z4127 u107 107),(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u106 Z1727 106),Z2660⟩,⟨⟨Z532,Z3823,Z532,Z532⟩,(R Z1318 u122 122),(R u71 Z1999 71),Z2794⟩,⟨⟨(R u112 Z769 112),Z3970,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1468,(R (R Z2351 u42 42) u48 48),Z2896⟩,⟨⟨Z945,Z4042,Z945,Z945⟩,Z1564,(R u121 Z2522 121),(R u57 Z3116 57)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3305,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1184,Z4151,Z1184,Z1184⟩,Z1809,(R (R Z2699 u100 100) u124 124)⟩,⟨⟨Z618,Z3911,Z618,Z618⟩,Z1365,(R u57 Z2076 57),Z2813⟩,⟨⟨(R u65 Z837 65),Z3986,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1492,(R u106 Z2374 106),(R u57 Z2917 57)⟩,⟨⟨Z986,(R Z4060 u124 124),Z986,Z986⟩,Z1584,Z2568,Z3155⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3207 u122 122),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1043,Z4084,Z1043,Z1043⟩,Z1627,(R Z2618 u179 179)⟩,⟨⟨(R u65 Z402 65),Z3388,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u57 Z1223 57),(R Z1901 u69 69),Z2752⟩,⟨⟨(R u70 Z673 70),Z3935,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1389,Z2183,Z2844⟩,⟨⟨Z886,(R Z4010 u124 124),Z886,Z886⟩,Z1523,(R u112 Z2465 112),(R u57 Z2950 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3251,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u70 Z1097 70),(R (R Z4103 u100 100) u107 107),(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u65 Z1676 65),Z2648⟩,⟨⟨(R u106 Z466 106),Z3602,(R u106 Z466 106),(R u106 Z466 106)⟩,(R Z1291 u154 154),(R u70 Z1950 70),Z2781⟩,⟨⟨(R u71 Z720 71),Z3954,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1450 u157 157),Z2318,(R Z2880 u184 184)⟩,⟨⟨Z919,(R Z4028 u76 76),Z919,Z919⟩,Z1544,Z2488,Z3067⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3275,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u71 Z1146 71),(R Z4131 u107 107),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1748,Z2664⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3888,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,Z1322,(R u71 Z2004 71),Z2801⟩,⟨⟨Z792,(R Z3974 u124 124),Z792,Z792⟩,Z1477,(R u112 Z2359 112),Z2902⟩,⟨⟨Z950,Z4046,Z950,Z950⟩,Z1569,(R u121 Z2529 121),(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3317,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1190,(R Z4155 u124 124),Z1190,Z1190⟩,Z1852,(R Z2722 u181 181)⟩,⟨⟨(R Z627 u69 69),(R Z3915 u100 100),(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1373 u123 123),(R u57 Z2083 57),Z2818⟩,⟨⟨Z849,Z3990,Z849,Z849⟩,Z1499,Z2395,(R u57 Z2923 57)⟩,⟨⟨Z998,Z4064,Z998,Z998⟩,(R Z1609 u160 160),Z2574,Z3177⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3219,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z1053 u69 69),Z4088,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1635,Z2624⟩,⟨⟨(R u65 Z411 65),Z3469,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u121 Z1246 121),Z1905,Z2756⟩,⟨⟨(R u70 Z679 70),Z3942,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1393,(R (R Z2195 u44 44) u171 171),Z2849⟩,⟨⟨Z895,Z4014,Z895,Z895⟩,Z1529,(R u112 Z2469 112),(R u57 Z3000 57)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z3258 u123 123),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u70 Z1103 70),(R Z4108 u100 100),(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u65 Z1685 65),Z2652⟩,⟨⟨Z481,Z3661,Z481,Z481⟩,Z1296,(R u7 Z1973 7),Z2785⟩,⟨⟨(R u71 Z729 71),(R Z3960 u107 107),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1455,Z2324,Z2886⟩,⟨⟨Z928,Z4032,Z928,Z928⟩,Z1549,(R u57 Z2497 57),(R (R Z3076 u44 44) u188 188)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z3289 u48 48),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u71 Z1153 71),Z4136,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1754,Z2674⟩,⟨⟨Z599,Z3902,Z599,Z599⟩,(R Z1347 u155 155),(R Z2033 u48 48),Z2805⟩,⟨⟨(R u65 Z821 65),Z3978,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1481,Z2363,Z2907⟩,⟨⟨(R Z975 u148 148),Z4050,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1573,Z2541,(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3321,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1196,(R Z4159 u124 124),Z1196,Z1196⟩,(R Z1874 u5 5),Z2730⟩,⟨⟨(R Z632 u69 69),Z3921,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1377,(R u121 Z2107 121),Z2823⟩,⟨⟨Z860,(R Z3996 u107 107),Z860,Z860⟩,Z1509,(R Z2404 u48 48),(R u57 Z2927 57)⟩,⟨⟨Z1002,Z4070,Z1002,Z1002⟩,Z1614,Z2583,(R Z3182 u190 190)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3193,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1022,Z4075,Z1022,Z1022⟩,Z1619,(R Z2592 u122 122)⟩,⟨⟨Z368,Z3375,Z368,Z368⟩,⟨Z1207,Z4164,Z1207,Z1207⟩,Z1884,Z2742⟩,⟨⟨(R u6 Z651 6),Z3928,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1382,(R u106 Z2148 106),Z2836⟩,⟨⟨Z873,Z4003,Z873,Z873⟩,Z1514,(R u112 Z2418 112),(R u121 Z2941 121)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z3237 u191 191),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u6 Z1069 6),Z4095,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1640,Z2639⟩,⟨⟨Z424,Z3498,Z424,Z424⟩,(R u121 Z1257 121),(R u70 Z1938 70),Z2764⟩,⟨⟨(R u7 Z695 7),Z3947,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1406,Z2303,Z2856⟩,⟨⟨Z902,(R Z4019 u76 76),Z902,Z902⟩,Z1534,(R u112 (R u108 Z2474 108) 112),(R u57 Z3011 57)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3264,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u7 Z1120 7),(R Z4123 u107 107),(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1718 u42 42),Z2657⟩,⟨⟨(R (R Z522 u76 76) u107 107),Z3746,(R (R Z522 u76 76) u107 107),(R (R Z522 u76 76) u107 107)⟩,Z1309,(R u71 Z1993 71),Z2791⟩,⟨⟨Z745,Z3967,Z745,Z745⟩,Z1462,Z2329,Z2891⟩,⟨⟨Z937,(R Z4038 u107 107),Z937,Z937⟩,Z1561,(R u57 Z2506 57),(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3299,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1170,Z4148,Z1170,Z1170⟩,(R (R Z1796 u100 100) u107 107),(R Z2695 u124 124)⟩,⟨⟨Z612,Z3908,Z612,Z612⟩,Z1356,(R u112 Z2051 112),Z2810⟩,⟨⟨(R u65 Z832 65),Z3983,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1488,(R u112 Z2369 112),(R u57 Z2914 57)⟩,⟨⟨Z981,Z4057,Z981,Z981⟩,Z1581,(R Z2565 u178 178),(R u121 Z3148 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3204,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1037,(R Z4080 u107 107),Z1037,Z1037⟩,Z1624,Z2607⟩,⟨⟨(R Z391 u137 137),Z3384,(R Z391 u137 137),(R Z391 u137 137)⟩,Z1214,Z1892,Z2749⟩,⟨⟨(R u70 Z667 70),Z3932,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1386,(R u108 (R u106 Z2158 106) 108),Z2840⟩,⟨⟨Z880,Z4007,Z880,Z880⟩,Z1519,(R u112 (R u108 Z2462 108) 112),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3245,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u70 Z1091 70),(R Z4099 u124 124),(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u65 Z1670 65),(R Z2645 u123 123)⟩,⟨⟨Z453,Z3546,Z453,Z453⟩,Z1263,(R u70 Z1946 70),Z2770⟩,⟨⟨(R Z709 u143 143),Z3951,(R Z709 u143 143),(R Z709 u143 143)⟩,(R (R Z1426 u76 76) u124 124),Z2311,Z2861⟩,⟨⟨Z911,(R Z4025 u76 76),Z911,Z911⟩,Z1538,(R u112 (R u108 Z2479 108) 112),(R u57 Z3015 57)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3269,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u71 Z1139 71),(R Z4128 u107 107),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u106 Z1736 106),Z2661⟩,⟨⟨Z535,Z3854,Z535,Z535⟩,(R Z1319 u122 122),(R u71 Z2000 71),Z2796⟩,⟨⟨(R u112 Z775 112),Z3971,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1471,(R u112 (R u106 Z2356 106) 112),Z2897⟩,⟨⟨Z947,Z4043,Z947,Z947⟩,Z1565,(R u121 Z2523 121),(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u112 Z3306 112),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1186,Z4152,Z1186,Z1186⟩,(R (R Z1823 u44 44) u164 164),Z2700⟩,⟨⟨Z619,Z3912,Z619,Z619⟩,(R Z1370 u123 123),(R u57 Z2078 57),Z2814⟩,⟨⟨Z840,Z3987,Z840,Z840⟩,Z1494,Z2382,(R u57 Z2918 57)⟩,⟨⟨Z990,Z4061,Z990,Z990⟩,Z1585,Z2570,Z3158⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3209 u122 122),Z35,Z35⟩,⟨Z1045,Z4085,Z1045,Z1045⟩,Z1628,(R Z2619 u179 179)⟩,⟨⟨(R u65 Z405 65),Z3390,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u57 Z1226 57),(R Z1902 u69 69),Z2753⟩,⟨⟨(R u70 Z674 70),Z3936,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1390,(R (R Z2191 u44 44) u171 171),Z2845⟩,⟨⟨Z889,Z4011,Z889,Z889⟩,Z1525,(R u112 (R u108 Z2466 108) 112),(R u57 Z2951 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3252,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u70 Z1099 70),(R Z4104 u100 100),(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u65 Z1679 65),Z2649⟩,⟨⟨(R Z468 u76 76),Z3611,(R Z468 u76 76),(R Z468 u76 76)⟩,(R Z1292 u154 154),(R u70 Z1951 70),Z2782⟩,⟨⟨(R u71 Z723 71),(R Z3955 u100 100),(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1451 u157 157),Z2320,(R Z2881 u184 184)⟩,⟨⟨Z921,(R (R Z4029 u76 76) u124 124),Z921,Z921⟩,Z1545,(R u57 Z2490 57),(R (R Z3073 u44 44) u188 188)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3277,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u71 Z1148 71),Z4133,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1749,Z2665⟩,⟨⟨Z580,Z3896,Z580,Z580⟩,(R Z1344 u155 155),Z2005,Z2802⟩,⟨⟨(R u1 Z795 1),Z3975,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1478,(R u106 Z2360 106),Z2903⟩,⟨⟨Z951,Z4047,Z951,Z951⟩,Z1570,(R u121 Z2531 121),(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3318,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1191,Z4156,Z1191,Z1191⟩,Z1860,(R Z2725 u181 181)⟩,⟨⟨(R Z628 u69 69),(R Z3916 u100 100),(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1374 u123 123),(R u121 (R u106 Z2096 106) 121),Z2819⟩,⟨⟨Z854,(R Z3991 u100 100),Z854,Z854⟩,Z1500,Z2398,(R u57 Z2924 57)⟩,⟨⟨Z999,(R Z4065 u100 100),Z999,Z999⟩,(R Z1610 u160 160),Z2577,(R Z3179 u190 190)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z3232 u191 191),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z1054 u69 69),Z4089,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1636,Z2626⟩,⟨⟨(R u65 Z412 65),Z3472,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u121 Z1249 121),(R u6 Z1912 6),Z2757⟩,⟨⟨Z682,(R Z3943 u76 76),Z682,Z682⟩,Z1394,(R Z2196 u171 171),Z2850⟩,⟨⟨Z896,(R Z4015 u76 76),Z896,Z896⟩,Z1530,(R u112 Z2470 112),(R u57 Z3001 57)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z3259 u123 123),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1105,(R Z4109 u100 100),Z1105,Z1105⟩,Z1687,Z2653⟩,⟨⟨Z484,Z3663,Z484,Z484⟩,Z1301,(R u7 Z1976 7),Z2786⟩,⟨⟨(R u71 Z730 71),Z3961,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1456,Z2325,Z2887⟩,⟨⟨Z929,Z4033,Z929,Z929⟩,Z1550,(R u57 Z2499 57),(R (R Z3077 u44 44) u188 188)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3292,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u71 Z1155 71),(R Z4137 u124 124),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1760,Z2677⟩,⟨⟨(R Z602 u5 5),(R Z3904 u76 76),(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1348 u155 155),(R Z2035 u48 48),Z2806⟩,⟨⟨(R u65 Z824 65),(R Z3979 u76 76),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1482,Z2365,Z2908⟩,⟨⟨(R Z976 u148 148),(R Z4051 u100 100),(R Z976 u148 148),(R Z976 u148 148)⟩,Z1575,Z2545,(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3325,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1198,Z4160,Z1198,Z1198⟩,Z1879,Z2735⟩,⟨⟨Z633,Z3922,Z633,Z633⟩,Z1378,(R u121 Z2109 121),Z2824⟩,⟨⟨Z863,Z3997,Z863,Z863⟩,Z1510,(R u112 Z2410 112),(R u57 Z2928 57)⟩,⟨⟨Z1003,Z4071,Z1003,Z1003⟩,Z1615,Z2586,(R Z3183 u190 190)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479041 ok2479041)
