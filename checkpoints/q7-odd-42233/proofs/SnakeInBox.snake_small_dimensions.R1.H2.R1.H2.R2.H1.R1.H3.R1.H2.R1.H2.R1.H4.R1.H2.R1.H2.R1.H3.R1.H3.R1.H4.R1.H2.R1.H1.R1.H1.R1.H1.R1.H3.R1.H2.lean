import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s1866919 : Store4 := (node (node (node (node (node (lf 548871) (lf 1531963) (lf 15906726093) (lf 786437)) (node (lf 117108525670547) (lf 9445602264933327044768) (lf 17181909176) (lf 119858847760436)) (node (lf 11611185315) (lf 6107603027) (lf 3162371) (lf 128657491050586)) (node (lf 91882494582086001678942224) (lf 139103053717661) (lf 3457347) (lf 91882494582086001678942224))) (node (node (lf 319495) (lf 68723570860061) (lf 17114734831) (lf 14630469639)) (node (lf 10330428900450144256008) (lf 13893181639) (lf 14020102025498824900668) (lf 138550679928886)) (node (lf 6715398561535624495238) (lf 14899929238) (lf 3162383) (lf 139654620758136)) (node (lf 93091568025198314593337364) (lf 140202699579551) (lf 3457387) (lf 93091568025198314593337364))) (node (node (lf 253969) (lf 9298010295745849426076) (lf 141303419363565) (lf 14227767313)) (node (lf 6241361941) (lf 981897982156300482) (lf 141304358887647) (lf 119859653066816)) (node (lf 3020251173) (lf 991317) (lf 3211559) (lf 3020251173)) (node (lf 93696104730989123407757334) (lf 1949894) (lf 3408249) (lf 93696104730989123407757334))) (node (node (lf 1712273) (lf 96114251527134608588390430) (lf 8121131093) (lf 109962437656616)) (node (lf 14966841503) (lf 7449731147) (lf 70926889590849) (lf 117661971955796)) (node (lf 4228243495) (lf 12765570287405265141786) (lf 3408183) (lf 4228243495)) (node (lf 4362543157) (lf 13355938164705535279146) (lf 3408255) (lf 4362543157)))) (node (node (node (lf 1204359) (lf 11584825526706189451290) (lf 16980484301) (lf 16643981317)) (node (lf 1237015) (lf 13356277955) (lf 2072795) (lf 138550545711156)) (node (lf 12148121765) (lf 102157552558725185994768402) (lf 3227907) (lf 139652607492186)) (node (lf 7084346957107568115856) (lf 53332690034767) (lf 3359067) (lf 7084346957107568115856))) (node (node (lf 1630343) (lf 68723570810925) (lf 17114718443) (lf 16107044871)) (node (lf 50031738707987) (lf 14430101703) (lf 17249050861) (lf 116560715481146)) (node (lf 89464347826477860678565896) (lf 5839167561) (lf 3293455) (lf 89464347826477860678565896)) (node (lf 103916265447589) (lf 6510338081) (lf 3375473) (lf 103916265447589))) (node (node (lf 9961593105864873607174) (lf 35738356244527) (lf 1085498367919390896) (lf 14630469649)) (node (lf 12684894365) (lf 7315497035) (lf 2105473) (lf 136352327729216)) (node (lf 11611234469) (lf 991305) (lf 3457321) (lf 11611234469)) (node (lf 104465954168982) (lf 15973531814) (lf 3539321) (lf 104465954168982))) (node (node (lf 10134659219) (lf 105015911309487) (lf 7852433461) (lf 11275075624)) (node (lf 2885984291) (lf 16040730831) (lf 70926621089889) (lf 131955623329876)) (node (lf 16040468655) (lf 68725987057755) (lf 3391803) (lf 16040468655)) (node (lf 8120639541) (lf 1071986469458493610) (lf 3539327) (lf 8120639541)))) (node (node (node (lf 1597603) (lf 35738222026805) (lf 69826572574827) (lf 12214919222)) (node (lf 118209782145171) (lf 13490495683) (lf 2089147) (lf 109963377180726)) (node (lf 10846928735012479320070) (lf 121510330671253) (lf 3547567) (lf 16912449632)) (node (lf 3557187619) (lf 69825498701903) (lf 3342685) (lf 3557187619))) (node (node (lf 237585) (lf 106115557187741) (lf 17114718383) (lf 12080021521)) (node (lf 120407194837147) (lf 936859236700815496) (lf 2089087) (lf 128655343566906)) (node (lf 828759099802173576) (lf 8120967255) (lf 3195163) (lf 828759099802173576)) (node (lf 101167217803412) (lf 1594332548849745954) (lf 3482023) (lf 101167217803412))) (node (node (lf 1695919) (lf 69823350956087) (lf 958563) (lf 16107044881)) (node (lf 2214846491) (lf 14027432133) (lf 70927023841345) (lf 117661166649416)) (node (lf 15906218149) (lf 51133398278171) (lf 3457325) (lf 15906218149)) (node (lf 35737953558581) (lf 66527500509225) (lf 3391869) (lf 35737953558581))) (node (node (lf 1220629) (lf 1581121) (lf 8121147447) (lf 138549740404776)) (node (lf 11476983971) (lf 16040714439) (lf 141304358969585) (lf 119861129461846)) (node (lf 16040452263) (lf 68725987057741) (lf 3309887) (lf 16040452263)) (node (lf 136901614297269) (lf 68726792478797) (lf 12214902838) (lf 136901614297269)))) (node (node (node (lf 1122437) (lf 33539064504365) (lf 69826572574767) (lf 14227767303)) (node (lf 2214780949) (lf 14295867589) (lf 1144052859522465978) (lf 12214599734)) (node (lf 12282306727) (lf 120960574849172) (lf 3244301) (lf 136355548954736)) (node (lf 3959840787) (lf 105785658228184424395685918) (lf 3514795) (lf 3959840787))) (node (node (lf 1417373) (lf 139100906021021) (lf 111225898279995991999184944) (lf 12885426193)) (node (lf 120407194820755) (lf 58829040083011) (lf 14093889002893308837950) (lf 139650460008506)) (node (lf 58827831861283) (lf 6510256201) (lf 3457315) (lf 58827831861283)) (node (lf 93694038668630720082395158) (lf 15839297700) (lf 3424627) (lf 93694038668630720082395158))) (node (node (lf 401425) (lf 69823216705591) (lf 974899) (lf 17046683665)) (node (lf 12819095707) (lf 15906480325) (lf 70927023743041) (lf 131954818023496)) (node (lf 7449485359) (lf 12765570287955625001034) (lf 3424565) (lf 7449485359)) (node (lf 35737953558569) (lf 61030076801067) (lf 3506557) (lf 35737953558569))) (node (node (lf 3557007381) (lf 96718788228421268019740704) (lf 2039929) (lf 105565196386356)) (node (lf 29140078338083) (lf 101553901283135817486237712) (lf 141304224751809) (lf 136353804124246)) (node (lf 35737416605737) (lf 105180088500219139439820828) (lf 3440961) (lf 35737416605737)) (node (lf 136902151184565) (lf 16175177963) (lf 14227767301) (lf 136902151184565))))) (node (node (node (node (lf 286739) (lf 11584834534455804051498) (lf 16980517101) (lf 1089632)) (node (lf 117110136283283) (lf 1597507) (lf 2039992) (lf 12080382004)) (node (lf 12148056227) (lf 6107619411) (lf 3187075) (lf 131956025983066)) (node (lf 132503030849705) (lf 1135028616763637916) (lf 3211601) (lf 132503030849705))) (node (node (lf 1122439) (lf 68723839311925) (lf 16175194319) (lf 786439)) (node (lf 50029725442067) (lf 14430052551) (lf 14020102025498824769596) (lf 139650191573046)) (node (lf 1384489) (lf 14430027926) (lf 3211535) (lf 139654889193596)) (node (lf 93091568007182266614972436) (lf 1144036915530023070) (lf 3309933) (lf 93091568007182266614972436))) (node (node (lf 385041) (lf 9298023808193998979228) (lf 141303419363505) (lf 14228267092)) (node (lf 85837127663781805736280084) (lf 1053955576194228418) (lf 17114718431) (lf 12885688384)) (node (lf 7315234859) (lf 8120967241) (lf 3375401) (lf 7315234859)) (node (lf 105015777091751) (lf 1949862) (lf 3424633) (lf 105015777091751))) (node (node (lf 1543675923) (lf 140200686117047) (lf 8121131061) (lf 116559507521576)) (node (lf 53330676293663) (lf 7449862223) (lf 70926889525345) (lf 119860995244116)) (node (lf 7449600047) (lf 999920078253801626) (lf 3424567) (lf 7449600047)) (node (lf 66524816023605) (lf 13355929156955920744490) (lf 3441023) (lf 66524816023605)))) (node (node (node (lf 1335431) (lf 11584834533905444192282) (lf 16980484269) (lf 16644087928)) (node (lf 5838921751) (lf 13624729795) (lf 2072763) (lf 139650057355316)) (node (lf 6641602578041397330052) (lf 1744981) (lf 3350935) (lf 15704342624)) (node (lf 8855301943827497320592) (lf 69825498701915) (lf 3391835) (lf 8855301943827497320592))) (node (node (lf 4899282953) (lf 68723570810909) (lf 16040943823) (lf 16643981319)) (node (lf 10404224882845128286226) (lf 7896134315035445444742) (lf 17249050845) (lf 117660227125306)) (node (lf 101716168335525) (lf 8120885333) (lf 3326223) (lf 101716168335525)) (node (lf 101716973625493) (lf 106390194929471084095471648) (lf 3408241) (lf 101716973625493))) (node (node (lf 1302663) (lf 35738356244511) (lf 1153054011731607728) (lf 786449)) (node (lf 12684861589) (lf 7315529805) (lf 70927023841401) (lf 138551351017536)) (node (lf 11879686309) (lf 1794139) (lf 3195179) (lf 11879686309)) (node (lf 101167352037526) (lf 66528037642313) (lf 3187075) (lf 101167352037526))) (node (node (lf 10403094675) (lf 105015911309471) (lf 13724936103172250435636) (lf 128654135607336)) (node (lf 87650737709102135901454371) (lf 13893198023) (lf 70926620958785) (lf 136353669906516)) (node (lf 11745452199) (lf 68725718605909) (lf 3440955) (lf 11745452199)) (node (lf 4362543145) (lf 1941613) (lf 11274616837) (lf 4362543145)))) (node (node (node (lf 873787397950718084) (lf 35738222026797) (lf 62129856929871) (lf 12885426183)) (node (lf 118209782210711) (lf 14295802051) (lf 1925339) (lf 116560447045686)) (node (lf 11342766243) (lf 14765695172) (lf 3383707) (lf 17046683744)) (node (lf 3557187603) (lf 69825498701855) (lf 3277151) (lf 3557187603))) (node (node (lf 368657) (lf 103916399665325) (lf 9372026984762365821102) (lf 12214255633)) (node (lf 102814874558611) (lf 110514207752328) (lf 69826438225983) (lf 131953878499386)) (node (lf 1400875) (lf 794711) (lf 3244315) (lf 1400875)) (node (lf 103366241058964) (lf 15906414757) (lf 3539313) (lf 103366241058964))) (node (node (lf 927837191354318982) (lf 69823350956063) (lf 958547) (lf 16643981329)) (node (lf 4228112411) (lf 14832771277) (lf 70927023808625) (lf 119860189937736)) (node (lf 15906349229) (lf 51133398212635) (lf 3309873) (lf 15906349229)) (node (lf 31339772813353) (lf 61030211084331) (lf 3416479) (lf 31339772813353))) (node (node (lf 3556941843) (lf 35738221944865) (lf 8523800663) (lf 139649252048936)) (node (lf 93469629776035) (lf 16040845519) (lf 141304358969537) (lf 14362083414)) (node (lf 16040583343) (lf 68725987057693) (lf 3350935) (lf 16040583343)) (node (lf 136902151184567) (lf 68726792478765) (lf 12885426181) (lf 136902151184567)))) (node (node (node (lf 1220741) (lf 33539064504349) (lf 69826438324303) (lf 14228185172)) (node (lf 270359) (lf 7822338331541218279556) (lf 2072701) (lf 128655075131446)) (node (lf 11745419427) (lf 1761367) (lf 3260685) (lf 138554572243056)) (node (lf 1482805) (lf 122610245099727) (lf 3260771) (lf 1482805))) (node (node (lf 1679517) (lf 139101174472885) (lf 111225898279995991998988336) (lf 12886089792)) (node (lf 1286173) (lf 58829979623499) (lf 14093889002892771967038) (lf 109964048269376)) (node (lf 10994736874783114616866) (lf 8120967253) (lf 3178789) (lf 10994736874783114616866)) (node (lf 93696104730989123407855654) (lf 1605796) (lf 3277173) (lf 93696104730989123407855654))) (node (node (lf 663569) (lf 69823216705583) (lf 679987) (lf 98967321215016)) (node (lf 14966579355) (lf 15906611405) (lf 70927023611969) (lf 136352864600136)) (node (lf 3154468903) (lf 12765570287955625000986) (lf 3473717) (lf 3154468903)) (node (lf 4362543159) (lf 58830516477995) (lf 3539325) (lf 4362543159))) (node (node (lf 5704687637) (lf 96718788228420168508112928) (lf 113643749955258445950943288) (lf 109963242962996)) (node (lf 29140078370853) (lf 941365585509941392) (lf 141304224686273) (lf 138552827412566)) (node (lf 62125695672361) (lf 121510733455565) (lf 3473729) (lf 62125695672361)) (node (lf 136901614280873) (lf 132507057873101) (lf 14228168788) (lf 136901614280873))))) (node (node (node (node (lf 548883) (lf 11584834534455804051482) (lf 16175177933) (lf 15704342533)) (node (lf 117110136348821) (lf 6644392003) (lf 2089213) (lf 131953475846196)) (node (lf 11611218085) (lf 6107586627) (lf 3195139) (lf 136354072559706)) (node (lf 132504104607917) (lf 1826911) (lf 3342673) (lf 132504104607917))) (node (node (lf 1237127) (lf 68723839311917) (lf 16175194287) (lf 1106016)) (node (lf 50031738724379) (lf 13893165251) (lf 14020102025498287898684) (lf 105565599039546)) (node (lf 89462576903014139050622984) (lf 122060220711062) (lf 3244303) (lf 89462576903014139050622984)) (node (lf 93091568025196665124454420) (lf 6510338141) (lf 3342701) (lf 93091568025196665124454420))) (node (node (lf 647185) (lf 1564735) (lf 1153054011731837136) (lf 14362001425)) (node (lf 10537361557) (lf 1053962173398221003) (lf 17114587327) (lf 128655746220096)) (node (lf 7315234853) (lf 794697) (lf 3408169) (lf 7315234853)) (node (lf 101717107859607) (lf 15973531814) (lf 3449251) (lf 101717107859607))) (node (node (lf 1812111379) (lf 140200686117039) (lf 8389566549) (lf 117659019165736)) (node (lf 6510092321) (lf 14027448519) (lf 70926889525313) (lf 14227865684)) (node (lf 11879702695) (lf 1810525) (lf 3473719) (lf 11879702695)) (node (lf 3825639465) (lf 16040960235) (lf 3473791) (lf 3825639465)))) (node (node (node (lf 1597575) (lf 855787295844155546) (lf 9298240007368015970476) (lf 11274616839)) (node (lf 100615985488019) (lf 111063963566275) (lf 2089195) (lf 102266795671606)) (node (lf 1368103) (lf 51132995624981) (lf 3449251) (lf 16107044960)) (node (lf 3691421747) (lf 53332690034719) (lf 3178845) (lf 3691421747))) (node (node (lf 756683911430455428) (lf 106115557187765) (lf 16040943791) (lf 16644104312)) (node (lf 10404368998033204142098) (lf 1646665) (lf 141304224653533) (lf 119859250413626)) (node (lf 101716168319113) (lf 712789) (lf 3424537) (lf 101716168319113)) (node (lf 103366442524836) (lf 7181459523) (lf 3441009) (lf 103366442524836))) (node (node (lf 1433759) (lf 69823350956091) (lf 1153054011597390000) (lf 1187936)) (node (lf 14832345237) (lf 7315628109) (lf 70927023841393) (lf 139650862661696)) (node (lf 15906250925) (lf 52233044189259) (lf 3260715) (lf 15906250925)) (node (lf 104465886920854) (lf 66528037642281) (lf 3219847) (lf 104465886920854))) (node (node (lf 10403111059) (lf 140200551833775) (lf 8523817079) (lf 131952670539816)) (node (lf 11208532131) (lf 16040714443) (lf 70926084087873) (lf 138552693194836)) (node (lf 16040452267) (lf 68725718605901) (lf 3522875) (lf 16040452267)) (node (lf 66524816023593) (lf 68727060930667) (lf 12080021509) (lf 66524816023593)))) (node (node (node (lf 172037) (lf 35738222026781) (lf 62129856929839) (lf 13422362631)) (node (lf 819742003734659206) (lf 13758963909) (lf 1925307) (lf 117659958689846)) (node (lf 100617059377319) (lf 14765695124) (lf 3178765) (lf 131957099724906)) (node (lf 3959873587) (lf 69825364451415) (lf 3318163) (lf 3959873587))) (node (node (lf 630801) (lf 103916399665309) (lf 1974385) (lf 12215001142)) (node (lf 120407060603027) (lf 114362699792520) (lf 14093889002893308969054) (lf 136351925076026)) (node (lf 58827831877675) (lf 712777) (lf 3277083) (lf 58827831877675)) (node (lf 1499191) (lf 1933508) (lf 3359091) (lf 1499191))) (node (node (lf 139273) (lf 34638576148527) (lf 958515) (lf 16644186232)) (node (lf 6375596059) (lf 15906513101) (lf 70927023808609) (lf 13422559304)) (node (lf 3288719399) (lf 52232909905995) (lf 3375413) (lf 3288719399)) (node (lf 3825655861) (lf 59930565173291) (lf 3441021) (lf 3825655861))) (node (node (lf 46731190509587) (lf 96718788228421268288241712) (lf 8523800631) (lf 100067638165556)) (node (lf 1351717) (lf 62128917192777) (lf 141304358904001) (lf 128657222615126)) (node (lf 62125695688749) (lf 68725718556749) (lf 3375425) (lf 62125695688749)) (node (lf 136901614297257) (lf 68727060930605) (lf 12885991488) (lf 136901614297257)))) (node (node (node (lf 1351813) (lf 68723570860085) (lf 69826438324271) (lf 14362001415)) (node (lf 270357) (lf 1630279) (lf 68727329235005) (lf 131953610063926)) (node (lf 12282290339) (lf 122609976533143) (lf 3293453) (lf 139654083887216)) (node (lf 93089501971846011145191444) (lf 122610245099679) (lf 3359083) (lf 93089501971846011145191444))) (node (node (lf 1679533) (lf 139100905971885) (lf 111225898279995991730552880) (lf 13422362641)) (node (lf 1946378261) (lf 58829979639883) (lf 17249067247) (lf 116561118134336)) (node (lf 1053937981860438178) (lf 794709) (lf 3227941) (lf 1053937981860438178)) (node (lf 93696104730989123407855638) (lf 15839297700) (lf 3342709) (lf 93696104730989123407855638))) (node (node (lf 1187977) (lf 69823216705567) (lf 13651122103079349665842) (lf 100066832859176)) (node (lf 12819095703) (lf 1695823) (lf 70926889590897) (lf 138551887888456)) (node (lf 4228243499) (lf 12765570287955624935450) (lf 3522869) (lf 4228243499)) (node (lf 3825655849) (lf 13355938164705535475786) (lf 3359103) (lf 3825655849))) (node (node (lf 46732801187861) (lf 141300197728433) (lf 2097401) (lf 116560312827956)) (node (lf 10773096719422698307588) (lf 1080978823360118928) (lf 141303956250817) (lf 139652339056726)) (node (lf 62126769446957) (lf 121510733455517) (lf 3522881) (lf 62126769446957)) (node (lf 136902151184553) (lf 132507057873069) (lf 14362386518) (lf 136902151184553))))) (node (node (node (node (lf 9518817198302440767492) (lf 11584834534455803985946) (lf 16175177901) (lf 16107044869)) (node (lf 810733704834072708) (lf 97322144410151951708749891) (lf 2072811) (lf 136351522422836)) (node (lf 12148088997) (lf 6107586579) (lf 3219847) (lf 138553095848026)) (node (lf 132504104607913) (lf 53332690034775) (lf 3227987) (lf 132504104607913))) (node (node (lf 1368199) (lf 68723839311901) (lf 140203907735759) (lf 15704342535)) (node (lf 50031738740763) (lf 14430036163) (lf 14020088509751603462204) (lf 109963645616186)) (node (lf 89464347826477860678582280) (lf 6510272597) (lf 3260687) (lf 89464347826477860678582280)) (node (lf 93091568025198314593222676) (lf 53332690051153) (lf 3285391) (lf 93091568025198314593222676))) (node (node (lf 385055) (lf 35738356244535) (lf 1153054011731837104) (lf 14362484822)) (node (lf 14832345243) (lf 5436448843) (lf 1153061708313116862) (lf 131954281152576)) (node (lf 90673421238059478307651620) (lf 991329) (lf 3424553) (lf 90673421238059478307651620)) (node (lf 104465954168998) (lf 1622182) (lf 3473785) (lf 104465954168998))) (node (node (lf 5570256915) (lf 140200686117023) (lf 8389566517) (lf 119858042454056)) (node (lf 2617548835) (lf 14966989007) (lf 70926889394241) (lf 128657088397396)) (node (lf 12819243183) (lf 53332555817045) (lf 3359035) (lf 12819243183)) (node (lf 66524279119913) (lf 15906726059) (lf 3506559) (lf 66524279119913)))) (node (node (node (lf 1335443) (lf 1548349) (lf 1957999) (lf 12214255623)) (node (lf 118208171532435) (lf 46734412128323) (lf 2089179) (lf 105565330604086)) (node (lf 10846892702916925472774) (lf 6241820693) (lf 3482023) (lf 16643981408)) (node (lf 3959857203) (lf 69825498701911) (lf 3277149) (lf 3959857203))) (node (node (lf 900799099506311300) (lf 106115557187757) (lf 17114718415) (lf 11274616849)) (node (lf 87421711769747) (lf 114912455614601) (lf 1153060608667254972) (lf 12483035194)) (node (lf 828755251310133384) (lf 6510272585) (lf 3162395) (lf 828755251310133384)) (node (lf 103366442524820) (lf 7181459491) (lf 3457393) (lf 103366442524820))) (node (node (lf 1695903) (lf 35738356211743) (lf 974965) (lf 15704342545)) (node (lf 14832607389) (lf 13758980293) (lf 70927023841377) (lf 116561655005256)) (node (lf 12684992677) (lf 52233044189211) (lf 3309867) (lf 12684992677)) (node (lf 1515577) (lf 62129453998121) (lf 3375485) (lf 1515577))) (node (node (lf 84672462880915) (lf 140200551833759) (lf 8121147479) (lf 136350717116456)) (node (lf 11476967587) (lf 14966972615) (lf 141304359002361) (lf 139652204838996)) (node (lf 12819226791) (lf 68725987057749) (lf 3277119) (lf 12819226791)) (node (lf 106115288719541) (lf 62129722712109) (lf 12214255621) (lf 106115288719541)))) (node (node (node (lf 303109) (lf 68723839311931) (lf 69826572574799) (lf 13422878792)) (node (lf 963870386419851398) (lf 14295834821) (lf 1794235) (lf 119858981978166)) (node (lf 11745435815) (lf 14295793812) (lf 3195149) (lf 136355146301546)) (node (lf 3959840803) (lf 69825364451359) (lf 3490145) (lf 3959840803))) (node (node (lf 9887797121271134814212) (lf 139100906021037) (lf 111225898279995991999184976) (lf 12482723857)) (node (lf 102815008776339) (lf 114362699776136) (lf 14093889002893308969022) (lf 138550948364346)) (node (lf 58827831894059) (lf 991319) (lf 3522845) (lf 58827831894059)) (node (lf 34638307581975) (lf 1933476) (lf 3391859) (lf 34638307581975))) (node (node (lf 270353) (lf 34638576148511) (lf 974947) (lf 16912449553)) (node (lf 10671579287) (lf 14832738501) (lf 70927023743073) (lf 128656283091016)) (node (lf 4228259887) (lf 52232909840411) (lf 3391797) (lf 4228259887)) (node (lf 66524279136309) (lf 59930564976683) (lf 3473789) (lf 66524279136309))) (node (node (lf 46732801122323) (lf 96718788228421268288241696) (lf 7986667575) (lf 102266661453876)) (node (lf 29139809902627) (lf 101553310987325458780586000) (lf 141304224751857) (lf 131955757547606)) (node (lf 62126769446959) (lf 68725718556701) (lf 3408193) (lf 62126769446959)) (node (lf 106115288703145) (lf 13429734148749316948012) (lf 13422862408) (lf 106115288703145)))) (node (node (node (lf 1613957) (lf 68723570860077) (lf 16175194347) (lf 14362402902)) (node (lf 466965) (lf 13490512067) (lf 14020102025498824900700) (lf 136351656640566)) (node (lf 12282355879) (lf 14899929286) (lf 3326221) (lf 138555109113976)) (node (lf 93091568025198314593337380) (lf 140202699579599) (lf 3391851) (lf 93091568025198314593337380))) (node (node (lf 918828892453732484) (lf 139100905971869) (lf 111225898279994892218925104) (lf 13422960712)) (node (lf 6241361947) (lf 58829979607107) (lf 17249067231) (lf 117660629778496)) (node (lf 1417261) (lf 696393) (lf 3162407) (lf 1417261)) (node (lf 93696104703966975552176150) (lf 16040648871) (lf 3252619) (lf 93696104703966975552176150))) (node (node (lf 1450129) (lf 96111964126363120197550110) (lf 8389599349) (lf 105564391079976)) (node (lf 14966579351) (lf 5436465227) (lf 70926889590881) (lf 139651399532616)) (node (lf 7449468971) (lf 12765561280206010400794) (lf 3359031) (lf 7449468971)) (node (lf 35737953542185) (lf 13355938164705535475754) (lf 3383707) (lf 35737953542185))) (node (node (lf 99516339626131) (lf 9445602264933595545776) (lf 17181909176) (lf 117659824472116)) (node (lf 11342749859) (lf 5839167571) (lf 1157564759124345024) (lf 14630518874)) (node (lf 62126769446953) (lf 139103053717709) (lf 3547567) (lf 62126769446953)) (node (lf 864792845495992488) (lf 16980484331) (lf 14630469637) (lf 864792845495992488))))))
set_option maxRecDepth 524288 in
private def p1866919 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x161a2b9c5f10b0115b6301857e80a7182c2b940238bee15b200cc019004500b600c802c805f0064017400d801a014a005c00b00a5002600480528027187c00945878c36004a2c0c611002515fe31280128ae718b4009456d8c2e004a025c04b002500a60148012804f009c00940238046004a012c025002500de2b980368093165402443b18b4e0ec228dc5a70a3514262d38508861316fc18440078b7e001a29ec5bf0a79152e2e6854a8a7f172c29f445d8b8a11722b4c5d30b6d15462e9858a8a73174c2b4451f8bbe147a29bc5df0b11030e2bf80c28a5315fc2b642878b620a1a0a3c5b1028d03ae2d880ea88d716ec23545278b7a11aa22ec5b908b9147e2da845c8763166c1d843098b0e0c22143c581050d051e2a8814681d714e407540c38a6e030a024c5290091146e2938048806f147c01b45198a3200da284c51b006d001e28480068e8f00343d1451380521faa03cc46700f108ae233822a85fb11cc3db42fb88da1d3a17cc4670f9106062338750821f01640c040fd802e03f2010c021021d0446010811085ef016c17b422d80b60be20fbc1f70459018603087e8855713a4289429b80520aaa0c4c06105f5021e03082fc8037006c043405f80be0622016c023005900be011802e831700a43a34095804a025204bc025012d04860138120803f007c14d410b80be062a00ec01d0215206e07281e104ed206615483c8902f177425b481585e60b9c2254813888e0ba42264811821a203e0dd87bf096d203624886ee8b4316c42d041579006055a2cfc767096915661d284b48a4717142ac4521872a1b8a28bc5d30b3d08a6115841b0092148c2e6851704520fcc1f8803687fb0d1c37543fb87f60ff401f43738a420122115c3730456128a114c4a1093e08ac1148371006d202e1c984b880f301e411581a090130d24367451d806e165428e480787da1282402c3690dc5200e0fe848290031ee43cb87ce82af055c37545058a0a001a0abc3470dc905560ab815503751ffe03881a08ffb0da424f430386061b8a116c10704591fee21c84a10ff317442d547f787d610fa3c7c4070f1d1fd608c81c68fe7093434747f18fe211d423b86fc8fe31a5423986a288df11bc23886948fdf04740e6477f81ba1dfa3f6c6690e1a1c4c357817f049a09d23f5c2ab05ca0bc4224437f87020dfc01f412d825a0ada3cfc48f092e1ae23a5c79f0e951fa616a82fa8fcf139c3e947e5832a091c0dd45b78b6e11723f1c4f108f91e0601387808fc3006c00f83168fbf063c0c6868c8a43172c29047dd831e067a296c5c50a591f6e27e847c8c7f0d1431f47d98ac606f23ebc1cf09051f56086876a8fa7088c23384a28b5f16c42d747d1820e0eea2ccc24d096d149629280488b2f16642cb47cf87da127a3e6c29307691f2e1f583b68f93087425145dd8bba177c2d4452b8a5618fa3e3c79709451d663cb84b480bb018402e87588f8b06340cf47c389de11f23e0c4f708f914ae030805d0a551efe2f185638b8a158a3dec17f024d1eee0bf84388f73104425a476f83f611fa2bec24d0edd1446288857c8f6f0e3c25a47b5832a06f23d9c1f103591ec617a84368a0b1734282473d8e7a01223d7c18d03791cde03c81a08a2b084413b41e383c6063c10887368a07145401b45018a0614023d6c07b03411eae09a813906b60d6405280a9057e0aec39d47a989b2093425d47a785aa0b441da47a5884a046c1e1479985521e62058c0b106c51e8e15387a307820c9421284230126014a3d1c011054e0f041e3842502411e8600e879f803e0eea2cec48509121c841c587048a27138c26b871f090a1c821aac4a70b9e144c2ce85b507ba0d5422e479d85420f023cdc42107811e6621183c08f2f1d9c2e7479588ea094425c456f82fe04a212fc04904be149c2d3856e8f27041c1db452b85460ad2116c22d0359142e024850b0a551e4610e82048f1f101401f45478b8a151a3c6c1f109051e2e39684a28f130a5c1da472d8e5a15623c3c11907851e161c7847309711e0e15183c08f0305bc029477f81c20c8239cc5770aaf174c2ab45438e72150a2e1c2970775157e2af85df0ae9143628685c28a5f172c297477d852e0c4a171c4b905c612da3bdc049015a148c298c5cd0a6107260f881c88a93085c251450f8a1e15223bcc1fd08fd17462e985d08eef1d9c2aa47758232072a3b9c1f908fd1dc639c85548edf0e2c25c476d83de07220d3c1a70a911dae20783c28abb14442ae476983f6120a3b3c5df0bb91d962e185c50b591d8e1b484a2834f16c42e3419d833a11540d347618406159e28985668ebf13e43aec1f309011d6e15183228eb30a5c15b475783f21d5627e847e8ea70a8c1e3454d8b4e15323a8c18f043a067a3a7c4cb08f51d361dd83b705b2101c01f474b87760edc16c829a8e8f0bc43a347498bbe16723a3c17300a51d16233822309a212823a1c07b0d051cc639880068e8303d41de473f811606f239ec5230a0f00dc28385168a031404003473b800e00dc28085cb0a291ce62ef855e866f0cdc379440b881600fa39bc463033d1cd623a8259096d1cce151831e8e63012428285cd0a451cbe29180488e5b14342ea472b86821b92394c119078d1c9e1dd8725852e1b52198c7250e4e1b8419886e48e4f0cec19586f28e4b1bac37c83270e1d) (q (ReplayFast.packedGroup 6 0x103c3c186ce80ef096c12e818f043a0dbc17c833b0baa173c38286090c56194c29185370ece0e2c18087dd034212d41ac845d01ee01dc17082850e610006000867303ca0c3a29ec2f90a5f0d9418a430f861e0004389818f1042087429785d50a46068403886ef062e0a5c2dc452f85f21bbc1b2851f8efa16e21d8c0d3108908ae377818f043a08ac2ea8523034201c41a187a3062d08ae37782f906ca0d0c3be86de80030c3c1a58821000219a411581e5017f192c3008623031e087403385d50b9e148c2b387670342081425b84b905c602f4032852901aa1dea033c18f043a0be425082cd0ec2019c05f80c1040a0de60d085230ad508ae0f2824d0d86096434c825d000a1d74387406786f214242c740058dca063c10e80050baa148c28681a105f601c41e88725062d0016372821d0c9618040c782f909420d9442b856b000a03040d0855d0b920bec1e8877d0da90016166818f043a0de42c685910b1e14bc01b80fb02860fcc2aa8209015a000c00280670762147a000c30f0696208444480010456073c1ecc1e9090219ba115c5eb0c5e063c10e822b07b212e42f185e10a46174429c87dd05f2080c0a080e906e214ce29e8518808f011c09d43d984561834317818f043a0e4c1c885a3074900060f2800080a7002c0294001845611f40004309831e087417c8365074a216425c422b831e087411540018696063c10e88610baa173c29185670ece068c3ee80fb034208141018785096e12e407b806502be0e4c05685330a6a153409d83d908ba0c240008885083921860c7821d074a12e444085e2874b0e9417c422b845617542e785230ace2182446c75d0d792136115872d00f110761c88393031e087420e85a38baa173c29185670ece06841028203096e01cc426441d87220e4c0c7821d05f212841b887610a0e147439785a3083a12dc2f185e10a4614e44228204883b107420c83f68ec3063c3b0488984b20934444865d0cbe0d1c445c75d0cdd2226410830f03ca11f443a42b984b609740c7821d072212cc292872f000e141c42e82b907e20eb41ee488783e6120a442c3470ca521d610e818f10ea1754440c523034201c41a3888091070a5c1dc48818dd621fe18b82970b6921f618a86ea90eb0be41b283470b6a1df43754845831e03ec0d0850900ca14d4056430f90420c3c38988770ce50c3e4108845067a19a443a81e5031e087443e84b90bc6178429185d103420c3c17c487d831e087406a82050ad621e629187ac90eb19a41a5887903ca192c300818f043a14a443a84b68a53063c10e815f040615ac29485230bb61f74250887b81ea1f2a43cc6690c961804311834b03ca063c10e837705c621d62f185e10a46174429c807d01f60be4102837510ea14bc2814377831e087428d83730a6a21e417c84a106ea0ddc281876181f6050c3b0855490f3063c2ea85cf0a46159c1028875831e01f40d08077015921164108259049a211419e86990eba1b0a422c875108a19a243ac87510ef0794432c36f05f21754291818f043a1eb2410c82110ca1224388487586821c3a439c70d08221c2a438c3c1054e1d2a437c5610bc206f441f84b890cf0844433486d8d9a091c351486b823a0aa4431486980aa016409442198d8a104436340fb843203ec3ee486780f6206c39c81a080fb063c10d807d034114f629e80fc90cb208423e885f8912217a431c00d0012009a430c1a1017a0812146c2a70519217e1a3871e90bb14c42a5813b04120194056485b87f20eda42cc5e310af148c42ac1a100e20c52429c5e90a222146126884f8422206a426c15f0ef51cae395870e9097107c1e04849867a1bb2423c33d0dd5211619d866e90870cf43314841842212e42f48511103520fe1c2808906410c1e1838006907b121c362483b85ea104421b48398e6616d20f1c3b703c61b0a41bc3430da520d61d683050ad120be10881a083c703d40f1482188fa20bc4104833868619ea418c0f5076d20be2da882d8e661d6c3c182f301be0e8a415c3bb076a054400e48298f4e0622413c17f0b0d209635d81f30d21208e38a82f50dad068e00a801703450ca641186e506521b52411c327065e1b3a410c47d0b61207e28885e8903b0ccc33f47f382fe077c13a47eb84b206f23f4c5e109691f26178829a8f470a5c36f428d85260a323a8c25d04b61cf23a7c0a90e751c2629b87490f560f7a356c6ef08e61b82316c681070e19fa312c6250c5a1bfc1ca86f28c5b0e2c1c786f08c4b1c4c37e83870e1116762ce870e8c3f06540dd45cd8bbe173230dc70f06d21c1230bc39f07420032173c2e705de0ad2308c247042e09d2305c16d02e203ca301c11b079117f60148025064517ee07283aa8bef1c2c1b487008be3093412c868e8bbf12e42df87f28ba716fc34e87b90d35173635287950d19172e34c85c5868a1a422dfc47504b212e22dec6af068a1a9a2ddc7130b730d1436f45b58b6a16de1a483470da916d638783450db516c619b858a8b2b07ac0ed865c866f0d1c19b45818b02165424f45a78b360e0c189459b862e033418945958942087434183690d01162e38783330df105260148027079103be07781488b03160424f4589848e076413a458781ca07ac13d4149829200722c0c6af06d21ab217ec4cf05f90bee22f82fa802717f4009457f8bf6) (ReplayFast.packedGroup 6 0x79412d818f109a08742f185e10a46174429c813b0452060407d82f90942081410186e901ee0dc41f6851d108a153c023417b843a063c126817b0d7a0ae61b782f90baa148c114c1e50f5905ee27e8229043a063c0f2825b02f618641b7845c84bb1cb40d0425b867a19020bdc18f03ca21341c5821d02f60be42ea85d70b9e148c2d08567027606040d080fb057105ee0c781e5109a12cc1c8837106de0e9c2fc817b0dd108a612c821d031e079411485d50a46068403d88870d2508a60c781e5109a096c10e82f909420dc41b783690bf2190430c86e907da0fd43a8851d082e153c25a85e30bc2148c29c81810762174a039c1e30936000403984ff04520e141c5838f04ba0794184818f03ca21341c5821d0baa176c291851102760f6431c86130839097612685f50c761b0435f831f003607941b2837d05f21754291818101ea1d32114c1e5061e063c0f2821d049a08a4360836905f2175429181a100e20d1419886ba84530794126863b0bea08740c782290342060403880f5062a0df43a642298aaa167c12686130c7217cc12d825d0aba176c11484930d8901ce00281e3000214bc039838b0c9218842ff818f03ca213420e8259110e1a5a09dc015002e0692039c393071613f410e818f03ca21342c0855b074a17542e785230ace06840c080fb040a080c03980f7015a14d42a68767096e1064208813a8ab717bc241417b8c1a1d4441e817b07ea156c2d7843a8c1f006c18f45ef84b2063c0f2884d071e0e2c1c2821d03e61f8430785ef0c6618d434a831f00360d941bd837d05f200fc2ea85d70b9e04fc29185a10ace06840c082b980e603dc15c401b86420c54034801a8b03063c0f2884d071618a43038651083a0964443869c8a5f078c002852f03ca1604241472b86d20be22c0c271040207cc39585e30bc2148c2e8818110f61602395c5bf0d2e0da417c85d50a4606041a280f50b862092392c4930c9d174e10480f7027514be0f1821d031e07942e985e30bc2148c2e881a105f201c429745d3800a000427e88870926174a2dbc1e10e49078e0f186710b6e0e2c24486668b6f078c00080050ce213e4423865e83c7001400081e31092063c27c84f7091216dc395824d0422077c0bf82750af215dc2ba85230a721d9c0d087dd01f6081425c84b705c602f407b80d50716106420886210c922174397472b867a1af22dbc18f0dd21c0c31486070ca21b1c416838b06020d9c12682110bc214e42a882030f56121c38a41e38b6e1cac383838b03c61b2c423c24d1081078e2db872b0e0e001400088470bc60ff42b181e5031e078c12c81bd0112022c3ad86fa908f0e2c2df81e2907b079410d80fb0a0d20e612687f384221fca416c7030afa1b1a3d1c24d09711cae000800509ee13e439585e90a22214431d802d0bd21444428865505ab0a5c15b83b505660b543bdc2e5010d1cae0f284f709f21cac0c784b9096e0b8c1c583930c4219243608703042221443bd84190af2146c29185350436068403980ac8e5713dc27c824d0d821b1c1c587b9107916de00285b709121cac2f188530ac61b2c0c781e5110e1a840de808901161bec3ad83fc8e571e1437d84b9070a1ccc1fe4655868a1aea2dbc001000a093412c84890d96078e0f1848287fb0d1436e401b862a0c4c3f5801b05120d8c01d849305d60b0a0f1c1f309f21a82002c0050cde078c0f283fc8b1b0fe41da43fd8e1e211c2db870e800b078c1fe866903ce1634395830b03ce0d2c05f825d00090ff60f4833b07fa078c2dbc30b10e9078e00087a30bc6148c28685b70e2219a438781e708f60f34386840309f6078a2dbc85f0b6e1952410c403076d195632a802d0b6216d43ad873301be0b9c1d145b790be0cdc41685b68f471e8c3888821070a122441c86249043000425c824d0d8613ec38687b9090e1c2a3d1c7a3068e1c7c00084b9049a1b2427d87190f72121c38b480581b601ba3f5c0c500d6006a3d1c3470b3a1c7a3bdc18f0422206c3b0c2050e6f14e42bb47318e4e1caa2a5c54b02751c9e19e83fc8437063c10d87368e4b063c433400188fa00020a1c21f0942050c101460d84ba096c39745eb832a1faa2e4c24d07b1000600085918d0e0d1c34143d9842e039413b422b8c3e19d2000c821000219cc0f2867307b21c4c115847d0e410f6643b8712800300040e7859107b1168e2e882f88b230794000407786de2012000c001104201dc3348667050a0964126865d0cbe222c1a3866880ef000441080770b4611f437f818f043a1c3c2e482f90b2215542b385ea8b9317542e7850d0ece0bec25b84b907a2103c2e486248bd71d9c102834f097117263c186d48b47096412686990d861d742c6c6ff04021c3c2c685a30aba176c2e4858105f60fac1e887890da9168e10e870f0dfe16343ee80f50b22175428682fb07a21c9a2c8c21d0fba03d42c7c2010f9616022c6c18f043a1b941b5845d85f221e42ea4077800201dc410430f897217842e8830880ef11f403b818f043a0c3c1b482f90baa148c0d0807110fd0cc614b8316861f0d1c3824077831e087403b82850bfe188432486e306de0be42e785670ece080c25b84b905c6057c1c98376850b0da41c582f90f2e12e203bc259049a01dc432888d0d2501de03b86e30dd60da41c582f90b9e1d9c25a83430662))) (q (q (ReplayFast.packedGroup 6 0x17420b43fb80ba0fea3a3c05d0e8d102e02e840a805b0174016402f80ba00ba0c5c05d031500fe02e803e8f03108c15083c486f701741be837b007d1d660a881b280a7017400680528ea301741bf840c8a7b0174083879307760b6429e474d82fe049c2a385790a551cfe22a844f04a206f239bc467000908ce02e82328a83119426785408d031fe421b46478c8e0f62339c67309ba137c38646738e1e138c38c417182e20482333c05d052e1df41da83bb0b360b6c0a8803e8cbb07f43aa428b85d60a2c160464d81220732305c0ff0c1514fe29f853a8097023c0254647874a1522321c49f08ea1d6231fc11f078518ee33b81950ce918d633c86750cee18a60ed824707b1188602e80090611184e03b86e506d61bfa308c171083918360498320883b017420e4285899e0a12002c19b000915760ed855c818b0174062803e800b12c4002455d88e615720afc4db02bd172627385c887b3139c1ec45b788d216da2fec78310e114ae272852a86e711d41b941e3880a078a2fac4db10a117ce212851e81af13443e9406d80da035a2f7c79d02930174004800d001605222e9c1190cdd169602e8780883b002c20e45a388ce088c0e887c48b3f13cc3b94129805607ac094458f879e20ea295c2170695017602e852b0c851626233821d0941161e12881ba80bb193402e863e8b03091c3da457388420f0a2a0c36f093d04462a081108adf136c1c5879482fb119c111818d034105de0bb817c8a570cb4295456d879e00ac0f5856e8a57191c19f852a8abb094439f455b874a09da2aac1ef035d153e27286108a9b091c0ca85890a971cdc101453d836206b4065853c846708cc11a803e8a7b054c01f452f83f600b2183c2db019e00fa182c305060d14a618c83b30365147e08b83c28a3b13cc3bc45158c6a002c004800d0ae512ce1e183c1053e047401443f7806e16941fb41bb831a07440dd417d82fa1cf2127c7a1049d0c263d0830880e71e84039445d8f4221aa20ec7a110c5012e3d0804a804b1e8401240278f42009a20cc7a10bf900a63d0802886ff1e841bf44178f421e3a1fdc7a107f5102e3d0874c807f1e8401f41498f420522204c0850629096e12d8180872b0e543dc43f5812607321d8c4f908fd0e9e25083a58ba215da1c9c0890fb10e460e882470a290de620884b686ef119c12e84a086eb13e423e437384a206ea1b8c41f0f050d3e1e083c7084a04821a5c17f0b110cee23b873e849f08f411f803e82c306f40b0824f06e50cc6326800b001215b206bc0d7012905860de8161037d0c3e27e875c8613002c006802485f30cfc36d422b883e0f0a114c349066a1be20f1c299076905ee180835a813f027c0d240d58ba214f203ec1e10f5901ce204840a808f0f3423d40018002011c345865b0d0601f403980d509fa19e40f1838507160e3c340867f045215240bd85da84530d941b7860f0cf9078e27e8679049a1a0c32d84b90bd205ee288815f83d6172206ac0470d161a0c0af80470d161a0c03e80730002126c27f83450cf6035425c85e30ac6221c33a81950906073c0bd81bd021a022c3a9867e82f7073c0f9822a81ab0964443867480fb011c345868300021a2403e84f909ee1a1406a815f870a0e3c33f873302770d1433d40d58cb619e40bf824d0d0612e4068c5e90a2202fe0f580e504f101f602386890d061a1c03e833b0cf901f602386870d060004419877d095a1e22039c591008f0014339804703ca1c4c039855d0bb60be41b2836f0a3e1bba039c673043a063c05f818101ea170c2dd4047800a000439180470e2619cc27c86cd09ee1c740bf821100e619cc27c86cd03be08440c781a100e201f405fc2290ddd01f618b82970b7501ce2ab85770b0d019e1d68006808f0014390801b868e1c4a002c001000a006c31186010c9619a4023871100e613f4361824d03be019c372807d09720b8c25b852901a90276418818080fb077c10e818f0bc617842f485230ba214e4288807d05f2081413b836b06ea0344422406783be093410e818f0616019c05f817b05f217542ed85230a22068404e827680cf0c2c0ef824d0c96180425c85e30bc2148c2e8818100ce03d41a5858e80e7006c0008005008e1c44334864b0c02188c27f870d027601cc372815f09720b8c25b841901ab08740c781e5045215542ae85670bb6081417c80d506d60dda0afc6e5043a17842e882f909420dac1f686ff09261c2a039c1e502be0c2c10e818f017e0d2c312817b05f21744437807282f7063c1b2834f062a0814038837882bf087425c85e30bc2148c2e884a107d60edc07a81e5030104ee00280010036011c27f825900e7221c34c40478cd2192c311818f040213e427b86c30e1a093410881df0fda15e42bb85750a4614e43b380fb0fba081410184b905c612dc07b80d502be1cbc208854a8037011c421804703c600140008073050a199c09d866d09fa197c0bd84b90f0a0e14332831f03c20f6400d857706ca168a0bdc4fd10a6197a09dc2850cce05ec25b841102750ae62e8856082f7199c10e85e10ba212841f6813b892619aa039c047000a093432f8259110e1972023c1e3000a0004039817b008e13f410e818f05721af409d8840808f0a1410e818f008e12e415c813a84b71cb417c413b83ca096c0c7884d050a17e430c841c808f) (ReplayFast.packedGroup 6 0xf1a452c4110dcd21ce43987128c9f09444074627878e18441e042ed89fe11f2175c2ed05d60f02302c3c305e20f1a0c1c011105505461dd8151076904c630286270c9e1cf208ac183022a04c2310c0930c410b461a2833d0d9d0ad615a82b305a2021a3c2c1bd08ba1e1203ec6af0dca1b0c341821100f920b635e81db0d250e7620e810a87370e6c1ce800b10591ebe0e887ae913b04141dc4877820a0eda437c1690261097612e84a2908b09ac41cc08d039100e601d80390819111e01c8109081501862258061088d008e004800d0016008a37ec89d0df90bf642282fc89cb139443b482d873a20b23efc4d910711f26218863e86bf0c041af415380ba054a3dbc47510dd0bf625882fc825f139c097474d899e1f220ecc1d90e991d463f087de8b1f135c2c7407d88d201f2023c01b008d14fe0c787b682a7054c29f45eb85b61d4222ec4750bd5047e08f845c88f7006c23d45f1840217c202ec15300b9228e02b805904f5228636a86bb0bea19ea44fc44d1026062244ec6bf09b61bca44dc6e5099e1bba2e4c549074a172244cc33d0e2511fe279847e8abf217c34986bd03b61b9437086bd0d260f642af833b832a076c19d48978d7a217c34981db07b1225640f85f491271bbc37284db0d7916de35b86ed0e461c44365868910ae16da340c681093d211e37284e30dd11d2635084df0d3116a63a485a880a7099413380528b070bb4161433b848e0cea250c84709410cc60068330845b1abc0c7868281c7160c397822d01c60eaa448c05700b209e2404c34110111d062ab85d10b1206041f58740911f08740c7820290ff21fc390488d84d609a400540538012014a2f8c5f110d9222e19686f289ab134c26a488983f206b2442c2f30865220642287230e26139c366487f8d3e094436448798d360944362406780ce149243bc223100d1fe634984650d411ae639184650ddd0ce623787f886530ca436883390dc119de25188470d7219dc06b86a490eb128c42386af0cee1f9c3524863908e218c33b487187da10e2436c86d0d7121ae35b86af06de1aa23c2c2510d4911c6238872085fb1e142cc86b705fa1aba433c195041102b606980ac90cb198c41386bc90c7088c35248618d8e091c34e485f90be1a4a034c0690049217e12386bc90bb162434148598d4a094434647df8f4200023dbc21d04111e1636686bf0f6e1b0a31dc7df0c751ac637a870b0d621e1242bc6b7049a1b2a358c6b1049a1b12429c6b70e221b2c427868890a318d434144eb90a21c4438f84eb0d95214642886c909ce1c3a428c4df09c21b0a17ec2fd0d551c7638e88510e1a1364361485189ae136c363471d8e261c7427686cc819b033406781b2909b1ba437284ed0d79211e10e82170cf12116422871109b61b2a422c4d1099e1b0a3ecc6b50e2e1c7c38c87d90d0d210e42186ed08d21a22421c46708ca19f2420c01b0f8a1c82073c0e70e461c7c269871a907b1ad4343818f040920ee03f806e9067063c1088204905b0e6c006800908311f263e487a290330a2414d446f88de1b1c273870c86730ce437944d589aa1c32274c71d0e2613a439040e781ce1c8426687188ff31c6c36584ed0e211fb626187230e36135c38840e78996039a3f0c7e108be119c34347e18e3e118c34447d987da16223e4c81f02bd1f1600d84750d3d036607080d906c51e862b887210f421c8a3c8c18f0f211e8626f87128ae31e842b8871e8f43132c26a87108ae3133c38745158e3a1bdc1c7870c8987130c38e84cf0e19130e26684e30e2511c637c838f0e1d11be27284e30d850e861d0832d08db0ccc37243a18de60cf4370437d86fa0c5212bc25504ae1cba1a1c1870261006e00d847106850e7e0cc800686870d0c237846d0d460e7c39984c2873f0e7c1d08514864b023c1924261809215c4130434388da11c400d86a308621a64237878306851d3e052874e86870d0c348416f82de0482262c3a10989180e399875b07420e7c31044c5873e1072261c3490d21073617783c082b7056c0e686170f410f261d0839f098a130c0a4811f039a0f2418e86028f6b11041db47ad82321d4a0adc09302b50f2630681cd0c9a056c1e480248c1b09bc1fa43c9854e0f22073c4dd0e39006e23680e7003510ae216842b0c4105362258445029a017a073c0e7066e0e8430646178742024c1df83248b63105c22444f5884213d42634309854e0aa4004802884db0474005842f1031039e23c80e70b61004e00680090016004a073c3090f5a09b430b87b5031610bc07387c48c2f1eb4136839f0c2e1f161a383308f6b0c9415481488f5b0c240e687ad08f2047c20e839f0b611eb618481cd08f216c43d0c11f08ba0c92097c21707b215dc2e88762821704c4097814b02150c260ad83c3066e024408f830908ba0e7c18f479d838a0f0a172c2e50535056e21784310c41039e30b83248043039c0ad814100410d7e1b5835e8a7f0c5418980cb05b200fa010c0210a7e03f23c7c1f509051cae273872a8473082c10381970332088410f873a817f13b40bf80be84630f0c3e483c6845f08c4117803e846f08e411b803e860f0aec39e405d80ba0c1a297c05d0a5d093e02e824e86130174184407380ba01ca22ec05d08b9002e02e800a80130174004400d80ba003230bc05d0c2d0dfe02e837e882f)) (q (ReplayFast.packedGroup 6 0x34c0ae825e864b1b3424686c48217042c026839c85830c8c160831e863b1be419a86da86071cc417fc6670b69017618a805d0bd50bf61db83b502120a6401f40df86460c7c06f81690c4d0be640482f90dd50b9e1c586e4856b0f0c30284328457046411542a18dd60dac382426f884a108c00441ef89e61d720e5c78707861f240e5865f04c61db40f7847f0ba60f2c259808d0bdd072e1e087c9079e0f340e586db0d9212cc2f782a100a602343b641cb83e211fc35d84b30bde09bc41c418b8dee0ccc3864163870a1cca014c6cd091e1b02011c78705720464394818b01ba072a00cc4b502c612e2009c2f509c60da4340400d8546002e39982e70569002600c8023001a002c0048419066a004a00cc2fd00160034004802900320a5c15942fd80160034004857f05fa0cb400942fd85fa0cfc01142fd883a1d4a05cc0b905da05360a6848281731da423e84ff090602e40ff42c3862e0b5c18a40b98d4219740fd86cb0d1202e423e87e30e22132439183fd08ea1d6c3998089070a173205cc0b90e21053601d87db03fd02e619986fa80c3148c030803b05d90186421886b110216dc1b780b9105a19f42bb85d1094100f6030803d02990b0618e80df0c4d05c61e08171078d0ae639482a7023218143c3864d004e1fbc3058620853719242478658846b0e3c1c386a3091e1a5a0e4c315062e0a641c141c187820a9c3c185fd01da04ac455403d831200f402f41ab826e080a0b2c2151169046e361869906761aba05cc36f112d023e14d82e500a2023a058c0b105fe1b8204bc86d0be2216201dc03b08f9023e211814c807700ec08183b708160334220808f081217f2047c0cd08120e8201dc78d007602e4153803b012e023c19440b98782183c1a740b185fe0c0a04bc291053e1f441a7408f8076111c0f182930b3600fa01dc47d09e213dc264808f004e1da42238757012e013c02680b9007602bc0e4808901ba037c04681210fe20f0c1e3840f083e11042c1829b027a1e2411a88b30932110c24180b1039e0d9419285b105fa178c2b1845d0eb102e604b804d009e13c427b808f004e1da42238417007e0ed414a82cf0536212c1e38121108a02e424c4097811e009c3b484470eae036408d8097082e00fc1da82951032144c028805e82370f0c3028425001103661e084230c4d025e013807f007613c427b808f0ed20efc24181f10242025c028816d00de02cc05a82c109320fe41f4408f804e1e640d5808f0c4e00242d28611054605940b688af07d6100c20b83f9080a0b0c03084c909e201fc1518611023e04343ab8483039e0364044806d063a08d424c837d02360d9419285b103821b2c36186a50d7a117415c8540838311d412881c10ac2174432386af0d52150435b46478b920b4438845c9842e12922d8c7230d9a1e7c38986b910da191a192c6990d1e1a8c35087f90b921a3211ac235041903660378321016a0e8a047c7990ed2111c3ab804d011e017c06c81c90f0620a42d841ab804e0f0c1e384250612023c0e4841703550726057883a835706ac24140d9811e0efc090832501c2072205cc08d0172072403780d900fe0b5c01f460f8ede11043c9444388fa1e3434c84830de6022c3f1871303f21b0c12887f1039e13242078441088612dc2f18563038204341da83c70512144c14b83a083570edc3cc81030356009c307862700120a8c2128165115d183e0478805064117363ca82510f8e178a274c63b09d20e1419080890b9a19dc1b283150c1e01c438387850d320e2c34b47078f5e1dc442845cd8baa21dc2ed44e98b9a01c418a836510ea13a42ed84750a221c1a2e6c63b0b9a15e43c285230cea1a3c417868c8b9b1c1c23a85cd0bc6148c428885710a5214631d88510342088c10e86a48f0b15d43b385790ac611d42e6883f0f0921de2b185110f5f1ebc23a8706909f11f44278299052621dc18a889d020a03fc01f80810831227625483b690ef0dfc2568876909f11f4189837f095a2272383c7070d311ebe31d86f10f0a1c1e33a868f0bea1a32378c6830d861a6412887ae89ab207c427436781da08c21b1c6130e0e1c441b386ec82930b4419f86d482370d8c05880b50292046c01342c385d60b0a158c29f05220ac2155c4d50e320aac38742ff86020bfc37848c7852e166a462c4c908f91e5e3e0871c89d317343cb867689ab135427448c380720eda460c6ed0d521a4c3748663117f085c29583a5094922f612381d1037122ee42f87f281e303c409047f38dca1af4427867c8a9708440c78249026e152c3f943cb87960f3433048b98d5e1a6412386c2916f102c082803e916b084c28348b38d52157c37648b183fe120a3acc3270d55017602e8758815b02b410448af90521122250c4a10b5321ec0c0410182020eda21bc2f507ba16a421b486f86120f021a5c6bb0d220d2c33047e58d321f94361485d90ba1aba08bc11707890e761ce861110dd147e31d85d50bb6148c28888510446067a12ec46704b910b6216851e915b0a6c31348ab8e9620ac00e803d003d219637288650dd11f1e2b187ae8f4b1e9400542ef8f8e12d20b4c2ef05e60f020b2c16902ca0f0a0b6c16b02da0f0a452c8a50dd122a636c84110dad169631385a503160f0a0b9c1730865009e0138029078d1de627c87788c9f076c32748a7822e) (ReplayFast.packedGroup 6 0x1e4c013805c81c310cc02680d3032a080434387d909120384079c3a30641038604481d50379036e38c86db079e19bc3c3817b05720bc40b9404f879e19bc07984930e0a121c38f842d009e0c8c19082a70612036c070870f00de0574013869f04961a1a027c04f085621ba027c04f0582012a079c0ff02260edc1f380f2804b0094057c0af00dd034e0b180d30452199c36d417b879e174c1e3416381a61ad40b1817b0e32199c36d83cf03ed05ee38c86b509161c7c2488721092a1c5c24b870502f61b6c043870e83ef1254248866f0ba60ae413482b4810f0fb4208838b00261ec4227808682f7199c069416381a6199c36d86b509221c843e2869f0e32122c38f84950e2e0fb420884970e0a058c25b85e10bca179c2e885af0b2e1c3c30d838b05ea05ec252843b075609cc36441638db61ad424887210f8a1a7c24b8705092a1c5c245871910fe058c3dc85e50b5e1c3c0bdc71f07da10442c7833b0cde07dc3f04163892e1c1424881630e41034e35a84970e0a125438b84910e42122c38f8719003e0a843e785cf0ece034c3dc816387161c3a0aec3cf057219ba069c6b5092a1c5c24b870509221c84245871f0542007c3e785cf0ece0e5437c80d3070a1ccc17c40d38d6a125c38284950e2e1244390841109161c7c1f682a1003e1f3c2eb85a108ae0f7415e82bb07be210423a81630b9e1d9c1ca86f90a6e16bc375862b0ca605ec25d80d304be09140ae82b90a1619bc2c283cf02fe10ec39382f682c70be435a84950e2e125c38284910e42122c38f82a1003e1f3c2e78767072a1be40b186b5092a1c5c24b870509221c84245871f0542007c3e785cf0ece0e5437c85370bae16842d786eb06020fb4208862b0ca605ec1ac87b90c860af422b884107be1eb412f87bb0cdd110e2b68425868a19a2211c1b50f090bce23a82f2840f12c4103441d8216147a183c467060d01fe26d807e883311d4407407d845a01f2125c47504950e5623983948813136c2be40b7831e22f2041c46709c9009e0418026816702cc01340af815e009a04ac0b7004d0246048802680d701ac013400f801e02521f7c3450d050a46148867487971ec43dd86ba825f091c09741dd8b2a197c0ee868e878b1c6c38686b30d8e2184097870286970d2c35343bf803e1bb437186a90d7a04bc3724081804e020418a40b5816a009a1cfc31b070e1454247870286770da419d4379814e1cf2183c78b033d0b0615382c085e70a8c23e8783078e1324207881085cf0b9c36c83450e190b9e33382e685d300b400642e78dd20cf438642b186661bda14fc84f08fa120c0fe84fe852b09bc1e2410b821619d40f0868e852319e4128868a846b1a6411a869482cb05943c1428586f21ac213ac2a70781052616881490dc9092e12c828483b7076c0f281e10cbd076e33c81eb0cb5042e0ed81d50cf1041e2458779020e0f1c1e088a7090e092a083c27505520f0c151802f0f82042c0fa81cf109e0a9c3a5810701ea052400f86bd0cfa2134354821111761ce43ee42758546213c153874b0256120a125c7c1063e13144424249857a0c1a105c6cd08e61afa103c0970d561bcc37e867f0d7e1a5426a8794811b007c3548893000101be0378026804b023401241998d361b14385856f0e010596151873305e60b02068c0d1040e082c1098215032e066439d40d184960924292872f02ca08240cb839e80ff0934068857c803f1cc403f801f08d20cf434141af8cfe18b41c7848f0d1501fe0d783a100fe10d4119c4830a5e00320d7c149003d06a626c859880ff01fc386833d003d01fe00f846508c206a403f871e83531f04398407788a20fbc09a83de80c311e4181401f803e11e4398401f8dd6007c374807f0dd6007c3e086e8803f01dc37786eb003e1f0c421401f803e1aa403b880c803f01dc37784350dd6007c373847d09de1bb41f68061090501de37583a10dca06a435e84d9003e1b9c2088455089e01dc1a286cf0ea61eb4086864f0d2501de03b81af0bd214440d486630dca1af405f824d09161aa203bc1af0bc6158c0d486bd0dd6115442180770dc215743c6869280ef210c375801f0dce1bb41f681af0bca16bc2f1856303521af426c841108aa1da43c686630d2620b43dd8373079e043403b41af83521af426c86eb003e1b9c208844f0b321ee43548497035b0b9c37141a98dd606a41ba884283530e74375412989e611f2043c5dd0f71007e2418129090e210c00f82330d5206a442d83b707d6018203fc03b1085007e24388430076121c4218129035a042401f801f0dca12543548061035e01fc16884871086040c0138107005a04a4158829f010e0ba41e0401f8252121c42181ad0dda0fac24a8109007e040c1da81070d5209d400f802700fe06bc0f881f90abe0a8c0b842758dca0a4416841ad90b61f2c2438843092a1aa403081ac80ef1d4c367406183e207e437686bd042e080442386e503f6230443280770af2123c0304129890e210c2008793076a0edc331829501ea00ec37486cf079e1bb424684950dde1aa4266839d0d7a085c0bf824d0906073c13a85790a8e04a21cec1f909050046008823086fb199c2dd41838c0a0f1c118881903050d3e2ea850d08f505a61548169063d0cfe09d86828677133c1c58642818f031c01f43298102009a12fc3570976)))) (q (q (q (ReplayFast.packedGroup 6 0x188c2478273050e126c27586730992035429c85570ba20874233818f030e0324122826704c6099444787910e920cc405380a903ae0b74409818107d60fe407484a70bee20d402740c98936095413984eb0ce6061c02985570e1e032424784c90ba20874233818f033607a40d08071026e0fac20284a706ca0d8c21084c7089620540c48297063104de15787430dc9032610e846701ea07a43ee405384aa09cc26f8053091a1c5a029c29d0542073c2e8821d08ce09542478273050e0da425384df093613ac33984c9033608041f883f3026e014c0c2828104fe03240a78240830b073c0cd8187030a19bc00e81d301da071c34f413784aa123c13982870ce6132416e8427026e09140e684c6826f0954304862b01aa14e44478791026e02941bc42af830e0ee4409844d05320a5c0c442a18aae060407a829d843a119c2e88255091e09cc14383690f96129a143c70509be1bfa139c48f0ba2119c10e84a304e61bfc12a861b09360d8c0f48741052e20da139c48f04aa1744233821d0946186c24d836303d2087423385d10ec61d0414b83490da9097e1a8830501d214fa12ac5570ba211f424184c9039e16a42c4409d84aa027412f87db0d85097e2e884cf04bd095610e84670aae174424d84b10fda16241f5825484bf119c10e858907d6155c12ac3b701ea09520f0c483062a073c3ff409d8ba21d141f5855703c2027212ac7d70fb903562ab85d1043a119c0c782550c82035431c825f0e8a035c1f5836504e60c5212fc29b0e56192a06ac25f0ca61f6c14380710ca20354147c4e30c95035612a80d50c810a1e12f86530aae174410e8467031e0684143865105130874233864b09c61d8c40387250c910a1e0e7875484e701c441881a484c3137c3b1425f84aa19042ab85d1043a119c0c7825f094e0d940f4885484bf0fac2ab825783d2027212ac33d0c95092e1a7849e849307a4390423f8eca10fa065c14f019600fa11ec01f0dd21b9c356880084731484370422985d20e82110c88b0dc9087e254847c815f012c05742198f2e22020ccc8990331082623e848309fe07f40fb419986fa1bba034c1990cce01a41d041f7805a0b520ccc0690332070636a81ab86661b420ccc069068a0cd4379419787da1ff20bdc6f302cf0cd436a412b877603b44154069881e01a43c1816708fa13cc36f834510e501a62418069081e04ac0e083c2825706640cb806906720b9c0bd840f091e0d8c2fe80f50922019c3c181fb03e206aa034c47d033201a425f832080d3066420782750922019c1e1810d0f06065c17381cf0112071409580690226056c0dcc1b903ab109433041b98b9605fc12381950372158c2bc854f017e1c42095c199081e124403387830786065c19c848f02f60b9c18a831706ca0b5c1c18039076e03d409581ab82b606ac0e5c3fd0e2106ae1f681aa82b7056c35d41ab842e17242ea85db0a8e1444221834a83330bb40cbc7c3081e059c43987830b7105ee385840f068a1e0c36b40838fa6020c2fb4175912a10220b3c2e70822059c38541738a861ef20b3c167067a22920b3c167005a0b540ba416782ce200c10c41678962059c13882ec82cf1044258840f09120dd410c816710e605cc3c38411096221cc016817b001a0ccc37a417b896221cc0bac345115105ce258819910f217a419985110dea02fc14f866a82cf2294258833d10e5058e36083690d9500a61c3838f0051057641583bb076a03b422083c282b70d14361410986fe08f40844147810a08fc294410986fe04240d9837f02120e040398311077904664588590822b0e9429540eb851220aa070c49700cd037e129880a81bb156c25140db812a0832069c1190f021fd43ba80dd001209bc0b38115022e0abc224402f805e0d0a068c0930f4a0242061c39704a612e203ac483001a07f4016406780ce05942de40678d560ccc357405d8f821da432e810b09d1009e1db82fd0212021418a838106f61262003c2ff0b161c640138721090a1c7c246871707da123c38280d3003e0a8424f85d70b9e017438b86eb060214dc1ac82bd05760afc1ad80a9014e194c31586090f561c6438f83ed00ce001c3a78525027e087c0ba814701ea0eec1db82d90819019e329862b0c121bac18085370f56065c1d78709081e0f0c3c18275021a1d2c07a80ea80bb1c640138721090a1c7c246871707da007c24782a1093e173c29b85670bae16842ed86eb0b161c1406986090c56194c02e8067032e0ebc09c83df07c610541ab80c280cf0e142d08721091e1c141808719090a1c7c246871707da1824315865300ea0d7c05480a500ce04d409b80d107121c3a068c72f0a0a141c18f83ad051e0a74143406787c20f8c20a841300cd01d61c2831b0e42121438f848d0e2e123c38286090c561c6432982bf05760af41ab80750a7e034411c8687048a036c34f819504aa030e104821f0185036e0ad81ca81870afc15d8239057a034412482610442219a03ac357057a0afc09a81370e5e146c12485050b26088403a83990752030a02ec0270e42123c382838d0e1d013e0ca80070a0a149412b81aa804f1cc4333831d0e32199c36d83cf0cde12c4069804f01b61a7c3e280df0e321c5c20880d30e6a17842e885e30ac6096425882a9054e009c1e1810d0c3e073c29e81d50d0d009e219860b01c2) (ReplayFast.packedGroup 6 0x1ee00b803502c1016e01a850480b300d42804057806a005c3974055806a005c2924049806a005c024404f802e142201bc017006d011e00b8506808b00d400b87aa8087052c44f40298d8600a435f4041882e0bf201ac0410c2a199c01a861d065a1862020c035066a187201ac62302ca0d1430a4033910604141bf4031816a01ba017c1af0d05008e38187c10e09006e39a82350969005e01780230962005c317801b0ca6192c10c84cf03fa0ec432b402f8c96006c32980170c5e00bc4018638805f008c0188657002e18bc00d865300ae1e3c3b486330c62063412881d108ce00bc111857901ba148c1b2836f03c21902018c01b0ca6120c01180170c5e006c329805900ae073c0fd81fd03ea18c431c863304a2063423a82790af2158c2ae81bb0c8a0434427875305a2192a011c01b0ca6196401187c30cad008e01886390cb2008c325829b06d200cc00d8653002e18bc0e781fb0c6200bc1d287e68067006c24186528063196400d8653002e147431740238036194c32580170c5e008c28e86388047006c329804f09ce008a017c2231145008e32b87c10ca1005e01180f5002e00bc31e801b0ca600c43288069079e00cc3eb88688067016402d85470b5a231421e40318036194c01a802301ea1f8c01d8631006200ca01ac03b0c62073c0ef848109fa18e2019c64b0fc61964462805900aa049408683c3081e00ec31887c10cae119c3ed86390446228c2bc85770aea148c2e88767033e035c22c85588063192c32c87c10cae15142e8809d0c6e125c3ed86490c720da406b402f8cce192c320832702ca1912011c02f0ca60edc1dd802307a218f414b83410c81008e0198045006a010c0188041002e04c40178653004618c40f38463008e195c050865100b2015403d85c705f619642108491078618dc08680150a8a049a03dc3eb0066011401a80430062010400b8131005e194c011863103ce118c02386570142194402c80550a1e049c08683490c7a0a5c32085730cb2132c17d85c101aa18dc231824b06d601ea050c05900b60f341f684dd014d011e0178653004618c402388210ca1011e23181e7008e134c2428658805f00bc32b821f076d00be01186310f9600bc31c864b0fb6005c46284670066011401a804300620104098805900b61944034843b0b56174406a81970c6e01ee24b8648805f119c11181df005e139c325402f874e228a011c01700c2194c017807b036206cc0e781f9041e18e4451857b0b5e00ec011865080f70184329802f024601c4016839d002e00ec32880230b6614442d685470a5a016402a80570c7207ac05088a31122083c3d98633036e02b4093402f807619441478657005e18e4027c4ed0c9500be11d8888804710d4034805900b61f2c21d401780f6005c1ce80610ca5006e1a3864a802f121c03d801b0cae18e4011865308be07b4023865107f20edc07a802f07a218f41b88789002d00be017847a808f016402d83cd009e011c07a85c7076e16bc3fb402380f6048c05480230c7902a601d864b005a02a2056c64b086a0f3c31e80a9801a0ccc322401b8cae006c31c846f09c200ec329401b89921dcc32984cb0035029e11f804680f7029c328807b090e195c318846700b2016c05483b7081e10a41f584930cb21924266843b0b5617443fe864a8153029c328807b0c62121c32b812300b2016c1db83eb091a125432c8637099a005439b85ab08e610fc32283cf0f0618f2053c07b10b5027e1fc80530b1901ee318812301de01ec1da812b07ca0f0a03dc0f50766121c32b80530ca201ec32987d70ca2125431b81810a461754144407b88ce079c26e804e80a7107c24983e9059e0a2c425404f879a011c017c1a710d1008e1a2864a8037123432c40178c820cac3224015809e008c00a82550e42066c24d801b0ea1005603d8123009e09540118721002a005c06a85390ba20874233849b031e1c4c3d082610b12128c0a282cd0a1214d4029802f000603a4056407b8aae119c10d804f004609541244053802a14e444780e9005f00542e88589028a119c10e84a3059a035400b85328047174412a849b0ae2162443d8015809e095424d87a10aae087423387dd03d2035402985d108ce08742518589059a155c0c781a5002a030405483f7014e013c12a85390e42008c3e2869f0ad209640644023831e119c12a85d1043a16242ab81a507d6027c3ee81cf00461b2403d81e50dd619bc2e98789005d008e02782550e4218ac06a80530ba2119c10e84a30b120b342ab818f034a005406080a907ee140c1f5809f0fba073c29c824d03be223c3c8866f027201942e9850101a6008c141823081930f5444740a98aae087423387dd03d2027c2e8858904aa0fcc38b8467031e14e40a1804f0e42096434f8557043a1f740f2822b0cdd029e2ab818f043a119c0d285d109461f7412a830d06ca01c40f4887c813f014c10e84670aae1f7412a81e90e31014e2ab821d08ce063c029809f0fb9014e2e88255009e126c21a80e710f61622027c04f0aae095402982570e1d013e029804f0cd2155c12a870f03ce060407b846701f6006c3008623091e09cc143849b09d619cc06a85510a72174410e818f07d60fe420b84a70bee02ec1b688350a321d3c12f82050a7e15a412283db09ea0e141b0404f84aa014c387801b0c02)) (q (ReplayFast.packedGroup 6 0x5c045817f08fa001431284f100d2022402c8451000e0f7428b80c90b5621c409280fa80b3027c0148017011605fc23e80050c4a13c403480890f9e175c2ed85af0a2221c402c801b104d016600b800508fa189427880fb000a005c23e862509e2126c01683a1007f0a5c042401b842e124403340178ed211f400286250f1e08d4246809f09e201a409180290112062c01783ed08ce088c04185d50bae148c2b185a103a2168c0be818d0346005c00d83dd07c200841d683af028206fc07e806300b214ea00dc0f5013e11f4002862509e201a4030802909360af41a682bf06aa0ebc1dd83b700720b6401f813f01fa14ec02c806300f5005e0028625091a11f4278818b00520224030802f0106175429184670f1e08d40c681d10346176c28885d70b42088c04f83ed00d2115c23b83dd0de60af415d838d01ca01e400b827a800b11f401480890936123c27f8199092e019c00282350fe200ec01782550ac217842c387d5003500163c7808b0052123c0cc849700ce093423e849b09fe022401d802f08ce09540ef80050aee11cc1ec86f2811719a40458664813f1c2c37a808b871e0e1c0cc848f00c102264628337014d02160a883b5056e02143d3840c810b0ed415b82b308021dea03fc48d0105018637f80610cce0d14369401d8cce00ec1db80ef013e126400e8037023a05a4060888d07e9007601d83b701de00740a7814b00fe09ac06d407f81b2030428940618dc60cf437f4049890e01a201bc367076d001e00380c90b69001e00f8667000e012401b86f280930ccc0038034806f001c0bd832f035500d61a286d080470cd433f4007800e00dc00380230086007a003c01f006a012400384c90ee60ce2003c02300c201fc0cc859f03ba12440338049091a01a40038455089e11f425e84bf07860c840868089004a02140df85650b5e022c084871a811707740dc865f0d960c941f683ca810b077434e81b90d1d01fe258804900ef0e7417640738b7e20fc22e40618ed2007c427803680931f0401187db00c21da40244061829a008e3c68023006f01441a286dd08ce19ea011c4850332122c03387c1090e01a43af848909361e3c38e802303aa056c0038061003e0c2c22781a902fe17942f485af0a221eec21e87df0a4e00dc411870a806f0b2422781a90bc2145c29c824d02fe115403b83d70406085401b860100fe17fa011c7c1090a1c740cc848b00ce1224243849b00c2007c185844f0c0e008c33686c70e2a1c3403f82bb01ca07ac126817502f201cc01b85268103213c3e081f680e7115410a80a50ec209da028c71108ce1a0a027c051009a22b2024c0490171011633884670cb5010e23e884f090613e40ff4033873e1bda012c1dd0e1a1b543f286c30cd200ac0b94007804a034c03080330806001a012c06101a600cc0128007003e1e241db83b505320114021837e808b034c01283b5003e0a641db84af01960c52003c4850556001a012c0d30916034c243806100661c5c03080330d6a132401286870c12034c22a8453089e122424280070e0a1c8427d86c90e1e167412682110812178429c8551008a20f2012c06100661824069849b003e0c2c0cd8073015a11ac244848b052e0a6438284870d6a093c3c982fd0e2e02d433780bb057613240278007026a13ec364802502f2084c2a6869e8067034c00f8033006b01cc2458487090a009a019c0d3003e00d4040847d0efa12b4019408181a600d43bc801f109e1f042278085019a066410c80d500ce02041ff806909121664312808a810311f400f80d3006a12ac1db83b5020a03fc14c8293010200fa045c5e30bd2158c28888a10f1e081c197808a81ab122c069408b8de61a6404586f0819b1f0c06940858ef2056a01ac0d306ea007c06987c1005a0b5407180350081017e2fa8066806b1f04243806903b6007c22787c308fa066410c848b095212ac03383b7062a03d40388599042200d2020c11f0cbd009600f81e3088e00fc0428041052603341db8103004a0304456826f00a20f041728513088a017c13e8554819b007c0f18447007e02141d980cd0629034e18180e90ed2034c074880301aa012623386790d06039427384350bda048c22a844f09061e3c3f181cf0cea0a440cc83330cfe01242b1873f01120c841c287950bce17a42cb851104f209dc0aa8225044e1274050c5fb058e0b7c1a2804701410126273844f0af2178c13c827701be12dc1718159044a01242a9810e81ab03a40698467003e120c093867b052e0c4c46380d501b9049e23383ee824b0ac41e781c0823f1aec1e786c681d3120c0e7847d0992034c23380c901d2038c3c681f909fe123c07d8109068a198436986910d760da42488067091a22fc1f686d68213115422786c70d3a0ccc37b849100ce12fc123862906420e4c2bc40fb8daa19a41e7870c81d3034c064846700760cfa073c56f0f7e0dca020c01f0b360102071c65b0cf60f3c34240dd8412123c1c140d5852e0b6c169812d110502e63f180b880df071403740d3803e199c0e540c98cce007a039c01f021201ca05ac01f021202d2060c79904de18fc00440b5895e01ce0398147003d01161018353008902b600f8109062502a6012811e814f1c3c37c8471070e123c38240358eee067200bc035002e05da050c035002e038a04ec0350609) (ReplayFast.packedGroup 6 0x542d7807d106600cc04084890daa03ec2438061005615b43858069014a1ef407b80470a960442010c483001e002c0ff83c900c61e74190400b8036002c10c84850671002e0108199090607c402a801b0e1a003c01686690d86000c033800b0daa03ec015802f021a1f0c0ec8032805f11f425e83c2804b121401940218006019c24181f100aa065445c800f0cd21b0c00d870d02fe07ac23a8021021a1dac0d485e30bd2158c28881bd013609e2010c6c3001e19a40f5801b00aa000c033819508ea22e417980fb0049006e00180670d86003c3e0803300361f8c0cc824d0432120c33481eb007608b4341805103fe00542f0802109760e143a3831f06420aa406840218f8200cc0018067042e103c13a80210a4606840c0807101ea0f0c1e0840b023a02a2010c00300ce09343e08033007e1b9410b856b0baa080c3a280d702660f4c1f583650e16014c189401b8f8200cc37980050036178c3f1800300ce0664239805680371bcc3e08033007e1b9400180670d86085c241800f0cd207ac2918563023607c4116868300a206840c0807101ea170c42d83bb0306102c14981c5023a00c400d8498801f003c09186c30006019c0838033042e120c23e878f0ed2073c2648055117208b43418051002a15842bb87b70722066424787e30e1a01fc2ea85cf083a148c2b381a10406026401080b6802300542f0400f801e1f0c00787e30066003c246870b0de6000c386833907da1e3c08d85610ba21da442e400f8de6000c033819908e6003c019800500ae178400a87690d05003e379819908e6000c03386c3049a08643e0870d090e0a142f185630f1e046a004c0510001000e00180590012016c00783eb0022199c1da83b705320a4c077802f0072083401b8101018a031c18a40378022002402d800f07d601641db80ef0006199c1da8293005e00e4106848b092e02cc01b403982d21dfc2d2403780d60722017c0370306013c0904011801e0fac02d8059076a0edc14c80cb029e08bc11b806d0629003e02d800900b2125400180550cce125c030807b00d2122c24880330332130c23a803d0d0619a403b818d03a6003c107822f06ee01c4161400f80b60024001800f02e203ac00880030012003c0b88059092a124424b807b0cce016c0c182b50c0a013402580f28023003c02c80030012122c24b805b00de1fac05981c8801f000c02a8495001212440cc848b0066125c03d84c300d2018423a803d00b61a0c33481d3031a003c0868419048a00ba007c05900061254248849700f6199c00882b50c0a01341d1800f064100be02c8003092a0024245849700f6016c01780ed041a0edc3f58039039101ee0048003029900f61c5803d0fd101de23a870b0e1a1b0c33480fb07da094440b87ba80b7122c248803b00ed00263b488030916016c248805908fa13fc0f18799092e17cc2d38009052622dc03c811301fe1ed41e14079865202ba02dc47d092e018402c800300aa199c02d84f1033201e4086817b021606ac40e818d01ce0cbc35f40798cce0f0c11884410f99016e245849109fd016601f805b0922126c02c86bd092a1b9c24b8061003e000c02a819908ea13443728363035a15bc40085e10dd2174401d87e70cf901663ed80790922066402c86cf0dca055c33186e9079e1254373849700c2135c043805a80f311b437040758d7a206c33e406f805e05bc1064003892e000a036c0cf0485000e248800300b7122c019403d8ba215441b487fd08a6001c1ac40038936000c333878f110e016c01d803d030604740958293003a105c19480b300de120a01ec003092a078c03a878f007a030414683f5003a04742038153012a01b202dc49b05d900f6241826b04d2070c03c800880071254248800302ca052200cc03f1135000e245878f092e0804019803f0d5a066411c80b10dce198c2fc8061003e0d8c372889b047a0064001803b0cf9006601f830f0d79000e40080d70446077c2e782ef0ece14dc20d800306b60d6400c803d01460afc07b805a80f30aa414a4047887a10e40a282cb008d01b6036820c80eb0bac162406d82da04f202cc7db00e9015634c803f0d26199c2e240198fa61cb4111830704b6067422d845903220d6c1ac82ef017a0b8402a4003807a14c406b85d90b2e173c29b85d50a4612e412980190446119c02a8003032202ac0cf835d01f2028202ac0d70b9e14dc25c82530032088c01e80550a6202741ad805904ba064c055404b80da012c18485a502da0832032c12f0cbd00fe185803f0741004e35d804100261b12005c47d054613c40054063885e10c400486170c19004e1f68012807f00fc185816505a1016603280bd015500fe01f81651115015e36188810f4500fe1858148807b030c00c80568067072c3888667109100be0b580f080530a8c278831f0c06003426081170059006e0f784f108421e6c31f803d054a023a002c01b073a001200dc005003604a4312401b800a200c24780e1005e119c00280890002221c3f84005800a1894246847d000a1894278801b00661c3200dc00500c201643098369069a126c044802908fa001431284f1002e022c034809f07da018c016801b007e03ea00dc017011600a4002809f07da05fc23e862509e201a4044801b0ff5018e22883dd0192145c07d85ab0f75016604f83ed0052))) (q (q (ReplayFast.packedGroup 5 0x1afa003c00b0022004c0018067001a001c0cc818b09da00741088055048e206c2bb80150049001e00380130962006c00b8625091200ca003c00d000e000c0078013040d00760038013001e19fa009c0130037001c00688b08027006c00981070065004e006800300ce025c10c8013000e002c01f88630cfa00542bb80748037004c006848f020e006a009c0070006003431d80110016008433c8013109e00cc19c829f0216218c247848d02c60974183807101ea230c0e44013804200440038679003a009c2478061005200cc233801280531f0c013c00d00aa001c01086790006019c0cc821908ea1cdc015402180420034003847d004e0184014802b808600ca014c00300ce003402a81d10016119c09740278022123c24484fe80430074003867b068a002a00ec01d005211f200ec00d000e000c02a81990216025c31d82f2801b007400683c9063e0c84153809301221f24136400d80420044176801d00221e3c016800d000e002c244848700d204ec005819900c20e2c32a81990016000c033805f103e1ea2010c01105cd00761d0866700160ccc01a40118fc61f04019800300ce001c10c8011004200042338119000e1f0401982190006019c00880210002119c33c8045007e02340cc800b003a00143a64021843206643e08033007e001c00180670042066423a805500221f0401980070016000c0338027003b11f43e0800302ba030401c8293009a024c19087ef073601e400e83fb0931009e239820b0cfe199400a857702bd00460cc801108ea1e3c02a4011843206643e08033007e000c03380070022008633e86bd002a09342bb87f280231e3c10c819900061f0401980070016015431d810b0022017421184670c690046003800b0006019c002881d0022177a00dc021007e20b2003c01b000e1f04005823305a2000c243847d090a12a4013401b800e006c24281988037003c3b486650d7e002c00387c10dee000c03384b1049a122405f86250aea1d9c02487a8800f003c005801b006a1e343b4803b003600cc176848f00c200ac0038013891a1b1c00580690025001e00d86bb0076010436383390066002c2288007091a01a436283ed086d00ae0ee803300160da402a800300ce00ac2278453000e18a400180670af215dc2b185510b0220fc1ac402b8066002c1b481dd00aa0ce40018067078a019408a8548804300fc001806710be0efa00dc01b007608ca00dc03f001e199c370400f8666002e007800b0de6006c016822105aa059a005c483001e002c0ff81b50d0619a4361801b0e1a05fc0f586010006019c0108199043209343ef85790aee15ec2a385230a72) (ReplayFast.packedGroup 2 0x400581488003001c094800b003e001c00180670332003402a8475001e08a43e087570001003e4018006801b221c003400180660064000400b8cce001c094800703320e74241800300ce19ec003847d09f200cc00a85e10ac2132400586d104e2073c039882480170ccc33386d4800f002c00980070666)) (q (ReplayFast.packedGroup 1 0x13f42798199000a120c14f81f300aa11d41a28008800b001c23e84c909f200cc2798199000a221c02a4005800a000400180670b7e178400a80228003) (ReplayFast.packedGroup 0 0x1818007073a000c00082ad0291000e00080070006019c23e84c909f2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1866919 : (runProg 6 (evenMask 217) (s1866919,get4 s1866919 0) p1866919).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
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
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h44 h76 h112 h114 h115 h116 h122 h123 h125
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u108 := (R u44 Z2223 44)
  have u50 := (R u114 Z2541 114)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1866919 := ⟨⟨⟨⟨⟨(R u1 Z11 1),Z1428,(R u114 Z2785 114),(R Z3923 u112 112)⟩,⟨Z454,Z1638,(R (R (R Z3101 u108 108) u122 122) u123 123),Z4054⟩,⟨(R u114 Z878 114),(R u57 Z2070 57),Z3317,Z4135⟩,⟨Z1186,Z2374,Z3627,Z1186⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1491,(R u115 Z2837 115),Z3961⟩,⟨(R u12 Z548 12),(R u115 Z1778 115),(R Z3180 u61 61),Z4075⟩,⟨Z945,(R (R (R Z2219 u105 105) u108 108) u123 123),Z3382,Z4166⟩,⟨Z1292,Z2427,Z3806,Z1292⟩⟩,⟨⟨(R u7 Z285 7),Z1532,Z2887,Z3993⟩,⟨(R u6 Z651 6),(R Z1900 u69 69),Z3245,Z4093⟩,⟨(R u6 Z1063 6),(R u44 (R u12 Z2239 12) 44),Z3500,(R u6 Z1063 6)⟩,⟨Z1347,(R (R (R u115 (R Z2641 u113 113) 115) u116 116) u123 123),Z3859,Z1347⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z1559,(R u57 Z2949 57),Z4036⟩,⟨(R u71 Z732 71),(R u7 Z1974 7),Z3277,Z4113⟩,⟨(R u7 Z1127 7),(R Z2302 u61 61),Z3574,(R u7 Z1127 7)⟩,⟨(R u12 Z1387 12),(R Z2724 u61 61),Z3882,(R u12 Z1387 12)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1453 u61 61),(R u114 Z2796 114),Z3933⟩,⟨Z474,(R u65 Z1670 65),(R u125 (R u121 Z3137 121) 125),Z4061⟩,⟨(R u114 Z889 114),Z2086,Z3321,Z4139⟩,⟨Z1210,Z2384,Z3733,Z1210⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1499,(R u115 Z2843 115),Z3971⟩,⟨Z599,(R u115 Z1789 115),(R u125 Z3186 125),Z4079⟩,⟨Z977,(R u44 Z2225 44),Z3388,Z977⟩,⟨Z1306,(R u44 Z2442 44),Z3826,Z1306⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1536,(R Z2908 u116 116),Z3997⟩,⟨(R u70 Z673 70),(R u6 Z1915 6),Z3264,Z4099⟩,⟨(R u70 Z1089 70),(R u44 (R u12 Z2243 12) 44),Z3512,(R u70 Z1089 70)⟩,⟨(R (R Z1371 u89 89) u123 123),(R (R u115 (R Z2646 u113 113) 115) u123 123),Z3864,(R (R Z1371 u89 89) u123 123)⟩⟩,⟨⟨(R u65 Z396 65),Z1571,(R u57 Z2956 57),(R Z4040 u112 112)⟩,⟨(R u1 Z798 1),(R u71 Z1994 71),Z3281,Z4119⟩,⟨(R u71 Z1146 71),Z2332,Z3591,(R u71 Z1146 71)⟩,⟨(R u12 Z1391 12),(R Z2749 u113 113),Z3886,(R u12 Z1391 12)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1482,Z2808,Z3950⟩,⟨Z516,(R u114 Z1722 114),(R u125 (R u121 Z3144 121) 125),Z4065⟩,⟨(R Z924 u51 51),Z2161,Z3339,(R Z4145 u112 112)⟩,⟨(R u57 Z1225 57),Z2390,Z3749,(R u57 Z1225 57)⟩⟩,⟨⟨(R u6 Z255 6),Z1510,(R u115 Z2850 115),Z3983⟩,⟨Z610,(R Z1848 u116 116),Z3211,Z4085⟩,⟨(R Z1002 u116 116),(R u44 Z2229 44),Z3443,(R Z1002 u116 116)⟩,⟨(R (R Z1319 u89 89) u122 122),(R (R Z2511 u50 50) u51 51),Z3830,(R (R Z1319 u89 89) u122 122)⟩⟩,⟨⟨(R u71 Z313 71),Z1541,(R u57 Z2916 57),Z4007⟩,⟨(R u7 Z688 7),(R u70 Z1944 70),Z3268,Z4103⟩,⟨(R u70 Z1102 70),Z2283,Z3531,(R u70 Z1102 70)⟩,⟨Z1376,Z2667,Z3874,Z1376⟩⟩,⟨⟨Z421,Z1587,(R u57 Z3003 57),Z4046⟩,⟨(R u65 Z830 65),(R u71 Z2003 71),Z3295,Z4123⟩,⟨(R u71 Z1155 71),Z2343,Z3611,(R u71 Z1155 71)⟩,⟨Z1405,Z2761,Z3910,Z1405⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z1486,Z2815,Z3957⟩,⟨(R u12 Z528 12),(R u114 Z1736 114),(R u125 Z3155 125),(R Z4069 u112 112)⟩,⟨(R u115 Z933 115),(R (R Z2168 u105 105) u122 122),Z3375,Z4162⟩,⟨(R u57 Z1235 57),Z2407,Z3763,(R u57 Z1235 57)⟩⟩,⟨⟨(R u70 Z277 70),Z1517,Z2881,Z3989⟩,⟨Z619,Z1858,(R Z3234 u61 61),Z4089⟩,⟨Z1022,(R u44 Z2234 44),Z3483,Z1022⟩,⟨Z1343,(R (R u114 (R Z2590 u113 113) 114) u116 116),Z3837,Z1343⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z1547,(R u57 Z2922 57),Z4013⟩,⟨(R u71 Z726 71),(R u70 Z1950 70),Z3273,Z4109⟩,⟨(R u7 Z1120 7),(R Z2297 u61 61),Z3566,(R u7 Z1120 7)⟩,⟨Z1380,Z2713,Z3878,Z1380⟩⟩,⟨⟨(R u12 Z433 12),Z1612,Z3052,Z4050⟩,⟨Z850,Z2034,Z3303,Z4129⟩,⟨Z1174,Z2351,Z3616,Z1174⟩,⟨Z1414,(R u114 Z2780 114),Z3917,Z1414⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z1450 u61 61),(R u114 Z2790 114),(R Z3924 u112 112)⟩,⟨Z457,Z1640,(R (R (R (R Z3102 u108 108) u116 116) u122 122) u123 123),(R Z4055 u112 112)⟩,⟨(R u114 Z880 114),(R u57 Z2076 57),Z3318,Z4136⟩,⟨Z1196,(R Z2379 u112 112),Z3690,Z1196⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1494,(R u115 Z2838 115),(R Z3963 u112 112)⟩,⟨Z587,(R u115 Z1780 115),(R Z3181 u61 61),Z4076⟩,⟨Z951,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3384,Z4167⟩,⟨Z1293,(R Z2432 u112 112),Z3816,Z1293⟩⟩,⟨⟨(R u7 Z286 7),Z1533,Z2894,Z3994⟩,⟨Z656,(R Z1901 u69 69),(R u125 Z3251 125),(R Z4094 u112 112)⟩,⟨(R u6 Z1067 6),(R u44 Z2240 44),Z3508,(R u6 Z1067 6)⟩,⟨Z1353,(R (R (R u115 (R Z2642 u113 113) 115) u116 116) u123 123),Z3860,Z1353⟩⟩,⟨⟨(R u1 Z370 1),Z1567,(R u57 Z2950 57),Z4037⟩,⟨Z749,(R u7 Z1978 7),Z3278,Z4114⟩,⟨(R u7 Z1130 7),(R Z2324 u105 105),Z3575,(R u7 Z1130 7)⟩,⟨Z1388,(R Z2725 u61 61),Z3883,Z1388⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1454 u61 61),(R u114 Z2797 114),Z3934⟩,⟨(R u12 Z484 12),(R u65 Z1679 65),(R u125 (R u121 Z3138 121) 125),Z4062⟩,⟨Z892,Z2117,Z3328,(R Z4142 u112 112)⟩,⟨Z1213,Z2385,Z3735,Z1213⟩⟩,⟨⟨(R u12 Z161 12),Z1500,(R u115 Z2844 115),Z3973⟩,⟨(R Z601 u5 5),Z1794,(R u125 Z3187 125),Z4080⟩,⟨Z979,(R u44 Z2226 44),Z3390,Z979⟩,⟨Z1309,Z2459,Z3827,Z1309⟩⟩,⟨⟨(R u71 Z308 71),Z1537,(R Z2910 u116 116),(R Z3999 u112 112)⟩,⟨(R u70 Z676 70),(R u6 Z1921 6),Z3265,Z4100⟩,⟨(R u70 Z1095 70),Z2276,Z3519,(R u70 Z1095 70)⟩,⟨(R (R Z1372 u89 89) u123 123),Z2664,Z3866,(R (R Z1372 u89 89) u123 123)⟩⟩,⟨⟨(R u65 Z399 65),Z1572,(R Z2972 u50 50),Z4043⟩,⟨Z814,(R u71 Z1997 71),Z3283,Z4120⟩,⟨(R u71 Z1148 71),Z2335,Z3593,(R u71 Z1148 71)⟩,⟨(R u12 Z1392 12),Z2753,Z3905,(R u12 Z1392 12)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1483,Z2809,Z3953⟩,⟨Z519,(R u114 Z1727 114),(R u125 (R u121 Z3148 121) 125),Z4066⟩,⟨(R u115 Z928 115),(R (R (R Z2164 u105 105) u108 108) u122 122),Z3341,(R Z4146 u112 112)⟩,⟨(R u57 Z1226 57),Z2392,Z3754,(R u57 Z1226 57)⟩⟩,⟨⟨(R u6 Z256 6),Z1512,Z2856,Z3985⟩,⟨Z612,(R (R Z1849 u108 108) u116 116),Z3231,Z4086⟩,⟨Z1004,(R u44 (R u12 Z2230 12) 44),Z3445,Z1004⟩,⟨(R (R Z1320 u89 89) u122 122),(R u114 Z2586 114),Z3832,(R (R Z1320 u89 89) u122 122)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1544,(R u57 Z2917 57),Z4009⟩,⟨(R u7 Z700 7),(R u70 Z1946 70),Z3269,Z4104⟩,⟨(R u70 Z1103 70),Z2285,Z3550,(R u70 Z1103 70)⟩,⟨Z1377,Z2704,Z3875,Z1377⟩⟩,⟨⟨(R u12 Z424 12),Z1601,(R u57 Z3011 57),Z4047⟩,⟨(R (R Z840 u89 89) u113 113),(R u71 Z2004 71),Z3297,(R Z4124 u112 112)⟩,⟨(R u71 Z1156 71),Z2345,Z3613,(R u71 Z1156 71)⟩,⟨Z1408,Z2762,Z3913,Z1408⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z1487,Z2820,Z3958⟩,⟨(R u44 (R u12 Z534 12) 44),Z1741,Z3158,Z4072⟩,⟨(R u115 Z937 115),Z2170,Z3376,Z4163⟩,⟨Z1269,Z2419,Z3771,Z1269⟩⟩,⟨⟨(R u70 Z278 70),Z1520,Z2883,Z3990⟩,⟨Z633,Z1860,(R Z3235 u61 61),Z4090⟩,⟨(R Z1027 u5 5),(R u44 Z2235 44),Z3488,(R Z1027 u5 5)⟩,⟨Z1344,(R (R (R u114 (R Z2591 u113 113) 114) u116 116) u122 122),Z3847,Z1344⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z1549,(R u57 Z2928 57),Z4032⟩,⟨(R u71 Z727 71),(R u70 Z1951 70),Z3274,Z4110⟩,⟨(R u7 Z1122 7),(R Z2299 u61 61),Z3568,(R u7 Z1122 7)⟩,⟨(R u12 Z1381 12),Z2719,Z3879,(R u12 Z1381 12)⟩⟩,⟨⟨(R u12 Z437 12),Z1613,Z3074,Z4051⟩,⟨Z856,(R Z2059 u112 112),Z3305,Z4130⟩,⟨Z1176,Z2360,Z3617,Z1176⟩,⟨Z1416,Z2782,Z3918,Z1416⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z1451 u61 61),(R u114 Z2791 114),Z3929⟩,⟨Z466,(R u1 Z1659 1),(R u125 (R u121 Z3132 121) 125),Z4059⟩,⟨(R u114 Z884 114),(R u57 Z2081 57),Z3319,Z4137⟩,⟨Z1204,Z2382,Z3696,Z1204⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1496,(R u115 Z2839 115),(R Z3964 u112 112)⟩,⟨Z590,(R u115 Z1784 115),(R Z3182 u61 61),Z4077⟩,⟨Z972,(R (R Z2222 u105 105) u123 123),Z3385,Z972⟩,⟨Z1294,(R u44 Z2436 44),Z3817,Z1294⟩⟩,⟨⟨(R u7 Z287 7),Z1534,(R Z2906 u116 116),Z3995⟩,⟨(R u70 Z664 70),(R Z1902 u69 69),(R u125 Z3253 125),Z4097⟩,⟨(R u6 Z1076 6),(R u44 (R u12 Z2241 12) 44),Z3509,(R u6 Z1076 6)⟩,⟨Z1356,(R (R u115 (R Z2643 u113 113) 115) u116 116),Z3861,Z1356⟩⟩,⟨⟨(R u1 Z373 1),Z1569,(R u57 Z2952 57),Z4038⟩,⟨(R u12 Z758 12),(R u71 Z1991 71),Z3279,(R Z4115 u112 112)⟩,⟨(R u71 Z1142 71),Z2329,Z3577,(R u71 Z1142 71)⟩,⟨(R u12 Z1389 12),(R u125 Z2728 125),Z3884,(R u12 Z1389 12)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z1475 u89 89),Z2803,Z3945⟩,⟨Z512,(R (R Z1687 u105 105) u113 113),(R u125 (R u121 Z3142 121) 125),Z4063⟩,⟨Z898,Z2124,Z3333,(R Z4143 u112 112)⟩,⟨(R u57 Z1220 57),Z2386,Z3742,(R u57 Z1220 57)⟩⟩,⟨⟨(R Z188 u76 76),Z1508,(R u115 Z2845 115),Z3974⟩,⟨(R Z602 u5 5),Z1799,Z3198,Z4081⟩,⟨Z991,(R u44 (R u12 Z2227 12) 44),Z3434,Z991⟩,⟨(R (R Z1317 u89 89) u122 122),(R u57 Z2505 57),Z3828,(R (R Z1317 u89 89) u122 122)⟩⟩,⟨⟨(R u71 Z311 71),Z1538,(R Z2911 u116 116),(R Z4000 u112 112)⟩,⟨(R u70 Z677 70),(R u6 Z1925 6),Z3266,Z4101⟩,⟨(R u70 Z1099 70),Z2278,Z3522,(R u70 Z1099 70)⟩,⟨(R (R Z1374 u89 89) u123 123),Z2665,Z3868,(R (R Z1374 u89 89) u123 123)⟩⟩,⟨⟨(R u65 Z405 65),Z1578,(R u57 Z3000 57),Z4044⟩,⟨(R u65 Z821 65),(R u71 Z2000 71),Z3284,Z4121⟩,⟨(R u71 Z1152 71),Z2337,Z3596,(R u71 Z1152 71)⟩,⟨Z1393,Z2755,Z3907,Z1393⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z1484,Z2810,Z3955⟩,⟨(R Z521 u76 76),(R u114 Z1731 114),(R u125 (R u121 Z3149 121) 125),Z4067⟩,⟨Z929,(R (R (R Z2166 u105 105) u108 108) u122 122),Z3372,Z4158⟩,⟨(R u57 Z1229 57),Z2394,Z3756,(R u57 Z1229 57)⟩⟩,⟨⟨(R u6 Z257 6),Z1513,Z2859,Z3986⟩,⟨Z613,(R (R Z1850 u108 108) u116 116),(R Z3232 u61 61),Z4087⟩,⟨Z1013,(R u44 (R u12 Z2232 12) 44),Z3446,Z1013⟩,⟨Z1322,(R (R (R u114 (R Z2588 u113 113) 114) u116 116) u122 122),Z3833,Z1322⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1545,(R u57 Z2918 57),Z4010⟩,⟨(R u7 Z701 7),(R u70 Z1947 70),Z3270,(R Z4105 u112 112)⟩,⟨(R u7 Z1116 7),Z2287,Z3563,(R u7 Z1116 7)⟩,⟨(R u12 Z1378 12),Z2707,Z3876,(R u12 Z1378 12)⟩⟩,⟨⟨Z428,Z1609,(R u57 Z3012 57),Z4048⟩,⟨Z845,Z2028,Z3299,Z4127⟩,⟨Z1167,Z2346,Z3614,Z1167⟩,⟨Z1410,Z2768,Z3914,Z1410⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z1488,Z2821,Z3959⟩,⟨(R u44 (R u12 Z540 12) 44),Z1746,Z3177,Z4073⟩,⟨(R u115 Z939 115),Z2214,Z3378,Z4164⟩,⟨Z1290,Z2421,Z3801,Z1290⟩⟩,⟨⟨(R u70 Z279 70),Z1525,Z2884,Z3991⟩,⟨(R u6 Z638 6),Z1866,(R u125 Z3239 125),Z4091⟩,⟨(R Z1053 u69 69),(R u44 (R u12 Z2236 12) 44),Z3491,(R Z1053 u69 69)⟩,⟨Z1345,(R (R u114 (R Z2592 u113 113) 114) u122 122),Z3849,Z1345⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z1550,(R (R u57 Z2929 57) u61 61),Z4033⟩,⟨(R u71 Z729 71),Z1958,Z3275,Z4111⟩,⟨(R u7 Z1124 7),(R Z2300 u61 61),Z3570,(R u7 Z1124 7)⟩,⟨(R u12 Z1383 12),(R Z2721 u61 61),Z3880,(R u12 Z1383 12)⟩⟩,⟨⟨Z440,Z1628,(R (R (R (R Z3099 u108 108) u116 116) u122 122) u123 123),Z4052⟩,⟨(R Z868 u50 50),(R Z2061 u112 112),Z3308,Z4131⟩,⟨Z1178,Z2362,Z3619,Z1178⟩,⟨Z1419,Z2783,Z3920,Z1419⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z1452 u61 61),(R u114 Z2792 114),Z3931⟩,⟨(R Z468 u76 76),Z1661,(R u125 (R u121 Z3136 121) 125),Z4060⟩,⟨(R u114 Z886 114),(R u57 Z2083 57),Z3320,Z4138⟩,⟨Z1207,Z2383,Z3701,Z1207⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1497,Z2840,Z3969⟩,⟨Z596,(R u115 Z1786 115),(R Z3183 u61 61),Z4078⟩,⟨Z976,(R u44 Z2224 44),Z3386,Z976⟩,⟨Z1295,Z2437,Z3823,Z1295⟩⟩,⟨⟨(R u7 Z295 7),Z1535,(R Z2907 u116 116),Z3996⟩,⟨(R u70 Z668 70),(R u6 Z1909 6),(R Z3262 u123 123),Z4098⟩,⟨Z1079,(R u44 (R u12 Z2242 12) 44),Z3510,Z1079⟩,⟨(R (R Z1370 u89 89) u123 123),(R (R (R u115 (R Z2644 u113 113) 115) u116 116) u123 123),Z3862,(R (R Z1370 u89 89) u123 123)⟩⟩,⟨⟨(R u1 Z386 1),Z1570,(R u57 Z2953 57),Z4039⟩,⟨(R u1 Z795 1),(R u71 Z1993 71),Z3280,Z4118⟩,⟨(R u71 Z1144 71),Z2330,Z3589,(R u71 Z1144 71)⟩,⟨Z1390,(R u125 Z2735 125),Z3885,Z1390⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1481,Z2806,Z3949⟩,⟨Z513,Z1698,(R u125 (R u121 Z3143 121) 125),Z4064⟩,⟨(R Z921 u51 51),(R u44 Z2130 44),Z3335,(R Z4144 u112 112)⟩,⟨(R u57 Z1223 57),Z2388,Z3746,(R u57 Z1223 57)⟩⟩,⟨⟨(R Z189 u76 76),Z1509,(R u115 Z2849 115),Z3981⟩,⟨Z607,Z1832,(R Z3210 u122 122),(R Z4082 u112 112)⟩,⟨(R Z1001 u116 116),(R u44 Z2228 44),Z3441,(R Z1001 u116 116)⟩,⟨(R (R Z1318 u89 89) u122 122),(R u57 Z2506 57),Z3829,(R (R Z1318 u89 89) u122 122)⟩⟩,⟨⟨(R u71 Z312 71),Z1540,(R u57 Z2914 57),Z4005⟩,⟨(R u70 Z679 70),(R u70 Z1938 70),Z3267,Z4102⟩,⟨(R u70 Z1100 70),Z2280,Z3524,(R u70 Z1100 70)⟩,⟨Z1375,Z2666,Z3873,Z1375⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z1579,(R u57 Z3002 57),Z4045⟩,⟨(R u65 Z824 65),(R u71 Z2002 71),Z3291,Z4122⟩,⟨(R u71 Z1153 71),Z2341,Z3610,(R u71 Z1153 71)⟩,⟨Z1402,Z2757,Z3909,Z1402⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z1485,Z2814,Z3956⟩,⟨(R Z525 u76 76),(R u114 Z1733 114),(R u125 (R u121 Z3150 121) 125),Z4068⟩,⟨(R u115 Z931 115),(R (R (R Z2167 u105 105) u108 108) u122 122),Z3373,Z4159⟩,⟨(R u57 Z1234 57),Z2398,Z3762,(R u57 Z1234 57)⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1516,Z2880,Z3987⟩,⟨Z618,(R (R Z1851 u108 108) u116 116),(R Z3233 u61 61),Z4088⟩,⟨Z1019,(R u44 (R u12 Z2233 12) 44),Z3458,Z1019⟩,⟨Z1339,(R (R (R u114 (R Z2589 u113 113) 114) u116 116) u122 122),Z3835,Z1339⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z1546,(R u57 Z2920 57),Z4011⟩,⟨(R u71 Z723 71),(R u70 Z1949 70),Z3272,Z4108⟩,⟨(R u7 Z1118 7),Z2291,Z3564,(R u7 Z1118 7)⟩,⟨Z1379,Z2710,Z3877,Z1379⟩⟩,⟨⟨Z431,Z1610,(R u57 Z3015 57),Z4049⟩,⟨Z847,Z2033,Z3301,Z4128⟩,⟨Z1172,Z2348,Z3615,Z1172⟩,⟨Z1412,(R Z2776 u50 50),Z3916,Z1412⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z1490,(R u115 Z2833 115),Z3960⟩,⟨(R u44 (R u12 Z543 12) 44),(R u115 Z1775 115),(R Z3179 u61 61),Z4074⟩,⟨(R u115 Z942 115),(R (R (R Z2217 u105 105) u108 108) u123 123),Z3380,Z4165⟩,⟨Z1291,Z2425,Z3803,Z1291⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1526,Z2885,Z3992⟩,⟨(R u6 Z642 6),Z1869,(R u125 Z3240 125),Z4092⟩,⟨Z1057,(R u44 (R u12 Z2238 12) 44),Z3498,Z1057⟩,⟨Z1346,(R u115 Z2639 115),Z3854,Z1346⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z1555,(R u57 Z2947 57),Z4035⟩,⟨(R u71 Z730 71),(R u7 Z1962 7),Z3276,Z4112⟩,⟨(R u7 Z1126 7),(R Z2301 u61 61),Z3572,(R u7 Z1126 7)⟩,⟨Z1386,(R Z2722 u61 61),Z3881,Z1386⟩⟩,⟨⟨Z453,Z1635,(R (R (R Z3100 u116 116) u122 122) u123 123),Z4053⟩,⟨(R u114 Z875 114),(R u57 Z2067 57),(R Z3314 u112 112),(R Z4132 u112 112)⟩,⟨Z1181,Z2372,Z3620,Z1181⟩,⟨(R Z1422 u76 76),(R u114 Z2784 114),Z3921,(R Z1422 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1866919 ok1866919)
