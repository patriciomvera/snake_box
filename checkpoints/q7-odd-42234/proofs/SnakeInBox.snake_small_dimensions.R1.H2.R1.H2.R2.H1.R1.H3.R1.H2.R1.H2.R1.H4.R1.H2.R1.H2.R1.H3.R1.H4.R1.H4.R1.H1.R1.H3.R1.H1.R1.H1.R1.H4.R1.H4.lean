import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s1846902 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 132503030849705) (lf 140202699612367) (lf 14362402902)) (node (lf 1204243) (lf 105565801365660) (lf 131957302050988) (lf 123156577386536)) (node (lf 10805829787) (lf 127007083520195) (lf 2105473) (lf 16107880534)) (node (lf 89464347826477860678565896) (lf 123709085556937) (lf 3359079) (lf 89464347826477860678565896))) (node (node (lf 1220741) (lf 105015642742935) (lf 1153045214564843680) (lf 10200743953)) (node (lf 100615985504407) (lf 140200686117047) (lf 131407411994799) (lf 1966132)) (node (lf 106113677910169) (lf 128106595147913) (lf 141304291655872) (lf 15033401440)) (node (lf 129204361732267) (lf 14899929286) (lf 3391869) (lf 129204361732267))) (node (node (lf 1417361) (lf 66524279119913) (lf 1908841) (lf 14630920282)) (node (lf 101715094446217) (lf 96716463925156082222497824) (lf 141303419117745) (lf 105565599039546)) (node (lf 55528894308389) (lf 129207314800843) (lf 3277083) (lf 139653681234026)) (node (lf 11879686315) (lf 122610379350219) (lf 12483338298) (lf 11879686315))) (node (node (lf 1302663) (lf 104466222637226) (lf 7449976939) (lf 17046839422)) (node (lf 837756402579759250) (lf 13356277955) (lf 1040443) (lf 16107700288)) (node (lf 127005875314855) (lf 1695823) (lf 3178813) (lf 127005875314855)) (node (lf 11879702699) (lf 15101305037) (lf 15704563818) (lf 11879702699)))) (node (node (node (lf 1204359) (lf 132504104607917) (lf 9371954918370892693662) (lf 819207)) (node (lf 84672462880915) (lf 1564735) (lf 13503584176538449985582) (lf 16107503656)) (node (lf 10671579287) (lf 118211393151171) (lf 70927023808609) (lf 123159932829786)) (node (lf 101716168335497) (lf 8265082710607389065360) (lf 3309935) (lf 101716168335497))) (node (node (lf 1122439) (lf 855785096552431766) (lf 1603340847951945764) (lf 426001)) (node (lf 118209782145171) (lf 105015911309471) (lf 140203773452463) (lf 102266795671606)) (node (lf 123708011454621) (lf 1044949476249747652) (lf 3350935) (lf 1966180)) (node (lf 102816082649251) (lf 122060220711062) (lf 1105925) (lf 102816082649251))) (node (node (lf 1679493) (lf 106115288719529) (lf 66527500754985) (lf 1187940)) (node (lf 828750302635278472) (lf 96718788228420168508112928) (lf 9445818464107209818288) (lf 123157785346106)) (node (lf 94569074278532) (lf 7315497029) (lf 3522857) (lf 1015928)) (node (lf 11879686309) (lf 122060556427466) (lf 13422862408) (lf 11879686309))) (node (node (lf 1695903) (lf 104466155389082) (lf 130857723322570) (lf 109961363914776)) (node (lf 10805813403) (lf 1613893) (lf 8389500989) (lf 117661166649416)) (node (lf 127005875364007) (lf 14966989007) (lf 3440961) (lf 127005875364007)) (node (lf 12819226795) (lf 123710025195735) (lf 1089656) (lf 12819226795)))) (node (node (node (lf 1597587) (lf 1387141674337476628) (lf 141302345490641) (lf 15704342535)) (node (lf 10537345173) (lf 69823350956087) (lf 132507192090799) (lf 12214255668)) (node (lf 14966579351) (lf 7896134315035445444742) (lf 70926889590849) (lf 14630715482)) (node (lf 128105521225897) (lf 1810629) (lf 3408249) (lf 128105521225897))) (node (node (lf 110512261243017) (lf 31339772813353) (lf 1612349146718330918) (lf 12482723857)) (node (lf 7896026205551489900678) (lf 140200551833775) (lf 141303419363537) (lf 119858981978166)) (node (lf 8265006124671624773776) (lf 1044949476249731208) (lf 3547567) (lf 128658296356966)) (node (lf 837765199746654370) (lf 8120885321) (lf 10200743941) (lf 837765199746654370))) (node (node (lf 918828892453732484) (lf 105565532897448) (lf 132506789404841) (lf 15704662122)) (node (lf 120407194837147) (lf 141300197728441) (lf 8658034745) (lf 16107651130)) (node (lf 56628540153895) (lf 15906480331) (lf 3424565) (lf 56628540153895)) (node (lf 15906218149) (lf 122060489179290) (lf 14630821978) (lf 15906218149))) (node (node (lf 139273) (lf 68723570860085) (lf 130857655943338) (lf 10201530392)) (node (lf 10805813397) (lf 13758963909) (lf 141304358756543) (lf 13422755912)) (node (lf 8486322024707295297670) (lf 16040714443) (lf 3318163) (lf 8486322024707295297670)) (node (lf 16040583343) (lf 123710025162959) (lf 17046741118) (lf 16040583343)))) (node (node (node (lf 73733) (lf 1396149973103861798) (lf 1153045214564942032) (lf 1015815)) (node (lf 47832447049751) (lf 106115691405471) (lf 140203907735759) (lf 14362001460)) (node (lf 53330676293663) (lf 128106595147973) (lf 141304358904001) (lf 126458870415456)) (node (lf 8560118009301034123400) (lf 14765555860) (lf 3506553) (lf 8560118009301034123400))) (node (node (lf 368657) (lf 66524279136297) (lf 130857454854310) (lf 13422960712)) (node (lf 101715094462613) (lf 9371810785588483047582) (lf 141303419347121) (lf 16107618358)) (node (lf 11476983971) (lf 129206375243971) (lf 3162383) (lf 139653412798566)) (node (lf 3288703013) (lf 6510157849) (lf 425989) (lf 3288703013))) (node (node (lf 9961593105864873607174) (lf 105016045559979) (lf 131957033582760) (lf 1187960)) (node (lf 102815008776339) (lf 9445602264933595545776) (lf 1024091) (lf 117660629778496)) (node (lf 100616656707747) (lf 14832738501) (lf 3408183) (lf 100616656707747)) (node (lf 4228259887) (lf 123709890977997) (lf 1089636) (lf 4228259887))) (node (node (lf 1187977) (lf 95509714830349899919622172) (lf 13429788191944845393964) (lf 100066832859176)) (node (lf 14832607389) (lf 56630687883331) (lf 140754602934462) (lf 123159664394326)) (node (lf 89462576903014139050622984) (lf 8781650092566125297862) (lf 3391845) (lf 89462576903014139050622984)) (node (lf 97318524526761) (lf 140202833862815) (lf 12214919222) (lf 97318524526761))))) (node (node (node (node (lf 1204357) (lf 132504104607919) (lf 140202699612319) (lf 14630469639)) (node (lf 10134659219) (lf 864795044787617948) (lf 130307833036972) (lf 11275108392)) (node (lf 10805829783) (lf 118211393167559) (lf 70927023841401) (lf 14362280022)) (node (lf 128104447402149) (lf 132505178579145) (lf 3457383) (lf 128104447402149))) (node (node (lf 1351813) (lf 104465954168998) (lf 1153045214430625952) (lf 10201735192)) (node (lf 118208171548823) (lf 140200686117039) (lf 140203773485263) (lf 983092)) (node (lf 123705863954585) (lf 128107132035269) (lf 141303352131776) (lf 139653010145376)) (node (lf 102815948431523) (lf 14899929238) (lf 3416479) (lf 102815948431523))) (node (node (lf 1679505) (lf 66524279119897) (lf 66527500755045) (lf 15033171985)) (node (lf 720660063086346376) (lf 96718788228421268288241712) (lf 9445818464107210014928) (lf 109963645616186)) (node (lf 55528894341157) (lf 129207314768067) (lf 3375401) (lf 1966200)) (node (lf 11611234469) (lf 122610379350171) (lf 12885426181) (lf 11611234469))) (node (node (lf 1433735) (lf 104466222637210) (lf 131407546245323) (lf 10200973336)) (node (lf 981871590655615122) (lf 13624713411) (lf 876635) (lf 12885884992)) (node (lf 100617059360931) (lf 7449731143) (lf 3277117) (lf 100617059360931)) (node (lf 12819243183) (lf 15101304989) (lf 1966085) (lf 12819243183)))) (node (node (node (lf 1335431) (lf 132504104607913) (lf 9371950412022486253726) (lf 1106020)) (node (lf 1220629) (lf 35738356244535) (lf 132507192090855) (lf 11275272232)) (node (lf 12819095707) (lf 127007486173379) (lf 70927023808577) (lf 14630551642)) (node (lf 128104447402121) (lf 8855378520966094717072) (lf 3342703) (lf 128104447402121))) (node (node (lf 1237127) (lf 104465886920854) (lf 1603338648727093284) (lf 1187892)) (node (lf 118209782210711) (lf 140200551866551) (lf 8855513644349823500462) (lf 105565330604086)) (node (lf 123708011454617) (lf 936859236700815496) (lf 3416479) (lf 983140)) (node (lf 129204361715875) (lf 6510272585) (lf 1106053) (lf 129204361715875))) (node (node (lf 1417373) (lf 106115288719513) (lf 66527500738633) (lf 15435874321)) (node (lf 828750302635262088) (lf 106115691389089) (lf 9445818464106941382832) (lf 12483067962)) (node (lf 94569275629700) (lf 14027432139) (lf 3260721) (lf 17046683768)) (node (lf 12685025453) (lf 999920078253801626) (lf 14362001413) (lf 12685025453))) (node (node (lf 1695919) (lf 1548349) (lf 130857723322538) (lf 117657945423896)) (node (lf 10537361557) (lf 55530505150531) (lf 14020102025498287898684) (lf 119860189937736)) (node (lf 6715398561535624495238) (lf 16040730831) (lf 3473729) (lf 6715398561535624495238)) (node (lf 16040452267) (lf 123710025195727) (lf 1015813) (lf 16040452267)))) (node (node (node (lf 1597603) (lf 1387139475112755220) (lf 123710025113761) (lf 15704580202)) (node (lf 702645114753925252) (lf 69823216705591) (lf 140203907735783) (lf 12482723892)) (node (lf 14966841503) (lf 8486430125394151096454) (lf 70926889394241) (lf 14630748250)) (node (lf 6789194545579406164104) (lf 14832672917) (lf 3424633) (lf 6789194545579406164104))) (node (node (lf 6198790635083801870468) (lf 66524279136309) (lf 1612345848116068390) (lf 12885426193)) (node (lf 7896026205551422750854) (lf 140200551833759) (lf 141303419347177) (lf 123157516910646)) (node (lf 8265006124671624741008) (lf 120410416455883) (lf 3195149) (lf 16108011622)) (node (lf 1053937981860438178) (lf 5839069209) (lf 10201636888) (lf 1053937981860438178))) (node (node (lf 253969) (lf 105565532782744) (lf 128108608430249) (lf 1966097)) (node (lf 102814874558611) (lf 141300197728417) (lf 1693423836756508728) (lf 12483231802)) (node (lf 56628540137507) (lf 14027432133) (lf 3473717) (lf 56628540137507)) (node (lf 15906349229) (lf 1810525) (lf 15033171973) (lf 15906349229))) (node (node (lf 270353) (lf 35738221977645) (lf 1941613) (lf 10201563160)) (node (lf 12684894365) (lf 918844288368394372) (lf 140203773386943) (lf 13422788680)) (node (lf 1384489) (lf 14966972615) (lf 3490145) (lf 1384489)) (node (lf 8781505959783715651750) (lf 140202833862871) (lf 10201653272) (lf 8781505959783715651750)))) (node (node (node (lf 172037) (lf 1396149973103861782) (lf 1013431976714698912) (lf 1106044)) (node (lf 87421443301523) (lf 140200686117051) (lf 140203907735727) (lf 15033172020)) (node (lf 53330676293661) (lf 110514274869385) (lf 141304358772929) (lf 128657893703776)) (node (lf 8560118009301034107016) (lf 1761367) (lf 3539321) (lf 8560118009301034107016))) (node (node (lf 630801) (lf 66524279136281) (lf 1071984270166769830) (lf 14362001425)) (node (lf 88520954929289) (lf 9371806279240076607646) (lf 132507057660081) (lf 12214796342)) (node (lf 93469629776035) (lf 129207314784459) (lf 3211535) (lf 16108044394)) (node (lf 4094042157) (lf 8120967193) (lf 1089588) (lf 4094042157))) (node (node (lf 1302673) (lf 105016045559963) (lf 128108541313192) (lf 1015825)) (node (lf 120407194820755) (lf 9445602264933595480224) (lf 1024059) (lf 123158187999296)) (node (lf 127004935774371) (lf 15906480325) (lf 3424567) (lf 127004935774371)) (node (lf 7449485359) (lf 123709890977949) (lf 15435874309) (lf 7449485359))) (node (node (lf 1319057) (lf 106115557187757) (lf 132507057873101) (lf 102265856147496)) (node (lf 8117414157133615939732) (lf 56630687948871) (lf 1153061708313116862) (lf 14362116182)) (node (lf 89464347826477860678582308) (lf 123709085573321) (lf 3424613) (lf 89464347826477860678582308)) (node (lf 106114751783085) (lf 122610245099727) (lf 12483354682) (lf 106114751783085))))) (node (node (node (node (lf 1335429) (lf 106114751766697) (lf 140202699579599) (lf 14630838362)) (node (lf 10403094675) (lf 103916332482716) (lf 131957301805228) (lf 126455112319016)) (node (lf 12819112095) (lf 127007486189767) (lf 70927023841377) (lf 14362312790)) (node (lf 97318121824393) (lf 132506252353741) (lf 3342701) (lf 97318121824393))) (node (node (lf 1613957) (lf 104465954168982) (lf 59930430971941) (lf 11274616849)) (node (lf 118209782161559) (lf 140200686117023) (lf 140203773485231) (lf 1015860)) (node (lf 123708011454623) (lf 114912455598217) (lf 3195139) (lf 15435874404)) (node (lf 129204227498147) (lf 14430027926) (lf 3441021) (lf 129204227498147))) (node (node (lf 1286277) (lf 66524816023593) (lf 57731273498665) (lf 15033573472)) (node (lf 828750302635278484) (lf 96718788228421268288241696) (lf 9445818464107210014896) (lf 117660227125306)) (node (lf 95119098552483) (lf 981897982156300482) (lf 3408169) (lf 1966204)) (node (lf 12684992683) (lf 121510733373595) (lf 12885991488) (lf 12684992683))) (node (node (lf 1695879) (lf 855787295844155546) (lf 130307900137643) (lf 100065759117336)) (node (lf 1286173) (lf 13624729795) (lf 876603) (lf 12885917760)) (node (lf 127005338427555) (lf 14027448523) (lf 3350935) (lf 127005338427555)) (node (lf 16040468655) (lf 1008927827197264028) (lf 1966213) (lf 16040468655)))) (node (node (node (lf 1597575) (lf 7084346957107568115856) (lf 6510321697) (lf 15435874311)) (node (lf 10268876947) (lf 35738356211759) (lf 140203907735787) (lf 11275305000)) (node (lf 14966579355) (lf 127008023044291) (lf 70927023611969) (lf 128657491050586)) (node (lf 101716168319113) (lf 8855446076609906966672) (lf 3482023) (lf 101716168319113))) (node (node (lf 1368199) (lf 1515577) (lf 13134568226422339960868) (lf 12214255633)) (node (lf 6715326495144419672198) (lf 140200551866543) (lf 9372026984762097385646) (lf 109963377180726)) (node (lf 7084274890716363292816) (lf 1044945627757707400) (lf 3449251) (lf 1015908)) (node (lf 129205167055019) (lf 8120967255) (lf 1187845) (lf 129205167055019))) (node (node (lf 1679517) (lf 101717107875993) (lf 66527500738601) (lf 15436226662)) (node (lf 10404368998033204142098) (lf 141300197744825) (lf 9445818463007429755056) (lf 126456320278586)) (node (lf 1368103) (lf 13758980293) (lf 3375413) (lf 17046683772)) (node (lf 15906250925) (lf 122060556427418) (lf 14362386518) (lf 15906250925))) (node (node (lf 927837191354318982) (lf 35738222026805) (lf 1071986469458493610) (lf 119856968712216)) (node (lf 12684861595) (lf 55530505183301) (lf 141304358887647) (lf 123158724870216)) (node (lf 8486285992611741450374) (lf 13893198023) (lf 3522881) (lf 8486285992611741450374)) (node (lf 12819226791) (lf 140202833862875) (lf 1089660) (lf 12819226791)))) (node (node (node (lf 873787397950718084) (lf 11363464596172608667668) (lf 141302345490593) (lf 1966215)) (node (lf 1237015) (lf 106115691405495) (lf 132507192058063) (lf 12885426228)) (node (lf 8191210140627843104918) (lf 8486466157489704943750) (lf 70926620958785) (lf 139652607492186)) (node (lf 8560118009301034123428) (lf 1810581) (lf 3449251) (lf 8560118009301034123428))) (node (node (lf 7379454313395251101828) (lf 35737953558569) (lf 131407277777095) (lf 12886089792)) (node (lf 2214797335) (lf 7084410014100092207262) (lf 132507057856721) (lf 12214632502)) (node (lf 11208532131) (lf 129206509478091) (lf 3260685) (lf 15436021862)) (node (lf 1053944579064430763) (lf 8120885273) (lf 11274616837) (lf 1053944579064430763))) (node (node (lf 385041) (lf 1531963) (lf 132506789159081) (lf 1966225)) (node (lf 120407060603027) (lf 141300197695665) (lf 1040509) (lf 12483264570)) (node (lf 56628540203047) (lf 14832771277) (lf 3522869) (lf 56628540203047)) (node (lf 8707709976289488486564) (lf 68725987057755) (lf 15033475168) (lf 8707709976289488486564))) (node (node (lf 401425) (lf 35738221977629) (lf 68726792478821) (lf 139648178307096)) (node (lf 14832378013) (lf 1630279) (lf 140754603065566) (lf 139651399532616)) (node (lf 57727649128487) (lf 16040714439) (lf 3514795) (lf 57727649128487)) (node (lf 1450033) (lf 123710025162911) (lf 11275395112) (lf 1450033)))) (node (node (node (lf 303109) (lf 1396146674501730326) (lf 1153045214564941984) (lf 17046683655)) (node (lf 100615582834835) (lf 106115691372719) (lf 140203773485287) (lf 819252)) (node (lf 106113677910173) (lf 128107132035271) (lf 141303419248833) (lf 16107962464)) (node (lf 1400875) (lf 5839052823) (lf 3187075) (lf 1400875))) (node (node (lf 9887797121271134814212) (lf 35737953542185) (lf 127558852591782) (lf 14362484822)) (node (lf 101715631349911) (lf 1581121) (lf 141303419314385) (lf 12214829110)) (node (lf 1351717) (lf 120410416439491) (lf 3293455) (lf 15704457322)) (node (lf 4094009381) (lf 8120770585) (lf 12214255621) (lf 4094009381))) (node (node (lf 1433745) (lf 103916399583387) (lf 131957033337000) (lf 1187964)) (node (lf 120409073901723) (lf 9445602264933327044768) (lf 1040491) (lf 12885721152)) (node (lf 100617059377319) (lf 15906611405) (lf 3522871) (lf 100617059377319)) (node (lf 7449468967) (lf 14832853197) (lf 15436128358) (lf 7449468967))) (node (node (lf 1450129) (lf 106115557187741) (lf 132507057873069) (lf 105564391079976)) (node (lf 1302559) (lf 113812943986883) (lf 1153061708313116862) (lf 126458199326806)) (node (lf 89464347826474012186542088) (lf 132505178595529) (lf 3457381) (lf 89464347826474012186542088)) (node (lf 132503030849709) (lf 140202699612375) (lf 12886007872) (lf 132503030849709))))) (node (node (node (node (lf 1597573) (lf 132503030833321) (lf 140202699579551) (lf 15033491552)) (node (lf 10403111059) (lf 105565801250972) (lf 1957999) (lf 128654135607336)) (node (lf 14966595743) (lf 127008023060679) (lf 70927023841345) (lf 139652339056726)) (node (lf 128104984289447) (lf 132506252353737) (lf 3285391) (lf 128104984289447))) (node (node (lf 188423) (lf 101167352037526) (lf 1603340847951945796) (lf 11275477032)) (node (lf 118208171532435) (lf 105015911309487) (lf 140203773452495) (lf 17046683700)) (node (lf 123705863938201) (lf 128106595131529) (lf 3219847) (lf 15704342628)) (node (lf 129205167038635) (lf 122060220711062) (lf 3383707) (lf 129205167038635))) (node (node (lf 1417349) (lf 66524816023577) (lf 66527500755017) (lf 819217)) (node (lf 828746454143238280) (lf 96718788228421268019740704) (lf 8892402629997261095088) (lf 119859250413626)) (node (lf 92370051022980) (lf 1053955576194228418) (lf 3457321) (lf 17047617662)) (node (lf 15906218155) (lf 122610245001371) (lf 13422362629) (lf 15906218155))) (node (node (lf 1433759) (lf 103366643761306) (lf 131407411765419) (lf 105563317338136)) (node (lf 4093878293) (lf 111063963566275) (lf 745531) (lf 139650862661696)) (node (lf 127005875298467) (lf 14027448519) (lf 3408193) (lf 127005875298467)) (node (lf 11745452199) (lf 1826911) (lf 983045) (lf 11745452199)))) (node (node (node (lf 1335443) (lf 1387141674337476644) (lf 106390194929471084095471648) (lf 15436144742)) (node (lf 10537312403) (lf 35738356211743) (lf 132507192090831) (lf 139649252048936)) (node (lf 12819095703) (lf 127008023109831) (lf 70926889590881) (lf 16107913306)) (node (lf 128105521160357) (lf 8855446076609906933904) (lf 3375481) (lf 128105521160357))) (node (node (lf 1630343) (lf 35737953558581) (lf 1612349146718330950) (lf 12215001142)) (node (lf 7895918115861830975622) (lf 140200551866527) (lf 141303419363561) (lf 117659958689846)) (node (lf 8264866511433774596240) (lf 1044949476249747592) (lf 3482023) (lf 17046683748)) (node (lf 129205167022243) (lf 6510272537) (lf 1187973) (lf 129205167022243))) (node (node (lf 1679533) (lf 106115288604825) (lf 132506789404873) (lf 15704342545)) (node (lf 102815008792731) (lf 141300197744801) (lf 8658034793) (lf 128655343566906)) (node (lf 56628003282983) (lf 14832738507) (lf 3391797) (lf 56628003282983)) (node (lf 12684992677) (lf 120960977551514) (lf 14630469637) (lf 12684992677))) (node (node (lf 1187857) (lf 68723839311931) (lf 129758144315562) (lf 123155503644696)) (node (lf 14832345243) (lf 13490495683) (lf 141304358887615) (lf 128656283091016)) (node (lf 8486322021408760414342) (lf 14966972619) (lf 3547567) (lf 8486322021408760414342)) (node (lf 16040452263) (lf 123710025195679) (lf 17046683653) (lf 16040452263)))) (node (node (node (lf 1089541) (lf 1499191) (lf 141302345474257) (lf 1106040)) (node (lf 47832446984211) (lf 106115691405487) (lf 132507192058031) (lf 13422362676)) (node (lf 1318945) (lf 114912455614661) (lf 141304358904033) (lf 15033204832)) (node (lf 8560081976655523119240) (lf 1613973) (lf 3473785) (lf 8560081976655523119240))) (node (node (lf 237585) (lf 66524816023607) (lf 130857454854342) (lf 13422362641)) (node (lf 2214797333) (lf 9371810785588751483038) (lf 141303419347153) (lf 128655075131446)) (node (lf 11476967587) (lf 120410282221763) (lf 3326221) (lf 15436054630)) (node (lf 1417261) (lf 8120967241) (lf 11275378728) (lf 1417261))) (node (node (lf 647185) (lf 11584834534455803985946) (lf 131957033582792) (lf 983057)) (node (lf 120409073885339) (lf 7121298999747529801888) (lf 1024107) (lf 139650460008506)) (node (lf 96218610196643) (lf 15906513101) (lf 3359031) (lf 96218610196643)) (node (lf 3288719399) (lf 15101305051) (lf 819205) (lf 3288719399))) (node (node (lf 663569) (lf 68723839311925) (lf 68726792429645) (lf 11274715176)) (node (lf 12684861589) (lf 56630687899719) (lf 140754603065534) (lf 119861129461846)) (node (lf 57727649128485) (lf 16040845519) (lf 3375461) (lf 57727649128485)) (node (lf 11215841098488869093392) (lf 140202833862863) (lf 1105972) (lf 11215841098488869093392)))) (node (node (node (lf 1122437) (lf 105015777091735) (lf 9445746397716005126304) (lf 17046757502)) (node (lf 118207768879251) (lf 106115691372703) (lf 131407411994831) (lf 15704342580)) (node (lf 123705863954589) (lf 114912455614601) (lf 141304291786944) (lf 15033368672)) (node (lf 102816082665643) (lf 122609976533143) (lf 3219847) (lf 102816082665643))) (node (node (lf 1286289) (lf 66524816023605) (lf 130857387475110) (lf 14630469649)) (node (lf 88520954912905) (lf 35738356260913) (lf 141303419314353) (lf 139650191573046)) (node (lf 29140078370853) (lf 129206509461699) (lf 3326223) (lf 15704490090)) (node (lf 7315365933) (lf 1794139) (lf 12214902838) (lf 7315365933))) (node (node (lf 1695889) (lf 105015911211163) (lf 1925227) (lf 17046683665)) (node (lf 120409073868947) (lf 9445602263833815416992) (lf 1040475) (lf 128655746220096)) (node (lf 127005338443943) (lf 8707854109071898132676) (lf 3391803) (lf 127005338443943)) (node (lf 7449600047) (lf 14832853149) (lf 15704342533) (lf 7449600047))) (node (node (lf 1712273) (lf 105565801365676) (lf 131957302051020) (lf 117659019165736)) (node (lf 4228112407) (lf 118210990497987) (lf 140203706269886) (lf 128657222615126)) (node (lf 89464347826477860678582280) (lf 132506252353743) (lf 3539301) (lf 89464347826477860678582280)) (node (lf 106114751783081) (lf 122610245099679) (lf 13422878792) (lf 106114751783081))))))
set_option maxRecDepth 524288 in
private def p1846902 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1f402180410926120c263428180fa01ec11f8233050218d22dac26d058916c611f85a984da083a2c9c5170ca915561448260850318bc15082dc84ff0a04025827e8a9f059421c45458492088a295c4f509f20a943c04495861e125227ec041008601fc24184cc89a30a8c267c49b09f907d624c837d099505f615084f8803b093c00dc12b0191005e2f385550b6a1f3c00b4019860a10da00bc5e70b72133c2e587c10b8615542da87570eb616c42d685a9002e0eb41d885d30b8e04ac3cb84d10b2617bc2f183870846108400c83e107c60fe41fb85bd00a201b412582a103fa0b7200cc01d003600640be82130bb6153c2958545030207d43c644d18aaa16d42f387970b72007400d879c899f179c04a87c3099e171c1db85d30f4a164c2f744cf8bce1f0c26784d10f82170c2aa85b50eb616c404a85ad0b521e3c1d285db060616e40be85bd0496089c3da822482fb007400d801902a205f410947c38aaa16d42f387cf0f991f062f385b90aaa16d4122801d00361f1c3ce87978f8a179a3c8c44f0871173e2cb84d28aab1e442e385e70b9e0ec42e5453f8aaa14fc26945cf8f2e02542e747978f22171c2f383b70ba51e463ad85b1006202543ab85b90f22172c3e580c90bce007400d87970f821f4c09585c30f8e134c2c8852b0a9e1f0a3e0c7910fa2172a3cbc7910b961f44220875b0b62025401887570b721e442e587cb0192179c09187c10bb61e5c2d685a9060a01b40af819903ca10e23e8c5e7075a174a3e5c5e70eb616c400e801b045a093c2e182130a9e14ac2c883ad0ba61f1c26984410eb616c401887cb0f2f1e5c19747cb8bce1d6c2d887c10bb611042d685a9060a1f2c091806d0bc60e1c24b820109951f2e3ad85b10062110404a80c30f2e108c1c983308f2f0e1c2f14791812a1d6c2d880310f22031c06485b90b5a16a400b83a5011a0c0c17f83a3002a041c03681570f96170c0ff87968f971d6c2d8809501920e8c08385e70f1e176c06380f10b5a0af411f81310f4a17bc28587ca8f330e1c20c4791845a00742dc85e700361d6c2d882130a9e14ac2c8824f0b8602543c785db0f22134c28a850b0f32174a3c8c7c10bcd1d5e3c885e70eb616c43ab85cb075a0ec42e985c70fa600c43e847d3845a179c3ad85b1012a032409585c3047e16e23abc7910bce1d5c3e8c5b50f9f09042dc4757812a0e941d183730f2208b42f3875b0b5a16a43e783f500da16e411f82330b8616f414e875704511f3e04a83a507460dcc3c8822d0bce1d6c2d885ad0b52005c2e983b70b8e0bfc01880c9018e03c4083808d026201b42dc8015059e055c11982290b791e462f387910a021f362f385b9003a006c109854f0a56164426980950b9e174c1db85c70f1e1f042ed4495892a10da3e5c5e7003a006c3e0879c8f2f1e5c0cc479d8f3a134a3c8c5cb075a174c2f185170f211f260a682188b4f169c2bb47c78a2217aa3e2c44d0bad0bde17b842e8f87085413b85ea8a7f14c42cd452980b214a429f47bf81be0f423adc7bf012a172c2f383bb0eb51f0622185d68a9314c42a4475b8b9e174a2a8c75b0aa11efe1da85e68f7b15e42a247bb880a129c27a47b9860e10da3dbc1ed00d91ed60f6829f00d915862b082788f67168c2a747b187d20e8a2bcc5a30af1164e28185ea8a5b14b42c947af8b2616542b447ad82260ae22a9c3f309f1151e10582dc82fb154c0be852f8a5e151a3d5c49309ed16862d185a08f531da42a647a7870e10823d2c3f307451e8e1a183d08f430f5c1e6479f8a6215523cec5910b46153c109479b8afa154a2e7c3a307e60fa42f784df0b9d1e661d183f30bdd1e5e22a85e28f2b16042c7479387fa0ea23c8c5ef09aa17aa3c7c30707491e36227849309951e2e28d83f308411d7e3af854e8f1309c410747878a06134a2c0c5a70b011e061ba87808f0b12a41ba806c8f0706bc238478183e201b229dc53b0e36135c39047738af21d7e2d185908b1b026404b875e8b0716342c1475f82a605543af80008edf0abc20384fe8a771c8429d876f035a06bc0d386450c0e175426a84d90e461c241a183410676005403680510ee6037c15780f904c51dfe131811307991dce29d876f035a06bc32286070baa135426c87230e120d0c3b980150ef3037c1e6457d8a5e15f23b8c151043114ee3b887790ede06b40d386450c0e175439084d90e12037406b87730a7601441e4877b86ba11a23bcc77b07a21de23bdc76f035a1de432286070ee21dce201840100d91dbe30386450ede1c8c3bd853b08e21dcc39084d90e120d04036877d855a09a23bdc76f0e461dcc15782688ee7191430385d50ee603b43bc80dd0eea14ec3b8477588d611c40e9835100a11dce32286070ef20374130877308e20d04390806d09aa1dd23bcc70909b21c823bbc1ed02751dd615687228ee7042c322860703e201b425187718e461dbe26a87208a771294251806c8a6714ec293c03d0a4e14ca3b6c34308dd1dae10c858f0ed3169c2ab476786821d9620083c88ec70bf43b0c33d05cd1d7e02c85250b3e14ea3aec53b00b11d6e29685a48eb30b8c234475782ba01b403c807b0c4609340644755847e1aaa3a9c7530df20edc3744753875a0ec437647518e9e1aac11f86908e9f08cc11b86948e2f1d0c39484430e651bee37d83ad0e2d) (ReplayFast.packedGroup 6 0x21a6026804b0905219e06b83ce90cb0b8418a486384d20714143486184c60714134485f8202106a42ec2ab04c1216e26d853b0d912166322800b0012172242bc3cd07a203e41a7805090ab146c2a94853821202b2428c0310659213e22684d2909b002c006802a903f090440f484b891610e21d9c3bd07661c0a424c3850845211e2c884d2908b0824264475f8ebe0842421c3e910392106095841c907f0c6417082f2907b0fd41f888208b2b06040a086468087165403d807f0086108a41dc12b0bcd20e6171834d05e515462a88210906f0f2408683ce906b05a421f483382c6088a418c0eb010a024a417c44902a21dac269482384aa19bc411482d8776198a415c08f01f518ae3158009001a002c2d14829875a1c1a413c4450855209600585648f73002c2e04541814a031a29ec44f0f71077609c81b0830301c403a818083b7076c0ee817a83ef069423540cd819a150429e81f6904713843a64821801a0024016481f8282113429fc53f041d10b60a0842c8f530dbc3e04585891610da23cc7a90bed00f623c803d0b091836325860d0a65207605283a290370294112413f827e083a40cc7210e92205e1d68704902b2054122823f0ced205633e82410d29204e409823904821a42409c677046619e22fbc26d0bed20460d0846c901f1014203800c86d30da41b9832e901b0a2c13782c2901706bc2404809875a19fa403c72f089a1a3a402c1eb03de04ea401c165087d20063f384688fff01ac1b784710be606c23fec4db09ae1b3a3fdc02f00560e92058c11101610e3e1b4838e8fc30dcc18a470d89b2135c38647c58e8211d439746f9821a0382376c475084d1b1e39d84750e5110260328061081119c625784b308d119be26d84d50dad0ee61dc8671076e0ef433746718dda0eec33443b98e3e19c41dc86f08d330bc419546078c1e181a30fc111016500d603c80348c37003c0f381b10082002230bc6b50bf61a42307c60f0df20ed433745f980860f742fc461581520892309c4d909b61b1a307c3ad077619aa305c5c9075a17b2303c71f0e060ebc3384605804200941cc46018d361a641d686a28bff00bc016843e8bfb11a42f984848bf705043c445f987820f7c2f980508bef08f42fac141041d17ce23481c708e1179622287c4802b179400a45ed8b9a18022f0c5c50bf917762df85f88ba317b430245c98baa17fa2e0c5e90bf516de2f885f68b5f17842fa45ab8b9217ca2d1c5bb0b4516362d9858c8b0f17742c345718bb215c22b2c5b70ac9157e2e0855e8a9717442a5406d8b5e01b2014c01f0051008e01187e0806b007c01a4033803e00ca036c5ab00d90036006806c8017002c0364009801201b200ac6150029180630080148bfb17f400a45f98bf20052302c61b002917fe30380148bf7185c00a45f78c3e00522fac613002917ce2ff80148b4717dc00a458d8be600522c3c60f002915c630580148acb17d400a455f8bf600522a5c6050029018e031801480c3018400a402f805e0052016c02d002900a6014801480cb019400a402b8056005201ec565007901662b880588a6b161c29a453d8b0e152a29bc5a30abd016629e8058807b14dc01e45358a6a00f2013c0270b1914ae017852a8fa3092c3e844d18a321342140c22d05011e16017878483ef01d40fb47e183861f821c7c07f071d0c560178314862300bc1884313805e0c4a01ac02900690e2603f8388871b01fc1c6438b80fe0e2a049c0210125083603e820c825b01ec096413380f604ca019c02900651e060178780815b00ac05640af805602ba058c02b016105ae016816a816700ac059414b8046052a098c07b026105be016816e82e300b40b8416d805a05b2179c02505e505260118148828f008c0a3412f80f604ba3e0c34d0f811fe602782868fef0d041e447f5868211a23f9c341093e11a23f8c031065d1fbe1a083788fdb00c406547eb81ba098a3f4c10d04c51f9e23d847d00a114e629c80588fcb0cd4234452587da13e21abc4c506ae132a0ecc3e907410006292800083af07640eb82188fc709ac13047e1826e05223efc03101911f761c0841a8fb706bc13047d987fa13fa097c10101d204ba00ec03100391f5e28e838709951206134826101da1dd223fc47f009e12023eac16104451f4e22184d30f2a10ca3e8c29f014208923e7c2350f9b0a2c10c47b7805a1eda3e5c49b055a13da3e3c2010936132a3e2c1410f86169a2cec61700d914e62ce85388f871e6c10747c185c60d1a3dac23704351e7627f84f50536148a3cbc2ab0455165603f807b084115ee2ca857a8adf135432e455d8ade15723c7c011010e15b22bac623014a18ba205c40b074515ce2ba85728c83004406f856c8817025410d4043808618f4320840a89fb01f427e46418cba190432c478d8ca21234264464189b219041f6875b875a1912205c04300be016c20483d70815010e021865d09aa19822e3c2f50b8d178e03d8079045a08dc12385e30c5d010e01f804307e60ff41f245a7828210a22abc5a70aad1d5e23984268bdf0544218455b8b2a156a2f3c0a5049603222f1c6230ba7029406445cb80f601e411682470192188a2e3c487085d170e24384f48b3f1dcc214416782ce10fa2b6c34707a114c6298856c85db0bb421345258b3e14922dec11b0a6714cc02c45b980fe)) (q (ReplayFast.packedGroup 6 0xd0c19d80d701be01443bb80628ca3059409d464d869e0d1a324c6cb028219ea30bc6170cf1191608782b48c7b0f441e480ef01c118e619482e5062918d604380e08c5f00fc27c85a109e9176601f80090bb1189e18d831f06bd188e1b2834b071918360ae822281e304c409980f10062031a2f1c03f035a0d6a2edc0f7050d175615885cf894a13da2dec1f1095516e618183a08b4f00fc005800d001217422d0c10f0f01164e018819883df07bc037457581560e8a037c03f00dd00b601f8407101e002c00487fb005a00ac115456f848221c22a0c5db0c1913f611e8540808b08f4022449786ee1ffa216c49710410a4e24e843e8453092411441dd83ce077209bc36d1111008609b8020850b021c4294281807e002c004800d0b0d046601f800b001200342f04019803201fe01f8009001a002c212407b811a022203cc03f0f6d01be00585d480bf0a4c10c405d845e083a02dc1190b7900fe01f8648808708c40a087c3085900fe01f86550cba01e42b7866100fe11d428c863500ba016c02f862b04ee15bc330803f0caa146431a8659047e12bc03d85010f22188c0218645075a0edc31e863908aa14f4313864d0282007c037862e80ff01e42b78661007e146431a807b0a021964021864500ba016c02f83ad076e18f431c862b0bc611542cf862680fb06bc235407980fa15bc330803f0a3218d403d85010cb2010c322807f00f215d42c88579076e18e419882e9084d01f62b7866100fe01f423984750ca2131a03dc6590ade198422084430896193431c86550b72161418385930c7900fe01f844109f900fe32c80430c8a1974287875b0ade198402e805b00be18ac140803f0c6a09dc03d85910af216843d9800707a6109c10882e9110101ee02186450a1e15d2020c57d0b9d00fe2b7866100be017402d862b0502010c322865d0a1e1e44311803f049e189c2d38846807f01f403d8041007e0a1416f45a78af21d6c2d3489582b2088a27ec4fd0ca91d6e2b786610eb61952449c3c704c522462468519111f0a6c27b479180861e4432244fd8ade198403f807d0996123427e4791877619622d6c2a10a8909ce2498790842b15e4213406f814a110c2ba85910f6615e403d807900de017402d85ad00be030c064808b049a18ac1398627028221c44138215069209d413b803c8aeb010c32284d3075a15d2446c245109d222e29084c891130b9418945cb86860f222bac2370b96091c2ba863c910f037c133488388ea10a23c6c0df079d1d6e03f807d08e611d43c64651891a1942142c2dd05360a122c9c75b008715bc330859300852206045839890e7032c0648083016521b619788650661215e0d7846e8eef118c0e8877706b5213615684a509fd20f61ae80f900a12086228847782be10e2176c47705d9202e15284f890030a8c27b47fb8c5e002c004800d0bb91f9e3ba86e50a161d323bac5030a221b9a3b8c3870a3a108a302c86d079917fe311800b001a00242c645f9845e08622f8c0f7012517a63b886fc8007000c42b45e5800620f22ecc0031099175600188208b67000c40540638006018a204c0030811152e00188008a7f000c2fc406180060182015c003005501960018064805b000c016448180061fea017c003005d109600185fe86b7000c24041db80061f9a028c00300a1070e0018774829f0d6c1794021838606c200fc2330a7d001e13b84ea800b053c0ed84308007000c00280070ba218142a58021000e001400185d50b82182c1dd85b3084a0294125801e8b9b128443945c5893a13da2dfc48b08d109ce1398143042916ee18983a88a8309b42f2416d8a8205b22b1c0e1079915060f78882884b1504010440d8682123c23443e587920ddc23441b989fe12bc27c413f855613fa024c519054213da010c0210b750116139813e804b06e416140218006001c00280210b9a158c2ea83ad0b8100862f488810b66158c01280a3003f0114010801f018621ac1d14025800e0014001802510f217c2023c451087100962b1804707fa0114012802100920f941cc406d835a09a2023c5e90ac601140988047000e001400185d1050e01b42f485c504ee158c2ea8513110216cc2df822f0042007c00380050006030c04a85c1043615642ad855d0b421ecc2b4859b041e0b14269840d09d610942ec406d8bd217142df8047000e001400182890516157c130806d09fd220e0f3846a8efb06b43be45b5845e0a2c2da406d83d601b425181b28a970f5c26c854a910322042ea8563800e001400180250042220c2b1488584ee1742441c007000a000c26c85d09103001c00280030776170243ec48d002921ee0b5843e8bd317a42f88007000a000c43cc4d50ba121de1b6843e8ac7152c1eb83988a6b03741e6427984f214d42b145e990f621dc15182a500da10141fb85e900060014003860a90ef000c002800710ee21e427b487b90ee0014001800710f213d243bc007000a000c43b82a510fa17b4203887a90ff100c1e4487d90ee0e6c003800500061704152887d09f20fe4305487d800e0014001887890f713e443cc519002921de43b80070006001424d801490ef01b400280070006126400a487583fe07ca114c15d053a08a2439c1ad08d521c6226859f8282167c269486f8226043413245418042007c2a0486d86de0f3a435c1070261) (ReplayFast.packedGroup 6 0xfec471c00d00121202470c31905c20c42057c087015d12fe25f84550a32051c13f81d48eab140c2e0474f8e9e1aec11786e28e9f1d3c3aa45f78ab614b4269821b0d750b2e16682ca81d7021407544e58ffa1b54272873e85970b2c211418f8daa1a9437285f70d19010e021885300160aec0c748db8dba09dc34e418f831e010c429800b055a06d20c7c04310a6063c005488b8e861d142818746831f0aec0c782268fdb1bd43f3c3b10e0d063e15d8043031e019c009800f0f8223441e480e101d603a41f683fd009a02cc179832711b91c0e0f686f1835204ea367c2ad055e002a363c6c70e89199e33384d2836b236c0da46058cfe223436c45098d1e223437342bb83e207a423542278cde06d6445874c831f0acc158800a8087063c02181b506320c8c113834108d222fc1e4422780d201ac15d82b7001e181407080eb01d2208428483fb07d6089a284c00f0742106c113c25b0a122384367815904921fb405782268d9f138436a867b0d96238c36740eb81d60382376c8230da10eae3a986f10e060eac38f46638a121d2c376874c836b01a40c78013001e0bcc02680e10c09010e0c7806b00d2003c17484010ece0f24302833306da0dc41b280e1009603ac07488eb064e0e8420d866309ea010c0da852308b20b343f68606836b06d422a851902961f9c15a40438882113c22981670e761b4439487450d121ae423a8271008523ae00982f28b43168434042a1854222d246fc31907411bb62878722839310ac376869f02821a1a0c7c1c906de215c0c788df07f60fac445825a91d3204c26948e7818e181a445c4d511cd1426284888b0e91142628185090e4107260c7860511be035c12f801307920ccc1b6834106e20d941798327089e11540e484190a02239446d88e789ba1cfa472c74b0d1e1d043a6872f0d4e238e23a856e8393014412a82e90742096c1cb81c9052a135400241c980d601a415c8521026213240e487e78276088446e47758eea1f9a470c4dd0e79237e30280d700d2004c200876506660db41b282f3064e0e8446f85170831237e00782ab01660a6c098839711bb030c30347c58f8a1d32445c5050e3d0836106888a8f8b1c8c3a5868f0e5e1f14353850f0add001639686190cb61cdc34686bd000a1a9246dc4d509ae1d02414c7450d8e1bee34487290e8615bc350418f831e2292222c6fb0e55096e39188290e95063e0c7825b0c09063e0c7840107920dc427a4191888a1d120c7c40105360aac0348013001e148c1e4833306da0d94179860507420e5c193825f01ae106c0598051025a031c1288191031e075246cc0510676152a46bc10f021209a246ac109010e02ca469c51d0ffd1e5622184310f2a134a460c00b1181212628e884891a318143e083ce8eeb1dd437185070e95233e24e84fe919b0e841d1830f1197028c2ec48c98a3213da407c00900290c260068309101d10ee253843a808f124c02348c7868611a2462c2770589230e0f7843c9183002400685b6917f0ddc08981f100150ea605483a8917b0c341878009005d22ee079812c8bdb0034004800b0bd922e600488b78016005245ac52309e9203e40783a8913b0fbc44e48b38f9613dc24c85d8916312fc25981d48d570f341e480d706760142333c6ab0cce08dc33246ab848e08ec35541ab8356002a457c4a909ed20f625e841c837b09f413d8050804b06f401246858d0a1a0c22487248d0b110c2268684807f00fc41e4003807e000a2f2c03f0bc916ce01f85b28a9700fc2a5400b807e002a004c03f0011003601f800c901f00fc407435b807e0d6a0edc03f03b514ae01f852a8f0b00fc3c24033807e00ca3c0c03f0f01014601f8050838700fc0e141bf807e098413181a701ae01420a1c443028610a40df820e88770c1421d48ad807e01bc004800d001600bc21d48ab8886109a2e9c24d0ba5209601f83df07ba014240dc223017a08aa3f4c1cf029103b63d283f3015202ac27f83a106ea17640dd81eb04d203b407147b9849a206a38ec03f001a1ee22cec03f0802100c2ce45a18d66054438c4355883a10841aa838a8aef00fc00688248ac300fc113843d0b4210e22a4c37107a21e4c1e4853981de18d2222c7430a1e1c7215fc5110dc106ee156826103d613fa0bdc1130fd100161188151088a050421585770afe16043b485490f3e10c42198219043a00140bd820f04260d8c07f81bb057e039c29c856087c700fc1f083e300a122a61ee83ce8e2b229c3a684d90e29229e26a84df0e2522963a284d50e8d228e237846903d606c2450c03f00160024006855e8fcf1f9c3a4489f86da0b941a2433f80260cfc0d9489d807e0cec02883db01a20f3244dc4a909fd18d6084863491330c3c1d0489781ae099a444c1a708d5208641086a709aa1a92440c10f0745164e22a859290eb00c443948538226042c1e648218cc620841fb84050c01211e01881929043198c089862b055a1a4c26d86a48cc7198c35047ff82561082331c6a50cc612343e1c4d70d3d198e35284f50a2e1f0c34d86a3077618041db83a30cc60e8434b80a3060618aa3e1c2ad09b61a4a3dbc3f70f23126427a44cd88aa13323bbc0a700c11d6e08780888137026c0304413807e104c09481db0991198605380db011119760898439086e0dcc03c4659826a21d40a54655807e))) (q (q (ReplayFast.packedGroup 6 0x14042928190924f06bc134492587da06e246cc00b02c61bc21e5c0dd07de0f2a378c6f100151a4624688d88cef19dc2f78690924709bc46887c100d203aa3e7c1510f9d1ba61f483c8897f088c05c822a876712fc1d983b50dd10f961a083e483f707ec0ea4921835604ea43ec6a7047e1b9a256c46b03de21f4256491f879a0f3c20087c091bb034402846d9801203543f746af8d8a1abc36c828b0bd121e628785a685b311ac43c804b01aa018c0d8412f85b20b6c127812e8ebf01fc376c803084904363af84d28107020c01540498092139408688dd0dd923f623481eb08dd199611982430cc923761eb83ed0ece0d641e483cd06460cec20d810101d221e648987ef90360142086c049021a1bb23b9c75109a515160a2819289db068443c8062821b1dcc02484e509da043422b832306320c9c00d87ef11fe100c1cb88b91036100c25285fb08d211ac27b806302920f1c0ee81e10a4602240c98545049e02c243cc15702751a7635a869d04660842419c5fb00c51dce02484e509da043422b8319064e006c178877307220e5c1d083c9079a0d0443c88330c6a031c30348a9828a04ea063c0c3018e093c098487980ce12b42fb483381a2035407480af016623723b9c3910ee5208e26d86d0903712940d0846a8ee71394276810d0092115c18c88ff06461fbc193801b079a0e5c27f84a50ee6040408488dc8ee70adc45b410d88a61fcc41c82f306b211a4454804d0942043448944ed89ca012422e84590632006c3b986ed0fe6171420184ed052611ac0f3807e8ee7139402484590036233c37640af91fa0574111822b049a02ba34ac4a902be10fa33ec4ff079219261b887c08bf706ac235420d834a11ba024c0490b7d05b641b833b00ce17dc1e6811107de02240b6820c8bef034406d816d00a116fe411866f0da916d63b98826844f089c2d3426f8792247c1e74235907216fc22d404987220122113c0090aee228438e862b0ae221e440f4049844e123400d88c90092006c113892112460c6447f832312221154193848d05d2110428a881708d206e420183c7072e09fc128823510e603ec05888d9011207dc2d1826f0bc108d612881170266031c04a85fb0da61a2c35d86e30d460a2c11a85b50bee15a22fdc81311d216442c785790f661da42fd86cb0cf6192441386cc8bf7185c10d828b0dba19f42fd869482db07dc03040498036089c49089230646244422a8767091a01240dc84f7080619c423583c7072e09fc40d88d903ee06840b688329037012c07d81dd103604ca137c5650ae2157c137881f0b81248e113848d107211a2490c44f0b8a20e4338491f821a03aa48ec7050cd70ed4339466982560ed433a44bf8cd60ec43344227897e089a48dc3230831246637a874b076e1c8a487c0db00110d6641c82f306b20f22473c1410d4912fe4878323122212fc18c88ff08aa0c9c00d88e70a3206e448a849b122f080c26449158802100c3ac491380120382488c3ed0a2e0f5c20c48e78372100c1c888d101d6235412888e6902f1b543a4868d0d7a1b9411c828b102d12fe00d81b90806100425f8049093607bc41948fd80de20ce2ec822a897f006c0dc83ed121e0c6447f8819003606e420083ed0806243c18c88ff0eb2006c220890f08aa0c6447f82e903720fb41c888d105e2126c27b883300c6021c06a822b00a2079c25f48338a2a20cc1168445039215f42cb84d311f9243e41c82f306b20f24486c3ed12170ff41d549098a2e0eaa00dc3910035241e0f481e303a9241635a82330d39240e0d3846e92031154179425f8226097a475c00b11d51b6e1fe88ff0f0213d228ac6db0e421d2428a86e48fdf100425187ee842b1b1c3a284d309ae164410a87268db71b6c37185130e3d1b6e28785110db523fe1fe83a091fb136c36948f5847220ba021c0110686010a451c3db00a121f609d80628fff146c3ff42bf8e860afc3a2487984e209bc34a48178d7a1cdc3a4882f0d19143626d86ca8a0b1414390850d0dc9141628385050db51fde21387288eb316742c6c00d092f002c47f42cb902e1c8212fc06902161f041e8404387a203bc08580e08037125c429801b059623f447688f50086097c177851f90f216da12fc83904bd125e429801b059623f447688f5008613cc1fe840107da1d6448085c08597214c00d88f50086172c3bc86ab0792069c41c8323059611ac017802b074e018c032871d0c16106c20c82cf095e147a165c04311ea006c3bc86ab034e0b2a204c23709a50b2e2e5887d08d5097e237825f079d0ade3fb8008803723f402188f510a6240c15b801b092e002215bc3c90682228427088c0803723f402188f510a6240c15b88a3064e0c8c17788eb00ca00ac20485ed05961c741da801b0b19228e41c83cf01c2012c451490391fa010c47a88530ece003400485d9005e1e4c38e890307da182a481c63d079a20e4070832301d2106c3054901801a23fe004860a91fb0aec47a48f18ef223c41e448ed80120dbc3c647558e9623b4269467f8cc60fac460800d00121d542d345e98d5e17a433f48fb902a134a10fc0c3043e032a47cc8230dad23de03582b491eb139402188d101be23c442981b5055a1d9400685a709ae16ba479c2ef075523c63e082e300c91926324869291df1c141d886f291db1afc11986a691d7) (ReplayFast.packedGroup 6 0x182106c3c501be08342db45358ef216dc29a86c88b5f00f42d7479b8ef2172c2db81af0fb6099c08580d703b61b222d7c74d0b5e136c36b891709c21e6c364866b0b6e0d043df479b81ba24bc0d382668cd71b2446085b7035a221a215c42b0f3601722e3c89701ae0d260f48262807b0d2401e85030a02198c3ba889307ae1e641c383e908461c14095866a8b83003442c451f83b6124440842bd8b660af42e0847d03b60d0c4128866807b0d2401e851f09aa171a4a0c3430a96035c1ef83ce807b147c01e845509aa2502374c3d70dd125061eb83b10dd21c1228fc03d08aa1354379427984f20f42091c44107320ee41e6851f1062048c075493f80ca0d1a364c40d0d92002a2f0c5e102321b2624885fa8d5b1bcc2e3c3b70e41152e1a182e70b8e152a34bc4db0d910ee626983b90d2e0edc356493d828a06940ea4939868617ca366c4db0d991b0e26d86c2922f11f410948c78676215a3adc5130eb60022270c343081a23b4445403d807a0d2626a8748857b16cc46385c084f3215c06f85c0807b00f426a872c8427209435541438686245a073c6930ade19ea01ec939036a110401e82bd09c213542f5865b0d1a1a9447382410ade134c2c885790f66209c0a18213041e0d240738278837f06f40df493b8776188201ec45f09aa17ac32d868d0dca1a94473803c9273135439b488d88f60cec1c182f107ba0d7a13ac07300ea0b1a022c0090aed00f62b78245111a16442bc87b3041e01144138275069200f2422c1db1089104e2488203052e104c16d493786760d7a3abc44105d21d5c00d47a782561e9a49ac10101d204b23ccc3d70f3124ce0a0888287730ee41d543ef87de0f32498c09d00551ace07783d087730e8440e83a3026e0ee41e483d107b618d2356c69b04661aca34bc69704661ab2449c6f3077a0ec4339870507d20f5c44946e987d21ba2497c82507991c7615782ab055a002438e492d81ae0a1a417c2e700c51c7614482ad05360abc3fd82810e3a15dc2d38119047220ba495c4010f2120be288882e924b0aa4153800a923f09a40f980dd0015245e17f82e692030f341e480d7066e0142289c0df0a261de2479c0dd0007218400182628ec71d8c03248f180121c722d5c00b001a00242f683b10b55228e35583d987b2228a476c2bb0922178a2ddc00d0bb216ea19ec33d0019224e095851e908b211402846e98dd204dc1d045dd839e0a1a2c3c5dd0b0e170447a85649117003406e83d0909b114c37d483d839607ca33fc6ef076e1c6a1d3c02f00560e9a2e4c1bd04c9006e1c8801a8b6b0f0c289c861104914160d1826883f706f40fd805085c7013437c83ce83f314143a687230a261b9a00dc01b05c607e41e4451f907a106a256c69508b907e600d81f907fa0fb447941fb833e07ea1f2c15d03e5060e0cf818303a90bce0cf826083f3006c17181b502db20dc1f288fd001901260ff86ec8037006c0b6804903f108d644583ed032107e6292888a809305b40fc8049003608d417986ab04f61c943ba42f3803601240fc816d046a23c41a681bd0eea0fb428a42358fb608d43bc85c10ba2140c39285b6846b1f6c449878d106e17042e880630a1e19fc1f685c882db07e4024801b095a05b4426816d003601240fc84ad0b6a0bcc00d8049112612b20b6c04903f2147c0b68901069a23c20b6c51f003601240fc84ad0b6a08d4220845b064605b22dac857078e249a0b6c2e911e20d340b6848d0eca11ac2da81a704fa01420b6c8f1078e09a40d381ad08ce014413e80f70b6a05b4476451f83f2012400d87db095a07e4024801b0a3e123444984688a3f147c1a681be909b23c41a688f1078e249c13481a7035a014407b8015109a23b228fc78d0a3d23c61e7825d08dd213608880888ecb100c06f877d11d912b60fc82350092006c1e483cd0d560d341a081a70eca240413081a701ba1de40e784ad01ba213445b476583f2012435581a7079a03741e48341046a006c174844104c21de413d81cf0b6a16cc402800a8b6b17042d185710b0e159447d81410b691c9624684fe8ddb055c0f945af8e82135c3a642158e6e072439241f9836a16bc024801b123e03740fc8765042a1bb420085010f96002a3b2c45510721d94005849b0352055c10081f28ddb07e402485af046a006c220845b06320c8c47f82151222247c06b825505d2245424d81a904c209ac33e828703fa07cc0b1800509ae1a1a33ec49b0a32245a10ac01b0cf907e602485af046a006c220845908ae0c9c48f80dd0cfa1004005815707da035c174819105e201440a281f9032608b410a85cd8e7a135c3a445af809223c43d4878d0b5e173426e85b68b9b012447887a90f1a018c1fe83ed12290bce3c68014846b012400d82f30fe6173411a86ed035e002c378c0dd04d108d6227845104691bb617980490b9a1bb400a80df11da04441cb80888ddb1de400a42f3809224ac2278359107220dc22084510f1a006c376892505e6013c0a586f107f60fac1d546878e7a1c9c34f86870d6e050400f492585d217042d180630ae215940a08241085615f42cb867f09a51bb622788390f1a24943b2849307fa238437689149257012400d88d101ba037c0da867d07fa10044708015001612a43af46f18de205940054929834604ea0c1c18303e5239e473868c8a4b)) (q (ReplayFast.packedGroup 6 0x183a150c06907b6148c27782a1059a0b3c2dc83db081721d430743db87ae1e841dcc0eb07310d7602d803d09460d041dc85fd06ba0f221dcc341007a128c2344227844e1cd215ec2af0a2601820dcc10101d2244a091c34f07a1016e02d803d024606e42ce85cd11da076c06b877c84f3167424d82ad057a16d43b241b9807a06e402d803d02460ab415788f104f224aa17bc34105ee1acc3b343898682198a13cc03d00b6048c3a482ad055e23c4259827909ae1cf213cc34109c209e20ebc2a50546075a17bc1db08190bb624d84f6844f1f3c35d41d7925623c2091c05b01031b4c26d874880b7020401e805b0a320bb41f683d70f421e641e4883902460a6c06e84fb0936126426b85a6824700f428c81d70882048c2cb84d70b061cdc37982270e090bb601e805b0a32075c16584d7010300f402d851903ae020437f82ed07da1e641d886ee85db020401e805b0a32075c17b409f801600342b8405b807a0bb41f6803d00b6075c176809f0f962452176c4410712115401e809f01020bb424c871d03710e2601e805b03ae0204220838907da09c4398869f0dbe1bbc37f823f09a6165c2c18226871300f402d81d70755016e01e805b07fa145c04082f707fa135c16542f78e360eb437f405b80b6115401e809f095e020422082ed827e0bb447d85970b0606dc26b87370d4a1af434685ef08c215ba176c73f0d3e0b6636f82770d0d016e01e805b01020f2409b83a104e2145c33f405b895e00f428b809f0102016c484427189ae23ba0dbc4d70e59016e412803d0ede1f6409f8289055a16ec1b081b708821d4426985910b1e166c2bc87690a62016c26b840b0d79016e39387310e7e1a7c32786110bbe1b7c38d86ef0d6e231417685f902aa016a12bc913001a15b2113c5c305ed075e1fe81b90db606861fe8880833b1a0c36e87cf0d69027e2728081807a123404084b3096a076c04f819d07da0f6c094841e833b00f436186e909ea1004400858c81fb002c305409f810211f401e809f01fa0fb445140fd8102076c04f80d7007a123425986e908fa11cc22083df04261d9c1e784030eca0d0c07381190c56002c1d5823f0ae211542cf857681cf0ab42d98062813f03f4040803d091a12cc37484730ece13d420183ed0756115407384db013e205a073c0e70d9503f604083df03b5027e2ea85a681030204380803d091a020428c86c30d921d0404f816d0ece13d41f680fd08aa05f408d85a682fb1464400411b8012228431585770ae209c440f40fd807a1464246845b0712082c264409f807a14643a0848d0d861b241eb83df108a0e2422a837d0a7e1b0c0be84fb05120a8c0218586810300f424680810dd2027c290845509ea03361f683aa813f00f4040809f019a05b420186c907da100424686e900360eac22a82270d92051c0b6806301fa174434840fd84fe123448384f6819b123429f409f807a1c64040c03d0a2e168c4858565097a006c01e848d0102172c3b383cd126e0b62040c4410aca168c01e85170772165c2c185910f66116c0b9827f003612341df83df104a06dc0fb81a109d2027c39b86e50daa1a94390826d047e16c42a5813d0abe22c4040819d037203f42cd85310b1e1da42c8853705120acc16182c504ae1af40eb811b0199027e01e85170aca168c04f83b70d2d13a62068009001a157a0d0c825088215942d1803d0a2e0ee42c887b304fe068409e872505621d4427486e50daa16a435244e98af2143421484db09d21a4c00f86a88b4700f42b2827f0036123422a85a30802100c36481470a7e05b4113888d00c6068402885d1811e0e620d0c1a11161168e4468565007a12342d185cb0ece0f3416cc5f70d920b622d1c03d0372209401e856504fe115424681f7028e22c40d0844111f6163c3b488150a2e0a24021855f081a0024159810f102e0e8c34b83ad0bd1159601e85170a421154485848d1112084a290c03d088223ec40a86fd0b22209435587b30eca05b43b384030bc21b242d185710aca14842e843898e3210041c44741809a013c3484719891a13d20b6c34302d91c06448803c8dfb00f424688888b0f00242c3455f8abe1742374c3fd09e91b0e152840309f5157e26d855e813f1b0c379402b813e00aa347c82d0d3519ae0f3813902e119a60e781cb032508361c6832a807b00f410687468cc717cc10945f58e320eb437e45af875a1c0229ac233043514260a68245835e04ea106c03d09aa1d12097c12f04c500f601e874b0dd200f447c845b007a1a3c106872f0e721d2c22082450a12198c35387c5048215bc44684d308e606f42cb801b0b06250412d83fb07fe19aa284c245007a116c106874b07d21c1c1eb86690ee1091601e868f0e9a1cbc3a586e70eea142412285910f661a9c290c2770be9083601e88f9007a1d2c10685010cc61e642d786f4841b00f4290874b041a14d447286e988aa1bd448c85af8dd21f9a29ac7790f36172c0de85b708f6231a106c03d0a421d2c1eb88250e4608344728455076e1bd2106c27b08fa069c270820d04cd148601e872f0e7216bc13f874d04d6135c3a0874b042611f40e781cb09c21a9c43e85350e961dd422084d30b221ecc3a684d70e82084c23e84e1009e0f5c290810d041e022c0a0868f08aa08341e883410712132424384910f2a23043ad814d1252) (q (ReplayFast.packedGroup 6 0x14fc16c80cd095a0c44008834305c617e2256c4ad08791a0e03486c48cf70f2421083cd021617ba32ac06902160acc1ff83d100260b9443d45e1819a1392292c4a9113613d4151852285c31a5c341843704de0b841cc418f8f661ff40c7872c88bb006c468886901c10e3e26d86c10d9619ec2928692819b033424e80e705b20e2446782af00fd0b66200840300fd053e16c87c2819b053c24980cd0db907fe2f0800c83070ab42da414f8db6053c23f801a829f1b6c22e814f0c82060c1eb87a107921de406e833d002a193c0ad84a710ed060e0a781830f3a129c09183ff01ba193c00a4183829e19042f086550019053e20086db08ba060c470801b029e1a542a841838806100432786b50db6117420084a902be060c188843e83070fb415688af0b921b6c22e84a9071e1a5417283cf01ae11fc291835f037a07fc0c180508b9320941ee83c3033e1724291430b8c820d6441c830b11151b6e06686db09261b7648484f485b3135c16c46db819a0eac32083d70f420f243bc80dd067a108409c801488eb1cf439584750e911a7639688db0d391a6e38f869b0ade1a0230bc6170d511b66257834707fe013431a46978802100c34b46c589fe042c1ff83d105ca10da23cc4a708f11b0e2a88014800f09dc00346b58aa2203a0b3c63d067a059c49f435390ca0d4a2a8c40108060032003c551000d1ace20084a307111aae004800d005112862008403059d11de25084768d2f0c4421e468388420b9421e4663868618f232cc4a108e1195615788f28c9f004c00583110952200a09cc00b0d9e12a409c464d8952018c18084368c830ab444d430b894e0c2c21b46118dca0a4435e460f86e60ddc21b456d8ada09a2306c1e703d610e2304c1a708fa11aa2fcc425068617f2091c0df02461de22f9c04d0ff1059e1b8836d02cd048e09186408bdf10f403c8781087117a61e483cd01ba10f4172802e8bc30c2c3b045df91861d7a09cc43902ca04e437888ac887b10f40f7843688430dc41b6843686cf0d9c21045d781ba043c00145d186da0ca22e7c91f04c209a40e5892c85e70bcc02845c3838e168c13345bb853613e22dbc04d00961212299c5df0c22193c29945a98bae182432385328693052c4024199840205740cc43038692099a142c3a1074616a4181828486a70cbc196835307190a1614283ff87a219341e643fb87f60ffc47545b1854e1832117c22f043516a61d083a305ca0a141e845a383a60a1a2cfc341079d0af6073800b0d9e0af2150c2a100a1161e3c685b68aef01bc2ec87970ff515b643081b28acb0abc27c4563855e0af2073c0e701be1df215ec0dd124e019c20182bd0686222a073c4a5035a039c1a184708abf1cc41408461855a12942f142ed826203cc2e341d78a32075c495859d08c20bb20ebc51903ae13e22a5c03310d9152615185ce8a730e1c3f845378a2e1c62063c031018d149611e8870859b036c166451f8a3e0522290c49d0dd217143dd84f5080e01e421f807f03d211c415d8351113d102e2058752841b00a410642cd859a1b6228fc0230cb113be2328654805b101401642f788020bda274c393124503b615580ec89c3012c28f40e7894a039a17dc3f905f513263b287788087010c2e5433f80d60cfa01fc1d3007d0b26039807505910c4e1898792897b0cbc198886506ea11e620684fe88b70024006863d08b601341a7856288af1a2436887330e521a84370847908ad12d6008845b07a10c86030806500c6095a106c02f00ca083204fc009013d0be61d183a1026e12ba00bc03d002e139425a819105f20afc1908524896b139400b85010e3200f2257c3c90a720f4200bc01700b61d0a230c2a3054a23c222dc371068d115e37086b90f9e1a22206c06911ed0f6e15884fe86bb01a403384aa85f7146c40542f989460d0401383d907910b3625187f485070f6444e83c88343021c3c783d1069e0f32090c5fb0db2018a013c3410be5005e02d84570242005c1eb87a11236107408083da802f016c3a2803d00b6115c09084f909ea06840f88487051211642208283059e0a9415987730b2e0d742c180170d9a10c426d842f0c621b1435482fb05f2009a141c1a109460dac1ba847f00360b320d0c1f103420e8c3c085490bb107160e181c505050d762c7876909b61b043da86a885af232c1d142a186761dea090c12109c9064e1dc83cc830f0a8c27f41218542016c22b8459007a048428d83d707920cec0c381930e89061e1eb83c90b961e84231846700360f6c44e80db00c209fc0a2813b030e24f20c9c7a1032608ee08584fe83270f5c22083db00360c8c19384ff1042121420d828900f207340e88117032608b4269859b0a62136c46286c0824300f402d845908ae0a84291835d0241062e10282d6824308ec27f84a5059e04842e583cd10fe0c5406d80d10c460cec231846700c2014400d88a903160caa090c4ff094a0b3c41283dd040a0e34307824f0062048406582d70726074c0e2832b0eda0c521aec52306430a8c15282cf801a22e211dc3a311be23fc0a18321059e1f6424384a50bb2028c05380ab02120e9c1e8892f034a0514231820503aa0b44334814d10461cdc39686730d7a08ec3ca42cf854606842ec42a180b60d7423f801b00d2115c22c803d07b60a842dc84ff06d60dd4166c32b0062) (ReplayFast.packedGroup 6 0x2fe20d80bf065504e61f6864106660e0409c807e8093012427241a386da0b941ff419f849e1f7a0c3c00d041901263a18049019a079441283dd07221e742e281fb030e0aac28984f90a4606f40d9885d0956068c3b14187819a01240c382850c0d061e066804903ca0f741c8879d104a17140fd8187033e12aa0fdc4a7071a04e20c3c37506d6061a0f7c3c501ba222c07e419f83ca0f4c1ef83dd0e2e20940cf82ad0d8e11fc3a281ef0b4a1f8c27541ef8af614b426989050ea210a409e81fa83cb01241e483cd0f3a19240f281eb90620e620f2c049079a03743ce83c906e207bc32486230ef203341cc81390e2e12ac2de81bb09f212fc135852304f624040318805027a05ac26b869f003e1ada0b5c6a5003e1af209cc6410f0a002c355832a80931d0c201840102720124279816b0b6a13920b5c0cd08060ff40b58607011a013c46880d5010e031c414416b809212a438b80cd08fe13cc201840107fa079417482ef05e2234400d806302d61be4303804b06a600c41a4416b85ee06f40b5859109a623ec057875082d71b1c0b541e5809212a406683fd03ca181c1cc826f0c46079c0c341e5809212a438b81e503d60334201840103de13cc24383fd04d209841e3826b0c0e18042fa8399097e0bcc03187e905ce0bd421785830b2e134c474822d108d0bce38b8805027a007c35c42938abe135c39b40498092100420182930012060c272429388061004149804905e61392180c3ad0d010bce15685c909ed01262018401009204e20f3c2e50fc10126024840307fa03340f382f309d2234406a80871052031c30342f383ce0ff404941e78d8e0124201840107fa03340f382ef08ba018c2a783530c0e111430080310ade202434d41e787fa079c30342d384de0e62111c30105cd079e024840107fa03341cc826f0c461b1c0f3834705ca0cac01886fa83cf188c363833700c607840b2884d087107863f0818786520cac01884588093100c2008139030e0ab402481bd0367171c1794049855a0ff406682f100920f3c19b82690352018c049c607009f02341cc4049855a061c027851f019a0bc427b86c708fe100c1fe83c701be024c17381b300c6097402486fa81270bc41af804d0d8e0c7431383990126078413082d1044616c437d41e18d8e079c0f081970df5088e16882d310e5061e156852309ed04de0c388b4819b243409b80cd0a6e2434066813707ae1d9c1e4833b07161e8442f890d019a0f5c1e487a1062603ac111452588e612140e681d1032e0eae1c784348627033409b890d07ae172c3b384c905f30af400a40cd862614941d5890d019a0be22bbc5cb07920f3419d80d103b617da292c137121a084e2468609042514863ec84f5054a148a189c90d019a0c4c17c83aa862704dc29080cd0a4a128c2b185d9001a0c4c1d54525921a1e72290c521121a04dc25281868a43243409b84a51169133e0f0846a896b1b3439b435d88da0704263423b81ce0af435a41d98a0216ec28a4137921a033425a83d7079204dc0ec823a84e3146c2dd423b921a12d41eb87a104761d0c28b8911099e0dfc27a849b0372107211dc90d096a0f5c1e487a10476145c488838506fe0d1c27a849b067a042c27c423b896a09c448683d707921e84066822301d60d7411d4271921a12d413884cf8f4203741eb83c90a2e24441c2837f068e0cf415684ce84e309c439d422387ae20e41cc40b9827e0aac1b8864903de088c057822b04a602e41cc44b58b9a1ab426b867e895b0aac25641cb81be048c25a83d106ca131c0e081cb110d12b610b813f10c2126c24c80dd0aed11e62c584888753146427c43898a3216ea1acc49b055a13fa187c59d061721e42e041b38802100c17b82ad0606037c1318261078e20bc0d942f7801606a436782608527002c361416b8af21fda09cc5511171033606681390a420a4c17b83fd119e05ac24e830b07be076c15d888100fd0c2e17b88cf008612741e483cd0cf60cec08584b3024201fa149c139019a0ff4467816b00860d6417083d70f621e8408783b882d712741fe864107121dbc03f4139819a0ff409c84930fb205ac033868308a219520b5c0cd052604e4249816b07ba1ba428c830b07fa01ac18784790752059a185c7d900f20ff4185843e82d704e414980cd09261f641fe83c9079a20e40b542938272033424983fd0c821dbc14944358e5a1a942b7868c83d3036c1ff4139827203340f483fd094e0e84185c30d0db20e8a0f4c0cd086a07a4185830f086d0c2e1fe86830bde1f6209cc0cd086a07a41fe8641061612b425381230272209429285c5855e03744304525894e07fc3c285de82730f342f480dd027112b61fe879c886b0ff43d887a103b2021c084830f061a1e1401786d90d9e1f620f4c0cd07fa07a406683fd0a4a1f643748523054a0a4e44c807e83d310d41d0416b82160ee2066c5e1019a0f5c1f687a10ece172c467810b062201e414940cd8bc2127406681e9119e13d402182e105ee0c44149843700f207b422884b302160acc235892f034a05aa170c2e105c7127427a88cf104a009c2928523054a01fa170c8cf093a1d9c1e68525021601fa0f4c5e1093a0334200840305b214fc17182e1093a07a41a18311052601e40f385c5096611aa0f4c6590ce207a42e242e38802100c32785e1093a))))) (q (q (q (ReplayFast.packedGroup 6 0x2424d817d07fa181c00d809307860e540448095001e100420180090022060c00b827f104a07f41fe80cd013a0304139844f0c1a10b40a68147031e180422281d50ab21d3c239821d0d7615bc33c40c180b61f841968031031e013c2ac86d30dc6089c345409387fa024c00d40338022005c06680df0f1a0ab4131834707060d4433e85f28037100c20083fd0eb2033401982ef00c6006c41283c309ca0ab428240b18562058c0f9401b802e126c0be83fd0c0e00cc46880cd05de018c00b849b05d2100c1fe801b09d2117437c854f01d202c404285cd0d0a23ec2c88579042a03040e4850c81831cb447381428163187c057c0c5018600c4128401b819a005c24d840308020ff415682f701ae06a42d1828710d6173c00d81fd02c6055c2638251064a21ca019c40308020ff4019859d0aa203f2019c03309c902161268031033101260638251018900ce0c18017093605f400b80cd009200cc040801700b60ff40668607073209bc0f3832d0062013e0c786850b2223ea024c273089e05943264033873200cc41885f1060500ce15680910066218c18140338122022c201840107fa005c06683c70066016c2e6804900c61f8417b832d04d6177401888d90d0a23ec2c887b30d0e1a7426b88e702d501262e683c700260b9c17a83fd055a100c200804f015e12fc3428815029a0122027c2f507fa0f1c048840305da0ab400b849b019a013c0b7825110e60c7c04281b300a2097441e40858d0a0d7c239814f086901e631485950c49013e3a8801700b60ff404882ad08020334100803110da0e0c0d985dd032e05342fa87d3036e1c9a024c4d30b2e160c21982928067088c139816500c5009e10083e4802f012401383d707da1e843b383c90676005c28082bf083a00cc2a481b880670a6c0df40178092009c1f683d707920cec06687a10ece00cc06a84c9010a036c1cc891305d212940a284ff08e601e415188210562013c3a184b50e9e1c5c00b84d3016216442c785790a4a1da44558031033a1b2a058c6670b2215e445587288067012401383ed0f4203341eb87670b9600cc06088b70ac60a0c0308853020204240d288cf0836107438b8743064a146c1cb84ff0186121c0968253016104b6454814d02b2199c2cb858308621cca060c049004e0fb43d080cd07ae1d9c2e58033073220c445b856305f6042c08488cf0f4a005c18a832d00620304058c22508ad00ce03384a5025a0782013c191004e012401980b1072204dc3b3890f07990516166881b125d02c601980cd004e0bc402483fd0802100c1c6800901ce12941cb85fd078e022404a8169016202740a284590a9502c604a82f1071a02c439487430e2e18040dd886d0062061c2d785a083771d5c2be859709a608cc35e84db0d51067e018886c82d3013c05c8485039a071c0f9814d02be05a40c3c743102602fc2698445089a1a2205fc5910b1e1ecc3b4821d0c2e1af205cc01b0c1a11aa027c0790bde20fc21f4033819a009c17882ef05d20124019804f0e2e02fc1c88397026e0f241e688b70ac6018405c8853020204243a181a509fe13e41d1848708c6148c30380c50fa2067c11682d105aa23a40ea85910b2e04f42bc87b30b061ccc0a186d10f1219da0a1c72d104e1a3205fc6b303f502e646e892e809f033417882ef00920b8c467849d0ece214c2f7883f0ebd00ce066802705de01241fe84010806010c1c8804f01721284252812d017e116401983528173012401382e9019a0bbc021804f072e1c5c201840107fa0bc405c8353005200c400581ab094a11ac239848503a21d0c490816311d216442bc87331156143439640b985e20bbc00d8459090a074402584ed0bb2031a055c403080206ec005404f88020be2021c403080212743af82d9084a0c642a74027809202e402782e307ba209406681e5072a010c008820d002e009c251838d00120ca43308314804f012445a84ff004e0a940044043809202e402782e30e2e07941ee80cd030e005c0fd838d06520bd40218143074e0e8c00580ab0146148424381ff0102134c332868e8087013c02480b905c60f740f28187002e03340fd838d06520bd41988717104a0c540218663127213e4243852303fe181c01887d111d21d0a106c6b30ac600220ffc5970b0610bc39941fb80d20d0431e41878092033435982bd0ac6061a0f2c1370091078603380e701c1013e05c83cd03d603341e683c90c46012419d85cb0ece013c1cc820d01220af431a82e10746005c18a8328826f129409b40b98172012425081bb894a14fa0a2c15d0baa16b4291413987fa181a096c04d009617f42428343106502fe37c83cf06860cec0318051028a055c49040b980920ff406680b9017e181c1cc826f0686188c0f040bf8092127416c80b9080610041fe8607009e0e64169809106860cec2128051035617ec0e886508173100c200823b009303340248501046a064415f83d70f4221041e4841906f61f040f54049819a01241eb83ed0f420f2423f80b90f82006c034837b06da106420d832f0a3603a40968031105102e627280cd00920f5c1f683c907321e8441880bf0116037409c82710e2e02e40dd87428173207405c41bb8ea20b3c0dd826b021a1a8205fc37b06da02fa09cc3ed0f42037406683d7073220c41e4864103fe04e41a3837b060a) (ReplayFast.packedGroup 6 0x10e00287670042006c00b848d0aee176415b85cb001600bc3c985ed0b820eb447840418426005a010c0cd002e0014446802107be02ca010c00501ce019c00d83cd0b96005c24683db019a016c02084d100d60084174804f0ea2010c1d087d907460c5c14481ed03c6208404a8087098e018c2398921096a04f403784db0d521b2c10d8557115501be39686d50dca1af4221826d0855013e00280e70101010e066801700360f3400285cb091a0f6c02d804109a2039c033806b111a02cc09084f509fe012c06a80e9096e07b403184bd1242052c0c6840a8083019c03585ef119d008600280e700ce064c00dc00507fa1004201801b00421d62019c2090989008600b85190a91006e00280170036008441283c109c1006e066801b05de100c20083fd092e1672010c0170042033400d82e907fa016c002848d0066175427b82bb10421974239874f010211142fa88ab08860102019c017004209fc066801b05de100c2008005111a12341cb80b3006604cc05680fb00c60f1c0d58470806700840408017000a033444680b300961234027801b00420bbc201840107fa016c01986c9098e048423580b900c60524192807b0c36025404e81970ea21a14474858f017e1da42d083ad0d5d00ce00b8005019a2234059804b091a013c00d839709e2008413f83fd00b611cc021800f01aa02b40448149079e025405d80bd013a11940cd875103e6053405f84d3088a11340194043819a0bbc00b840308021234021806303561bb4058838f102d0086066801b05de10041fe8017000a09e407382bd041a182a00dc4030802033400b805b000a123400d809307be209405583c103b624e4270846d0b3a01bc2d386ab004207040cb811a8127100c20083fd01261d62059c1db0fdd024e0028093027102b606a882a8127005c1cc809103b6206c348404f8972133a00dc40107fa005c002827901ce0af410685510c1500462018401061d001600b80050a2a140400883df07ba006c26881d9009e1264096404f800a040428a4011802e001428a85010022006c268810909e9006e00b80050a2a100420181d70036126c185401b8806100400b85150a02075c27b82a30615004600281d9002e001428a85010802100c0eb87cb0615001e34284d2800b006c066801700b6001c178800500220e441e440118a3219243e0837d03ea130c1048482800b033400382f105de006c00b800509d200442498649093612641e483d1095e06e41ef8913009e030412f83210092036c0ac822a809300c40614011800a033400382f1003600441ef804901b60f6c27f825f01d50126003801107be001427480cd05e20bbc00d801700b613fc12f813100920ac410f825706360c940188379009e0f1421d8167044201ea024c40d0db20122008c007019a006c1e487c10b72181c066801b000e0f243e085b9002e0df4035806906da001402d832f0062006404987fd05950016003801b002e0014324849b09320f241e8812301ba03f2002c0cd000e0bc400b801b00b604fc00283df104a0e4c06380e1027e005c0668011055a17642dc88d50166170c0e54011827e144c3ec80b2800b006c09f8255019a001c174801700b60f241e687c106da108406e80d706fa16e446a860700920cbc0458031000a17343a8868509a616442bc87b303921a72003c01b002e004400380ad0a32040424c810907be0f74096c80b04ad042600b8499079a0ea4085845a8203005c28c84f4818307a412b40ad818202b41ee83df000e004400d801701b6040427f849904ae15d43034101800e02b406080db07ba0f7c008801b019a0acc075c2570b72181a06dc01b01b5030606680ad07ba0f7c00380110036005c02d80c1103a03ac12b82b309fe13e424984b1033e013a075c37d06620ca40188305009d030606680ad07ba0f7c00380110036005c02d80c109261264027825710a200c419884b109f218bc08283950185030606680070022006c00b805b01821a0c027885101d6042c0d183d081d7006c27f40c1856a13fa056c007002e006c066805b07920f340f58399015a0244075863502160e8c27c84ff0962124c31c40078036005c1c4801b002e001c0608825095a036a060c0110036033400b805b0181001e00d80cd002e016c080800701ba0abc06383d109f2068c25883288203048c06f80ad07a1001e00d8017019a016c00880c1104a12b41ef83d301fa0df42dc8331065202cc01883050092022c00382cb0d0a053a07ec00d11e2002c1ff83a703dd031e15784fe81830f241e6877901ba0cf4056800b068e00bc35583830d3102b61be85d08023005c00d80cd00d6019c24d84d101820f7c06383db015a00440d083ff01d6038602480db8c0e0a14066404982620122056c0cd002e016c24d80c100ce006c063863d07be03840d1843707b613440278851015a1e4c303404f809e024a063c01700360d62003c6a30e9211d4371874f000d030600d80170936019c1e684ff055a0ee2049c4750181006e00d8391012500ce18086048037005c20084030036002424d817d002e1004201801b0012033404988d101aa00cc04387a904de126c1fe886b018e181a02dc44f00b5031e178805103fa030c06280c7064e0c6c1928251106a131c23983ab01831a8c369872b0dc61cd427e868a8127005c20084030036)) (q (ReplayFast.packedGroup 6 0x534155822b020218cc28c80bf0b75040613b82c88023014c02a803900ae00dc01d80150a8201d403882310021005601c80570076015401b8053020214cc31486570cb6191c1208141089a00543de8180826f122c32941018ca6191c314848b0cb604dc425814d028a040431982770295040632d8137109605340a284db0c6214bc2cb81010292197a0a5c52f0ad601d4039823d05920b042808507051213dc32f41498cae0904281884e828b050403a807102f2090432b41378cb618a401c803b00a6015402b80370b52195c22082410b2a14bc26d85970c62213c3c385110cbe194c44886328037006c3a3411b904a04da02dc66f00b61d1c0ed83df01ae09f409b405b828a016c19d8341037a046c004405b90ae016a07ec20b0a3a03f20a3c289119100ce2288032828b0a5c47e833b037d04560bd8114813f03e407b809f068602220a1c3d701ba0fba085c0130285016e02d89031049003e085800e828711ac2378371068904e613082a9054e002200dc8070886006c39c4137826e0c0c1e683cf06de002209bc0dd0efd04ce08c8009031605743344107814a041c40e822907e20022070c0b101c104c61f983a106ce0d52096c4f709ea0ab40584127808a16e416b408d85fe0232083c3f50ae9039e06380e6810b00c440e85e7010a0da40838008824714741058387099904861ce8432823f145c3e580b109e9046e14c87ea80cb0e941d080a300c9046614e829f0011042605884fa82031464249888e817b049405e402982561474014406b860e01aa07ec12b04960b7207dc6d50b7e001430940f5849a0202076c0b109f1016e002805a80ff01fc2df40e3800a03b2069c1110bad0136069804c81b3036402640a98152013206fc0df0099003e00780e281d303cc074809281e318443a640eb835a07ca073c04501c31594004401988ee006206dc615112a013206ac927117e1e0a00cc009093e0062068c74509b22294002870e80f701ec39040cd861a10da060c70d01821cfa063c4050f2103062718712817f044445940898112013205ec2a505b502ee095851d05bd02e610182a305b902ce15287b7001102c61fb83f9001102be24784910011000600082eb0a4d02b6235847106a20d12036c2a700d902ae133826102160ae2047c08f0099029e2e587790099024e0d78266811b0bbc194406b87420fc41d2806b07410196307843c80930d4444f804880c70a64004406188a2082c0ca404d80c2019403180088093118c21b401b8036122c391874b076e012412d4043891611ec263834b08d1006e228848b0e960234026801b08f60e14263401b8e9602340268451085a010c23e83e30035012629e86f480371144425804d085a056c021847d03b612dc24584370036006445e87ec8037024c08f806902b611c40d8841b0bca044438383b1076a1bd400d867501ee012204fc0d1079d010e24584c7082e10441bf80090aee010a026c451098212e41038201009a105404f8051023e049c0048675092a0ed4383409f84021144245884b086e0614234834d0672108419880090622040c1d1404d8402081c245804d00a2027c3f28008813f122c228843900d2081c245804d00a20804228815b030a11a41a7834d067210dc20d83310bca0c42026c20708a2122c026809f014e11a204fc20100121fcc02684510085023604684510916027c1058207040202bc02880ad00120ae41bf874d09b61b5c05580b10c1e107a058c127117624d413140ab81ea02aa057c47b070a130a056c09f040e114424580ad08d2130c1a580a6815b076c25d811f01570f8c211409f88a2122c262835709960dfc2168009013e11f42458471014f024c2c2409f88a2122c265837f098a10b4004847d08ca10e40ee83e307961c52011c023032d02760de829905b5024e44e889e811b0584228884a810f1d2426a874a810300c440e80a50ba6041c0784045880e10140044029849e151a00ac44d1265002e10584550fad0026006800b001200a400a402f87021a62014c8f100160034004802f0bb200a41d2808080530234478800d0016002401484810c1500a6005800d001200bc0148045010e12042d54087870e0caa022c00b001a002402285ff076a12042f6404585020e44174800d0016002431580930b560c8c22a8571008a09040a088270afe15f43cf8597010e1404211812b0232221410740938016238a046c8f100160034004802f0bb202341d285aa811b23c4005800d001200bc01485d9065e0e1c1d2860a810f134c221809e8103002c0068009005e00a42d5860b070e113c197407f8e2a06d4412848b0c1101ee38283af0ce501be1f087dc80d70e7c088843c80b705b42c3404f8c7e001432f404789b21afc00286b080871614245889f08d1010643085db04c500f617e832a8067001401e40218faa05842b0401b82f601fa00bc15b008d00460a8817e800b033400b800507da145c3cc4005802e0014246801b0a02008400884f48043001400d85010a92145200dc017000a1234066805b00860f7c41281db00361464019401b8086209400b8005091a0f7c0ed81f71272008400d80cd0082013c030806b014e0e8a035c4ff020a0acc3228607011a02ba027c005019a005c02d801b0042010c246882507be076c02781f7127223c400483a70b19013e1be834106b9) (ReplayFast.packedGroup 6 0x135430e401d8c26139c3894015835e069c06c80cf06720142008c06700d204e4055400b8cae00e401d805300aa015c01b85a90016112c31b84430c96004432183ad0c760c1c22080651275004632d86530022197c04884db0c61004626a865a8017194c00a802f002a002c01886428017007432f80150a02008c00581ed0165002e0088625002a140400e865f001600a42a983b2803b020400ac0390076014c02a8057006e005429984d70cb500563298015007200ec029805500ae00dc2d484d30b1e1da4011814d003a18b401a85410f2a121c01e8633008618c402f8219028e197a021c0150046053400e84d30b1e1da4316804305120862021c0390076014c02a8057006e16a400a8023029a00d42a08795090e00742d985e302e100f600a8023029a00d400e866b09a6166c298858f0ed218b43e682c900d618c41358554806b194c00a84d30b3614c42cc85730b1e1da4011814d003a18b40398077091600d431987cd00f201ac318865f009e0a24048807109fd00d6011814d003a18b400a80350c62017c10c865f051214643d5403580221894228820b00861614245802302b6057c30481bd00a200d432183ad0c76033445e804d053204743bb8114806b147409484cb013a02e2011c0230c6e196c1d8863b006a00c432185030cbe1444319850107e614ac1d0403580221894041806f0c8e01d404184390cb6008c31b844b0b2215e40088625006a00f4310824f0106015c02a8053007600dc01c81370a66194c441813d00c101d60118637002a015c02a8053007600dc01c85a90896134a01ec023077a18da01ac0230c6e18cc01a83bd0c4100d60418035007a190c31d801d0c5a01d4148828b0cbe18c41f98641119901d600e862d002a01d403982c70ad2156c04280950a6a18a2042c7a50746021432f4083804618dc02b805500a600ec01b80390a82111c0468083004618dc1de8621006a18ec01e8643025602941f987a501421ffc26880a301730dfc00440a580221894127812b0ca6082c05d80a5037a16fa052c3e1109102360118637077a188401e8643003a18b404686528143146c098408d8512004431280290c660a44145865f012218c2042c3e909be18fa03cc01d0c5a005403a807305220b1a01ac023006901be2288652807b008c1db86368047194c01c80570076015401b805300221894011864b08a6212c299827309ba197a011c0230062190c32980810cbe14040088625005e002e22a83870f8e02c40058123041612640048125017a00fc20f40318a1e196a011c08500de18cc01e864300f2197c00886250ca6115400a807500e6166c29882c705120eec1d686210c7600c409382010936008c0f94079803a18b402b805500a600ec01b8039052201e201ec6530c66196c00a808d0ad214b401e40918a2e047c3e5849901c1023600e862d002a01d403982c7101a0a2414886310cbe145c3e580ec80df01bc329407187ce196c32183d5081d01be32d80110c4a01bc31080710c86040c26a865e80df082c0374085802a00f601e84d2810701ac31940818a06196a03cc06b088616a2035c01d0c5a005403540718022189410583b7077618dc310806f849e164a035c4090f5e09d2010c04d00a10076010801d005f01c43194021803a18cc31480150042166c298807880430044312802f0c760ed4310824d002a134c220803d0042192a01ec4430c8d00be01e801d0c66005402b805500a600ec01b803900de18841de8637005e18c4071865f0a1602042b4852d09a611042d4806b08861502040c62900f3040432d40718a22196a037c03d108618fc40e83f309be197a01ec01d0022189432183bb076e0eb4310863701ea18ea00ec01d0c8600f432980110c4a092407e8621077a0ed431b863b08aa0e1c04680da807b0a540178630806b0ec431b402f89b6196a00ec0110c4a0eb431d893b014a1ee41d2881d06e6046200ac0110c4a08b400a8643003a18cc12382370c4218b41d683b70c76020431b401d8ca60054321862904861884119862d002218941db801d08aa18da00ec0110c4a0eb41db863b010a18da00ac0150c6608fc31440158022189400a863b003a18dc1de8621020e00ba00ec01d005f18b41198628803b005431d80110c4a00743108031107500761218628802b08b4008862507360ed41d886210c6e00c4095801d0c52032c11980910c5a028400a802f006a0f8c099837b007900d609587710ca500be00a808302b200d4028806f070200bc19884530fc100d61028544802b0bc41778051010608140ac85448023195c05f801100a6015401c8057006e00ec00a85410cae112432d87870b2e14bc0b980788023196c329865f0cae01c4288850f0c66190c08186210cae18a412080710a1e190c28886330cbe014c02a803900ae00dc01d80150a82112401a824b0c5a0544008854309b616043b48631043a0a6c42a81210c7500d632b80710a1e190c288863302561404329865f02e602e405887a711a618dc01a837f0762032400480a30c75040e32b83bd076a18dc31d83870f4a0fcc2dc878b09a2040c00440718cae014c02a803900ae00dc01d80150a82112403884d3017f090431440718c52166c29885970a5e194c32f805300aa00e402b8037007600542a08657089201d4038824109b600440bf86310c5a))) (q (q (ReplayFast.packedGroup 5 0x9a4144822f0aba166c3aa801b00ad00ee0d381d308d50066002800b09aa1a9c2df800300661dd400c874b04d6018c01f8061034e2184397808b08da0a2400d80890682134c04a88d70b1e00243b4806d0a6a00ba019c00500b50066002800b09aa1d2c02d887c80171d2400586e5003208fc3524019800a002c3ba80188017000c00285bf04f606f419d8783104a002a00cc003000a16fc00c806d005600cc04480f70082168c12c82a900a500ce00285bf000600ac3a4893101522472015c783124e0d0449240198dca17cc352874904d6000c00285bf01e21af401d8019005201f402580f908e6121421a872d0066008c09e8135003e110c4258736804700142df89270e061eb41e6401980ca1d240448095045e15642ad855d0f6615a42cd805d05860b142698177022e02dc220868d0ce6026c015870505960ec41eb80230de61d141cc801910ca14e2032c749000a16fc08682110a9a1ecc3b48567043214d416182c5029a02540ba8117016a1a3433980c5018606341228088807703dc02085a304b211aa001c0050b7e00ec1a0846708c609a415d800300110186002874b0d4e1cbc00d810c80770f4400285bf0076035400583d900c209a40d683fb007a021a01dc1a704ce074c237400d800a16fc1a187a3079e209449c8377034e240c0e9826510de07c40064027835a0a9c0134001800200ea01ac1af007e00d2031c0f9050d00e638987150e1a184c01c87090e220edc1dd803d0dd619b4230812680c307c40898377001100e638780390e25005600a84688043147427d8413021100560d681a7002a002419a833f0041017e14b806280b302c401e40398072184a02bc70b000a1cba01cc7150e1a145c246803880a7014c23640558f96039a029c3410011013e15585b2807b00f41d6885b059500f601e86f709b21c1201ec0050e0e13543824039825a1c52008c03908f1000e008801301ba019c069804f0532000c01e856c809f001406980110026037402381130f4606d2023c0dd00ce2184131856d013e0a1a008c14301ba00140218047079a24bc43081a7020a043c1548299002207e401f81cf10420e54235874f01120e8c243813b029a014c03d84d50e8e01fc0274053818a030c0c48250809f1d2c39787950e71011e0218113022200f62da803d106d010e00281b4807b037413188610676249c04f805080470fac1e483650835002e06f83ce8003002c01180008077008c005875c8073008c0058528806f008c0058058806b215c1a7810a806311c41b780ac8033114c00c401d803a03ea017c4d5008d00a60e181af0389008e011860309b21862011c619000a) (ReplayFast.packedGroup 4 0xc00e87150122004c00bc05509fe12e40758044802700e426c8818801f146414d827d04160084097400d800600e426c86bd0e92007438a814d11221b94005c2370ed61022002c003007213643a4801d0e2a004c0d7804f0f0601f42d98031015a1af41b2847305120a6c37282370016024c1358035038603cc35280050e5a16dc21a80170e6e110c204801f0b1e04f43b487c90489002e001803909b2007438a804f0d7a16cc3c18013035e02b4018807d06ca000c38a801d0536003c07780e9000a00e426c87490dca08dc14484730e5a16dc005800d0966012439b8443081216442c785790ed210a410c813d0a110036001803909b21d2438a80c70079002e28b841e800b140420f8514800700142df800301ba002c06f81af001a11c41ad807d09de0d0402f89250571003600285bf0006037400c400b800a16fc00180dd01ae0d0c00583c9001a006605780d0801b24e4150400b800a16fc00180d7078605b40ed80d08007003400285bf0006099c0d3811a800700142df80030016135401987750e9609ac3538019005200ac07c802f00461cbc09e801b003d006600285bf0006002c26a80330be61dd400c80a70b3e00ec036800902260444023403b8b3e029c00284d50d4e1b9c3a583bf005e00ec02880f7011202540888009035a)) (q (ReplayFast.packedGroup 3 0x1e21a87488003000c01c84d90e92007438a8001012214ec1db82cb0a7a1bca000c0030072136435e872d0e92229c22f87370002002c0b9823902a2001c3e987950b1e0d8c0ef84890ed2162410e80ff006d002e001803909b21d240ed801d0e2a229c22f868d001e1b9411b828d051e002c3e9879506c60042005c003003a1c541448091007213640a6801710310006001803909b21d2439b84430d7a076c0728473000a17ac00e871511ea1a34006800f0dca08dc204800b0b22163c2cd815502a615e43b485310852109c10d8025012a004c15682af00120d8400c87050132025c00040198612013404780888027) (q (ReplayFast.packedGroup 2 0x1c000803909b21df402280590e9100060018001000a007400a846a800f000c38a84ff00060004234801d08d606b438a82af00120db427a83a1007213643a4871501a2145c165400181a2000c00e87150002047c44885148003000c01c84d908e61d2400e87150002085c155813f023e001c013802d0079) (ReplayFast.packedGroup 0 0x2010c060400180061c54000848d01a100060018715003a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1846902 : (runProg 6 (evenMask 217) (s1846902,get4 s1846902 0) p1846902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1.H4 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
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
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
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
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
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
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  intro h44 h56 h58 h59 h61 h106 h122
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
  have u126 := (R u122 (R u121 (R u106 Z2978 106) 121) 122)
  have u114 := (R u122 (R u121 (R u106 Z2980 106) 121) 122)
  have u90 := (R u122 (R u121 (R u106 Z2982 106) 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1846902 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1196,Z2422,Z3960⟩,⟨Z368,(R (R Z1530 u90 90) u126 126),(R (R Z2801 u114 114) u126 126),Z4040⟩,⟨(R u71 Z714 71),Z1775,Z3264,(R Z4128 u56 56)⟩,⟨Z977,Z2048,Z3784,Z977⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),Z1365,(R Z2486 u108 108),Z3979⟩,⟨Z506,Z1567,Z2845,(R (R Z4059 u56 56) u90 90)⟩,⟨Z771,Z1835,(R (R Z3313 u124 124) u126 126),(R Z4145 u126 126)⟩,⟨Z1034,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3874,Z1034⟩⟩,⟨⟨(R u70 Z272 70),Z1390,Z2647,Z3998⟩,⟨Z567,Z1608,Z2905,Z4077⟩,⟨Z860,Z1892,Z3446,Z4161⟩,⟨(R u70 Z1086 70),Z2304,Z3912,(R u70 Z1086 70)⟩⟩,⟨⟨(R u71 Z308 71),(R (R Z1476 u89 89) u125 125),(R u61 Z2702 61),Z4014⟩,⟨(R Z627 u69 69),(R u65 Z1670 65),(R u61 (R u57 Z3118 57) 61),(R Z4098 u56 56)⟩,⟨Z933,Z1958,Z3598,Z933⟩,⟨(R u71 Z1139 71),(R u106 Z2366 106),Z3930,(R u71 Z1139 71)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1204,Z2433,(R Z3965 u114 114)⟩,⟨(R (R Z417 u89 89) u105 105),Z1534,(R Z2830 u56 56),(R Z4044 u56 56)⟩,⟨(R u71 Z723 71),Z1783,Z3270,Z4132⟩,⟨Z985,Z2059,Z3824,Z985⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R Z1373 u123 123),(R (R Z2563 u49 49) u58 58),(R Z3983 u90 90)⟩,⟨Z516,Z1572,Z2850,Z4063⟩,⟨Z781,(R Z1846 u108 108),Z3328,(R (R Z4149 u56 56) u114 114)⟩,⟨Z1041,(R (R Z2222 u105 105) u123 123),Z3896,Z1041⟩⟩,⟨⟨(R u70 Z276 70),Z1406,Z2656,(R Z4002 u114 114)⟩,⟨(R Z578 u108 108),Z1613,Z2909,Z4082⟩,⟨(R (R Z896 u90 90) u114 114),(R u6 Z1924 6),Z3515,(R (R Z4165 u124 124) u126 126)⟩,⟨(R u70 Z1095 70),(R (R Z2323 u105 105) u125 125),Z3916,(R u70 Z1095 70)⟩⟩,⟨⟨(R u71 Z312 71),(R (R Z1480 u89 89) u125 125),(R (R Z2747 u113 113) u125 125),Z4020⟩,⟨(R u70 Z661 70),Z1693,(R u61 Z3167 61),Z4103⟩,⟨Z942,(R u71 Z1993 71),Z3616,Z942⟩,⟨(R u71 Z1150 71),Z2409,(R Z3934 u124 124),(R u71 Z1150 71)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1292 u25 25) u58 58),Z2469,Z3969⟩,⟨(R u106 Z460 106),Z1541,Z2836,(R Z4048 u90 90)⟩,⟨(R u71 Z730 71),Z1794,Z3277,(R Z4137 u124 124)⟩,⟨Z995,(R u122 (R u106 Z2160 106) 122),Z3859,Z995⟩⟩,⟨⟨Z187,Z1377,(R (R Z2616 u49 49) u59 59),Z3987⟩,⟨Z525,Z1578,Z2893,Z4068⟩,⟨Z789,(R Z1851 u108 108),Z3339,Z4153⟩,⟨(R Z1051 u69 69),(R u44 Z2231 44),Z3903,(R Z1051 u69 69)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R (R Z1423 u90 90) u124 124),Z2680,Z4006⟩,⟨Z610,Z1626,(R u44 Z3071 44),(R Z4086 u56 56)⟩,⟨Z907,(R u70 Z1941 70),Z3566,Z907⟩,⟨(R u70 Z1102 70),(R (R Z2328 u105 105) u125 125),Z3922,(R u70 Z1102 70)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1488,(R (R Z2752 u113 113) u125 125),(R Z4029 u124 124)⟩,⟨(R u70 Z670 70),(R u106 Z1730 106),Z3247,(R Z4110 u124 124)⟩,⟨Z950,(R u71 Z2000 71),Z3756,Z950⟩,⟨(R u71 Z1156 71),Z2413,Z3938,(R u71 Z1156 71)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R Z1344 u25 25) u59 59),(R Z2482 u108 108),(R Z3975 u126 126)⟩,⟨Z493,Z1563,Z2840,(R Z4053 u90 90)⟩,⟨Z749,Z1828,Z3299,Z4141⟩,⟨Z1002,(R (R u106 (R Z2165 u105 105) 106) u108 108),Z3863,Z1002⟩⟩,⟨⟨(R u6 Z256 6),Z1384,(R (R Z2642 u113 113) u123 123),Z3992⟩,⟨Z556,Z1585,Z2900,(R Z4073 u56 56)⟩,⟨(R u65 Z830 65),Z1884,Z3382,Z4157⟩,⟨(R u6 Z1069 6),(R u44 Z2241 44),(R Z3907 u90 90),(R u6 Z1069 6)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1456,(R (R Z2695 u114 114) u124 124),(R Z4010 u124 124)⟩,⟨Z618,Z1635,(R u61 (R u57 Z3111 57) 61),Z4092⟩,⟨Z926,(R u70 Z1949 70),Z3574,Z926⟩,⟨(R u7 Z1118 7),Z2357,(R Z3926 u114 114),(R u7 Z1118 7)⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z1505,(R Z2777 u56 56),Z4033⟩,⟨(R u70 Z679 70),Z1760,(R (R Z3260 u123 123) u125 125),Z4124⟩,⟨Z972,Z2005,Z3776,Z972⟩,⟨Z1190,Z2418,Z3950,Z1190⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1198,Z2424,Z3961⟩,⟨(R u65 Z396 65),(R Z1531 u126 126),(R (R Z2804 u114 114) u126 126),(R Z4041 u114 114)⟩,⟨(R u71 Z717 71),Z1777,Z3265,(R Z4129 u124 124)⟩,⟨Z981,Z2049,Z3789,Z981⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z1370 u89 89) u123 123),(R Z2487 u108 108),Z3980⟩,⟨Z507,Z1569,Z2846,(R (R Z4060 u90 90) u124 124)⟩,⟨Z772,Z1837,(R (R Z3316 u124 124) u126 126),Z4146⟩,⟨Z1035,(R (R (R Z2219 u105 105) u108 108) u123 123),Z3875,Z1035⟩⟩,⟨⟨(R u70 Z273 70),Z1391,Z2649,Z3999⟩,⟨(R Z575 u108 108),Z1609,Z2906,Z4078⟩,⟨Z863,Z1895,Z3508,(R (R Z4162 u56 56) u124 124)⟩,⟨(R u70 Z1089 70),Z2306,Z3913,(R u70 Z1089 70)⟩⟩,⟨⟨(R u71 Z309 71),(R (R Z1477 u89 89) u125 125),Z2729,(R Z4016 u90 90)⟩,⟨(R Z628 u69 69),(R u65 Z1673 65),(R u61 (R u57 Z3122 57) 61),(R Z4099 u124 124)⟩,⟨Z935,(R u7 Z1977 7),Z3602,Z935⟩,⟨(R u71 Z1144 71),(R u106 Z2368 106),(R Z3931 u56 56),(R u71 Z1144 71)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1207,Z2434,(R Z3966 u114 114)⟩,⟨Z421,Z1535,Z2833,(R Z4045 u124 124)⟩,⟨(R u71 Z726 71),Z1784,Z3271,(R Z4133 u114 114)⟩,⟨Z987,Z2060,Z3825,Z987⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z1374 u89 89) u123 123),(R (R Z2565 u49 49) u58 58),(R Z3984 u90 90)⟩,⟨Z519,Z1573,Z2855,Z4064⟩,⟨Z784,(R Z1847 u108 108),Z3331,(R (R Z4150 u114 114) u124 124)⟩,⟨Z1043,(R u44 Z2228 44),Z3898,Z1043⟩⟩,⟨⟨(R u70 Z277 70),Z1407,Z2661,Z4003⟩,⟨(R Z579 u108 108),Z1619,Z2910,(R Z4083 u114 114)⟩,⟨(R (R Z897 u90 90) u114 114),(R u70 Z1935 70),Z3548,(R Z4166 u124 124)⟩,⟨(R u70 Z1097 70),(R Z2324 u105 105),Z3919,(R u70 Z1097 70)⟩⟩,⟨⟨(R u71 Z313 71),Z1481,(R (R Z2748 u113 113) u125 125),Z4022⟩,⟨(R u70 Z664 70),Z1699,(R Z3184 u58 58),Z4104⟩,⟨Z945,(R u71 Z1994 71),Z3617,Z945⟩,⟨(R u71 Z1152 71),Z2410,(R Z3935 u126 126),(R u71 Z1152 71)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z1293 u25 25) u58 58),Z2470,Z3970⟩,⟨(R Z468 u90 90),Z1547,Z2837,(R Z4049 u90 90)⟩,⟨(R u71 Z732 71),Z1795,Z3280,(R Z4138 u126 126)⟩,⟨Z998,(R u106 Z2161 106),Z3860,Z998⟩⟩,⟨⟨Z188,Z1379,(R (R Z2618 u49 49) u59 59),Z3989⟩,⟨Z526,Z1579,Z2896,Z4069⟩,⟨Z790,Z1880,Z3373,(R Z4154 u56 56)⟩,⟨(R Z1053 u69 69),(R u44 Z2232 44),Z3904,(R Z1053 u69 69)⟩⟩,⟨⟨(R u7 Z285 7),(R (R Z1427 u90 90) u124 124),Z2683,(R Z4007 u56 56)⟩,⟨Z612,Z1629,(R (R Z3074 u58 58) u59 59),(R Z4087 u124 124)⟩,⟨Z913,(R u70 Z1944 70),Z3568,Z913⟩,⟨(R u70 Z1103 70),Z2329,Z3923,(R u70 Z1103 70)⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z1492,Z2753,(R Z4030 u126 126)⟩,⟨(R u70 Z673 70),(R Z1742 u114 114),Z3257,(R Z4111 u126 126)⟩,⟨Z951,(R u71 Z2002 71),Z3762,Z951⟩,⟨Z1158,Z2414,Z3944,Z1158⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z1345 u25 25) u59 59),(R Z2483 u108 108),(R Z3976 u126 126)⟩,⟨Z501,Z1564,Z2841,(R Z4055 u90 90)⟩,⟨Z755,Z1829,Z3300,Z4142⟩,⟨Z1003,Z2170,Z3864,Z1003⟩⟩,⟨⟨(R u6 Z257 6),Z1385,(R Z2643 u113 113),Z3995⟩,⟨Z558,Z1586,Z2901,(R Z4074 u124 124)⟩,⟨(R (R Z840 u89 89) u113 113),Z1886,Z3384,(R Z4158 u56 56)⟩,⟨(R u6 Z1071 6),(R u44 Z2242 44),(R Z3908 u90 90),(R u6 Z1071 6)⟩⟩,⟨⟨(R u71 Z301 71),Z1457,(R (R Z2697 u114 114) u124 124),(R Z4011 u126 126)⟩,⟨Z619,Z1637,(R u61 (R u57 Z3112 57) 61),Z4094⟩,⟨Z928,(R u70 Z1950 70),Z3575,Z928⟩,⟨(R u7 Z1120 7),Z2359,Z3927,(R u7 Z1120 7)⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1509,Z2782,Z4034⟩,⟨Z682,Z1763,(R Z3261 u125 125),(R Z4125 u114 114)⟩,⟨Z973,Z2042,Z3778,Z973⟩,⟨Z1191,Z2419,Z3952,Z1191⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1200,Z2425,Z3962⟩,⟨(R u65 Z399 65),(R (R Z1532 u90 90) u126 126),(R (R Z2805 u114 114) u126 126),Z4042⟩,⟨(R u71 Z720 71),Z1778,Z3267,(R Z4130 u126 126)⟩,⟨Z983,Z2051,Z3817,Z983⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z1371 u89 89) u123 123),Z2554,Z3981⟩,⟨Z510,Z1570,Z2847,(R (R Z4061 u90 90) u126 126)⟩,⟨Z775,Z1838,Z3319,(R Z4147 u114 114)⟩,⟨Z1037,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3876,Z1037⟩⟩,⟨⟨(R u70 Z274 70),Z1393,Z2651,Z4000⟩,⟨(R Z576 u108 108),Z1610,Z2907,Z4080⟩,⟨Z872,(R Z1900 u69 69),Z3509,(R (R Z4163 u56 56) u126 126)⟩,⟨(R u70 Z1091 70),Z2311,Z3914,(R u70 Z1091 70)⟩⟩,⟨⟨(R u71 Z310 71),(R Z1478 u125 125),Z2736,Z4017⟩,⟨Z633,(R u65 Z1679 65),(R u61 (R u57 Z3123 57) 61),(R Z4100 u126 126)⟩,⟨Z937,(R u71 Z1988 71),Z3613,Z937⟩,⟨(R u71 Z1146 71),(R Z2379 u126 126),(R Z3932 u56 56),(R u71 Z1146 71)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1210,(R u44 Z2448 44),Z3967⟩,⟨(R u106 Z451 106),Z1539,Z2834,(R Z4046 u126 126)⟩,⟨(R u71 Z727 71),Z1786,Z3274,Z4135⟩,⟨Z991,Z2061,Z3830,Z991⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1375,(R Z2567 u58 58),Z3985⟩,⟨Z521,Z1575,Z2857,Z4065⟩,⟨Z786,(R Z1849 u108 108),Z3333,(R (R Z4151 u114 114) u126 126)⟩,⟨Z1045,(R u44 Z2229 44),Z3900,Z1045⟩⟩,⟨⟨(R u70 Z278 70),Z1409,Z2662,Z4004⟩,⟨(R Z602 u5 5),Z1620,Z2911,Z4084⟩,⟨Z898,(R u70 Z1938 70),Z3563,(R Z4167 u126 126)⟩,⟨(R u70 Z1099 70),(R (R Z2325 u105 105) u125 125),Z3920,(R u70 Z1099 70)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1482,(R Z2750 u125 125),Z4023⟩,⟨(R u70 Z667 70),Z1705,Z3245,Z4105⟩,⟨Z947,(R u71 Z1997 71),Z3619,Z947⟩,⟨(R u71 Z1153 71),Z2411,(R Z3936 u126 126),(R u71 Z1153 71)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1295 u58 58),Z2471,(R Z3972 u56 56)⟩,⟨Z474,Z1561,Z2838,(R Z4050 u90 90)⟩,⟨Z735,Z1798,Z3283,Z4139⟩,⟨Z999,(R u122 (R u106 Z2162 106) 122),Z3861,Z999⟩⟩,⟨⟨Z190,Z1380,Z2626,Z3990⟩,⟨(R u44 Z534 44),Z1581,Z2897,(R Z4070 u114 114)⟩,⟨(R u65 Z821 65),Z1881,Z3376,(R Z4155 u124 124)⟩,⟨(R Z1054 u69 69),(R u44 Z2233 44),Z3905,(R Z1054 u69 69)⟩⟩,⟨⟨(R u7 Z286 7),Z1428,Z2692,(R Z4008 u56 56)⟩,⟨Z613,Z1631,(R u61 (R u57 Z3106 57) 61),(R Z4088 u126 126)⟩,⟨Z916,(R u70 Z1946 70),Z3570,Z916⟩,⟨Z1105,Z2332,Z3924,Z1105⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z1493,Z2758,Z4031⟩,⟨(R u70 Z674 70),Z1746,(R (R Z3258 u123 123) u125 125),Z4112⟩,⟨Z958,(R u71 Z2003 71),Z3763,Z958⟩,⟨Z1163,Z2415,Z3946,Z1163⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R Z1346 u25 25) u59 59),(R Z2484 u108 108),Z3977⟩,⟨Z503,Z1565,Z2843,(R (R Z4056 u90 90) u114 114)⟩,⟨Z768,Z1831,Z3310,(R Z4143 u56 56)⟩,⟨Z1004,(R u44 Z2179 44),Z3866,Z1004⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1386,(R (R Z2644 u113 113) u123 123),Z3996⟩,⟨Z559,Z1587,Z2902,(R Z4075 u126 126)⟩,⟨Z845,Z1889,Z3388,(R Z4159 u124 124)⟩,⟨(R u6 Z1074 6),(R u44 Z2243 44),Z3909,(R u6 Z1074 6)⟩⟩,⟨⟨(R u71 Z302 71),Z1462,(R (R Z2699 u114 114) u124 124),(R Z4012 u126 126)⟩,⟨Z622,Z1638,(R u61 (R u57 Z3116 57) 61),(R Z4095 u114 114)⟩,⟨Z929,(R u70 Z1951 70),Z3579,Z929⟩,⟨(R u7 Z1129 7),(R u106 Z2360 106),Z3928,(R u7 Z1129 7)⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z1510,Z2783,Z4035⟩,⟨Z686,Z1773,(R Z3262 u123 123),Z4126⟩,⟨Z975,Z2043,Z3780,Z975⟩,⟨Z1193,Z2420,Z3954,Z1193⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1202,Z2427,Z3964⟩,⟨(R u65 Z405 65),(R (R Z1533 u90 90) u126 126),Z2806,Z4043⟩,⟨(R u71 Z721 71),Z1780,Z3268,Z4131⟩,⟨Z984,Z2054,Z3823,Z984⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z1372 u89 89) u123 123),(R (R Z2562 u49 49) u58 58),Z3982⟩,⟨Z513,Z1571,Z2849,(R Z4062 u90 90)⟩,⟨Z778,Z1841,Z3320,(R Z4148 u114 114)⟩,⟨Z1039,(R (R Z2221 u108 108) u123 123),Z3881,Z1039⟩⟩,⟨⟨(R u70 Z275 70),Z1394,Z2655,(R Z4001 u114 114)⟩,⟨(R Z577 u108 108),Z1612,Z2908,Z4081⟩,⟨(R (R Z895 u90 90) u114 114),(R Z1901 u69 69),Z3512,(R Z4164 u56 56)⟩,⟨(R u70 Z1093 70),Z2317,Z3915,(R u70 Z1093 70)⟩⟩,⟨⟨(R u71 Z311 71),(R (R Z1479 u89 89) u125 125),Z2742,Z4019⟩,⟨(R u6 Z650 6),(R (R Z1687 u105 105) u113 113),(R u61 (R u57 Z3124 57) 61),Z4101⟩,⟨Z939,(R u71 Z1991 71),Z3615,Z939⟩,⟨(R u71 Z1148 71),Z2382,(R Z3933 u124 124),(R u71 Z1148 71)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1291 u25 25) u58 58),Z2459,Z3968⟩,⟨(R u106 Z454 106),Z1540,Z2835,Z4047⟩,⟨(R u71 Z729 71),Z1789,Z3276,(R Z4136 u56 56)⟩,⟨Z992,Z2062,Z3858,Z992⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1376,(R (R Z2615 u49 49) u59 59),Z3986⟩,⟨Z522,Z1576,Z2890,Z4067⟩,⟨Z787,(R Z1850 u108 108),Z3335,(R Z4152 u114 114)⟩,⟨Z1048,(R u44 Z2230 44),Z3902,Z1048⟩⟩,⟨⟨(R u70 Z279 70),Z1418,Z2679,Z4005⟩,⟨Z609,Z1623,(R u44 Z3069 44),Z4085⟩,⟨Z905,(R u70 Z1940 70),Z3564,Z905⟩,⟨(R u70 Z1100 70),(R (R Z2327 u105 105) u125 125),Z3921,(R u70 Z1100 70)⟩⟩,⟨⟨Z315,Z1485,(R (R Z2751 u113 113) u125 125),Z4024⟩,⟨(R u70 Z668 70),(R u106 Z1721 106),Z3246,Z4108⟩,⟨Z948,(R u71 Z1999 71),Z3620,Z948⟩,⟨(R u71 Z1155 71),Z2412,Z3937,(R u71 Z1155 71)⟩⟩⟩,⟨⟨⟨Z35,Z1322,Z2475,(R Z3974 u124 124)⟩,⟨Z490,Z1562,Z2839,(R Z4051 u90 90)⟩,⟨Z739,Z1826,Z3298,(R Z4140 u114 114)⟩,⟨Z1000,(R u122 (R u106 Z2163 106) 122),Z3862,Z1000⟩⟩,⟨⟨(R u6 Z255 6),Z1382,(R (R Z2641 u113 113) u123 123),Z3991⟩,⟨(R u44 Z540 44),Z1584,Z2899,Z4072⟩,⟨(R u65 Z824 65),Z1883,Z3380,(R Z4156 u126 126)⟩,⟨Z1057,(R u44 Z2240 44),Z3906,Z1057⟩⟩,⟨⟨(R u7 Z287 7),(R Z1449 u25 25),(R (R Z2694 u114 114) u124 124),(R Z4009 u124 124)⟩,⟨Z616,Z1634,(R u61 (R u57 Z3110 57) 61),Z4089⟩,⟨Z925,(R u70 Z1947 70),Z3572,Z925⟩,⟨(R u7 Z1116 7),(R u106 Z2356 106),(R Z3925 u114 114),(R u7 Z1116 7)⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z1494,Z2770,(R Z4032 u90 90)⟩,⟨(R u70 Z676 70),Z1754,(R (R Z3259 u123 123) u125 125),Z4123⟩,⟨Z964,(R u71 Z2004 71),Z3775,Z964⟩,⟨(R Z1186 u56 56),Z2416,(R Z3948 u90 90),(R Z1186 u56 56)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z1354,Z2485,Z3978⟩,⟨Z504,Z1566,Z2844,(R Z4058 u90 90)⟩,⟨Z769,Z1832,(R (R Z3312 u124 124) u126 126),(R Z4144 u124 124)⟩,⟨Z1032,Z2214,Z3868,Z1032⟩⟩,⟨⟨(R u70 Z271 70),Z1388,(R (R Z2646 u113 113) u123 123),Z3997⟩,⟨Z564,Z1589,Z2903,Z4076⟩,⟨Z856,Z1890,Z3390,(R Z4160 u126 126)⟩,⟨(R u6 Z1077 6),Z2276,Z3910,(R u6 Z1077 6)⟩⟩,⟨⟨(R u71 Z303 71),Z1468,Z2700,Z4013⟩,⟨Z625,Z1639,(R u61 (R u57 Z3117 57) 61),Z4097⟩,⟨Z931,Z1952,Z3591,Z931⟩,⟨(R u7 Z1130 7),(R u106 Z2362 106),Z3929,(R u7 Z1130 7)⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R (R Z1529 u90 90) u126 126),(R (R Z2800 u114 114) u126 126),Z4038⟩,⟨(R u7 Z703 7),Z1774,(R (R Z3263 u123 123) u125 125),Z4127⟩,⟨Z976,Z2045,Z3783,Z976⟩,⟨Z1194,Z2421,Z3956,Z1194⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1846902 ok1846902)
