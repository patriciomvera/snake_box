import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2476403 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 132507192058031) (lf 155653) (lf 155653)) (node (lf 1351717) (lf 3211601) (lf 1351717) (lf 1351717)) (node (lf 68723570860061) (lf 131956831289446) (lf 68723570860061) (lf 68723570860061)) (lf 8120967257)) (node (node (lf 385055) (lf 17249018041) (lf 385055) (lf 385055)) (node (lf 128105521160357) (lf 3219847) (lf 128105521160357) (lf 128105521160357)) (lf 35738222010417) (lf 52232909938767)) (node (node (lf 711652314142883974) (lf 9482770506746634698944) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 16040452263) (lf 12886007872) (lf 16040452263) (lf 16040452263)) (lf 14027382921) (lf 57731139018789)) (node (node (lf 12684861589) (lf 3227941) (lf 12684861589) (lf 12684861589)) (node (lf 35737953542169) (lf 119858042454056) (lf 35737953542169) (lf 35737953542169)) (lf 14966989007) (lf 16712016041))) (node (node (node (lf 1597603) (lf 62129856716849) (lf 1597603) (lf 1597603)) (node (lf 125906229469349) (lf 3359067) (lf 125906229469349) (lf 125906229469349)) (lf 139100906021037) (lf 12765570287955624935450)) (node (node (lf 270353) (lf 17249050845) (lf 270353) (lf 270353)) (node (lf 102816082665643) (lf 1105925) (lf 102816082665643) (lf 102816082665643)) (lf 141300197728441) (lf 1008928926708908190)) (node (node (lf 101715094462601) (lf 3547567) (lf 101715094462601) (lf 101715094462601)) (node (lf 106114751783085) (lf 16912539772) (lf 106114751783085) (lf 106114751783085)) (lf 50033081278531) (lf 61029942616163)) (node (node (lf 10805829783) (lf 3309867) (lf 10805829783) (lf 10805829783)) (node (lf 16711622837) (lf 136351522422836) (lf 16711622837) (lf 16711622837)) (lf 123709085573325) (lf 1630363544824922154))) (node (node (node (lf 1122439) (lf 141303419347121) (lf 1122439) (lf 1122439)) (node (lf 127005338443943) (lf 3424613) (lf 127005338443943) (lf 127005338443943)) (lf 35738356244511) (lf 8389369947)) (node (node (lf 82814444134824463330082835) (lf 141304358887615) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 90673421238059478307651620) (lf 12885991488) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 6644359235) (lf 123710025212113)) (node (node (lf 50031738707987) (lf 3326223) (lf 50031738707987) (lf 50031738707987)) (node (lf 3557187603) (lf 14630920282) (lf 3557187603) (lf 3557187603)) (lf 7315497035) (lf 1908841)) (node (node (lf 53328528777241) (lf 3178809) (lf 53328528777241) (lf 53328528777241)) (node (lf 1531963) (lf 125357211287616) (lf 1531963) (lf 1531963)) (lf 6107586627) (lf 110016824881924623227781164))) (node (node (node (lf 9887797121271134814212) (lf 2072825) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 57728185999397) (lf 3342701) (lf 57728185999397) (lf 57728185999397)) (lf 140200686117039) (lf 139103053766813)) (node (node (lf 99516071190675) (lf 141304358904033) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449485359) (lf 16912523388) (lf 7449485359) (lf 7449485359)) (lf 1026932878448541828) (lf 9445746397715736690848)) (node (node (lf 1946378261) (lf 3490073) (lf 1946378261) (lf 1946378261)) (node (lf 11363464594523139899412) (lf 98966247473176) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 15906480325) (lf 128108608659625)) (node (node (lf 8264866511433774596240) (lf 3391811) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 103916399583387) (lf 126458467762266) (lf 103916399583387) (lf 103916399583387)) (lf 48934106488855) (lf 7584211023)))) (node (node (node (node (lf 286739) (lf 140203773452463) (lf 286739) (lf 286739)) (node (lf 55528894275619) (lf 3391829) (lf 55528894275619) (lf 55528894275619)) (node (lf 68723839311917) (lf 136355548954736) (lf 68723839311917) (lf 68723839311917)) (lf 12691900407449987498008)) (node (node (lf 1302673) (lf 141303956185273) (lf 1302673) (lf 1302673)) (node (lf 8560118009301034123428) (lf 3441021) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 11806208975238779568160) (lf 69825364451359)) (node (node (lf 31338296188951) (lf 3187075) (lf 31338296188951) (lf 31338296188951)) (node (lf 26941189365801) (lf 14630838362) (lf 26941189365801) (lf 26941189365801)) (lf 15638143173) (lf 13134550210374361710628)) (node (node (lf 2214846491) (lf 3211559) (lf 2214846491) (lf 2214846491)) (node (lf 66524279119897) (lf 131952670539816) (lf 66524279119897) (lf 66524279119897)) (lf 16040714443) (lf 7449976875))) (node (node (node (lf 172037) (lf 13577312605488510795824) (lf 172037) (lf 172037)) (node (lf 8412526040113556504708) (lf 3539291) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 139101174472885) (lf 121510733373595)) (node (node (lf 1319057) (lf 16980484285) (lf 1319057) (lf 1319057)) (node (lf 102266125508770) (lf 1187845) (lf 102266125508770) (lf 102266125508770)) (lf 7121298999747529801888) (lf 1843297)) (node (node (lf 6789122479188201341064) (lf 3227913) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 132504104607919) (lf 10201735192) (lf 132504104607919) (lf 132504104607919)) (lf 12175256455500821782594) (lf 13208364209916567371814)) (node (node (lf 12819095707) (lf 3178801) (lf 12819095707) (lf 12819095707)) (node (lf 12416524441) (lf 12482953274) (lf 12416524441) (lf 12416524441)) (lf 15101206733) (lf 8389501029))) (node (node (node (lf 1122313) (lf 132506789224625) (lf 1122313) (lf 1122313)) (node (lf 15503515811) (lf 3359079) (lf 15503515811) (lf 15503515811)) (lf 69823216705583) (lf 6510321741)) (node (node (lf 84672462880915) (lf 140754603065534) (lf 84672462880915) (lf 84672462880915)) (node (lf 15906218155) (lf 14630821978) (lf 15906218155) (lf 15906218155)) (lf 13624713411) (lf 141302345490641)) (node (node (lf 102815008792731) (lf 3195157) (lf 102815008792731) (lf 102815008792731)) (node (lf 1482805) (lf 15302008932) (lf 1482805) (lf 1482805)) (lf 6241755205) (lf 66528037642343)) (node (node (lf 87046200935750735069642768) (lf 3391803) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 33539064487979) (lf 138551351017536) (lf 33539064487979) (lf 33539064487979)) (lf 6241804309) (lf 139104396091597))) (node (node (node (lf 1286277) (lf 2072757) (lf 1286277) (lf 1286277)) (node (lf 89464347790445215167578120) (lf 3441009) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 17114325179) (lf 1135028616763637916)) (node (node (lf 810733705035423876) (lf 141304224751841) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 4228243495) (lf 1187847) (lf 4228243495) (lf 4228243495)) (lf 56630687948871) (lf 6778806339)) (node (node (lf 6241394717) (lf 3244315) (lf 6241394717) (lf 6241394717)) (node (lf 12685058213) (lf 119856968712216) (lf 12685058213) (lf 12685058213)) (lf 5436465227) (lf 16712016103)) (node (node (lf 2617548835) (lf 3342661) (lf 2617548835) (lf 2617548835)) (node (lf 855787295844155546) (lf 139652607492186) (lf 855787295844155546) (lf 855787295844155546)) (lf 103366625961301253300994070) (lf 62129856897071)))) (node (node (node (node (lf 1204357) (lf 1144046262788145326) (lf 1204357) (lf 1204357)) (node (lf 55528894341157) (lf 3539285) (lf 55528894341157) (lf 55528894341157)) (node (lf 95507501207548606221221916) (lf 139654620758136) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 16711884953)) (node (node (lf 1433735) (lf 68726792364093) (lf 1433735) (lf 1433735)) (node (lf 8560118009301034107016) (lf 3359103) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 106115691421873) (lf 123710025195727)) (node (node (lf 84628054252200188107210772) (lf 3260675) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 35737416605737) (lf 15301927012) (lf 35737416605737) (lf 35737416605737)) (lf 972891882010476680) (lf 15638241477)) (node (node (lf 2080595991) (lf 3408169) (lf 2080595991) (lf 2080595991)) (node (lf 66524279021593) (lf 102266661453876) (lf 66524279021593) (lf 66524279021593)) (lf 8781650092566125297862) (lf 7449894987))) (node (node (node (lf 1220741) (lf 132507192107217) (lf 1220741) (lf 1220741)) (node (lf 56628003282983) (lf 3342687) (lf 56628003282983) (lf 56628003282983)) (lf 7084401006900703232156) (lf 122060556427418)) (node (node (lf 1543675923) (lf 2089087) (lf 1543675923) (lf 1543675923)) (node (lf 4094009387) (lf 10201636888) (lf 4094009387) (lf 4094009387)) (lf 9445602264933327044768) (lf 53332689952801)) (node (node (lf 7969822190145161576584) (lf 3260685) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 132504104607913) (lf 12080783412) (lf 132504104607913) (lf 132504104607913)) (lf 120410416439491) (lf 131407277777063)) (node (node (lf 14966841503) (lf 3162419) (lf 14966841503) (lf 14966841503)) (node (lf 106115288703129) (lf 126456320278586) (lf 106115288703129) (lf 106115288703129)) (lf 8855446076609906966672) (lf 8389500973))) (node (node (node (lf 6198790635083801870468) (lf 8892402629997261095088) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 26940786663461) (lf 3228009) (lf 26940786663461) (lf 26940786663461)) (lf 11732696719070832476190) (lf 68725987057693)) (node (node (lf 1946329107) (lf 140203706269886) (lf 1946329107) (lf 1946329107)) (node (lf 12684992677) (lf 15301910628) (lf 12684992677) (lf 12684992677)) (lf 5167947843) (lf 123709890961569)) (node (node (lf 120407194820755) (lf 3211543) (lf 120407194820755) (lf 120407194820755)) (node (lf 33538661834789) (lf 16107315312) (lf 33538661834789) (lf 33538661834789)) (lf 14027432139) (lf 62129454227497)) (node (node (lf 106113677910169) (lf 3277119) (lf 106113677910169) (lf 106113677910169)) (node (lf 34638576050203) (lf 15301640278) (lf 34638576050203) (lf 34638576050203)) (lf 5973254165) (lf 1135039063399366860))) (node (node (node (lf 1679517) (lf 66527500640313) (lf 1679517) (lf 1679517)) (node (lf 101716168335525) (lf 3391859) (lf 101716168335525) (lf 101716168335525)) (lf 17114325151) (lf 53332690034767)) (node (node (lf 47830836371475) (lf 141304224555201) (lf 47830836371475) (lf 47830836371475)) (node (lf 11879702699) (lf 10201653272) (lf 11879702699) (lf 11879702699)) (lf 15503777987) (lf 6913024035)) (node (node (lf 85837127663781805736280084) (lf 3490077) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12819161239) (lf 131951596797976) (lf 12819161239) (lf 12819161239)) (lf 5302214727) (lf 16175145189)) (node (node (lf 2886000675) (lf 3342663) (lf 2886000675) (lf 2886000675)) (node (lf 35738222026805) (lf 136354475212896) (lf 35738222026805) (lf 35738222026805)) (lf 12617996332616565440534) (lf 7449927759)))) (node (node (node (node (lf 1335431) (lf 62129856946281) (lf 1335431) (lf 1335431)) (node (lf 99517145063587) (lf 3473751) (lf 99517145063587) (lf 99517145063587)) (lf 139101174472891) (lf 51133398278171)) (node (node (lf 1695919) (lf 1711436585126035516) (lf 1695919) (lf 1695919)) (node (lf 3959791659) (lf 3473791) (lf 3959791659) (lf 3959791659)) (lf 141300197744817) (lf 140202833862815)) (node (node (lf 119307280507029) (lf 3416479) (lf 119307280507029) (lf 119307280507029)) (node (lf 91880723694654925561987088) (lf 16107233392) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 1044953874766004360) (lf 15906676901)) (node (node (lf 6375596055) (lf 3522857) (lf 6375596055) (lf 6375596055)) (node (lf 11511308769138242289688) (lf 123157382692916) (lf 11511308769138242289688) (lf 11511308769138242289688)) (lf 62128917192781) (lf 1630363545496207402))) (node (node (node (lf 73735) (lf 141303419363537) (lf 73735) (lf 73735)) (node (lf 96218610196643) (lf 3490145) (lf 96218610196643) (lf 96218610196643)) (lf 9298010295745849426076) (lf 6510321755)) (node (node (lf 3422740499) (lf 210015244501054) (lf 3422740499) (lf 3422740499)) (node (lf 7315267629) (lf 12080685108) (lf 7315267629) (lf 7315267629)) (lf 5033730115) (lf 12986944728738600452128)) (node (node (lf 50029859676187) (lf 3211535) (lf 50029859676187) (lf 50029859676187)) (node (lf 8855301943827497287824) (lf 12886089792) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 1679437) (lf 130857454854310)) (node (node (lf 35736342749209) (lf 3424565) (lf 35736342749209) (lf 35736342749209)) (node (lf 136902151184553) (lf 139650460008506) (lf 136902151184553) (lf 136902151184553)) (lf 679955) (lf 68727060930637))) (node (node (node (lf 237573) (lf 811091) (lf 237573) (lf 237573)) (node (lf 57727649128487) (lf 3441003) (lf 57727649128487) (lf 57727649128487)) (lf 140200686117051) (lf 123709890977997)) (node (node (lf 3556974613) (lf 141304359002305) (lf 3556974613) (lf 3556974613)) (node (lf 1433647) (lf 16107217008) (lf 1433647) (lf 1433647)) (lf 13758931139) (lf 9445746397716005191888)) (node (node (lf 981871590655615122) (lf 3375385) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 33538930286613) (lf 16912621692) (lf 33538930286613) (lf 33538930286613)) (lf 14027432133) (lf 13282196226605860028456)) (node (node (lf 123705863938201) (lf 3408193) (lf 123705863938201) (lf 123705863938201)) (node (lf 11584834534455803985946) (lf 16912449622) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 1531272257321074708) (lf 1135037413527748780))) (node (node (node (lf 385041) (lf 66527433523256) (lf 385041) (lf 385041)) (node (lf 97318121824393) (lf 3539315) (lf 97318121824393) (lf 97318121824393)) (lf 35738356260913) (lf 69825498701911)) (node (node (lf 87421443301523) (lf 141303419248833) (lf 87421443301523) (lf 87421443301523)) (node (lf 11745452199) (lf 12080701492) (lf 11745452199) (lf 11745452199)) (lf 14027382981) (lf 57731139264581)) (node (node (lf 14832345243) (lf 3277089) (lf 14832345243) (lf 14832345243)) (node (lf 104465954029718) (lf 98967321215016) (lf 104465954029718) (lf 104465954029718)) (lf 7449731143) (lf 15638241449)) (node (node (lf 11208532131) (lf 3293515) (lf 11208532131) (lf 11208532131)) (node (lf 33539064504365) (lf 131956697071716) (lf 33539064504365) (lf 33539064504365)) (lf 5973401625) (lf 69826438291535))))) (node (node (node (node (node (lf 548869) (lf 140203907735759) (lf 548869) (lf 548869)) (node (lf 29139809902627) (lf 3244369) (lf 29139809902627) (lf 29139809902627)) (node (lf 35738221977645) (lf 136354877866086) (lf 35738221977645) (lf 35738221977645)) (lf 6510288921)) (node (node (lf 647199) (lf 16712016089) (lf 647199) (lf 647199)) (node (lf 101716705222793) (lf 3375485) (lf 101716705222793) (lf 101716705222793)) (lf 35738222010401) (lf 69825364451415)) (node (node (lf 1253401) (lf 9482770504547611443392) (lf 1253401) (lf 1253401)) (node (lf 16040583343) (lf 704519) (lf 16040583343) (lf 16040583343)) (lf 15638143175) (lf 59930162274341)) (node (node (lf 14832345237) (lf 3309861) (lf 14832345237) (lf 14832345237)) (node (lf 66524816023605) (lf 123156577386536) (lf 66524816023605) (lf 66524816023605)) (lf 16040730831) (lf 9150666052579048063144))) (node (node (node (lf 873787397950718084) (lf 62129722499121) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 6641602578041397330052) (lf 3391835) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 139100906021021) (lf 12765561280206010400794)) (node (node (lf 401425) (lf 141304224653533) (lf 401425) (lf 401425)) (node (lf 102815948431523) (lf 1089543) (lf 102815948431523) (lf 102815948431523)) (lf 106115557105825) (lf 1144037465621479582)) (node (node (lf 119309428007063) (lf 3383707) (lf 119309428007063) (lf 119309428007063)) (node (lf 132503030849709) (lf 17046683655) (lf 132503030849709) (lf 132503030849709)) (lf 5302214723) (lf 57731273482311)) (node (node (lf 12819112095) (lf 3457325) (lf 12819112095) (lf 12819112095)) (node (lf 12953526441) (lf 138550545711156) (lf 12953526441) (lf 12953526441)) (lf 15101206735) (lf 1941613))) (node (node (node (lf 1237127) (lf 132507057660081) (lf 1237127) (lf 1237127)) (node (lf 15503532199) (lf 3457381) (lf 15503532199) (lf 15503532199)) (lf 69823350956091) (lf 6241869853)) (node (node (lf 10134659219) (lf 141304358756543) (lf 10134659219) (lf 10134659219)) (node (lf 11879686315) (lf 704517) (lf 11879686315) (lf 11879686315)) (lf 6644392003) (lf 141302345490653)) (node (node (lf 10404224882845128286226) (lf 3490067) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 3959840803) (lf 15033171985) (lf 3959840803) (lf 3959840803)) (lf 5436448837) (lf 62129454243941)) (node (node (lf 53330676293661) (lf 3211577) (lf 53330676293661) (lf 53330676293661)) (node (lf 34638710399027) (lf 126456722931776) (lf 34638710399027) (lf 34638710399027)) (lf 6107586579) (lf 139104396091621))) (node (node (node (lf 1286289) (lf 2040037) (lf 1286289) (lf 1286289)) (node (lf 57728186064937) (lf 3285391) (lf 57728186064937) (lf 57728186064937)) (lf 140200686117023) (lf 139103322218701)) (node (node (lf 99516339658901) (lf 141304358904001) (lf 99516339658901) (lf 99516339658901)) (node (lf 3154468903) (lf 17046683653) (lf 3154468903) (lf 3154468903)) (lf 1630279) (lf 9445746396616225063072)) (node (node (lf 6241361947) (lf 3522841) (lf 6241361947) (lf 6241361947)) (node (lf 11363464596172608667668) (lf 102264782405656) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 15906611405) (lf 136905372803303)) (node (node (lf 8265006124671624773776) (lf 3178821) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 105015911211163) (lf 131956025983066) (lf 105015911211163) (lf 105015911211163)) (lf 52232641470535) (lf 7584210991)))) (node (node (node (node (lf 548883) (lf 1144046262788341966) (lf 548883) (lf 548883)) (node (lf 29140078370853) (lf 3424597) (lf 29140078370853) (lf 29140078370853)) (node (lf 68723839311901) (lf 138554572243056) (lf 68723839311901) (lf 68723839311901)) (lf 16711950553)) (node (node (lf 1433745) (lf 136904835801273) (lf 1433745) (lf 1433745)) (node (lf 8560081976655523119240) (lf 3473789) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 11806208975238779502624) (lf 69825364418639)) (node (node (lf 48930482233367) (lf 3195139) (lf 48930482233367) (lf 48930482233367)) (node (lf 35737416622121) (lf 15033171975) (lf 35737416622121) (lf 35737416622121)) (lf 15637979273) (lf 13134568224772871192612)) (node (node (lf 2214846487) (lf 3227943) (lf 2214846487) (lf 2214846487)) (node (lf 35737953443865) (lf 136350717116456) (lf 35737953443865) (lf 35737953443865)) (lf 14966972615) (lf 7315677259))) (node (node (node (lf 303109) (lf 13577312605488242360368) (lf 303109) (lf 303109)) (node (lf 8412526040113757855876) (lf 3195229) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 139101174472877) (lf 122610245001371)) (node (node (lf 1450129) (lf 16980353213) (lf 1450129) (lf 1450129)) (node (lf 1417261) (lf 1089553) (lf 1417261) (lf 1417261)) (lf 9445602264933595545776) (lf 53332690051153)) (node (node (lf 7969714099905612644488) (lf 3178765) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 106114751766697) (lf 11274616849) (lf 106114751766697) (lf 106114751766697)) (lf 113813212455107) (lf 108202919607636519910162470)) (node (node (lf 14966579355) (lf 3211569) (lf 14966579355) (lf 14966579355)) (node (lf 16711622825) (lf 119859250413626) (lf 16711622825) (lf 16711622825)) (lf 16174948557) (lf 7315693645))) (node (node (node (lf 9739988966106397196292) (lf 141303419117745) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15503581351) (lf 3408231) (lf 15503581351) (lf 15503581351)) (lf 69823216705567) (lf 8389402717)) (node (node (lf 1220629) (lf 140754602934462) (lf 1220629) (lf 1220629)) (node (lf 11879686309) (lf 15033171973) (lf 11879686309) (lf 11879686309)) (lf 13624729795) (lf 123710025113761)) (node (node (lf 120407194837147) (lf 3227925) (lf 120407194837147) (lf 120407194837147)) (node (lf 33538930286643) (lf 15435874321) (lf 33538930286643) (lf 33538930286643)) (lf 7315497029) (lf 62129454243881)) (node (node (lf 87046201075363972919820304) (lf 3440955) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 33539064487963) (lf 139650862661696) (lf 33539064487963) (lf 33539064487963)) (lf 5570600981) (lf 139104396091565))) (node (node (node (lf 1417349) (lf 1876149) (lf 1417349) (lf 1417349)) (node (lf 89464347826474012186542088) (lf 3457393) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 140200551866543) (lf 1135030266232406172)) (node (node (lf 1237015) (lf 141304224751809) (lf 1237015) (lf 1237015)) (node (lf 7449468967) (lf 1105937) (lf 7449468967) (lf 7449468967)) (lf 12027664488512300269574) (lf 6778806307)) (node (node (lf 4093878293) (lf 3277083) (lf 4093878293) (lf 4093878293)) (node (lf 846777897163456660) (lf 123155503644696) (lf 846777897163456660) (lf 846777897163456660)) (lf 5436465223) (lf 136904835915945)) (node (node (lf 2885984291) (lf 3162439) (lf 2885984291) (lf 2885984291)) (node (lf 103366643761306) (lf 125359358771296) (lf 103366643761306) (lf 103366643761306)) (lf 12617996333166656897046) (lf 69826572574799)))) (node (node (node (node (lf 1335429) (lf 9372026984762097385646) (lf 1335429) (lf 1335429)) (node (lf 88253503491431971867082756) (lf 3359063) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 106115557187765) (lf 139654889193596) (lf 106115557187765) (lf 106115557187765)) (lf 136354476007576)) (node (node (lf 1695879) (lf 208915598770268) (lf 1695879) (lf 1695879)) (node (lf 1400875) (lf 3383707) (lf 1400875) (lf 1400875)) (lf 106115691421857) (lf 140202833862875)) (node (node (lf 84628054252196339615170568) (lf 3293443) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 62125695672361) (lf 15435874311) (lf 62125695672361) (lf 62125695672361)) (lf 1044949476048404616) (lf 15638241445)) (node (node (lf 4228112411) (lf 3424553) (lf 4228112411) (lf 4228112411)) (node (lf 11511056563710483300376) (lf 105565196386356) (lf 11511056563710483300376) (lf 11511056563710483300376)) (lf 1712209) (lf 7449894955))) (node (node (node (lf 1351813) (lf 132507192107185) (lf 1351813) (lf 1351813)) (node (lf 56628003266595) (lf 3375457) (lf 56628003266595) (lf 56628003266595)) (lf 9298023808194401697964) (lf 120960977551514)) (node (node (lf 1812111379) (lf 69826438225983) (lf 1812111379) (lf 1812111379)) (node (lf 7315234859) (lf 11274616837) (lf 7315234859) (lf 7315234859)) (lf 9445602263833815416992) (lf 53332555800657)) (node (node (lf 7969822190145161560200) (lf 3293453) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 7084346957107568115856) (lf 12482723857) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 113263389532354) (lf 128108608413863)) (node (node (lf 8191210140627843104918) (lf 3195187) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 136902151184565) (lf 131953878499386) (lf 136902151184565) (lf 136902151184565)) (lf 712787) (lf 68727060930661))) (node (node (node (lf 237585) (lf 9445818464107209818288) (lf 237585) (lf 237585)) (node (lf 31338833174565) (lf 3342697) (lf 31338833174565) (lf 31338833174565)) (lf 12953575611) (lf 8389369933)) (node (node (lf 3556941843) (lf 141304359002361) (lf 3556941843) (lf 3556941843)) (node (lf 15906218149) (lf 15435874309) (lf 15906218149) (lf 15906218149)) (lf 6778560579) (lf 123709890896033)) (node (node (lf 120409073901723) (lf 3227927) (lf 120409073901723) (lf 120409073901723)) (node (lf 33538661834773) (lf 16643981329) (lf 33538661834773) (lf 33538661834773)) (lf 13758980293) (lf 66527500738601)) (node (node (lf 123705863954585) (lf 3309887) (lf 123705863954585) (lf 123705863954585)) (node (lf 32439015923739) (lf 15435874390) (lf 32439015923739) (lf 32439015923739)) (lf 6241689621) (lf 1135039063399366828))) (node (node (node (lf 1679533) (lf 8121024600) (lf 1679533) (lf 1679533)) (node (lf 92919941079177) (lf 3424627) (lf 92919941079177) (lf 92919941079177)) (lf 9371810785588751483038) (lf 69825498701915)) (node (node (lf 10256524826167014998022) (lf 141303956250849) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 11879702695) (lf 11274616839) (lf 11879702695) (lf 11879702695)) (lf 15503843527) (lf 811075)) (node (node (lf 10805813403) (lf 3522847) (lf 10805813403) (lf 10805813403)) (node (lf 12752191654) (lf 136349643374616) (lf 12752191654) (lf 12752191654)) (lf 6375989323) (lf 132506789388457)) (node (node (lf 3422871587) (lf 3162443) (lf 3422871587) (lf 3422871587)) (node (lf 35738222026797) (lf 138553498501216) (lf 35738222026797) (lf 35738222026797)) (lf 1777753) (lf 7449927727)))) (node (node (node (node (lf 1597575) (lf 62129856946257) (lf 1597575) (lf 1597575)) (node (lf 125905424130211) (lf 3490135) (lf 125905424130211) (lf 125905424130211)) (lf 103916399665325) (lf 52232909905995)) (node (node (lf 927837191354318982) (lf 1711436585126035516) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3959808043) (lf 3506559) (lf 3959808043) (lf 3959808043)) (lf 141300197744801) (lf 140202699612367)) (node (node (lf 88520954929289) (lf 3449251) (lf 88520954929289) (lf 88520954929289)) (node (lf 91882494582086001678942224) (lf 16643981319) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 1663051) (lf 15369543845)) (node (node (lf 6375858207) (lf 3162411) (lf 6375858207) (lf 6375858207)) (node (lf 12953526453) (lf 125356405981236) (lf 12953526453) (lf 12953526453)) (lf 12396644407632502292496) (lf 13355938164704931299370))) (node (node (node (lf 188423) (lf 141303419363505) (lf 188423) (lf 188423)) (node (lf 11342766243) (lf 3514795) (lf 11342766243) (lf 11342766243)) (lf 9298023808193998979228) (lf 68725987057755)) (node (node (lf 5570224147) (lf 1720444884026638398) (lf 5570224147) (lf 5570224147)) (node (lf 4094009381) (lf 12482723845) (lf 4094009381) (lf 4094009381)) (lf 6644342851) (lf 12986944728738332016672)) (node (node (lf 50029725442067) (lf 3244303) (lf 50029725442067) (lf 50029725442067)) (node (lf 8855301943827363070096) (lf 704529) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 5436448843) (lf 1071984270166769830)) (node (node (lf 53328528793625) (lf 3473717) (lf 53328528793625) (lf 53328528793625)) (node (lf 136902151184537) (lf 12885606464) (lf 136902151184537) (lf 136902151184537)) (lf 6107619411) (lf 68727060930605))) (node (node (node (lf 368669) (lf 811059) (lf 368669) (lf 368669)) (node (lf 57728185999399) (lf 3457387) (lf 57728185999399) (lf 57728185999399)) (lf 12953575599) (lf 139103322218715)) (node (node (lf 3557007381) (lf 141304358969585) (lf 3557007381) (lf 3557007381)) (node (lf 3288719403) (lf 16643981317) (lf 3288719403) (lf 3288719403)) (lf 15369543875) (lf 8302034753247350751392)) (node (node (lf 981886983952629915) (lf 3408153) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 11363464596172608782372) (lf 17046683665) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 14832771277) (lf 132506789404901)) (node (node (lf 123708011454621) (lf 3440961) (lf 123708011454621) (lf 123708011454621)) (node (lf 11584825526706189451290) (lf 17046683734) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 1531274456344330260) (lf 1957999))) (node (node (node (lf 647185) (lf 66527433523256) (lf 647185) (lf 647185)) (node (lf 128104984289447) (lf 3252619) (lf 128104984289447) (lf 128104984289447)) (lf 35738356260897) (lf 53332690001951)) (node (node (lf 10268893331) (lf 9482770506747171700960) (lf 10268893331) (lf 10268893331)) (node (lf 12819226795) (lf 12482723847) (lf 12819226795) (lf 12819226795)) (lf 14564253893) (lf 59930162520133)) (node (node (lf 10805813397) (lf 3293473) (lf 10805813397) (lf 10805813397)) (node (lf 12752044182) (lf 102265856147496) (lf 12752044182) (lf 12752044182)) (lf 7449862223) (lf 16712081641)) (node (node (lf 11476967587) (lf 3342667) (lf 11476967587) (lf 11476967587)) (node (lf 33539064504349) (lf 136354743648356) (lf 33539064504349) (lf 33539064504349)) (lf 66526963769431) (lf 69826438291503))))) (node (node (node (node (node (lf 155655) (lf 140203907735727) (lf 155655) (lf 155655)) (node (lf 55528088969251) (lf 3342673) (lf 55528088969251) (lf 55528088969251)) (node (lf 35738221977629) (lf 138553901154406) (lf 35738221977629) (lf 35738221977629)) (lf 8120901657)) (node (node (lf 647215) (lf 16712016057) (lf 647215) (lf 647215)) (node (lf 128105521225897) (lf 3391869) (lf 128105521225897) (lf 128105521225897)) (lf 35737953509409) (lf 52232909938719)) (node (node (lf 18143619768341) (lf 9482761497348356702400) (lf 18143619768341) (lf 18143619768341)) (node (lf 8781505959783715651750) (lf 1106006) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14564253833) (lf 13134568226422340206660)) (node (node (lf 14832607389) (lf 3326245) (lf 14832607389) (lf 14832607389)) (node (lf 31339638497305) (lf 125355600674856) (lf 31339638497305) (lf 31339638497305)) (lf 13893198023) (lf 7449976931))) (node (node (node (lf 1089541) (lf 13577312605488510992464) (lf 1089541) (lf 1089541)) (node (lf 8412490009117514285188) (lf 3440987) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 106115557138605) (lf 12765570287405265141786)) (node (node (lf 663569) (lf 141304224653501) (lf 663569) (lf 663569)) (node (lf 102816082649251) (lf 1106053) (lf 102816082649251) (lf 102816082649251)) (lf 141300197728433) (lf 1144037465621381278)) (node (node (lf 119307817394325) (lf 3178761) (lf 119307817394325) (lf 119307817394325)) (node (lf 106114751783081) (lf 17046757502) (lf 106114751783081) (lf 106114751783081)) (lf 6107553867) (lf 61029942616135)) (node (node (lf 14966595743) (lf 3522861) (lf 14966595743) (lf 14966595743)) (node (lf 12953526425) (lf 139650057355316) (lf 12953526425) (lf 12953526425)) (lf 16174948559) (lf 7584194661))) (node (node (node (lf 1368199) (lf 141303419314385) (lf 1368199) (lf 1368199)) (node (lf 11745419427) (lf 3506533) (lf 11745419427) (lf 11745419427)) (lf 69823350956079) (lf 68725718605901)) (node (node (lf 10403094675) (lf 140203773386943) (lf 10403094675) (lf 10403094675)) (node (lf 11611234469) (lf 1089622) (lf 11611234469) (lf 11611234469)) (lf 97322144410151951708749891) (lf 123710025212065)) (node (node (lf 10404368998033204142098) (lf 3522835) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 3959840787) (lf 15033573472) (lf 3959840787) (lf 3959840787)) (lf 6241787981) (lf 66527500755045)) (node (node (lf 53330676293657) (lf 3277113) (lf 53330676293657) (lf 53330676293657)) (node (lf 34638710399019) (lf 131954281152576) (lf 34638710399019) (lf 34638710399019)) (lf 5973368901) (lf 132507057823949))) (node (node (node (lf 1417361) (lf 2039989) (lf 1417361) (lf 1417361)) (node (lf 89462576903014139050622984) (lf 3375473) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 12819325103) (lf 139103322218653)) (node (node (lf 702645114753925252) (lf 141304358772929) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 4228243499) (lf 17046741118) (lf 4228243499) (lf 4228243499)) (lf 47834057990211) (lf 6913040483)) (node (node (lf 2214830101) (lf 3162395) (lf 2214830101) (lf 2214830101)) (node (lf 12685090997) (lf 105563317338136) (lf 12685090997) (lf 12685090997)) (lf 8707854109071898132676) (lf 16175145191)) (node (node (lf 8265006124671624741008) (lf 3195205) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 104466222637226) (lf 136354072559706) (lf 104466222637226) (lf 104466222637226)) (lf 52232641372183) (lf 69826572574823)))) (node (node (node (node (lf 548899) (lf 1144046262788341934) (lf 548899) (lf 548899)) (node (lf 55528357437477) (lf 3473749) (lf 55528357437477) (lf 55528357437477)) (node (lf 68723570810925) (lf 139654083887216) (lf 68723570810925) (lf 68723570810925)) (lf 15101272217)) (node (node (lf 1695889) (lf 1153058409375531192) (lf 1695889) (lf 1695889)) (node (lf 8560118005452542083208) (lf 3506557) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 11806208975238511067168) (lf 69825364418591)) (node (node (lf 31338296188949) (lf 3219847) (lf 31338296188949) (lf 31338296188949)) (node (lf 62125695688745) (lf 15033491552) (lf 62125695688745) (lf 62125695688745)) (lf 15638143185) (lf 13134568226422339960868)) (node (node (lf 4228128799) (lf 3309863) (lf 4228128799) (lf 4228128799)) (node (lf 66524816023593) (lf 138549740404776) (lf 66524816023593) (lf 66524816023593)) (lf 16040714439) (lf 7315677227))) (node (node (node (lf 565253) (lf 13577312604388730732592) (lf 565253) (lf 565253)) (node (lf 1368103) (lf 3342685) (lf 1368103) (lf 1368103)) (lf 139101174472861) (lf 122060556427466)) (node (node (lf 1712273) (lf 139104127525053) (lf 1712273) (lf 1712273)) (node (lf 3288703019) (lf 1187973) (lf 3288703019) (lf 3288703019)) (lf 9445602264933595545760) (lf 53332690018385)) (node (node (lf 7969822190145161576596) (lf 3195149) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 132503030833321) (lf 11275477032) (lf 132503030833321) (lf 132503030833321)) (lf 120410416455883) (lf 13208337187768711561254)) (node (node (lf 12819095703) (lf 3309873) (lf 12819095703) (lf 12819095703)) (node (lf 16711622809) (lf 123157785346106) (lf 16711622809) (lf 16711622809)) (lf 132506252353741) (lf 7315693613))) (node (node (node (lf 9740061023700435124228) (lf 9445818464107210014928) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 8486285992611741450374) (lf 3424615) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 11732417495893935505438) (lf 6510321693)) (node (node (lf 29138736029715) (lf 1153061708313116862) (lf 29138736029715) (lf 29138736029715)) (node (lf 12685025453) (lf 15033475168) (lf 12685025453) (lf 12685025453)) (lf 111063963566275) (lf 141302345490593)) (node (node (lf 120409073885339) (lf 3277077) (lf 120409073885339) (lf 120409073885339)) (node (lf 31339638579237) (lf 15436226662) (lf 31339638579237) (lf 31339638579237)) (lf 7315628109) (lf 66527500754985)) (node (node (lf 88521357631641) (lf 3522875) (lf 88521357631641) (lf 88521357631641)) (node (lf 34638576115755) (lf 14630469718) (lf 34638576115755) (lf 34638576115755)) (lf 6241853509) (lf 139104127590605))) (node (node (node (lf 1679493) (lf 138555109966004) (lf 1679493) (lf 1679493)) (node (lf 89464347826477860678565896) (lf 3482023) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 140200551866527) (lf 1826911)) (node (node (lf 47830433718291) (lf 141304224686305) (lf 47830433718291) (lf 47830433718291)) (node (lf 7449600047) (lf 1187975) (lf 7449600047) (lf 7449600047)) (lf 12027736546106338197510) (lf 843875)) (node (node (lf 6241361941) (lf 3391773) (lf 6241361941) (lf 6241361941)) (node (lf 12819308711) (lf 125354526933016) (lf 12819308711) (lf 12819308711)) (lf 6376005711) (lf 15638257833)) (node (node (lf 3422855203) (lf 3211591) (lf 3422855203) (lf 3422855203)) (node (lf 104466155389082) (lf 126458870415456) (lf 104466155389082) (lf 104466155389082)) (lf 12617969311018801217558) (lf 69826572574767)))) (node (node (node (node (lf 1597573) (lf 1144045712428351662) (lf 1597573) (lf 1597573)) (node (lf 88255274378863047984037892) (lf 3408215) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 106115557187757) (lf 1794139)) (node (node (lf 1433759) (lf 208915598770236) (lf 1433759) (lf 1433759)) (node (lf 3154485291) (lf 3408255) (lf 3154485291) (lf 3154485291)) (lf 141300197744829) (lf 123710025195679)) (node (node (lf 84628054252200188107194376) (lf 3326211) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 62126769446957) (lf 15436144742) (lf 62126769446957) (lf 62126769446957)) (lf 1044953874094915720) (lf 128108474179749)) (node (node (lf 6375596059) (lf 3457321) (lf 6375596059) (lf 6375596059)) (node (lf 11511308769138242387992) (lf 12080300084) (lf 11511308769138242387992) (lf 11511308769138242387992)) (lf 62127843434573) (lf 6644391979))) (node (node (node (lf 1613957) (lf 141303419363561) (lf 1613957) (lf 1613957)) (node (lf 10846892702916925472774) (lf 3408225) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 9298023808194401697948) (lf 122060489179290)) (node (node (lf 3422724115) (lf 210015244632158) (lf 3422724115) (lf 3422724115)) (node (lf 3288703013) (lf 11275378728) (lf 3288703013) (lf 3288703013)) (lf 1597507) (lf 12986944728738600517712)) (node (node (lf 1269787) (lf 3326221) (lf 1269787) (lf 1269787)) (node (lf 8855234388183685070992) (lf 12483436602) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 119860593524939) (lf 131407143297191)) (node (node (lf 1318945) (lf 3375413) (lf 1318945) (lf 1318945)) (node (lf 101716973658265) (lf 136351925076026) (lf 101716973658265) (lf 101716973658265)) (lf 745555) (lf 62129722662989))) (node (node (node (lf 368657) (lf 9445818464106941382832) (lf 368657) (lf 368657)) (node (lf 57727112241189) (lf 3359083) (lf 57727112241189) (lf 57727112241189)) (lf 106115691405487) (lf 8389369885)) (node (node (lf 29139004497941) (lf 141304359002353) (lf 29139004497941) (lf 29139004497941)) (node (lf 15906349229) (lf 15436128358) (lf 15906349229) (lf 15906349229)) (lf 6778626117) (lf 141302345474209)) (node (node (lf 120409073868947) (lf 3277079) (lf 120409073868947) (lf 120409073868947)) (node (lf 29140480991253) (lf 16644186232) (lf 29140480991253) (lf 29140480991253)) (lf 14832738507) (lf 66528037642281)) (node (node (lf 123708011454623) (lf 3350935) (lf 123708011454623) (lf 123708011454623)) (node (lf 11584834534455804051498) (lf 16107044950) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 1531274456747098180) (lf 1080994217999302828))) (node (node (node (lf 918828892453732484) (lf 8121024568) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128104447402149) (lf 3473779) (lf 128104447402149) (lf 128104447402149)) (lf 1581121) (lf 53332690034719)) (node (node (lf 84023517438318590189256710) (lf 141303956250817) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12819243183) (lf 11275395112) (lf 12819243183) (lf 12819243183)) (lf 127007486173379) (lf 811043)) (node (node (lf 10537361557) (lf 3178785) (lf 10537361557) (lf 10537361557)) (node (lf 12752191638) (lf 138548666662936) (lf 12752191638) (lf 12752191638)) (lf 7449731147) (lf 16712016101)) (node (node (lf 3422904355) (lf 3195211) (lf 3422904355) (lf 3422904355)) (node (lf 35738222026781) (lf 139653010145376) (lf 35738222026781) (lf 35738222026781)) (lf 6510288983) (lf 8523735119)))) (node (node (node (node (lf 1335443) (lf 62129856946225) (lf 1335443) (lf 1335443)) (node (lf 99517413531813) (lf 3539287) (lf 99517413531813) (lf 99517413531813)) (lf 103916399665309) (lf 12765570287955625001034)) (node (node (lf 1187857) (lf 1711436585126035516) (lf 1187857) (lf 1187857)) (node (lf 3959775267) (lf 3539327) (lf 3959775267) (lf 3959775267)) (lf 106115557171377) (lf 140202699612319)) (node (node (lf 101715631349911) (lf 3482023) (lf 101715631349911) (lf 101715631349911)) (node (lf 91882494649641645491191824) (lf 16644104312) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 5167996995) (lf 1062977070777794724)) (node (node (lf 86441664369572614550798358) (lf 3195179) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12416622761) (lf 126455917625396) (lf 12416622761) (lf 12416622761)) (lf 12396716465226540220432) (lf 1630363545496010794))) (node (node (node (lf 319495) (lf 132507191877809) (lf 319495) (lf 319495)) (node (lf 127004935774371) (lf 3375461) (lf 127004935774371) (lf 127004935774371)) (lf 1564735) (lf 53332555816989)) (node (node (lf 3422773267) (lf 1720444884026638398) (lf 3422773267) (lf 3422773267)) (node (lf 7315234853) (lf 12483338298) (lf 7315234853) (lf 7315234853)) (lf 5033746499) (lf 12986944727638820388896)) (node (node (lf 50031738724379) (lf 3260687) (lf 50031738724379) (lf 50031738724379)) (node (lf 3959857203) (lf 1187926) (lf 3959857203) (lf 3959857203)) (lf 5167996997) (lf 127558852591782)) (node (node (lf 53330676293663) (lf 3506485) (lf 53330676293663) (lf 53330676293663)) (node (lf 136901614182553) (lf 119859653066816) (lf 136901614182553) (lf 136901614182553)) (lf 5839151171) (lf 68726792429645))) (node (node (node (lf 630813) (lf 679987) (lf 630813) (lf 630813)) (node (lf 31339370061861) (lf 3506539) (lf 31339370061861) (lf 31339370061861)) (lf 12953575583) (lf 123709890977949)) (node (node (lf 83417800140907063963435012) (lf 141304358969569) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3288719399) (lf 16644087928) (lf 3288719399) (lf 3288719399)) (lf 125907840311491) (lf 9445746397716005191840)) (node (node (lf 1286173) (lf 3424537) (lf 1286173) (lf 1286173)) (node (lf 11363464596172608782356) (lf 17046839422) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 15906513101) (lf 136904835916005)) (node (node (lf 123708011454617) (lf 3522881) (lf 123708011454617) (lf 123708011454617)) (node (lf 11584834533905444192282) (lf 123159932829786) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 1531274456746983444) (lf 7584211047))) (node (node (node (lf 253959) (lf 17249018089) (lf 253959) (lf 253959)) (node (lf 101716168335497) (lf 3449251) (lf 101716168335497) (lf 101716168335497)) (lf 35738356228145) (lf 69825498701903)) (node (node (lf 10671562903) (lf 9482770506747171700928) (lf 10671562903) (lf 10671562903)) (node (lf 16040452267) (lf 12483354682) (lf 16040452267) (lf 16040452267)) (lf 15637995717) (lf 59930162520101)) (node (node (lf 12684894365) (lf 3178789) (lf 12684894365) (lf 12684894365)) (node (lf 1515577) (lf 105564391079976) (lf 1515577) (lf 1515577)) (lf 14027448523) (lf 136905372803241)) (node (node (lf 11476983971) (lf 3440973) (lf 11476983971) (lf 11476983971)) (node (lf 68723570860085) (lf 138553766936676) (lf 68723570860085) (lf 68723570860085)) (lf 53332287348761) (lf 140203907735783))))) (node (node (node (node (node (lf 286727) (lf 140203773452495) (lf 286727) (lf 286727)) (node (lf 29140078338083) (lf 3375445) (lf 29140078338083) (lf 29140078338083)) (node (lf 68723839311925) (lf 139653412798566) (lf 68723839311925) (lf 68723839311925)) (lf 66526963769369)) (node (node (lf 9961593105864873607174) (lf 16711884985) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 6789194545579406164104) (lf 3416479) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 11806208975238779568176) (lf 69825364451407)) (node (node (lf 31337759301653) (lf 3162371) (lf 31337759301653) (lf 31337759301653)) (node (lf 1450033) (lf 14630469639) (lf 1450033) (lf 1450033)) (lf 15638077637) (lf 13134568226422340206628)) (node (node (lf 1302559) (lf 3162407) (lf 1302559) (lf 1302559)) (node (lf 66524279119913) (lf 126455112319016) (lf 66524279119913) (lf 66524279119913)) (lf 14966972619) (lf 7449976907))) (node (node (node (lf 73733) (lf 13577312605488510992432) (lf 73733) (lf 73733)) (node (lf 8412526037914533249156) (lf 3490139) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 106115557138589) (lf 122610379350171)) (node (node (lf 1187977) (lf 16980484317) (lf 1187977) (lf 1187977)) (node (lf 95669055742114) (lf 139269) (lf 95669055742114) (lf 95669055742114)) (lf 106115288670369) (lf 1144036915530023070)) (node (node (lf 101715631349897) (lf 3211529) (lf 101715631349897) (lf 101715631349897)) (node (lf 132503030849705) (lf 10200743953) (lf 132503030849705) (lf 132503030849705)) (lf 6107521091) (lf 13208364209916567371846)) (node (node (lf 10671579287) (lf 3457327) (lf 10671579287) (lf 10671579287)) (node (lf 16711688377) (lf 105565599039546) (lf 16711688377) (lf 16711688377)) (lf 132506252353743) (lf 8389533805))) (node (node (node (lf 1630343) (lf 141303419314353) (lf 1630343) (lf 1630343)) (node (lf 127005338427555) (lf 3539301) (lf 127005338427555) (lf 127005338427555)) (lf 69823350956063) (lf 68725718605853)) (node (node (lf 10403111059) (lf 140754603065566) (lf 10403111059) (lf 10403111059)) (node (lf 12684992683) (lf 14630469637) (lf 12684992683) (lf 12684992683)) (lf 13356277955) (lf 141302345490649)) (node (node (lf 10404369013426501148690) (lf 3178773) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 11289668610479358230546) (lf 15301640209) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 7315529805) (lf 57731273498665)) (node (node (lf 87045020344130017658339344) (lf 3359035) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 34638710399003) (lf 136352327729216) (lf 34638710399003) (lf 34638710399003)) (lf 5973368853) (lf 132507057823917))) (node (node (node (lf 1679505) (lf 2072805) (lf 1679505) (lf 1679505)) (node (lf 89464347826477860678582308) (lf 3408241) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 12819325087) (lf 1008927827197264028)) (node (node (lf 810733704834072708) (lf 141304224751857) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 7449468971) (lf 139271) (lf 7449468971) (lf 7449468971)) (lf 56630687883331) (lf 827491)) (node (node (lf 4093911069) (lf 3195163) (lf 4093911069) (lf 4093911069)) (node (lf 103915996881045) (lf 10201251864) (lf 103915996881045) (lf 103915996881045)) (lf 1695823) (lf 132506789404841)) (node (node (lf 1335331) (lf 3227973) (lf 1335331) (lf 1335331)) (node (lf 104466222637210) (lf 138553095848026) (lf 104466222637210) (lf 104466222637210)) (lf 12617996333166656897094) (lf 62129856897103)))) (node (node (node (node (lf 9518817198302440767492) (lf 1080995317645164718) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528894308389) (lf 3490133) (lf 55528894308389) (lf 55528894308389)) (node (lf 68723570810909) (lf 138555109113976) (lf 68723570810909) (lf 68723570810909)) (lf 136904298930329)) (node (node (lf 1302663) (lf 2072701) (lf 1302663) (lf 1302663)) (node (lf 8560118009301034123400) (lf 3539325) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 11806208974138999439392) (lf 105784551419033653416149022)) (node (node (lf 84628054144109948558278664) (lf 3227907) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 62126769446959) (lf 15301640199) (lf 62126769446959) (lf 62126769446959)) (lf 1044953874766020804) (lf 15906709733)) (node (node (lf 6375612447) (lf 3375401) (lf 6375612447) (lf 6375612447)) (node (lf 66524816023577) (lf 139649252048936) (lf 66524816023577) (lf 66524816023577)) (lf 16040845519) (lf 7315480619))) (node (node (node (lf 1122437) (lf 141303419363565) (lf 1122437) (lf 1122437)) (node (lf 56627600613411) (lf 3318163) (lf 56627600613411) (lf 56627600613411)) (lf 139100905971885) (lf 999920078253801626)) (node (node (lf 1204243) (lf 1153060608667254972) (lf 1204243) (lf 1204243)) (node (lf 3020251173) (lf 10200743941) (lf 3020251173) (lf 3020251173)) (lf 9445602264933595480224) (lf 53332690018337)) (node (node (lf 7969822186296669536392) (lf 3244301) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 132504104607917) (lf 12080021521) (lf 132504104607917) (lf 132504104607917)) (lf 120410282221763) (lf 13208364209366475784230)) (node (node (lf 14966579351) (lf 3326257) (lf 14966579351) (lf 14966579351)) (node (lf 106115288703145) (lf 125356808634426) (lf 106115288703145) (lf 106115288703145)) (lf 16175079633) (lf 8389501005))) (node (node (node (lf 11342651529) (lf 9445818464107210014896) (lf 11342651529) (lf 11342651529)) (node (lf 1384489) (lf 3457383) (lf 1384489) (lf 1384489)) (lf 11732696719620923834398) (lf 68725987057741)) (node (node (lf 1677893651) (lf 1153061708313116862) (lf 1677893651) (lf 1677893651)) (node (lf 15906250925) (lf 15301640197) (lf 15906250925) (lf 15906250925)) (lf 1613893) (lf 141302345474265)) (node (node (lf 102815008776339) (lf 3162391) (lf 102815008776339) (lf 102815008776339)) (node (lf 31339638579221) (lf 16107044881) (lf 31339638579221) (lf 31339638579221)) (lf 100344827939109294114947140) (lf 66528037642341)) (node (node (lf 123705863954589) (lf 3277117) (lf 123705863954589) (lf 123705863954589)) (node (lf 34638576115739) (lf 15033172054) (lf 34638576115739) (lf 34638576115739)) (lf 6241853461) (lf 139104127590573))) (node (node (node (lf 1417373) (lf 2039929) (lf 1417373) (lf 1417373)) (node (lf 97318121824421) (lf 3359091) (lf 97318121824421) (lf 97318121824421)) (lf 17114325167) (lf 53332690034775)) (node (node (lf 47830836387863) (lf 141304224686273) (lf 47830836387863) (lf 47830836387863)) (node (lf 91277957943850287122169894) (lf 10200743943) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 13893165251) (lf 6913024067)) (node (node (lf 6241624093) (lf 3440925) (lf 6241624093) (lf 6241624093)) (node (lf 12819308695) (lf 126454038577176) (lf 12819308695) (lf 12819308695)) (lf 7449747535) (lf 136905372803301)) (node (node (lf 6644080675) (lf 3227975) (lf 6644080675) (lf 6644080675)) (node (lf 1548349) (lf 131956428636256) (lf 1548349) (lf 1548349)) (lf 12617996333166656798742) (lf 8523735143)))) (node (node (node (node (lf 1204359) (lf 1974385) (lf 1204359) (lf 1204359)) (node (lf 95119098552483) (lf 3424599) (lf 95119098552483) (lf 95119098552483)) (lf 106115557187741) (lf 52233044189259)) (node (node (lf 1695903) (lf 208915598639164) (lf 1695903) (lf 1695903)) (node (lf 32438613270563) (lf 3441023) (lf 32438613270563) (lf 32438613270563)) (lf 106115691389089) (lf 140202833862863)) (node (node (lf 88520954929301) (lf 3350935) (lf 88520954929301) (lf 88520954929301)) (node (lf 62126769446953) (lf 16107044871) (lf 62126769446953) (lf 62126769446953)) (lf 1044953874766020744) (lf 15906676933)) (node (node (lf 4228112407) (lf 3506473) (lf 4228112407) (lf 4228112407)) (node (lf 11511308765289616048152) (lf 119858847760436) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 62128917192783) (lf 1630363545496207434))) (node (node (node (lf 1105927) (lf 132507192074417) (lf 1105927) (lf 1105927)) (node (lf 10847144907794593103878) (lf 3440993) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 9298023808194401632412) (lf 1810525)) (node (node (lf 1812127763) (lf 210015244632126) (lf 1812127763) (lf 1812127763)) (node (lf 4094042157) (lf 12080021509) (lf 4094042157) (lf 4094042157)) (lf 4765294659) (lf 12986944728738600517664)) (node (node (lf 32437673631771) (lf 3162383) (lf 32437673631771) (lf 32437673631771)) (node (lf 8855301943827497320592) (lf 12885426193) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 119860593516738) (lf 130857454854342)) (node (node (lf 35736342749213) (lf 3391797) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115288604825) (lf 138550948364346) (lf 106115288604825) (lf 106115288604825)) (lf 680003) (lf 62129722662957))) (node (node (node (lf 630801) (lf 9445818463007429755056) (lf 630801) (lf 630801)) (node (lf 31339370061863) (lf 3391851) (lf 31339370061863) (lf 31339370061863)) (lf 106115691405471) (lf 105181121531399715726917660)) (node (node (lf 1946361877) (lf 141304359002337) (lf 1946361877) (lf 1946361877)) (node (lf 8707709976289488486564) (lf 16107044869) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 11953940561512599404548) (lf 141302345441441)) (node (node (lf 837756402579759250) (lf 3293463) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 33538930286629) (lf 16912449553) (lf 33538930286629) (lf 33538930286629)) (lf 15906480331) (lf 13282196226605860044840)) (node (node (lf 106113677893785) (lf 3375425) (lf 106113677893785) (lf 106113677893785)) (node (lf 11584834534455804051482) (lf 16643981398) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 1531274456747098132) (lf 1135039063399170220))) (node (node (node (lf 253969) (lf 8120893496) (lf 253969) (lf 253969)) (node (lf 101716705222823) (lf 3506547) (lf 101716705222823) (lf 101716705222823)) (lf 35738356260921) (lf 53332690001999)) (node (node (lf 10256777031044682629126) (lf 141303956119745) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 16040468655) (lf 12080021511) (lf 16040468655) (lf 16040468655)) (lf 1035941177349128326) (lf 1876069)) (node (node (lf 12684861595) (lf 3211553) (lf 12684861595) (lf 12684861595)) (node (lf 12349390998) (lf 139648178307096) (lf 12349390998) (lf 12349390998)) (lf 6375989319) (lf 136904835899561)) (node (node (lf 6644129827) (lf 3244363) (lf 6644129827) (lf 6644129827)) (node (lf 68723839311931) (lf 126459138850916) (lf 68723839311931) (lf 68723839311931)) (lf 8120901719) (lf 8523735087)))) (node (node (node (node (lf 1597587) (lf 62129856913489) (lf 1597587) (lf 1597587)) (node (lf 125905692598437) (lf 3178841) (lf 125905692598437) (lf 125905692598437)) (lf 139100906021045) (lf 12765570287955625000986)) (node (node (lf 139273) (lf 17249050861) (lf 139273) (lf 139273)) (node (lf 10994520702001000833058) (lf 57349) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 106115557171361) (lf 1144037465621479630)) (node (node (lf 119307817394327) (lf 3514795) (lf 119307817394327) (lf 119307817394327)) (node (lf 97318524526761) (lf 16912449543) (lf 97318524526761) (lf 97318524526761)) (lf 6107537483) (lf 1892455)) (node (node (lf 10805829787) (lf 3244331) (lf 10805829787) (lf 10805829787)) (node (lf 12416622745) (lf 131953475846196) (lf 12416622745) (lf 12416622745)) (lf 14027448525) (lf 1630362445313294378))) (node (node (node (lf 581639) (lf 141303419347177) (lf 581639) (lf 581639)) (node (lf 11745435815) (lf 3391845) (lf 11745435815) (lf 11745435815)) (lf 35738356244527) (lf 6241869901)) (node (node (lf 5570256915) (lf 141304358887647) (lf 5570256915) (lf 5570256915)) (node (lf 7315365933) (lf 12885426181) (lf 7315365933) (lf 7315365933)) (lf 5570617411) (lf 123710025212121)) (node (node (lf 50031738740763) (lf 3293455) (lf 50031738740763) (lf 50031738740763)) (node (lf 3557187619) (lf 14630469649) (lf 3557187619) (lf 3557187619)) (lf 6241755211) (lf 130857387475110)) (node (node (lf 35736342732825) (lf 3522869) (lf 35736342732825) (lf 35736342732825)) (node (lf 9150449853405299277976) (lf 123158187999296) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 5839151123) (lf 68726792429613))) (node (node (node (lf 630829) (lf 203416228479026) (lf 630829) (lf 630829)) (node (lf 57727649128485) (lf 3539307) (lf 57727649128485) (lf 57727649128485)) (lf 17114341567) (lf 139103053766861)) (node (node (lf 86321931657363) (lf 141304358969537) (lf 86321931657363) (lf 86321931657363)) (node (lf 4228259887) (lf 16912449541) (lf 4228259887) (lf 4228259887)) (lf 15369609413) (lf 9445746397716005126304)) (node (node (lf 2214830107) (lf 3473689) (lf 2214830107) (lf 2214830107)) (node (lf 11363446580124630417428) (lf 92369177608216) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 14832738501) (lf 15638257893)) (node (node (lf 7084274890716363292816) (lf 3547567) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 105016045559963) (lf 125358956118106) (lf 105016045559963) (lf 105016045559963)) (lf 52232775721031) (lf 8523751535))) (node (node (node (lf 647175) (lf 17249018073) (lf 647175) (lf 647175)) (node (lf 128105521160359) (lf 3187075) (lf 128105521160359) (lf 128105521160359)) (lf 35738356228129) (lf 69825498701855)) (node (node (lf 10671546515) (lf 9482770506747171569856) (lf 10671546515) (lf 10671546515)) (node (lf 12819226791) (lf 12885426183) (lf 12819226791) (lf 12819226791)) (lf 13356277897) (lf 59930430971973)) (node (node (lf 14832378013) (lf 3195173) (lf 14832378013) (lf 14832378013)) (node (lf 35737953542185) (lf 11274993704) (lf 35737953542185) (lf 35737953542185)) (lf 14027448519) (lf 16175145129)) (node (node (lf 93469629776035) (lf 3178833) (lf 93469629776035) (lf 93469629776035)) (node (lf 68723570860077) (lf 139653278580836) (lf 68723570860077) (lf 68723570860077)) (lf 66526426882073) (lf 132507192058063))))))
set_option maxRecDepth 524288 in
private def p2476403 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x32e602c8adb1aa62afc0758ab707360ddc6b58d39072232e45594d3980b234e456d4d75929e29fc4ba4d5380b22b6c1c78d399ad621da698c56d1a6133ee1d78d1899bb0ebc66e4cad805a00a467d49c7875e0cc425449419462245e0438917128101660758059158632b41be8d6b1a722afc4b38abb1aa6248c4e38d749aef10f46a44d7590ca2adc430833d06ea2b7c21e8d7387fa0f5a68acd65116932b656180eb1ad632b2689c5bb0cde187a656c865156e345455f83a712ce2aec19e8d13195934564328ab7005600a44308d1515bd35c63ef88b49adf28245438a349adb00b4014864b0bba282c48d8a8911261ecc6574d6b8bf22b0a6b4c15507d91f163e28074933324844cc4d678ff222d24c9ca7d1325359665d8a3c9ac70d8c6b0cd3f112d01660758ac30bf201646b08ada996700b40158cb29ac321dc1c8838915662adc6688cb984862b4c65c88729abf1f2442b4d2d8f8a215a685c7c91a59340622f8ce482170e3c43b405982162b0c2fc80eb00b210f46838ab71a16340269fcc291371342e21e8135070234fc1f783c71a1535763258d371a1d356e6148a0a80b303ac0c8810b158617e402c837d1a722afc4b38abb1aa6248c5378865156e0e1419e8ab310c60ddc56782430b662b4c372885e9ab31f946abc6e50e4d3556372872c9aa7281c6874d518f661c324dbc6ed0e510f2e37287e50e861ca202cc1350052009c08a895b123226dc4328ab71a7e0fbc02c83cb15c501660138029022a25644918a9100b1259e229837480b301645538001153e22e445b868b0d0605144b3890d1a9f24e43fb80869a9b090c39c43cb9a962aec1e58cac9a9711a41f34d498cf222e26a3c807118d32e63a28cb89a8b090c6684d43916a350665d8a329a7f00ac0148027022a0d8c697895a9a7b08b41bd4d3b85fe026a69cc3811a2134de5078897123e2a3269acd2f13b134ce35d8d318ade22d2697ca87136d32b6015802910ca32b251fca87147d34b63e5807492c328ec4b04d2b993a22da690c7e5116d33fe3f7872e99fb26a44b2ca7f12c933be3fa88b699b32a044b3410b832203ac084810b19de336455f8d21159633fc21e845f15c619e443b8adb11722a444918a0719f934a63d987431905346e68d89b499ff2afc43b8cff15b5349e33c8d258fde22d2691c41907cd348602c8aa700021aa40e58975121225940a1887715b6348456f802b1a2621946438ab69a4300ac0148869156e0cf4689835e9a3f179c2bc88b49a3b1fac45a4d1b92462a4445c4d19866212c268bc3ab06e93366677810b021200ac0148cd915b6218456f8865156e3456689840706c5344e4de891f141e343a688c865156d20760158029080e0d8c4da89b7103a26e2687c02d0052342240ec9231232246c54889d9151222dc243881d1129343630586e09a170f9c55d4d098b661762683c3a106e934161fb8896932b24744ca4d0390be26d45498a6e8f9f1f3c03a4d01957e33fe1d3837499fb00b4014886115be33ee32585dc99f326d44918a91116933de3fe88c899eb0e8c1ba4cf3950e2a12678c919150a225a677ccd915b6042c084819100b2000454f80f712a224344b38143028a00ac0148865156e0cf41af89bd123e283c6494ce1874e3382676c24306ed324e0168029192533ae47988b70fca2b5a674c4591871339e33988b899cb0e6c1ba4ce38b5e1b82670c45f06e9337e3a6887899bb0cc42594cdb92462a4445b4cd98212042c43b4cd787560dda4dfc921137d3356198828e99a710ac03a4cd1873a0dda667c91f141d33362ec8ccb948629b45064cc986be331e5078cc5947626f2661ca87141133063848cbf98b626ea65ec221051132ee5498a90997321ac5674cb78f662b3a65ac63b112d32ce3728708931729ec4c54cb190c22b7a657c863159d32b61af8ab699570f54654c923138d329e22f837a994b00ac014835e994713a42f3857b0e4d328645e8c9f942e327653e8a9693df29ec4f74c9b924629bc376885e99331fbc45b4c978b761a0427485e6991b0e6c6464c9589c61c9a649c5b50bb132463af873c991f1ff442a4c8d885212ca645c3a106ed32263b4873c990f0cf41fe835a990b2a4c5244c838dca1c1a640c2db053d31fe25c853d0a52135c4f98a7f13c531be2c68c6e98fb20242c6809a98f71b9c3d2879898f308f43b5873c98ef1b9c3d4879698eb1b9c3d48c350f2e31ce5418c7195262952637c303013531b646d88c698d71b9c3d04c698aae0b2403a4c678fba2fb2632c80318c723544634c6196d603645cc4a4f94da293a617cc2f001d317e0aa863098bb134c3824c5b923a290a62cc5eb0bae314e6298a1298af24340698c559216003a629c923140d310600782111881314632f8074989f24e4626c061189724344964c498fba1ca2623c90901a6241e483800e988b036c621c00f188301844838a7f125530fe3a78706987b021c2cd8c3b926e29fc4ff4c3988260f9a61bc7b3186b101c44a4c3389de30c629884cc985f021c4858a81127130b649c80869857224c614c91b1511309e3a48874984b090c39e4c238e9e21d2610cc1510ed307e3a48872983b2e743a48b9e9837306c5fd8c030e86302260dcc1b17ee1d245fc4c1b8e8a1d3c6004c1997a217ec5f54c15982a305e30085f7179d30565eb85f517e1) (ReplayFast.packedGroup 6 0x386c507891f137a0e9c1d58b39165a21844318b591692101c10783629af3083c6bc4e3390ca2cc2718ca13124628cc35b4e2f838a1ada6e9c86116a931660758b3d0cda18dc05480a71ba62cc462c8b550bee38bc06580d91652375c0994c598c6e19b46e98b3101d62cf42d98e31165217e406c8c589c6302a40538063155a03ec1d680e70265374e7188dd31c5321945aa4dd381d62cf42d985f70bd6284c4918a070baa133c59e85f71c52007c07d8b29015a029c0468aed0a3214443a084f71ba621e2714c0a9014e02245768e29020138c60758b3d019621945aa85f71c5f16cc62c4e2d98a617aa715c4e30a2138a61cf813286df04ac1b781329c4f0c5c4134e258fb6382a711c7db10a138862d985d49c3f02ac05383ab1b6d387637387a50fbe34543834e1b8b66175a70cc0ab014e0df46db4ded8e821d3c3a28dec9c2f092439f4e1584921cf2709c5330c69277605580a70e821d4c1488b2c924324844ee4e11902a2152707c7ef0e4d38363ef8e0b8cf222d2704c5b30c96175c703cd5b113538166148dea9c0709444134e01913630a66148a409bff1d144394dfd8e8221ca6fdc7ef0e5137e61cd84b29bef1d4c4394df5849207fa6f9c5bd120d37c632588929bdf1b9c3d584d50e0937b65a68c8f16a137ae3d488949bd31b9c3d2874f0e093156007898912172a04485490d921a134c62a4de78386313e6278086991f02b4055806700ca1ff46478de58fb221426f1c7a10f3215042944de18f5230d26efc7a31bb31dfc42b4d0981aa0d72542c0d91a1124262f98909150a376459c4ddd8e8a21e26edc383067a0fc41ad4dd990d22cc44308d8f16a9323e05680ab11aa323a495c92b00c1374622f88c8950b24242f98867169221845aa80ab014e21cc3a087530e8a271e5968db91699246e3ef8b50923302ac054837d08a612a2484c5f3015a02ac053808d0116271c431886b16aa2cc448c8b39121221cc43b874106fa0e1c59682911b721c645a688150e9221445a849198be6363a484cb591ba22d1432589c710c62d544358b310be624242f980ad0152029c59e85b308be37641f78897150a2a2448c891b141621cc43b85d70baa1d041be80cb099e04a428980eb09c628542f64dd9815602a42548dd786fa21da4e3cdd1168a2d643258b490f52271c5aa88651662224c544891b141617cc3088b3d1652373e2d98dc781b2175a4e3cb5916921ea403380650fb237445a2864b015a02ac05480a710de21b44498a8312462a446e787411b8e1d4c3a2874f165a2d345a888510fb61ff45ae88ff116e0ebc21e829106d2271a6e9c76d07222cb26e8cdd710d62cc46e9887f1ba22d526ebcdd71ba621fc5aa85f316921d3c5a8860d11f22ca40858b389baf374c43f8dcf16a937561a089069ba7374c3058b54999b33343824dd39b9e371c4358b311ba317cc30689099a722ca2483c909120d373e2f988729b9b2a146e5c7a9112537261be83ef09662ce26e3c74101562d246d1874f16a1371622f84b09b87101c44b4dc181b20d726dfc4cf0a2536f614c829d0c3e187409e81410a4e147c62149f394fe27ca21ac4c90aa61382219c43500de10ca6ddc35f06c20df41f784b29a5b16b46964db9874636de121828e99a710b46694db59002091c39c4db387460dca6d8c1db0cca1b726d7c8c71196118c6374dad8ac601d433287d89b57182c5e74da98abe13826d3c80110a936965e8874317a5368e0328067015a1f6442b4da18ce62f92628c66118a1367e2c4857d10a9295644d8a831246295453787970c36217a467c805119d367640185a510a9366e22f88ca9b330edc0ee81309b2f18343704d9589e61cda6c9c7650e71364619884aa9b1f0e0c43b4d8d8bee343a6c5c85705ee21326b6c919146a1ada6b1c4f30ffe1cda6aec04f026133ae3d48ace9963013c097491d845a1ce240ecadb103a32c448e4a43947a1f944918a9111792476675874106fa03ac431876f159e28f45218923123a29245068ac31a1e17843b48ad30dca1cb4688c22d06ed33ae1be888d10ca218455b8adf00b22abc56185f30c1e2b2c6ae8abf06fa03ac68883fd1ac532c640e8adb196233ac55f88f711d623d45658adf15ae35b45614d899b0a224a675c37d01d60dfc5598ceb158535762038d5c99d7218c430837506ee2b3c56f843d0486101c5698d11159623cc46e8ad715c630dc6758d8599762a0a688c5f51ab932c66888ada903b2b6c40e8059155e219455b8ac3075a03ac6588abf1b0a00ac4308adf0ede290c48e89bb1b111dbe4308adf10c62b3c3a0802d00561dba6c2c0eb005622344308d8515be283c48f89bd1b13321c6b1c967157532c61d68cb10e8200b4015802910c621845678adf080e358c1b14cb1911a32c43078aca9b0b17cc6874d6393762474521876f8ede1c343d98ad6903b2b6c4328ab701d62b0c6c28d63159623dc47488f311ba2afc56f8ad715c620746c3c43d06e9358e6b18abf11d623d456f8ad71adb17d46b64d6390ca2adc658ccb1080e192c01580291ac5361602c83ad155d360e6a48d81993e179a50bca7d142d35fe110828c9afb314c2f34d7b9526284a6bcc31704d935ae6428a3c8edf1d043b1876f1aa72b4c6598ace93a3021c226893d14c6274265cc7a7112901666b5805915b632e469cc38910ed)) (q (ReplayFast.packedGroup 6 0x77e05481de83cb02a40f2405180820142640c2ad1901078605481e098df011c637410180860402074c03101d10cde0558336845700cc11541e38152078a126c0450499138601a84e0845300cc114422580660892113c033044d088e01982229e2302a47884f3180623cc2767c5531d9d10d601a84349edf0b0c19b4f6d838a0e042444f6b830a19ac7b4c073087539a673488b69ecf075c2594f658b1e160442a4f63909e160c42b4f61809e145a7afc58d1021296e5368a5a9ebb013c09949b994fa26e27a6c5bb1b01295e5438a56927305cc256492d9ea21fd40438939150224b47a687b10f5e01827adc2a106093d6626d84cc9eaf06ac1f34f558b5a1b7a49bc937010d3d4e16482a69ea319447a7c40f112d3d3644a8893081e103432780609e9719fc45c4f4982da0d72499c061145e24ca7a3c6831e8b16ec2f34f4390b21c127a0c1830db53cfe427855d10a93cf60d284b09e7733cc50a4f019e02209279cc1db095d242e485800e9e6f18ec72c4c4b80c2312c4d549e794f6279a79aca0113cb2a044f24f338f0218444464f31818a05d40734f2f83f608a2796c04f02513cae0da84a89e530b141534f2783fa0f92792c04f0c2204c2791c63b11253c8611682889e3f013c28c4f1d8f4e35c478dcd8511293c663398d249e2f167461dcc3b010d3c562d788569e270fbc2554f11833e05cc0f04f0f836a1aea786c4cf0b261442733c7b31e0529267338a489e171e044464f0991f23c1e2d788549e0b13bc26d85149e07209c780c8951dff33cc5334efd952e22d277dc22d1df303ac1bc47d3810e24dc49247c58f8e1f123e8c7d100e61f4a4f5ca7f13d53bde12183729deb1d447134ef384920dea778c4f30e793bbe5448a370ca2225c0b386b69a571a3445c4a4d9a562932776cb8317de2fd45d683170886121a775c58d10a13ba62338c6e9dcf0bf41534ee58cc6199403a4ee38cee1aec2b585e6892b128424a8372886301c403984309dc306c42394edf8bea388276ec74510e93b6e22e80fd06e929c6538885e9a77011469d4ed9900a11ac4644ed7864e201442a4ed588e2232a768c20f1da23932769cb1d013524de53f89369da332fc1ad4ecf899214ca6b5c7271ad61c12576c85f15da179a763c4e31d8d3b3604380f3127a298c4aa4ecb867a0d6a764c5d519961c22763c0eb0bd93b16234837a9d87041470d4ec191a6231a727c317105930ae3828a4198562902686c7430e0929ae5358b4d025602b4053806300ce18dc430886316b219ac5a48ec116ba3434367887d11e62d443a18e4f1d65343605680a91a193b0605680a911ba24243704ebf91263af66ad85d4941729f45054a6b8ed22424031806710c23af453588f30cd53af609580ad0152018c03386e10cd529ae4308b5916a21e9c03380630c6e19ac44988dd11ee2a2c5ae8b3914da1f7c5358e1f165a0c5c41387511d77218c5a44eb994fa290275bca1b14762a6c45a495d94fa257275ac4cb0c69392e37287471c953ace3d98d591cd6224a758c86b16913abe7248b449d5b0e8c2594eab8c0a21ca754c3b709513a9e21e88b69c27007c0638e129d4b23543fe88c69d47179c3938ea1949e286274fc7ef1699327642f88b5193a29ca74ece3d11693a6e3b68db89b9b2a1c6e64e998fb622da74bc43d06e52a465498a911d2b1f7c45b4e9389c6179a748ca9910563a3e5368a6a9d1b04cc5944cc591da1b82507ca0f198a0d72745c4cf0ba93a2622188b69d0f1e947414e858ee2215a741c6e70e0d24ee49d8086991b0e3c1c48b39191a2cc2740cd410d6d38661c88e19165939fe46c8d9a947328ec51c4e7d98e61e6273dc7b30e0939e600f81551c2539de3d388269ceb0ff444b4e7388d22322738cd7b146539be3bd88549cdb07f41534e6b990a2a0a734ca911ccf2a4c5324e658f4e2d42731cd85112d39864498e5f9b0a22d272ec75510e9396e6b889239522248c5418e598f4e224a72bc6b7112e39566798a349ca71f74376872688f711ec35b4e518c0e042a727c4e30a2d39361078c829c97083c3844e498c0221ca723c0ad0156239c3b188549c8b1e8c3824e438c02307a720c6031c5d38fe06c835e9c7b2a5c71dca7d149938e630288769c6f181443c4dc58f2222d26b6c6050215323605580a9191904ae09589091b8931661f883d694df248c537885e95db28545438a70941335b4504491f8bce314c2ea46bf815a029c0468aed00ce2ab427b84e10a2504ae35f8b3d123e2d5462c866d0c6e04ac5948b3d0bee02ac053887310ee1d041be838907222cc45968e1905222d341108dff1691371671c8b3d123e2d542fb8c59011a02243528e3714272ce443b80ab01520df46e2412b8bee16cc05680a9014e04c4095837d0196386c50389231426179c43c84e30e82145a71bc5f70152029c71b4e39967a247c5aa85f718b202a4053808d0112019c03186c30d4a19ac46c8b391c6f042c5948dd70261247e59e80a718b202a448f8131165217e4336863700ce018c4328861166219ac33480d90d26386c5ae8a0712462a441ba8e35887a22e248fcc59167a18dc05480a700c62ab4432891f165204ac073801f1c6a02b40538067155a218c27085189c6b02b4053808d15da019c556877509c21da427b85109afb35f470d491f90ca2cc41be85f901b2) (ReplayFast.packedGroup 6 0x3ede19e8cc31a5e27241af8ecb0dd21bac06d80d307f2241c4958fb58c923ece26a85d49f631bb44e44faf921e27da7d4c38710ed0f1e46583c69a372e6437ccb970cde2e521e3cc151f223eb437c8adb17e22e2c58d8bfb17ca2ed45eb8ba10c7216d419e8d1b078e2a5c54a8a9b141625bc4d98a391f52386a1e3cbb51a362f1c19e8639041e2d4c58d8adb078e0df41d28b7301b20d7c6638e1a8df33eb47c88c151bae1be27d6cc1117ea3e0c7244fab87f2310a37ccc150df22b6c5f88b8b16362d4c5fd8be5176a2f5c5d086390b6a0cf468d8bc7078e2a5c54a8a9b141625bc4d98a390bae3ea637486eb0c3e1adc059816101b2241c09f8fa792ea071a1e3cd1b067a16d431c820f117222d42258449078e0e147d38a37146a282c50b896f1366175c2f386e90dd6187c0598579185d3e9e2da86390d6a1adc698893112f2071c0af81651f4b187c2eb8a0b14490f1e45c8fa5146e28d44dc89b3078e3b2a7d2c33d0d6e06d425683ef1d963e8e4da8fa18dce29ba68dc4431a362a8237cc6f9175a2dec7cfcf99175d3e7666c8c2c8df33e5443b8f9b17062e345c28b7916fe2e0419e85bb0c723e7454b8a0b12de175437c88729f3b18e455a8b2d116a1f6c43987410e9e2e247ce8a37141625bc37c85d49f3b1ad435b8593036a2134256842d1a153e6e1c38b9917363e663a98e489f2f16d42f54f9590ee3e4e7c9838d07062de27c9cb7d070e2e4a1e3c3c70c3d2a861f88aa09f233e447c98bdd0d062f3a7c9c6730cf22f327c8cbf517b619bc5f44f8f97e218ec5f24f8d8b02162c28b4f8b96fa1d445e24f8990ee21d460c8753170617ec5bf4f878b32165c6274f8597ea18ec5f44f8397fe1d4c5c74f8185fa0c040ff4f7f848e1cfa7becdeb17f53dee3b287369ef3162c2c384cc9eef162c27b4dfb8dda37ea768ced11eeb1ea45ff4f6f8fba1e5a797c1ab02ad3b465928bfe9c131b9c3d487049ab32ffc5e583f71bd5348e5118b258dce1c12590c7a70f522fe2351c0950d491a7e35180970d3d2c76049808f0d492c460d7810096032c445804b198ea21d545fd4b1597d6181c5b64b1196222f3c2ff8b6a962317ec3038b66961b298c2fd8a72961327f431d8a62960b39d444987b317352c065f88bd70bfa2dca57ecb99172a17ec5d04af987fa1ecc5568af59a7e2252578c07102ad2bae02380450e7d2a1e0fd8a8695930eb45b04aad841e321a552c3ad16d92a8619e837f041e0d6a549c1c50716123a543c2c504452a061068c8294ff1d1c7684a7d8bea382253dc7431ab1008e56c802294e72b145394a71958229c2536cae114d9298e5668a6294a32b745284a3b95ca28ea517cab9145d28ae5588a2a944f2b545134a2395a2288a510cab51441286e55e8a1a93fb2b244fe4a7988a6348a04dcaad013527e655589f8808300bc0204037954600da4eac02513a929de0198f2e94eb0bc47b74051805e0142025c09f0095013604f804c809700e4025404d8072013204dcaa50135006e00d809a8033006404d4017802e026a011cb19004529ce582802294e32c040114a6d9642008a531cb0d0045294658e802294772c940114a2f95f2008a515caf10045289e58a802294472c440114a2195ea008a50dcafd004527f6584802293f32bac01140918122008a047c08f0045011e0238022808b011401140418082008a01bc0370045275655080228127024c01140438086008a030c9d500c1003e4ea800e935f27544d7498593aa2612043ca2f010d244e517891293eb28bc4fc497b945e25ea4abca2f12ad24c65318930922b298c48a491194c62442487ca7b121d278653d8a50930329ec4c0495394f6254a4a5ca7b129524a653d8928868f2a041a349df950228aa4e6ca8113e92676540899c92ff2a044bf4949950225224a2ca7f1289266e53f899a930f29fc4c3494f94fe253a4b7ca7d12dd27265438a70898b2a1c2624171950e05c24d9ca87144526c654389c8934f2a4c51042c193be0b020cec9df033903064ef80c0934b277c4e6496393be258a49fca3b127d24d651d8934934728ec51349739476286a177ca6d05dd250e536894290bf29e442f497194ee217a4b7ca7310bd25b653a885e8a9f27f42a744c593c213121a3c9b3068d25164d8834685df269c17742c1934a0b024a1c9a3058106764b9819c82e325b40b8493f92e205c249ec96f02e103064a280c0926b250c0604087927e021a498c93d010d018649a8060925f24bc030491592620182007c915001d244e489800e92232444007490f921e003a759c7431d6535ae3728d6a9ee730845f84e37871238da6d7c0471b5d368e0558da299ff1bb467f4f33877a3cca774c0471dd13c961de8f249db70e9476d4e4d8e8e39326d8c8f11b613dc62fd8d8e98fb011c63e40f5807603d218ec0a306390c6e051831a838f02840e341cb8142072a0e4c0a103910c660518318842700ac10942158056085207bc03b01ed03ce01d80f2846b00f411a4237807a08da275c03f09d513b601f84ec89af00b426b4c7f805a31fa2cdc0a50b35012e013804a8b3b02942ce404d804e013206ec02901b93cbe1628f2e9edf02ac7b74e1f8ed6387a6d4c0351b5113de02384f68b6302b42d840e580620392073c03101cd0cd60558334866702ac199433981560ce219dc0ab0675))) (q (q (ReplayFast.packedGroup 6 0x419e30a90671172110c832506b9a621ad2834c8671781419e8319065a03a2f1a831ca971372411419e8ca5153a248454a89b108860fc4825848707ae0f54765835d04be07ac0698e49028a2c6c82a8968a0c340745c5505f8bea386a82ec7e51785416e3ef8bf8a0b31f7c5e25057904a097c4145055921e414e2db86f312dd414606c8f6d1a6a0d72827c585099614ca826c5b30bd5412e1f881bd091141264338b84a08f16cc4b75045867a0fec821c0db06b941060d284aea07f006c00b80448a831e642a087a0a07b1ed42cc8824a077071c35c50399ae2302281bc20f0e1938763a88e1ca06b161c767503396f22e645d1886117423e644338b9aa0632fc45c1902f10ce2faa817c387205b1d4c43a502b899e1762814c861204f407c6084fb7841e3eda812c6f5120d408e3268649189940861c38ff9867a3fe280fc387203b180443b501b90b2172c384501990c62ff280bc4bb09ad40564308be499930e14184c0d91992371a160c141027e130c54a89b3153a36f437a851f0a4a1e2c4858907125630b41fc820b06120b02809c5b70b72241a6e3c6031b8d404606c8b5e8b87170c487500f871a21d2806c44b1171402e5a58b13189d402637985c11391401e0e386bca00b08c41178c2ea007164c35a50018f8621327ffcb8b1fbe30227fec317090d3fee1c388749ff30fe47fbc20b06b53fd64f589e29fe727cc4954ff1916a35c47f7c7ef18010f1e1e3886717e62e8c5ec8b8d0bea218c7f6cfa9181d3f4e2fa85b3152e2a6c5058a171fa625ba7f5c9cb144a36f41ea4fe98c72175a7f2c92115393f7e18b837f090d327637687ef19393f7654a88b48d3f1f6c42643c78d3e0f041e34fc7889611246274fad841a0fcc18882991fbd3e6e07583749f1305046214d1b9ae22e225a0c37d06b920761d384ac8a77029405086ba878f0f1c21e881d0a762eb45bd8b9117522edc2fa88611f522ed229dc53b19262d0460a8d1b1f8e3eb43378bd71f522dfa649cbeb17a219bc5ef4b419a363eec19e85b3168219bc7cd8b8096830cf46498b8293fb2d0400d8017003227f229dcf89182a14ec5fd8b851f522e6a7e9ca390bce3eac35a453b982a14ec5eb8b7f1f522e5229dcfad0a762de47cc8ba08a7714ec7e3cb811f522f9229dc33d0b6618e429d8b8b0dce29bc4b88a3312e6268c35b8f711a7217ac6bacd750c3d14ee7d4853a9f5b2e0c5f88fa917313e267e38f8917d62e6c5e88bdf0c720cf42d98fad198626cc4e485d70baa187426180d30a7a3f4a7edc6ed17ed3f4e5878acf0dea3f4626b800f13d13eb62d9833d0c72285451a85e70bd61ad435b818b1f5a29bc50385d70baa036406984b70a86135c4f1894f01e53eb631c86b5161e2b3c7d58a07134e187c30e81410dda130456786f51f813eae260856b0bae175406985431fa13e267dd85b31f122e045cb833d1f371b9c53789b51542117c5de4f899f123f74437853b1f993e262d98b8317320cf4649c6e710be26fc550845f177d20767c88fab103a30547d688b9152e2a5454d8a0b142e28e47e98f9b1fca3e242dd85e70bd626cc64986390bae18742ea86b50d6e059405884bd0a7a02947ed4f8997ae3e245bf4fe597f63e245c24fdb807e3f6c7eb8b791fc30cf44e44f9b97022f947c4cf9b1f113f4e5c18bf11f363dca7d5cf91175a2ee455d8afb175e2e445d58ba90c7217d445c8fe10b6a2a5c66189b3142e3b7c70d861f0c3a134c06d80d31fc920767c88fbb0b6620745f48bdf172e3eac45c4fc58dce25ba40ec5b3103a2b3c5878beb17362ffc31c85f5067a22e454b8a951416285c4b789b30baa386c2f384c10c3a14f40698fd2903b20742d98fc5174a2de45cc8ab715ee2cbc45c8639152e2a5454d8a0b142e26cc51c85d51c36179c2f5861d0d6e1354269816501623f6a7e2c86f1f8a22e45fa853b171d3f162d98fab9f8a2a521e3c3c711963eaa7f3c9a718e236f43cc4fab9f223eac5d68bb915762bec5998baf17222eac5d486390b6a17d47f08cc31366175470d861f0c3a134c06d80d31fca25cc6bd8a9b146622e445a86b7031a15d41768f9d02853f962f385eb1fae06444e48143067e3f8e48789689fc32eb42fa8bab0b6a18e45998afb142a28d454a85e70bd61ad435b88b9116a15ac0c582ed122e24c44f88a0512d63f8c30f8a25141617547f084d50fca16727f1c18b016e057c0a14fe1975616d45d686390baa134c2764fdf8f5a250a7d5cfab1fbb21845d14fdb947e3f5c4e48343121e3f044978fd98e8e1eb45404fd78dca1bac7e04fab9f563f564308bfc9fa715c47e8c4d713c627ac48386f109d93f3e2248ecc9f573ee47d58fcd90c22e327d5cfab1f8f3eec40ec5f510393efe4e48a949f573e444378fbb0a7620764308bf28a7716d419e86391f8e285451a85e70bd61ad435b856b103a062c29d837f070a35d430f8a2514163efc4b74d75831604f40a081c71aea03ca29dc0a50ad600fc10785b51f9a1ba43758fbf140e28444d389bf0c3e1874765813d028214ec7d54fbf8dd61ba4372803f1c36034c7df4fcd814a083c2da833d12de25c442f8a25199e26fc30f861d1c362a84765813d0a7603641fc8fcb838e3f2648a89789f8f16d47e2c33d1f871b9c4e44fc1807e15c47dfc4ed1f7b003c4f84fbb90c22f627dcc86117cd) (ReplayFast.packedGroup 6 0x112422583fd0c9639d45448a83151a282c4dc8a17197628e46a89093212e2bcc5598b2b10de0cf48338937185a27041cc80d91b8e0d8483c820910c62e12849caf315662cac224844b067a3b2c822835d01a6424c84bc5f516fd424e65d909d041208448354d51a12e0e141be864b1cea2a244dc8eb90892112c19e83fd214217cc2fa807f2132083c44683610e821dec2e88d5116e101fe2f98a8913723ae4541833d07fa424c107888d06c21d043b780db01a6171c2e8909f14de1c3403d807f0dd61ba43df87bd1885428684b838506fa192c73a8a8d14722a0c65d8a891372282c221844908960cf41fe8cad20ce42845938aef126e25d44318b6d041e0d8406d81c70d6e19e45b350a1950632ec5468a3920ce2a2450b89b914161124225833d213a083c1b080d3213e19e42d985eb0a7600ec7e7509f95123ae45818b3b185a184483f888d12de1d0480d509da12619e42d985eb0d6a179c537803b1f55425e3258e75151a28e45418cbb1512285c4dc8a0b0892112c19e83fd155a329476590451ff20d7410180d3212e17d4849509b90c62f0284cc86316d9425e84a86790b6617ac29d803b20d542565818b3b20d5424e4318bd0a11b110c224844b087a223c1e0908d17062cac5798b8b16fa192c3008e7515062a3465d8a3910ee34e41be8fc521154236846909197e2423e1c38f72a11b110c224844b087a223c1e0864b1cea2a0c5468cbb147242241be8387070a2c6c5a98bc7182a3324845c6b7116a1ad40da856f095a12c449b82cd12ea10e40ae81c6a113192c73a8a8d14722a0c65d8a891372282c224844b067a0ff476590451ff232941ae820301a6407458d8b53182a41ae81990678cfa41aa819c93720ce30b207bc0f72065421e6a48b94a10b1fd445a508381ae033c833c92b20ce242a840d07f14de1c241a1890ca0ff1bac374890aa0eb0e941ba80eb172a34ce33c904c81ef03dc6998bf29e1f0dfc1f88443067a26d44de8d2f195232ec66789d907ae0f5445b88b90912121c0ca82e70af6057c1888937185a245c4ba892b19b228c40e481450d1e03642fc85bf1c3615242ec4d33970621844338beb205e2fc21e3c7df17dd03de19e83c701ee2e346098d3316ea0e147878bc908864142787d06f181e41d4787507da046371c83cc5b70b72242a787c0d9067a0e148378c0f1e1e0d744de8961136a32ec4dd89950c0641e41c28b5915c20f0421e83a710c60dcc1ba8bfd045a03ac08881b5095a12c418382cd05e6099c21c8747030a05dc60286330c6209240d78587207d3c3e83a83f907f60fbc06c83850c060cf41af89b5137a32ec6678a3910c62ff483c8adf16ae2c7c21e844b089217741d3867d1a623c3c256507b926e30b449d890f1256408c833506f8c0634e2699cb8d15be2c7c19e861520de0df41c3837f181e2f2469988631db62ff45ec820f0cf217d42d9907b1a922a5c54a89b9142e25bc4d883610bd61bac37483d701b6034c487819112d2051283dc5b316b22b7c5708b57163e0cf421e844b08920dcc1ba80eb0bd6285469789c906c21bac37286e901a6242c602907b18593f3e2258fce9a672e348378387181e0dfc5e4837d16b22b7c5708b57163e0cf41f783fb07f20d644318edb17fa2f6433c85f50b6634cc6a48a971416285c4b78e1b0bce17ac37286e9204603ac60289ed09da0ddc83dc24b0492159c81f4d338b6617d433c843d089611242568375036a03ac2f58a1512e635ec6618a9b146634cc2ee506f971a4074607906f20332f24221907b1542406283dc9b5197641e66a48bd8a0eb083c80c506f971a407460783bb15be2d5c58f886317fa3f0c8378bd90bea35247db8a94a0df2b7c5ab8b1f087a2f641ba86790bea03ac7db8a150bd53f0e2d98bd881ef0f1c07b8fc2a0a30fc482850618b662f6a814cfa306bd3f0e8148b8e9a9f283c70d46af94de28f438340f7867a218407b8d4f1716219c5c28fc31f8a22e454a86af16fd3f1633c8b7e9f87219c5c2838916be18041be833d087a0dd41b980eb01f62dfc33c85b30bd628544b989c915361b9472488b5170e1d043ed82490e6e13c45104d4f81ee0df443083871a9e33245eb88b9152e419419e85b31f8938b63f78c029a9f419419e843d199230541ba80eb17ae16cc2f58fc3142920863ef8c088d5f16cc7e140f790c21abc830901d20f2112c2248c1520ea332445a87f520de41d466488b510ce41945a98b1b067a185449b893b12a6353c4dd89b5137a26546678961147203dc2d98fa081ef32a45a98b1b185a336449b897512762b6c19e8e2d01ee016c1fc8fa10b6e16e40a2890f052e0f6a07bc93713fe249461690230bba03dc35a805d0096167458c882104d938b623a80db01b2071c35b85c91f41353e8328b5315b60cf48228ff906be353c49580d301b22f5c26a80f30b6638b476f4cc98cf22f5a07bc0d91276254c61690230bba33240e085b901ee044283ccc1520ea35245eb507785c20bac1334d4f96a62c6c56d8ff91a9d41d68328b5316362b6c54a8fb720e716cc5eb507190ce2c3a6a7d0231a9d41964338bfa8bbb24dc616892b204613542ee46af90c21abc83250678b6e13442ea46af88860fc4430906120ce19e48388ecb1a5e276424486af10ee2f5a838c86120c241be1078867203a2fea836c771109d)) (q (ReplayFast.packedGroup 6 0xa5c3a887e52171070632586030d6e070457b8b2f20ce177461650838cf22e522eecab7189a43ac8738c2d189a24dc30185dd09aa033c841907f040a1c2a878cb93074e2cbc57b8b950cf217d4845457988862e4c1d38449089610f43258b2f15ee2adc44b889307de0ffc20084ad036a15e430190eb189a30b433e86b7146632ec84250eb8f7a439e4318b9a8af3192c5978af7172a19e42fa85b30d6e28dc5198a0b142e32ec70d85eb0bce382c86685791f9d432e80e8b98a16f1ea45cd4f73a0ce24dc86589750a8e401a765c44b089230b43d78c4c80ff03dc03f8ecb1ee542ce08286b69ee73dcc5c74f858bf62f6a7b9cf851cea2a3451c8a83134e2a245f48b2315c62fd419e90b30b6a0dfc1c2896f1f22187430f813d028204fc7b990258bea2f6a7b9c4c30d6e071c81289749d9701fc1e080f7111e3b2c7b98b8316562bcc5c0863b21da39d421e844b0892110c5448a83151a2df450589a7197628e433988b506fa16d46e3861d211615d4300893713820e627b9c07f01ee3dcc8738bdd1f2222e432090b6a1cf3e44871c64b21d542de6c28e749ee73b2c1c3807f067a03dc22584491ee62c2c5658b4317ba2fc47c886410b6a39d45448a8312de269c65d861d0c3e22d42ba8141185a41fc84f4f739d960e141bf837d00fe03dc224844b087a0f04447864b1cea2a245418a8d134e32ec51c8f730ce622d4339833d20d716d48734f73960e2cfc5de8f91211617d45e64dc5867a2f947c785b50ce639d45448a8312de269c65d8dc50c393b2e03f833d01ee0ff47b98b8316562acc5798b810c7619cc8768e75089611245448a831372269c65d8ecb06ba22d42da80d312de18740f790e29ee701fc07b906b17ba3dcc3208e75216e2a22835c07f20d603da877c53b20ce1adc7d3c93702ca3e9a835c33d07fa41ac8768ac7160e2cfc3258e75150632a465d83d5116e22e467782e70cfe32aa876c63b0ce643ae73a90e99b0a22e26d0c64b1cea2a0c65d901d1b4222e2835d06b067a192c73a8a89150626e44d38cbb155a439433985b5116a439e30e87918f2225ba872c86317bd41ae224844b067a0ff4325906b1cea18045448a8317ca2b6c58d8b531372269c65d86730b6a3b2c1ae88b50c3a25bc10180d321c715d42618c2e816f064405b8144a1c3066c33b8c2ca1bf1b943a38708a1bb1e344e450db8032288286cc92f1302435e6f58214a1ab006452850d38b3a1aea868ca8d14721ada05dc5ef0bce02ec07950cf98522252866c0b10b7e17aa865cc4d218630b2864c32f10ad431e1058360a18b1fd449b451d8892112c33e88b3127630b44878c4d0a3a1ebc3798796a18719f48338d310c9e3f2c35d50c18bf621da85fcecb1ff242f61018c42a17716fc05b85eaa17308dc133444f867a3fe41ae8915016625ac0a2407f8c2a0cf407b83fd00fe2fd45718b2316b62e3c3258e7515122a0c5468a0b142e32a451c90b306fe0e145ed85f50b663b7c70d908d12de12ec06d844f07ae0f540fb890f12d2051433d81890d6d113e2fa844f033625ee0c686b6889f17d470d80db1dbe12ec84685b3067a113c17283db028a25a44b28953121e25d407986eb038e17b47d586bc889f113c4e9897b010e42d60e38ee2a167192c73a8a89137240745568c111aa3218c5ff407f867a03dc1fe8d5100fe42cc5e785b30d1a42d445c50b793722ab484f50b3867a0ff48598bcf0b661fdc85a88b6a167424419e83fd179e16cc85990b5952e2a544b78cf3136222543c683d4a1672c2c5658b4307fa22dc6778937215a39d444a86530caa24ac3df909ea15b0cf45448a8312de32a43c983d4a14f034c1b04cab867a0ff4498893712d6429c73a88950ca619544958ff9056632ac4da50a7867a2a2454189b9195242b41eb5091a1222e0a840c3d50f1222da03fc33d07fa192c73a8a83195232ec1eb83d5116e22e46a482e70cfe19f485790a70c062dfc2f982e7151226e475c8a83067a0ff4859837d00fe2c9c5778aaf213230b4107888d06c21d0406985c7210142ce4dc833d06ba171c3c9896ea14f192c73a8a83197622e433e867f116e0ff419e8ca907aa0b9c1eb8a891372282c30a8cad211a429c5958af3126230b44b5814501b60d842eb81eb20f1429e50588b90cfa19fc45b82e71a9226e419e90a6a163036c1b050a7a11a18545818b3b126230b44b590a6a15f19f433f8fc52153185460a90a8a15b0cf4822835d2157034c0a250a98c9639d454489b914160cf41fe8cad20d60e1c58d8b53185a336484690a7828a036c851c3610bae425e1019078a11b16e406985d6a0d7192c73a8a89141632b45468a39150632ec4dc833d07fa407476590451ff20d7458d8b530406034c8354d51867a03dc21e844b0892110c8468d5117062efc1d39097070a2f3c2d990a30be62234431877b0ed20dcc5f58bef17da08b437283cb214b293c4b650a3979e16cc5a18acb16160cf41fe886317d6083c6f58a891372285c4b783610dd61ba4069890b12a230b4079868b0bd542863b4888ca12f2efc1d38b83212e17cc446886317d62be43bd8beea13f218c5f5509d8ef6223284bcb8316862b2c58583fd10c62fac55689b5137e35ec65d8a8f1cea225432986550f7e24ac49b8bcf0b66347e3458d1ea12715e42f34d818d1636046b34d518886) (ReplayFast.packedGroup 6 0x2a244d3906a800b43f45418cbb067a0ff454489b9215e2a3451c8a171326282c75c8449089615bc01f80050076001c01c803d162e441c32587b3041e1d441b0901b04d240dc06d85f10626174484a456fa1fa2a3451c9097150632ec45a8ca9151226e44c984430892112c1fe833d0ade016c02f820b1286192c87780d30bea3f7c2ee8917127642e466c8a051252262c35c8145009616741ed87e50626207c14b823704d13f7e3f58bd48adf43f45468a39212e2a0c65d88b5067a0ff454489b9215e192c2b7805d01b60d84101820f1fbe440c2ee4fdf9416279483c896f202e176a2b7c8b5067a0ff44dc90af0886112422590c31fbe083c1b080d30b8e25bc83f89770bba071c2b786b8a187430c85c86b69fbf440c7ef9100a20f218c58750978c96425a882c5dd20a6242a881c7eb2203218c5fc50ff87fa0cf41c290fd151226e46e050fd8c9639d287cc5bd0bcd439e12e882aa18f0c4c3dd8826a15f00a40158360a153285c2f85097814a028435c501987fa32e27c3c0a51f0d3dce1c08f729c3b04bc098817b03c533260418fcd010601fc430901911ea302c664886317fa083c70e508f9f364132844c0eb209941262d985e6a07703fc1ba503988860fc41bf8317090e2a4654889d6a06319e45dd4fdf985a24c4811897920753ede1f88fde9b8b110c45c4da18afe16c2664c67917b1250e19e83f9218d0b06873862c810701fc041888f11fe11d41608b8b17e2250c1c28dc517e2192c73a8a8d14722a0c65d8ca9151226e450583fd067a332445c88b707ae0f54677867f05ce42a2664cb5316362b6c5f8833d089611246648c1521de419c1b085d7212e17724a1cbf117160ff419e90891b42192c73a8a83195232ec1eb83d5116e250c45c42c18582423c5c142c180fe020c44788fb102e23fc23a901d070e0e245958af30c96180473a8a83151a32ec51c8fc50581250e17390ae858322e4224844b20ce1ad435b810d926e25d44ff81c700ba1672041c08320622fca041c94300fe41245c58c0f021a0dfc1c28bc711de332460490f916a62c6c56d8b8b152a26cc19e808317ca16d431c89c921e20b02041c71f0c2a30545eb8a971416020c260c64d01b6386a041cb5316362b6c5c58a9b14722a544d88a97142e26e419e8bd70b66179c82689c90982020c66c80b71f6e0fe410583db06c20a5c62b4fb7a0463f22086c07f128641245a98b1b15b62e2c54a89b3152e26e419e9045021a40e45f285b50c722724160c61d0582187a086cc1500fe250c8248b8b181e04347db90f9980643e45eb50fb8dda344439450f9867a418e2d98c9c9f6f2e2c19e90f7182a2e2c38f861520c62a5c4dc90451ff22d4c58d8adb152a0cf45eb85b31f6e2a5c50b8a950b66179c7e989c92046130404150f7952e26e406c835f041e4192824d049203e2e32824d01f1c92180443b8f9311de2e243a79048a1e318f487850b58dce2fea041c97713da13b454d8a39152e285c04190b49f931adc35a818b038e16647e450f38de62722878c13d0c3d43ae3f78c04a1cf06ac319503b9f0e40ea85cc1c7212324c44bc508b9d9e18ca843c24b0e7d41d64d889d89e930cf47a450518fbe2f8a4a1c943212140e63398b81203e2f927a4c3fb1e91401e2a68c4c9a130cf41fd8d089ee70cf4828494380fe250c5c68fc51172110c5be88ef1a35250e03f8943182a22e42218fa9181e2f1c4779038928719e480f8bd6821b19e47d48bd681ef3e1c803407f81ee01fc0868ba485670ffc44a82b307a917762258449185915e635b86b5038e151c7e443958f7e2a020e0c8b90892112c44b88930d6a419c1ff8547189d04365cc864b1ee62e841ca8603021a2a5454d8cf31472225c44990f307de0ffc20090f6821b3dcc5d08b790bba0e545cc857915122a2c5468a39210e192c301906714163ae41c58b9306fa2cbc57b8ab7087a112c2248c2d2106070443186b707fe2e6c0da810d041a1efc25885d7060e41e414b89428af32e647b98ba10af241d21cacf730bba2e645d0864b165e2adc8459087152a33cc44b88931a0a0ffc200839521d631344e1508b8c96223c1e0843d08961124221857915062a3465d8a3921e13dce2ee837d1732192c5978ab716f23e4c1c6860107223dcc83a8a97152a2a6c5058a1719e628e444b889307fe10045ca86790b66439a83ad08717313dce300864b165e2bdc44783c1087a112c2248f7315062a3465d8a392106422a7b9c449089610f45b086010c962cbc57b8ab7112e224c1ff840120ea28dc54b8f72a0eb180450b90748bbb2e648658ba10bba42e45418cbb210d42e65cc90cb17421774325889711260fbc1ff84012172180c87988b9153628e487bcab7165e192c35a8547189a280435b81b51a0a2e4c1d384ad08b6117487a856710c62c142ce50f59662005c00d8019145d43ce8418b98a173192c6828b9316c20eec87985f3217143ce325889708020ffc68288930bba2cbc55b8b950cf216cc6a48a971536282c50b8a3921cf3b7c2f586b70a9624544bc818b038d42e6431888d160a1dec5cf45dd8c962cbc57b8b79111e0f0421e844b0892110c5c983a70af22a245458a83151a3ae45058993197628e4878860320ce24ec49b898b13fe420c35b88b50d6a06d425684b107de0c1c0e090e700be08343df89430b3a)))) (q (q (q (ReplayFast.packedGroup 6 0x302a134c26917122e2c8878b7ea22327fc2cd510f971a219c5c2910d8e9e442e2fb8872a21337a4881cd651ae143fe2c986e0a107083c19e8ff9208a0d7c62680d321de41fc814cc5b12d93ffe05280a310552c1622487cf8fda22da3e6c7cd0f9d24760ee83a5095904ae87f80a9015a04ac371426984d22c1448e42699ffe0cf403f8269210615e46078bd70cda1a0c5f2865b20ca083c2d991030c1a40a2881c20f0dba0774814cb73070a036481449358b6a0cf40698141126943fe05480ad0dc13a1e1078e86a1ef00fc01d85eca19724dc492804a84d33ffc841891d219615e46b88a9517ae01fc2bc833d0b662dcc3068a3f1a5e27246b88a971532264c74782690dee4192858c59b1313018450243138c4a18740a0813d0c7e310a134cb7303ba2d4c58d8b5515ba2b6c19e86a917f62c6410786e90dca1bac8778c4706fa0fec1898c4d1256249c4c48a01120e012c0698dbb06c20c1c1f78269095a08dc21e80850b36409a189c2ab06261edc772882d0b261b8a1fdc33d07f642c2623c33d1ff241141af8c47125543be26a87b5206d432e8658385067a1f7c87b88b4a1db1b9c871c7a50e09432e1c28e5ca10730248418c0aa18718fc2ea4ffd88863ff47f288b89fff01fc7ff88fd160b2c14859c38706fe2f1a582d0b321861f7c45b8a9d1242397458250c3888615e45e34ffd87e23ff2859cc0921070e1c816886717f13ffe478891c9d2703642ec4b05978e0fc47ff491d981e302c2bcc3871cb901fe03f891d174a2e647498579160a420c47a8b9308862e6445c88f517262a54679864b1a090976244825d09152c1648e8ba51732420c58250278fda0c3481350ad8ca2100444b4b059d2624745cf8579174a2c145cc50a787fe428e3dd88949d87285c5058ec32099380e1e587b31c06320a84bc4cf1dbd2c163ef88b5152a33cc32588631609425645a8a971536282c50b8a391c3642cc8264f2b8d6a20ee72a88928af33a4c447891d174a2e6403f88ff11f6420c41d88b9152a2a6c6798a391e5611d45d08b2f156e2e645bc874d173a425440087ff21ea061c3258601203a225c449839107fe10042bc509596f22e843a68b9d0e822bf443b839116c21ce47bd824b09e63b6c87a483b9732420c41d5091857a225218ec31d057241ae1ff8894907720ec795cba115fa21ca41dc43d17422e6483587db107622d454a8a9b19e628e43258601203a225c35b837d07de3caa835cb7917421d345ce8741087a2ae439c8f7b15fa092412584f109e62bac87a80ff1bae0dd2749c91d1746218474950279d2222da80bc0f30bd53c3e1c581c509193a4e48e8ba117322e8c5bc807f1d263e4c4778b9f0eaa3922749c91d21962e826acc6f1045e1ca2655c7ef1739247603f833d000a2b8c5918b5b171e32ac1fe8f0f182235641bf8385179623d4606901717fe083c3a887b3112a2a245458eb9132626e47478e4d206e1c1c1b08c070dd21bac26a8e9301b6034c493890f0ed2012c49790c706261f6c48e8268a037395435c4d59971e3c3c608901717fe2be45568c0d137e23d45478d58a02f2e3c787886318213f7e8688e749e1f407c5fa4cab800a304c4308caa9a7f08b474b4cab800a2e3c8138bf4952316642a58824889f1bcc48740f5816203d2041c6e5180d001619e807f010600145858acb16862e0c5488bf307fa34fc47a8bbf08860dfc22788b919de22dc3fb8cab1e1e2a245418a8f137232a4490904507ae12240ca8f1da1220722787cacb16862c2c73a86411e1e2a8484f444f86fe0ff419e8a97152a2a744dc8cf3136224848228e7507ae122432086530312113a69fc00500fe020c5488bf317de34fc4944cab87fa0cf41c280f7136a26fc6548a8f07ae39d40ca864119553bb64dc835c9a7f01fc041800515222fbc5f98b831a7e3c745448eed13722f3c5858acb168617741fe833d0b6625bc749909e9f8b112c224893713fe194c32a8fc70f760c4c2cd88289e3b0ff45a18acb161639d444a86530caa1eec7e38eed8d162f3a69fc005010601fc5488d3e9d27083c853907e9a7f2fcc664c3fd1e392a465c183c111d6239c5df8bef08860fc41bf8a911dd90016041807f199200143258e75150632ec69f8d4916fd34fe2218b7d11ea2e247e28d709a3716cc74949299d2a0ff4494494387fa2e2468d8929952a14766798cb8800b3324041807f000a43b41fe90e30cfe19f433c864b1cea2a0c65d88b716062cec14bc33d150632a41ea82e707ae2a244dc90af126230b44b590ad0b7241e40a28203216107de69f8e74800b0ff419e844b0892110c0028abf166e2bfc3258e7515122a0c5468a0b137232ec51c80f703ee419c2ee90a3206243ba0fbc5f5177503de1c28dc0800b23d4002867921fe192c59d8b030ce619e45ea833d07fa39d454489b9215e2a0c6548a8b14b63a3c50588b30cfa112422585dd12763364494894301a6036c0a283db01ee1eec1898297105241e448786ad12de12ec2ea40f7867a39d45418ca907fa112c06d867d0bba336433980d3028a0f6c224893112f22a244dc90af151a28e45458a5b0886147407b81f70b8e25ba4a1d0af06c2098412e8203041e41e42eb86ad10564402494c33d07fa42bc643835d1ff2411410180d30a3915be69f835c800b43fc87e80050c762a0c65d88b5067a) (ReplayFast.packedGroup 6 0x1c5c7be8caf205e3fb2657cbc111f232ba7bec3fd067a0a5c07b89bf151e3df238bc443087a09a403f90550e2e3fb65e388f91fd91c5e2218717070e41ce43b891d8bee2eea38bc2ad087a09a403f88f9123a23e40958716a0af01fc13488f9025616bc73a86370dc6077438bcab10e2d4156156844304d201fc081829715ba2d5438b8bc6a04f2dcc8178b6c8e2f014447c812b0b5e1dc428c871709be213442b87db065e01d40ed86e30dc218dc3368e5f1ce93fb648e8b72855b09a403f8fed05593f3e30588f31f9d3fb643088f308862f243058fcf874e427267cc49d1a590ab6134807f055a33e47e78c0f052e18345ba4fcf87de0cf488b886717f64454664ccc901ed3f363b2884c9f471a1c45a4cf98be63fb4221843d067a23b488b8bc7123a2dcc1c280d910ce2fec107835f199326d4373907314dd287e3418bd0855b110c21e8269067a01fc50f8add16aa303c5e388ed055a0fbc66986630b5a1f2436c86e30cda128c0ee885316e61f6c67c80f6855b23b456e891d16e60e1406c8867055a2fec32d820f17ca0d7c2da8fa2943f110c21e83c1143e0a5c6648bc916ea23e47e2c1dd074a12c41668439030a336e2d786e299930e1c14b902d0886219c476812b17822b445b6842b1992077477285ad0dc53326669802f00622ac40ee83a50265287e1c38443087a40b414b8a1f11da219c657cbc1123a2db2518c66d14610ab6476812b115e342c0ed82ac987b16d430f4a318b5e1b6250fcbc916ea23e448e4929865e214a156c4af10861b8a134c07f04d209845c482ad1251250e2fb904c855b0ff421e844316fa0ab430588f7074e2e24446886306e62e1411687b3112a2a2471d83cb0ed22e1a156cb8b055a250a347c5f310ed0ab6459844908962e245798ab316560cf4354857907122dfc3458683122e27c42fb85b3204e2a245058a1712de21cc3a482ad211a38847e784bb09da17b2156d027150632a45458e8f151226e4224844b122e28142ee8cd907fa0cf432986551f9a166c3dd8829056a0ab41b090ab07b518263a78b848af321dc2fb8b7e852f181469c426383de0852130c26900fe098414b89290af222cc14b83fd067a1aa4657901915122a2c5418eb913723a3c65d90af0c12083c3a887b307f63ffc87790c704c631346988a010b35182680c8a89150632ec5458e8f195e21bc35491070b9e1e9c19e83fd137242bc50583851166112422582631a623f1449b89ff143e1a3c34185b50b36150c30485d48d1f112c2248917146224ec19e83fd137242bc4598fc514161a3c2d9896f187a150c2ed90530dea034c4874caf91660ff419e8af9195e441c2e7901915122a2c54189b91d1e32ec643835d0406034c66487a720ad33266989104863b1e9c78142978af22c5c56b8b4f063a0a5c3078b71070a332214bcb4f15ae2c5c33683fd19920dfc1c28bc516e223dc0ee86dd0c6e39d45ea8a830d1a1a2c341829699930ff419e8cc915122a0c4dc8ca91976321c1ae83d507ae22dc677820301a606541739055127533261fe8e75112a194c32a833d199226e4829835d01a642fa664c9cb152e420218ec60b063915e6305857898af258c50e4579999215e2625c6ef12dd173e4318b468af30ff419e8ad7169e0c7445c8a97152a26e450b8cf3136239d444a82b307ae058c2a6891512d6218c3208bf9016e083c1b08bd50b9e413218ecb4f15ae10f42248443178a0e9c47b888d10c61d041b98bf9045a0c741c28b7103ba12c425682f3059a0cd218ec20f07fa2ab44dd89bf132a2a3c1338e75112a0ae418e86550ca6312a130c26900fe098487f4297852e336a130c2611252420a130d0832232406454489b9210615e480c8a8315163a3c54488b316a62c6c56d833d17ae1a2c88e85b314de315c13187b90f763f1c1fd826121cd315e2d98b1b16a617745058adb067a1aa461e85430bb6414c37a8c56987b11242258c3c84c720941318828a23b2d4c58d8adb0d523f1288dc7b31049446684183fd223226fc5478cb8a23315e41fe8c8704064464541833d06ba2d4c58d8adb01a62f5c34585b30bba29bc379890aa2333fe45a98b1b15b60ff473a88951e921ee47e3868b17ad445e2f98fa8a22b18345b950ff84d23324841cc091f5240e62fb8bd4a02f16cc06985cf202d409e73a90a71f9b19543298fc69b832a0c4d3861c92c32694547426984d225847e64c47999e25c2570c30f090d277e1c08dc092c309a403f8c4712c221846059039179125864308c0b17b223dc305886317fa1d441078b5915be2b845ab8b1f0cda0cf4346868b0d062f9c2d98961070a2dd40ee86dd0dc2197432c859300ea0aac81389df07f626ec62d8e86a04f30b42ee902693bf1d4462690ef1f4228f24b0c5b311ee218c5fe875115be2d5c58f833d0d52420c4dd89b5137a316c65d8a6f199e25848778b050dca1bac3748c2d180a242c4ef90ff16ea0eec85050ff81a617e46e780ed222a0442841c751041e2b7c5ab8b1f067a0d7c84180d9185a17745ba81dd21fe409a88ac1690cad3ff63a88e86928325043474c4784d2311c4308c0b17920dfc7fe4c4784d201fc430860b221e218c5fe875111ee0cf46b88a97152a3ae44dc90ef188e3f0c4e44c47841e2b7c5ab8b1f0dca1ba43758c05188e1da41be888ca2271bd4487510f90c2)) (q (ReplayFast.packedGroup 6 0x9a444a83a315060a3465d8243239147ee00a80130022476c4358a2f23f629c422f845315ca2af43bc8268a3f71d0400a80130022218c528886b145e47e61c18874a3b70054009801110c629448ed91f7a33a2b128fac8d1106a232a8edc015002600444318a5110d628bc1c1838714e2476c55a516d91c645b28f9c37b074a04028f8c095020147be17f824ca3db047c08051eb860209328f4c317080e3c0a8f3c8df22b5479667989d8a3c70e940ee84a8a3c309341bd51df91c637428eec19b13a1476e1d1877322c547663ee8826a34f17cc00a801300222b1458685ff234e2ac28ebc2e905ba121a411c823091d459e34b9166a3ab190444b51d38b6a19042eb4ff788063fda8e8c46b07c9473e201835b056a121a8e6c7dd0045030606980c0a397192c6e15173900e45ca8e4cd21144d471e31b86dca38b190434190e91b85470e2038486a3830a9c1f550bd841642f2821c405208545ae01a802f0efe45aa8dfca89112d33264858cc8a37b10ec1f351bb880e036432591ba941f03642fc8a0f1b9d46ee1ae89b91512370a8dcc015002600443bd919b8ed245428a9c60f233501b61dd801500260044308919b236e008c03686ab22a546de47a909ca36b23dc8d9c60b111946c63be9162a35f1f7c63d51ad85f21ce28d5c92501b2012a8d4c0b30285428e20690a2a34f0edc84051a58b3a1af28d1c97110be333c4df85d906be1c0443c51a18ce622e430f843d233f04d41f34d9191de36428cec5f710ed466e1dd9080a333194c4495081806200bc840519792de3faa8cac575232712e4294518f8b6a463a4bdc67b12f5273e3a78872882324544e78410a323192c72c4e878ea23a1a8c7c0d91f89452e04a914aa31b10641f2518b88260f928c4c2f70669412e220904aa30f112c7a551858bee386a8c1c8d7118d46062a185451c4145fe8be848902d2059470d517d82de05ac70d517b8fd619f445a5179860e164c41651778c1a1b728bac693119545ce404809aa2e308fc22d8378a2df33cc8b788928b8f1d4c2e3516f9986272437d85d4a2db117c67b45c7870e083c3738707147a291c53789bf06be171c43c5163805e00cc8b1516b8b5e14628b4c69718c9459e34c809aa2cb03ac0da8128a2c70cc41485161900a200c04d515f8f02456a8aec6e90dd6241a8adc06b005e00cc146829105e60cda8acc741002a004c00888f711ba23cc5608ae500461aac3d98c3515aa2a243b59157a23228828aac7e51e0545468a8802295eb2bd41ae51538ed22b528a8c6ab144d453e1078751062e44144ed84869b4304cc09781a103c501b601a802f00da14546d08518a29b17d40e28a091b9d452e04b880ea293237c538514788b2237c46551458f66008a8a1d08d042208248a0c0db227f13542698c42a27b29bc541513b8b0e18ca89cc031005e074407e8128a26f0e4443b4e8384223a0a3ecc07100de1f6289ac5ed1d421cb2899c77b0a3144c627384e9185d44be2da912d8c72371a749c5b30bf23a4a895c96f22532a2444a51278b6617e406c8a0f0bb144962d78516a247131c27b51218bf2373a88fc3e7058e0fb288ec2e303e20a7a88cc40706fe083c88251178ea21b9c3ef8705220f3bd451f8a669d0f1b9c8148e86837f102c0df848ea1632254449840b0812151485851059d7226e487fc70721cf216c1ad50af834a077a855c46907c9420e8148704a0af2d1400c801714c5409e3188635030a155403a4eb38dd60cfc4b74c4184123102701c3cb1a7e22da524c40d0f7e22524c1c6eb067e2722355c7b30dca1d0c3f28983116a29243938d6b1d66292c71d802d0a9228fc6798a69190622547ff882502de0aec0308d310d5628142cd4a498fca260c45b8a49087a22d43a186e50f6600fc2bb8e0314d2299c75c8e3b19e6320c3828cb30796224c44a84b7045a15240b782bb204e420c4f684eb0bbe178c82b5083845a07a421e890b0b72173482bc87312de2d4c1a88b2f20ab0e841b95027807e409a701c7e5130622d42bb803f116e29240cd87430dca1ecc7ff8825126e245c4ff89f11c061c1462d8a8b11261514355859a9c0715dc25b854309d619e42cd49838fca1d0c37287b3152e2a5454c8eb91c7633cc7478c830e0a32cc1e58e03112622547ff8827057607a42a482dd02de313449989ab13060c6461a8212a04f31346644a498fca1d0c3d982e905be0f2c52488269f8b0ff43208f7d86ba331c2eb4cc98aee31260cd8c2c8e2f090c1d5828c819b03341a0835c8d3f1bb462442ad855a09a403f869f0e2e332430690269993445c5fd83fd067a332238bd1170e2e4452657c0190036010a38bc3fd067a32ba34fc69f04d201fc1e082ad111e1c5c21988f9087a3df47e290269efb1a7c7be82ac8d3f09a403f83c1055a223c38b843311f210f482a869f1f8a2dca34fd055055a1c5c1c3826900fe0f04447843311f216bc3b89057150632ec43b85f716ce077437186e1030a19b421c88b50f8e1a7a840c1dd02653fb63438d668e2f0ab41fe8269067a01fc38b8fed052e42046648bfa9fdb110c21e91171fd942061fe833d052e32be06c80f7136a26f44df8ccf151e39d444a86530f4632ec2218bc711f22d4c58d86f70be616bc3b88bd7109a16cc3ed85d914de22d425d84d70d1627942ee4717855a110c21e826900fe) (ReplayFast.packedGroup 6 0xc4019887b15ba0e841d68a2f1456036490e521f81de487a910c13f0882067290fc685209948768e48ad1041e00d4017801500260044430888714da101c1b189bb18b639343d98ad90b5e44ca903cd3d0e5145868e48ad1041e28fc6978e4d21be0d8c1af82bf080a45828fbcee7215547b63f78e88a3cf0fc48d8c33d14fd459e6ff8a50a2cb2ae41d091f6a2c347245688aab004a152c26992191255454634488b89bc30054009801100620e9c52891c915a20e8c51080332059314e06c836280d71a2c6b3403180620054009801100d62b9422f8c531bc2004c22f837311be45443b4824d060223228a8c8df08be0dd4008916122c9314e018806b15ca117c1ba8011240e2b743c091e71e664592035d21f006200cc00a8013002201ac8fb91c915a2005400980110e2e46c48a8406d8d56008a035d21f23922b44018803300d600540098011144201b401187b30d562b546298add10ca46e45178af91436114c4b3837301d6092c19a91ed11ee2b343258893158a2a2450b8d3298a70054009801114424724568806d00461d4490e406da3922b4490f803100660054009801118a601b48fb4c53a43e00c400a8013002228ac8b38a1b08a6259c0758c531bc1373e0ea84b098a70054009801110ca46dc517860b159a2b143258d3318a6373a8b3d21f006200cc00a80130022459c56e8865236e28bc305833d07fa2b34562864b141d487e019801500260044536886123ed4876019887aa43712b4254884711f548462dd9210a3db004444684b1034247b290ccaa3004a0d0419f8906a42f1d3c43d4de19bc2294290ac0eb1a21484634185eaa41f169c426520d838a0442018c01500260044018920994a2459e0198876a2b318342884abd836a3cb2018c015002600448b18031159a004c008801510ca28bc560803323922b4455e8ae522ce23cc8ac802322b6455c3a88a20a2cf00cc0188acd157a2b948e48ad10c1646e44465157a3922b4400a801300221aac3d98c3715aa2a2438b9156957b004c008801510ca28bc8e48ad111ba01a455e860b111a1dec0118af90f022ad2034c46911920dcc465830122cd00c6354803100d22b940098011002a21945178ac1006603640e28da106ea03ac088895b198648168b191eb8c9647aa8b2cb111195368621e84691ee62af2034c013002200548b2916280632ac43088069006200bc6d051658026004400a8865145e2b043258dc315122a345058a171472459453951eba37621746e35165806200bc33c8dcf1a661adc8b28ab0a2e71adc72a8dc29b0f03ac6c35153888e313a89cc6831171380e46a88ca9bc300cc8e48ad110f637fc3a98ad51dee2ad213dc5bb0cde17aa04dd1c915a20054009801111d6237c53686ab15c900ce04d8a891506285c71d8cbb24122b7413d8de10066454c7014de1a272483c5728de11569380e8b9803284f7004c008801506fa026c544920915ba21945178a83197638ec50b91c915a228ac1c28381156a29c438b91b104f6289c0118ae50fca380a8b9d205159900ce0098011002a0df44328a2f00d200c40178ac106fe2ad490a8032a273004c008801506fa219451791c915a20dd41b980eb045a2b146998acd22a62b041bf8ab50e2e289c90883cb0efa2b626f0c781241900ce035802f00660a1c146877d23f909ee1be845f06e60dd446f8013002200544328a2f14560e1455a920d04f612c40d081008137004c008801506fa482456e8865145e3784572921714e2117c46f8375227228ac1c28ab5013606bc465513986fa004c00a8011242e29c422f837311be44e404d88c9002645cc8f55161a272117c1ba88df00d6223408f88c9096245848c4409b86fa004c00a8011242e29c422f837311be08fc46588c90b1e026a90bc013002200541be8865145e0dfc1c08ab515621e048f38f32a427192c7104de18026004400a837d24122b744328a2f00d200c401780331bc2484c560837f07022ad45588781051a48561b88129025e068c30781e2a42737840098011002a482456e8865145e47245688453157a218453683fd1bd537860098011002a482456e8865145e3784510837f070a29c45589163239201b45684de1a4122b741be91c915a2005400980111dee1e045138de100461aac8b1c86114d937860098011002a0df44328a2f23922b448b18ac110c2378453652118b6600d40178d330bda2b34271860b0a2948361be837501d62b1490691e791b6479a907c37d06ea03ac0098011002a2194517837f070a29c45589153159a2b146998ae511be4836826920b8cda232a38bc02f00661dac38b520986fa481e8e48ad1005e00cc6ff8ad5240e2ad41218dfd0519481e8e48df715a1481600a8013002210f422f8ae51a9229ca900c64b112d476e2d985eca3930054009801110d6218c5178a5123b6008c8e4920107060e1c5388ab50486469c60f8a26a4030054009801110c6294490092038bee29ca900c0150026004443191f790ee29428e4d1c9002a004c008886314a20dcc1be91f6a3ff06340c788b8a3f7162429951c9802a004c008886314a2476c011886b145e47ec8e48ac1070647fc72e8a20a3ff01ac8fe802f0066456c1b6828aa3fb0bd419b51c9806600d48fd871d0f4610f400a80130022219c53691db004621ac517802f08be114c5728abd07fa))) (q (q (ReplayFast.packedGroup 6 0x1d044398b550eea1da45a492591699247e59e85b3165217e405680a724fe2d54535860b2496146428b84cf09c6247a93fc87710e638643a48b4ca4fb1ecc92e527b87ee225293cc409090d15b62b6857b104949ce93988e924d749ac5aa52778402320a612c761184949d6305812aa4e7242409552719a9a2cb2937cc2d03d2242a936c20f21e949ae4848e8d9d1a2cf2411c8230d7506ee0dd86b684ff0dec13f83749edb10f47b6526983721222933c15507d549963d48706931326242ce526394021672930c7b31855497e3258ebf8f4e3afa92ec6411125379605680ab00ca019c7238de4a4b74794244525991d223745ac86ab16b9495e0aa8632a4ab28fc50a525388a60f92746c5f71d1949463d188509d1b3a34927c74122153a3674680ad014e019c926c5170a32131c270524b815a02a433686790db62d12746d24b169a02b405480a70ebe145c28c84e3099e16cc9268a151986176443b80cb06fa3864746524d8b66492c5a680a9014e17b4075887706fa04c470c8b28a497442c38f80ad014e02343a092498a2e448c28c524788a6491c0ba8c38a48f21ac037845307360dac1b983e507ce07f40b9822504de12a2922c331109d490e3d28796a483248424351ef86ee47bc1ba523f803e039283ad07507a9106e20d841d00e91f3e16f87cea47b224c44b87b9080224aa91dc341188548e60288512a46f268c54d45c38ac6061403a45c18b82170a91ac17302b141fe4d9861d187a22e42ba8193016605841768931127630b44b5890f20fe050c1a189c8a4673ae44dc90e70e1148c63b3922f84821ce23c8ca83134e2a2430f861d079e1e42916c463119548ae46c92299012489e23088c8a44b0cc442b5223916e33bc8ff82e1185948762d788f90dc54866016802b0e19482639c92090e6d482e2788046a41313c41248046a27744ec31852058bea036c8e48d6f1c3528ae59480190036005c51552038b32192456851c98386193435b50f9862a313a813c4b721f100460089026995f004465747cd80221f3281fc011207d02460088090963b004458e408f8022023a021c0110085024e0088092808b004402240478022011a575c01115d51f1600887c49dcb00447724dad802236b2685c0111a15334e0088cd298a300446284c69802231a203ac01100e946e606c81c50066368408a907d234f249c026517d8fb61e5a8b5c9e309ad450e8a18e1aa2cf1a0c45a515f8eda1cf28adc2cd066d455e0bb8156a1031bb44b750778f66320a664c55b0a2531262b68c48988300442678593008e01042f9851095cb0df41bc4add8d1a111c45d4ad18cf21ad2566c40711392b1626a84d318812ad61748cc895631b9438b81f715622ad2560c5af0eca144a55cc5ed0aee17aa0fbcc83150207da55ad005185a099c15c8c4c956308c483b8728831f03bc2f5818f02211c5e10681f7840a310a04dc5b30bb2083c01984d306be0d8c42d834122fa1c1c48782bf125d01a61d184531ded00d6008804500860cf47628a1a8067082419f835e804b0e8c1bc40158756004e3be888c802300cc55c8025002a004c008886524062942019c0250be600cc1be806915ba026c5588035159a4204560837f156a45ac8af409b8bf22b12034c015002600441c1838714e2469c55a4033802a004c008803314a2480c0124033804a17cc00a8013002200d45668033156a1c5c1d58a2722d61e04011915b0136223201ac015002600442fa8a728067472456880250be600540098011006621845368035111a1dec8dc802315ca2be40348a1a806b472456880150026004447b88dd11e62b0457280230ea2455a019c025002a004c00883ad145617e4539403183ee321a012d1c915a200540098011006600c40128ab1075a0ea401a516591aa2322012c033002a004c0088031004a45928b0c7bf081222526f0c1a702012b663418d7095ab20c436f4aab8ea24462445c7671a9900968e48ad1006200cc00a80130022009453883a7074600d65288a21005f1d4c43d402581b2472456883490206222c56a8031006600d401780150026004423a8025080636844dd8d2f18b627646f08a21077e0c445498acd0c161da428c85af1556008a012c47501b247245688349020600c40198015002600448b0824f041e0efc0128a11137e0d8c2039162804b036456c80250bb12b6600a8013002216cc5394025a2c211d401883490206093c1df888701b24724568803322c2083c4458ad508ea00c41a48103049e0efc26a84d3002a00440098769004a0d7c4dd8c5b006a00bc28c8aab15b216bc9028acc955747247fe8ad0804b2aac00a8013004a004442e92190bae24ac32a9162a2c32ad46f0c0150026004401883ab2411222e01891c915a20054009801111160eac8b34da1880608441b14aa381d60dea445c015002600448e48ad122ce2b142d9921d159a0054009801114423784560803100660e841d68a2f145603640e29161142a28d4551888b0c9619e45368ae51b42234c905488b806200d401785e70d76138c2c985111116144a551cac5002a00440098031075a28ac1d08a2f01b200cc90e8acd1bc22b040e28a2122c2256c08880ed01de16cc8e48ad10e8e1b945258a151946083c5558aa3004a453476485e509a64014396521da3922b4400a8013002228843a38de11582) (ReplayFast.packedGroup 6 0x2ba405680ab014e2aa443b837d051e090c5a68e43167a2d442d9885710a2238c3ed8b5d1c1619e454b8fd314160d3c2eb501f811a022c0448eb121ea04ac80f8b44a17f1bcc85f4b35815a02ac59a88ef10ad41de65d8e0c9d63018c7584fa78736117c1b94f438dda1cb2763c64b1dbd3abe3f788ba95472a8c2f64de7837a379a6f2c46906e52cd60318b490f461f0c0548b589653007c0ab40a980c62d24431886b015224660958b4500c62d24431901d16a902a61be808d0116022487a812b168a192c05680a9014e2d54300838707122cb45948de512322a245058a17167a16cc70d8edf0196133c0948ec70a2524661c18b3902562d143258e75113a2cd41f789189bcb018c3bc8b4895eb0ff457a4da38cfa359a647c3fd1129019e3af873880c7323c432806280cb316c5458dca80c701945ae8c8f1b46234c5ac812b168a192c46d8b511d5e237c59c8de500ce2ca40458089011a43d40318acd077a2a245558b2c9b47323c7d38da31f4e2d645a88c8f1d5e023404580891e8643d46f28067165204ac5a280630c960df41dd83bd16722cb42038acd041e1d448828a889f4f21846474f4390ca323a6f2cc8f0f523792757c067165218446474ded83f6089264acc950a21323e6478b5500ca2d7437b8dec991f323c5aa4e9f880e391e88c91289c33330c51f8e189c6708ec1b94e1f947e34bc87f4c8f82563aba033cc8f16b21ea40958b4500ce323662d8a8b1be1242622c88c880cf04ac5a2860312122d440328b5d1c3e23540338b4d10c22d546468ddc9c3f24245a8806516ba387c46d8da38ef61bdc6d14e1f82562d143018067169a37fc5aa4909921204ac5a28c8f16b2019c5a687430f661b943828603099e41dc05680a70a32387c4e78b549c3f022c044808d0f0221949368b2c9ba71e0428c4c8f9ba604ac5a28067169a27763038dfe80cf04ac5a28c8f16aa019c3b68765165a2d441c889dc9c333d0c2ea4067991e2d540328b5d02061bdc0958b451c32019c3fe8e9e991f323c7194067825602b405380670e6e13c430984e10a31323e0328b5d0dee04ac5a28e4716aa0e2470f8b2d0eda323c74fc9dd16a1391e37b80ad014e019c3b489092499387e1c2812b168a180c01741e98dd607a43834c5598aa08d26c9c45f1b65277630392168d7f272450a409d8ffa364a032c08d0116022470f90f5013a2d540958b4520de2ca403288730bf62cf2032ce1f013a2d5435f8b390dee01943a08753165a0edc93989dc9c3f21a45ac812b168a192c70f8dcd9b9a2a5270fc12b168a02745aa86011c3e1f6c9464e1f813a2d544398dff24e22d3204ec6bf02562d14574809d10c22d643d4864b11262a245418a8d141632ec51c8b3d0cf217d46a48e0b1c361adc833897b05da3b0c7d3491b9cc622da35fcb3d02562d147238b290cf24a24935808b0112023448d86bf074243d48a6864b1bcb21845ac491b9c3e3a7a35fce47251249ac3ed86f70d7e1da46f2891a8d7f02245a687e516a21dec35f801f00424a4e08091ee9c8f4a2493592930fb64a545a6891b02562d1405680ab0ec6391c428873716b21e8c27192978cf216cc32585e71e76224a94ad26b251202b4053808d0e3e1f945a886110ef6448e89991230a2d4a4e0958b450bea2cf2948c409189949c63a0875324e149ce9398228a5134a24935528f8dca1ca2944c12b168a4a245418cbb251b382c59e51eb870247aa944c12b168a022c044808d10c221945ac91cb21e934ce2fa8d32a50b07e41125283871a40b293fc7b7125549d654b8a17209939a63ef8e691de949ce05580a7052207e414750f98c2e1e5a175c2eb1859372645c81970bd520665038a0b19762a2445a88731032224a095c12b0c1a372274cc40b1d1b195444b4dc99b923a345aa4e65899e176a6e4c12b0c1e21941d680638152029c03181330262030c0734dbf8c1a1b6a509c30f21f1247e3dd8315104d04ae0958b5d123e2ca459e85f91cca2d546b68a1294d745bc26b412b923e04ac535860b1d3129ae59e80ad0152247c53586df0cda04ac2d98b290bf22a5c5058a170bd6179c271860b0b662ca42fc80ad014e2d5443b8873020e1d046df85d894d749cc5ac8b3d123e2ca42fc80ab015218dc5358b5524ea2a546798d6d10ee372444b527594d63a6648f8b3d16aa49d45a88b290bf202ac0548d6d10ee21cc59c837d0e8212c4784843d1d3149d659e8b290bf239945aa88730e8249fa732c91f24e938a60758d06966307f41f6491fa5062d544798b5111ee2ce446e8b5d0112022c046927316b2247c3298655167a16cc59485f90d522cc49448b4d1c3e2cb471490f501b2101c7328c3515122a2c54189b9142e3a3c65d8d1f06c6496410592849ccb49cc5ac88f31cc938a69418e28a517264c1365289a4e62d649418b5511ba2d744798b510d563aea943c7a723d12cc605580a706fa0e2c1c08b2d1662387c5a686ab169208843bb8290a5072cf459485f925060e3c59c88f9138f2d444e38872a50b2ba404e8aa900c231345028c2d0b361fb43e78828a5072cf459492818bf221da92cc0ef0d1a17aa925c3a31ded271e05580a70e821d243aa89c6a12715ec8494d1f9af632ec68f491f9652247c5a888f311f2492a48fcb29123e2d7447288dd24972ce46b68b54923f2cf459485f9123e)) (q (ReplayFast.packedGroup 6 0x2e5c5cf88db18da232c3fe880318de13dc0d48eb4a54f018c43285f509c621845d1886317361ecc94b8ba5199e25cc2d9866d0bda4a9c44088cb118e11c463752a781d6205c95788650bea138c4308ba310c62e6c3d99297174a192c76f806310ca133c1ba845f08de11c45c990f518de13cc463887f254d4abe432886117462e7c32586a910c62e6c3d9859323ce2e5c7918e55255b17d433786b4a4e7218c4328b9b24e62e72955c73909e64aa617f847101154a9e43288611746192c5cf886317361ecc5ce92a5172a17d4449926f90ca21845d1886317361aac5d287430f661b945978ab715ee2a245458eb91416285c71d8e8f1a521c142eb8ca309a64a9c28784e30bda1c9c2f3872d033202c43f4926ea54f21944308ba310c62e6c3d9887d0f02231c5bc87db1de94a9643292a38b662e52950cbc3177e2f145e08bbb0dca4a7e32587b3253b16cc94dd13d11254a665d7820f16f54a5631a862d02f2055a946c06f0cd54a2e5d987b3175d4a260638156995f018c00b8caea4e71d0c7295271901e2342936c6e51a1946ee5ce8bed178647ac5b74d6b973e1f745ce48238c9619045ee481d89fe14042b2481b90c246ec40e88db180a208c5f9887d10fe237c5e48c0b10362f9c8f38863214a2ff4432850f0a3235ac2c284cb09ed48362aa85329ad7138c602874317922fcc5d1862d0c6e2f643ee87a51ca635ac52584d319864832935c2a507c948362fa85b300921d0c3728b57163e2b7c6e38e1b1dbe42345ba80db158a013c5c6831706fe09b44c78c851af61cb42f38ca30cf63fda8f3c57d0c6a18b40bc855b0cd515f62be85510b61429621a86350c5a05e42af866a9037218c4308bfd0e8621945d1863910362f642fa866f229a2dd48528a07141a330c6bd8c5b146a09ec35b86b501d606d42c98f250a1e2e342678e4aa14b45345ba92050bea2d5c58f8edf211a133c56285150a1e01240278593171a1ad418b837f251628da40dc5b50c721d0c3728b57163e138c5ec85f50cde481475185e7142a285c51f8cc3146e3b7c84686b5158a206c641482391b6237c43f888110fa230c4114d79a14a394a50ec603038a28246e348238cda218c4308bfd18161d0c5e48bf30dca21945d18bd90bea0dd407581af209a285450c8a1d142e28fc6618d2f132a258c4908a3719622dd490691e71af206d40f1817d0d6e05cc1f385d3176e1c141f88822a41b0dfc5c68373009e08fc7c6918e9af3479c0658f5d02662e340248d78a3cf06bc5ec85f50b662d5c58f8adf0bae18e43248be701361a6c5c6918f232f08fc1b94cb181b20e0490641e583c607940bd8cb0a2e3060421d481d90c246ec5f98c0510c62ff43728b57163e21945d191e7232e2324465858f100a463c5ec81af034a1a740d585b30bea2f9c31c881d22e2217c4b889bf199e371c70d8edf211a2dd406580db158a18441ad837d025945c6430918f035606bc4328ba3067a2edc8b88375249b0eac1f681fd049920761f783e7176e0fc440e8bc8a32f21845f9886317fa1b9421e886116ae2c7c56f8865174611c422f846f08d2463c5e48bb710060fc419e88c717b219b434d85b317ce18e48cb51e7a3ce2324465858f101e0c048b851e790c621845fe8c0b180a46ec5f9886523ce2e8a921c303101d479e21e87a508be11a45e48bb71c1e3dcc5c68f3316e946ee0318861180a218c5fe86e510ca2e8c46e8bd90b6646ec8f388c7060611c4637918f1006160c60587a50e86117c2348bc9176e0cf47079083171a133c30592318f02143a90bcd031541479e4308697036211bc8c751bb91ba232446586970d3242e48b8518f80c6006400d801714d945c6031886306e60dec1d58887110a0eb40288b11003e13dc8a7c5150a2e156427051379ee62dd2898c1ad18dd445e267851494ff2f445dd8bd516fe101c3d9837f14fd43fe0278290a1df013c14750b98602022a81fcde116cd022e031808aa03f04d41f64aab95562e1a7d5c8591f550ab61a482ac84c3093c1304fc58f4a445a741c5b51f8909a64588268800b0d24002480d8f5a3a0a405c80b01322032189c5b506253f2629d8fc8a02f036480b42ad849e0ab2805c37f229d098645882608e2f00ac38b4ac580562b12802c03f22613f1619e8fc49d8717e47614269869209a2002c8b100093fde01e90049faf0cf48c74fc1814242e275dcad320153ac637392429c1f0dfc8f34de1870246ea6cac5f9243d34ee1bf8ff698931d448774b5d8bfe44da540c74715012d6625e8fc08987130c7eb4b558dda383a1cac74707292d464009230969b02946244b49874645c25a2c4cf0a1d15fe28a857f0a312cf60318019002e006c5134b398b162ce2574c06308de11c44038ae9002e02344428caf06ed2be61bf8af896731da439b4b3580c6006400b801b14e12cb66ca89c695d3018c4038c7d011a1cf2554c0c71bc1271e0318017003600645754919835e0dea053cb8b0486300a046c0631a75022e00c903e8113304c6998bd880c70234044808b00c62d2475890f5014e218c5aa838312310c264b18a1082570e0c80e40a7814e2d540318eba815b192c18440a780c62d2480f8b2d0ef22ce40958b450c02029c5ac8b35138d02ae10080a9899e1c72053c0a90f4604ac5a2864b0c02018c5a48779011a022c0448eb121ea) (ReplayFast.packedGroup 6 0x1cdc2718b95235e2e64968c5f5252d4b3e5cc92c9a35e2e5295dc479257623243b492c583621ce439b858b01194aee4318865173621845d188dd10fa2e6439b864b1b964aae75a8a8c88f3219423c8ba5118e234443e92ab0e6d11e643288611746218c5cd87df08f231dc28d90b11b962a2c5468e8f0ed21cdc5ca92bb1d6a0adc5cc52bb90fa1cdc432886117461f7c4318b9b0f524aec75a8b9311ee2e6295dcef51a9a2de2858c86510c22e8c31b86410c5a2e5a23cc86510c22e8c3ef886317361ea45978ab714b6295c5458a9914ce39646f5864b17322e5415b88b71ae223dc3458b93216211e44144a8190ca2a045ce873710fa1d8c46391ad973e1f7c5d24a818e3e1fbc6b58c6d17491e4616883e4856f21944308ba3235e16cc5978ab710c62e6c37387a9056e2a5c54a896f19e6295c4498deb0c6e194c3208655172e18b428d879f18ee0b9c0fa83c9056224ac4cd829e856f018c43288611746218c5cd87a90dce46bc4638ba50b662cbc57b82b71b964a6c5458a5b150222d445b8c770f321a2c341868d0a360b945cb8c2d0c5a267432e86590f223c1e1558074856f2a040318637235e21944308ba30c822e5c316851b0c62218c5cd86e7118e2e9435485b3116e31dc21e8a5914b625bc5458deb07de0f0c5c88153029a05541f282b721ea14c42968093054601d2540c865235e231c5d2886117461f7c3f78b9f173a1d8c39b8a810c6e19045cb862d0b0a132c29985ab0c161b62540c865235e231c5d287ef173a1f7c5cf87630e6e138c3fa87f710c22e8c4318b9b0b662cbc57b8dcb1512285c5648a81185931a62ea92c50bb52b2634688b9032e17c2540c06310ca218c5cd91af118e2e943ef8b9f0fde2e743b1886117461b9c3d485b32536372c5448a0b15023ae46a68ac9068e07b438584cf0c1616bc899888d0dc2049c0284ac9815e4822540c5b3156e2bdc1a283431216134c56485d48f231e6445b81f5079a0a7a15bc86510c22e8c4318b9b0f522e648d788c7174a1e443458b2f15ee0b64346893713fe30b455b851b15022e7c3ef8c7714b6295c5458a67112637ac32986550b36313415b882895031dec031851b10ca21845d1886317361ea437382d9235e231c5d287910d162bdc597868d185a1a0c5cb85b3156e3c1c39c8b9d0fde326463b8a5914b63ae44b78a8b112637ac31b86530caa0fbc1e18631189a2e44540840907ca05345bc8b9318d249123c8c09910ca46bc4638ba50b661e445cb91ad0c6e18b428d92bb258222d46b887ef173e2e743b187370e72132c1798f3f0a654b0643288611746218c5cd87a90dce2a5c54a896f19e6295c6f5879f07de0a4c96052bb90ca21845d18863173610f404688b9152a295c63b87df0fde2e7c5ce87630e7146b643288611746218c5cd8dcb150632ec45a8d710fde2e7c5ce87631b9b092c39c479190ca21845d186411b9a4aec5418cbb134e22e445a861f026a1f7c3f78791173e2e745c88763235a0fb295dc86510c22e8c32088631b962e6a6e6c86510c22e8c4318b9b087a373445c51af90ca4aec8d78ba511ba1a5c34c88c9258f11bc87a51af90ca21845d18863173646bc5ce86ab173e1dec33692bb10ca46bc5ce88611746218c5cd86ab173e23cc2d78e6f258e21343d192cf21ea06c496452cf8d562e7c2d788f30dca162c3488b970c82224c544860b256a145c75c888d099e0a0c382874716f14b26031886510c62e6c33692bb235e2e744308ba30d562e7c47985af1cde0b3c3d186e50b66069434a81ab172e1904449929b1506182c65d89a70dc622e430f85c3079e0f9c5c852c790ca21845d1886317361aac5cf832905ea0bc419192c725922132966d27b259736146e252c98f4621945c988611746218c3ec87ef087622d41f28a95172233cc93d52c785e60bd44428372a35f4aec43291af11e61d8c39c873709c6162c963869521ea3c1e1798f06a58f21944308ba30cda16cc4318b9b172e19046e58a89142e179c564c5f30bf22b2444651af90ca4aec2d991af173d4b162fc80dca5870e9c1b952bf848e07fa8d7c86510c22e8c4318b9b0f6619b43738d71152e2a544b78cf314ae225444991af07de190414983c90ed22e5c5c887390d221a5404683e4a57719b443285b310c22e8c4318b9b0fb6163c95d92bf174a22d454b8a9519e6295c6e58641172e1a5487a82fd060620045cf8b21235e225437383ef12de4b061f283c917214afe2c78699101243d295dc58f0fb619b443285b310c22e8c5978ab710c62e6c57b8b9d0dca4afc9608ba50d321a4c46292bb21ea2e5c5cf82fd0c821ecc72c8a83203f269c7f3861f203e2e42960c865173a218c5cd86e50fb621845d186ab173e22d454b8eb91c761c9c271860b0ef616bc28784cf1c114afe3a087430e8e2e7c5bc860b11e64af61d5888ca577163c34c880521e94ae6031877b0b5e182c8db86d907760ee402892b7a266145c2638da8a56b1dec305850ea5634a9c95792b1256721f443f850ea5634a9c46588c715d21f6c43288611746218c5cd8b9f0f6617d432585b3165e2adc5ce86e50e86396494d8a8915163ae45058e3b1d1e34a42eb928f24e6209c0f680b505ba4012953c86511b631b44658805100611c487a4eb580c621945ca85f50b6625cc27185e70cda19e433792a7174a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4b3e3ad8738a5930bd442852c78efe43ba960c1b1035218c26c1c5b31b054aee1fb91d4a54f4a9c6ff52b188e24b1a957c74f1c914aae43992a78bee2e52952ce59173d4a460ee86e099c717cc67151a98c4618740ca91a8a4df200c4635231809e1442453c0632462219c5cd82b7174249bc5ce8745114e19b494888af0f46342c0ed87ef096612b41988843087a2de437188bd0be62a5c75c8e3b19064a3c1298878a523018c77286c524e70cbc25948a7a46249cc0318d0b114e076c36f8843096549ce031923110ce2e6c15b8ba124de2e743a286e5165e2adc45786370cb63b945cb832f0b6a12cc94884ab03ba1b4c21e8b6124e6215c30287db060643d45ca85670d0622f47518a9709ce1dfc5058a171c7625bc5bc85d71b2a4a3c05a8ff6a463018c45588a919a616b491881d50926128c24f885710a64a9c36c83732172162495252a78b1e42e41b9523180c6334c2d688a91156219c5cd82b7174249bc5ce87450dbe1b8c2f992a710a6163c91884b125220c0c87a52a780c6334c2d688ab0dc61b7c4548329093a2a0487a858f0b0e448c952c5090ac949be031926f10021ffc87a81d5254a0cbc419883d1dca22bc36f849d15014a9693788010ffe43d40ea87650b5e215c45488a7095e06c436f529180c6075425984b11156334c0d88f54a4df1d94937527380c6229c4948ee4a4df018c4338b9b056e2e8489188a91a16229c0ed8b950bee16bc15b8ba110aa1b7c19892c516f212b43a9923186fa21e2891c063109e213419785ad1dca334c45749898c9619e42fa85b3152e2a5454d8a0b142e33cc51c8e211c36179c449889715a213540b584e90f7e2622795c855109e164c3d18f2aa163448c84bc06305060142783c88310fa1b620a8c1511de6023a564c3a7150306bc0d8837492fb08fc6d944799d861ada15bc865056e2a0495d8b9908f22e7c4308ba310c62e6c3d4897d0b1e201487a869d172e3c8c4328a81056e163c23c8b9f100a43d434e8b97118a1f6c4308ba310c62e6c3d486e715162a0c52d8ac91cdf0a4c3cc497d90ca2e5415b8a8108f22e7c46d88c903624b1c0318865056e2a0495d8b990bea25f43368479173e236c4308ba310c62e6c2c585811cde1dec42682cf0fb201d42b0850f0a2618440288b6106622e4c0e290d11b952a064328479173e4a9c15bc86510c22e8c4318b9b0f522e947838b95056e2e6432586790bea24fc94b87db09c62a0215bc865174a2e5423c8b9f0ef63c1c4308ba310c62e6c47985af0c164ae415b888d0db21b843ed817f212e2e5c858819f075a077a8d7ce891b0a49ea858c6350c62146c31b8c7718e6372a84bc6410d0624fa80fc23d05193c1e4328ba510ca407c3f78b9d1e0e11e45cf87630e6e25f44308ba310c62e6c3d492bb17324aac449501f92fa19b443288611746218c49f8b9a9e0f25f4336886510c22e8c4318b9b0fb624fa75ac9c915d32a5445e4ac990ca16d44be866d10c22e8c4318b9b0f521b9c5978ab715ee407a4bec86510c22e8c32592ce927f397c6e5447990ca205c23c893f0b1e25f44088095172a46bc352497d88f224fc2c7866d0fb621944308ba3165e2adc4318b9b15ee231495d8b990c9625f46e5880915162a0c87a8a5b134e1a740d58c7b172a2e5c14985b31b7a0fb45c8493f88f21f6c40b886510c22e8c4318b9b0f521b9c49f8ac911ba232c75a8dcb15122a2c75c8e3b1d1e182c574858d0b06201c5ce87431a524a3c930882704a2133c9188b7895d32ba49214eb5860621944308ba30c6e19048588b970b1218c40d490f4959321944308ba3174a11e440b880b127e1f6c5978ab710c62e6c57b860b172a16cc75a84e30b1a13c440882d905fa0c0c56486370ca61954858851b0a6631dc960855114b622dc45a86d91516066c34588f71bd630b49488b929593018c43285b310c22e8c49f84790fb6218c5cd87a90dce2cbc57b8dcb25362a245458a83142e296c65d8c7718f622dc45a8ac90a3607d41e686830d162e445cb8c2d07ca0fb4316899d02ee1964783829e9d6b219423c8817101624fc3058b950b661da44308ba310c62e6c373873d060220442c485832162143c28b84cf24c23afc3a885f916f2013c5b0493f90c621945cd886117462e643258dcb150632ec49f8ba51c1a2e5249fc86510c22e8c5cc88631736192c6e58a8d1512282c23c897d1012201c87a8187172a3ad484b92b081a3192c6e58a8b14b631ec63b8a83134e3a3c5448eb9151a1ea437392611bde1c1c412882709a607ac157859705b63e1c616899d139a41e44858c810a52050406890f108021ac449f497d90ca21845d18863173611e43ed864b1b962a2c7478a891c763ae437387a9173a49cc3a18d2909c64a3c9308825104e080411684cf0b260c1c1288b790f020a24443850e88f3205c431886517361b9c4308ba308f22e743558743174a25f446388dd11be21fc5cc8b930c962e546e592610b6617d495784cf24dd25f623c886510c22e8c4318b9b173a1d0c40b8d6b0f521b9c55b8af725762e64952864b1b96498494d8a891516133c2698eb91c763a3c52d8d29251e1c9c4138c7718f608040f682af045a138c128851b052607fc2668213145e25f40578906a5772194964447990ca11e495d8ba488f311e443288611746218c5cd87a90ed2) (ReplayFast.packedGroup 6 0x32646b28e08a7eb30447c28872a7e74fc445b53ef9fb64fbc4398e2ca7e31fbc5fb53e591c21b626facdf50ef637d43b88df50042133c3a084e1086a01cc3b2877f27c94fbe45b8a971d721c249f6c87317f54fae34d862ca7cb10f4319862d07c619b4348869b182a4fac0ff822b10d24f9c9f28873181d4fae11693e71d3a4fa64398c02a7cf21cc60853e591722a5c75c93e390e638245fd53e1866623fc42953df98222e3c5ff902f17494f766098bd90cf22fca9e1d3c317a14f6e5f6867917a54ef66068bd50cf22fba6facdf50eea4ef29eccc0d1d3a30029decdf508d20084267874109c210d4039855909fa1da43c093bd27a14f5e6058c1317b22ff45f987a50e0a35947064fdb8dce3f6a9dec6910c660f8c9de8865045540968128bf4a77b19b421e81ff045a114c43082b7277a4f066098e9d18094ef69db93c1152a4ef49eacd7127a74f4c5ed4df58e2237d292fd25f18114f4e7638bf4a4bf497c5f853d1901616429e7cbd70cf22fc29e6cb8917f230248178b9ea79730645fd4f8597ea3e1460853c995323a3c3ef8826a78f35943824df588d210d427e8df4a78719e45f54df58c5a18cc348858f07c60f7c6fa93c3115e114c48153c38f064f0c10c886ca78b192c5f553c3847607fa9e0cc0d169e30045fc8ad717aa2fbc4c488b89beb37d40fc873ea77f302c6098c0f22122ff29deca07141a32ec62d88b91da137a65eb8bd11bd22f529dcd3b9277717d42fc8b6aa7732f3c3018b66a76f2c8467993b5986a224c3258bbea7671c4427053b186fa0dda036c06d14454ebe0d681a707d94eb63a787a50dce420a9d5c07100e610e2135c20f06fe09aa9d4c8f925214e9e2fb8bdaa74b08841d7836aa74708c43f98728a6c300649b053a18ab2157c3714d798dda35e29cfc325273b116c258513b98a210ac330865b14f2114c0a984ab095e0e940f0508ba276422a2a8c4d90a261544266501f8432407a6cbc5af1b2d4e6e2d786dea73316ec33785fb0bcd4e5e1a28a6ea72b08f49b45393843a0daa228c9d308a14e463b087389f1304f47c4538f886a144a9c6c8e311914e2e3d28bd0a71303ec1df538788e21a644685287a50e2eea9c2cffd0f4a441a163c1ab07da3d5c16382a6a7070ff4647896107ad4e064d387870c3945964029164a6ff08fc1bd537d88de11c400d537b87524dc29bcc76d25f14dde34b9182a6eb0c9414352f9900e4be29b9c58b11a14dc6238936f81fa0de2741c0d9174e3a0c5e4536d880e12229b5d0b90e794da63b0873ca6cf114c1f3536584860e8c3b3913124954d8e17a8852a6c3005c00d8a3aa6bf1e948838706a6bb1174046839b08b64d6e6578376a6b3215442682cf06654d5e4c0892ea6ab1f1442853538ffa238c46653519cde0f92920d241151d4d3e1ce8ef6a69b0c5c781534b82fa077a9a4c01b002e0064539534785860a9a295c52b0b2215642664427884e07829a2c755170d0cde147828d05960cda9a1c39d232d4d066798f22a67f1ce41258b2ca67b092c2378372a677201c4048caea67324144635337a632168c2c884350a211b5e097812902e6078c36b88c6a66b2e944358bfea44711a44684d439a861ae2862c5b315d9401e17983349d031fdc8624483874a259a23fced91192200c65744778bf6192c23f889708ee467223dc47b1a9111de33c847709063a046a4447f8c9619e45418a8d197628e48ce8d4908fe1ada41fd10b17a11096423883f05ad0ae6213842500e905a620389db15122a5c8e18489186a370c15c922302d2401a8e3c40713b62a242448dc3036a471a69ac4871a6a0d6a999c3ad07560142857c6e3215e1b62998c2431b254cbe23792d49d3b1fbc74e8dfaa65b2a843728d02a6571ecc4495329952e2a5452b896f07921e62993c78b0c394c960d781b11de54c8e2378018a6431db4898531f9012232298ec46500314c6e20b841500e94c663af8b2ca62f108c2108074a62b147c627531388d23794468837b07522c42988c6e71bd61ea473e530f88a60dca986cb7f071a2eea985c2a307c94c2646488cb05fa163c00b5307a60e2e143a68bf6a60f1d143a98b86a60b2ff43a98b8c8b872fc431c8be480c7018c2e1523980c648e2008c06300211f3603187cc8033018c00c401780c6005a00dc06300351f1603187c49dd3018c7744ee580c63b926d6c0631b59342e0318d0a9b5f018c6d74cd380c6334a628c06318a131f60318c7c80a3018c0284c6f80c631ba03ac06300e9104615f8410a6074c045fe886117f54c064338863181d4bfe15b8ba125fb21ac5fd52fb8eca1ffc97cc4f30e754bde031808b002e006c00c80470e7502763fe809d0e6e13cc04652f58dca1d1438252f38706309a932c6e724c94bc61688228819b0e0406650d580c6006c86a4ed380c61a6c34e8ed2a5df242c626833f1a754bb646490b906f5106e031841aa5d7192c6e552e9837a19ec86852e780c61da4289850f0c220142972c43d11a12b56031807518a214bc316482f905e2b5286dc0630036436a898c06306ee1cf48988738a5c717cc60f881710de2f0c43b838310e64b8660e92df90d6306a77fceff10494b760bc92889eaf06c47ab52db917638f494752d980c6006400b801b1435004e1dc88f500254b5e01082a6a5ab20244685289834e4a22969c7a7173d)) (q (ReplayFast.packedGroup 6 0x1b949305473975e34145e0536386064d8aa38cafd00fe51be4398bb4a8db3b4c00d8019002e2c32a24cbf30bf62f62a14d31d28dd506604b81a91d9e18d2871cbfb181e49846044a4385fe133c21a85071b52007ca368a430c6a2184a3881b10cda196c6289419003611cc2c786cd10d2438a366c32f0d99506632d81b101321a929feca45199e21cc7108bd694870bfc6d48507086a18dc21e84cf0e8251cca3c81b11486006ca2386910ef61da4a24931d27e5290e3368637087a1d0481b877b0f021da49fe8fdb28ee302ca208a43180943a65c3942917ed40de336843d0e8243a45fe8c13181e4efc37387650efe30145c68e9d206e094ca0c50e985ea0c0c04c81b10cda18dc21e87410d4a1b0c429931d112643a4a25547985fe10d46d4801f28da18d2a3bd31d087a4fce7ed93f2a8eb2f648858c0ea7e7224c5448a831d7232eca1b870527e551ce00f946d0c6a51c634d937ca8df28fc6798893288151b60bc81a902ad50765fd8c11181e507460142ff8e220bfaa35c4df00e951a671e8c98a823317ca08862c8b0f005c2c39256a8cf2ed46078c0920322e82a32c33d2705516e5dc945b1825518e60a869128c317dc9a4545f9022271aa13cbb51822509c5c5545d976e304c5c682611745516e6069019174951667c98874a8af2ed45d0833d07ad51565d48269172951463d38bb2a89f1e9c6064c59867a31627dfcbb517ae300c5d0833d0b661bb47df8c98a89b2f2c5ed8ba5182250b61c1919c961b2c3443954119d9e13240495299a5322e429dbcbaf17522ed45d68bb30cf2442258ec07f16394eb60638100a0172a2c439927b178d37d6203900a963b2ebc5da8c2317650bfe21a82ff276e50b443e82ff086a4edc9d68df5099e1d0458e84530c5a50b4461866d2822240c348944d28952c7617f8435276e18b4a1688c310d237d442388ed163a18cc1f183df029a13643bf8075044e0b5a58ec4350c66055458e542da85a22ba9dbd3ad05fe37d4a2793b6a7f7005c01153b788d24fec9fc866d086a504421e84cf0e82114ca28801b0d22219415b9449276e50bca29ca951171514621a87690f0247be3198155110a010c8f7519b94da28ec8cd8a22a89f37d417f93ad0ef64fee2348435282210f4267874108a64fec316866d288e4d84a26c01b002e435451191090045504e0218a51008a288c011837706fa308a9fdc4cf0e824fe43369447002e2cd486a877f206e0e3486d53f9886a18b29d6c46505fd40dea09887527f10bfe21a94110a0e133c17f9451289e11cc9fd8af10a1240dc316866d0b1e514c434886121c710f43a090e30eda5132871c43d21c601fc42c885b175e2ed49d68bb2a8a723bc3668491115d513e21a9411289d514621a9411087a133c3a0945127f62bc43168691288e1dec3b4878128922194a065451886a513e9f5863315e3006c00b8af109c151265fe86e727ad511e336869127ea305445c8a9519e621cc5fd8c0f25d62fc281bc8f1115e124c37146cd91de214a17fc6cd10c2025421a86330d9a18b481b866d05ea0bfc18180990a0e10f42678741288e5124a26cfdb21c7512c45c8a971d7237a48858bfb21c63022a25cbdb22163042a24c4fd0e7d511e42988ed0d4940de04a846111862ca64578869086205dc59484e08d9b10d4319862d0d9a116c81b54178b663a1aa05c0c5281540de21a862d08de19b417a82ff060610f42678741282e1da43c08fdb27fa22e454b8a951d7233cca209037056d505e28585090a0e13f421e84cf0e7e1e0ca0b886ca88b1c148418c5b27fe2a2c93d525f982a303c5eb85b324bd1b3604a850b0a120bd417f83030a0e133c42987650ef6116c3a0843d11864fdc47f86cd10ea0df41bb9443818e0404a058132a8832ff48718c0aa87f2c8444a543d98262f2c7ba9437185249eaa0ec6ab1811505e3a0839d050e0804a0e9416a87739245f95439a2162f62a1bced1182550d60388073086d50ce5e08407173550be5ff8ba5181a2f2c7688c29186d507e18b8bc0a7fb116ca0f531d964250bc5fe4df59bea4ff498e8715286600640a981b11d9e18baa19c2ff28630a940ff542b88d611b400c531da7fa37d421a942b03624c72a17c7a5181550b61ef8632a84350845ff542b8c5e054c98e542998023f145e154178e824fdca0a88730efe305447e86d8a82b4fdca0b9421282a50965bf9283177550865c7928317954ff66fa94210e2a3b3c9fe5423917222dc9de87e527b54ff69fe94250362508aa13c26117415096317814b2847006404682fb03fd508601084e1086a01c49fe541f971e304c5ff8c0717722f2c60683170fba0fdc733541d9fb64fdca0c9416a83723e442954198cda1c244398a3d197622e49d353f7a7ee3042a0bcbd117fe50569f785f727ed504e51e8cbb117221d460853fda7fa50460d881a90c5d4ff600e93fca64711c4991540f800a2dec8178baea8135024a06c07f17722ebc5d886ab1765502e0ba8156a81301fc5db540780fe2ed26b9c33d1ae540de5908c8f16f640dc5d74df58e2237d2a02cc0317162f1c60783170fba0c720bdc12f026205ec073540397662f145cf8bef1ee62dc2a00c5b317a94ce622f9338a7ff16cc5d44df59bea025c21a801d0042138403893fd82ae18ca9fdc4350c654fe65fd8e09181d4fde5fd8c03181e) (ReplayFast.packedGroup 6 0x31c021547da84e442ca475405a80a2ed4a3e8c0ea9c32edc3258baca9bf2ec42218bc2a91b06bca4654dda79e3042a46c1a70c5d3fbe7f78e89291a2eb2142d21b050a12baa6dc32105ad536602180450049535e5d68679175153565d283831795417682e8bc4a9a72cd496c8dc526c153461668438a99f2f245df92131775533631886330d363b3aa65c193028953265f68bef177e4bcc5cc54c7979e2e645428b6aa8ff51fc5eb85f916e553165d492071ce9507e34e82ff23e94fe62038ba6927305dc49c52078c962f3a7bfd35704252baea0f8b84893f271c7bf8aea867736a419d80971d9e0b02061c0c300850cee6d4849f05fe4fe419d86911d9e18cc90394a9a1da1e0a903c4e115e201c494494a8867736a49fc866d093e0bfc3a0833b0f06138421a80710c664a2458e908b982a3f6ca25836f116a2a5c71d920727d12c7634d90ec86770cec8458da9093e0bfc270843500e21db4319928910d20dd41be8b1c8677422c6d493f9093e0bfc34d8ecf0c6613f42708af100e61db4915880906763dfc15494c384960c1273dc64b17d901b600b806c81072ffc0418e7a80db463c59e801900da4d82a60c017231e2cf400c8a2300461ecc97a4217842e07faa5ecbb31cea2e7aa53cbfb181e300ca3b8c08a76f1ecc647508b893e0bfc6d494bd294e422c34a86911d9e18cc876d3ad21d9422e84594a70cda4edaa5fcc29191d4ede6d484cf0e82138421a886d00e218cc94493b6a11736a43a094b121161a74349946d275b08fc1b9837b07524eb2a5ec49f09fa1e0c17f8741297a133c270843510da01c4316863305824a2433693b70d2252a4a3753b7a8964efc98e8c15276e20dc966864b19ca2efaa5ed4b10d2651b4a5dc809210d52c646894b10c5952e626784350c5a1a4ca5954b78d562f12a5acc8f173152ce60a887324bd52c62c48ecea86f075490e543580fe2ed49f0cb7b1ff62e429c4c3fd07b547861bd83732712010a7f7cbcb1776382c5df4d158c5a4f843194b2986ea0dcc0218245195d127e17f8d151b524fe4284850709c210d40388633251206ac7f788ed0dc622bc594849f06e93fbe6d493f90eca3fbc3bf82ff1b5210d431984e100e23cbc00e81ab25121a9404c91e0a7c306aca054d159fde0bfc3a094a727c2141c3b2877f099e1a5434894370cda50d45fd8c0f180638243f78d14a86b36a434a86911d9e1384a1a8632a95b077490e543580e601c47979289281651bc00e8225286a23e41948853217252b41bc5435a86a52be43a837d06d63e4aa56c37d10e950de9b0943718b62a2c6098c1117fe4f7ca108deb073623e41948f12a9572004194941aa953092c1bd53e1a94e3fbc17f87410a0e1d943bf93e0a81f4a2431953e19b52138421a863300e201cc79792890356007435280990b1e09349f083790736503c9fa4e059c0a3822032cbff18260194a1b54718a12141c36c540fa8e201fca078bb4a94f36a49fc54a5975e110c5e054a3a51209faa50cbb708862f22a4fcbb5178e110c9fb549b841e2e8aa4bc32910a551b634d869d28d951be00b8156a8331a4c47093379b521b627f7c2ff23ea1a7434d8fef23be201485c900a9fdf0bfc8fa869d0d363fbc8b290ed8116402e657837a9fdf1d042678da9086a18b43498a43948650ec6074a43982a50543d48e0918b6402ca3744259b9651ca17fd49709b60bfa1b7c7df1fdd0bfe52194972832131c264802106de0bfc2af85070ef61e043b48425101643b403788610cd6119400d91c18d221642876c075029a06143864425804211ac22c8425067218d40bc83e307be01d416b8865044d0dbea4b84db06dd1c3623291c086df0bfc1b78637099e1d04386865b1a43305441bd3fd1bd24fb488590ed18111c36521949728320bfc2af850b0a12141c1b784c7099218dc21e84cf0e824c7441b90a50cba01d4a4d870d1fb64fcca148c051816304c54a8d208e1b1d04a4d863507be0f8c3b6870ca1c72fec37390e28e1b4c7421e846508a6006c19c933705ae1f6c100870d17f630445c58c091cd22f1a386d421116e2a5c75c870d107d526e31a83df07c61d04235801b0b221f6c40387831fb621b410e82d7060e511e98e9293282b2f448858bfaa5271c1462d8a3f1516299c4138dcb181540de98e93fd0e0a4fb241bd037084b11ac34d801a86df20dc52182ff18a21084330865b0efe1d9428585090a0e525c26384c9004250641b784550d9a006c434858f044e18d41f1842486df008400f846703c621a4073836f077e4a4a41bc2ff0abe1d9452194970992131c283949b0efe10f42678741288e429431a865d02a60f8c1ef8075084a08042299414884b109416b9363106e52762c8801aa88f290ca4b84c9098e141ca4d82ff099e40de0d8843d0e82511c81b801aa93711ac236801b0d36200c2c84e7b97fe303473d8c12a9331b9c5e8541983625062a4bc2ff292b1c446d45493981e52465c58c0318122f1c5d087a70fba47a2a47d45517b552367058ba8a9172ed473a8ba0a9132e3c5d280f716ed521e03f8bb8a90b2fd45d28bcb143a2ddaa41c65d00e95146a4194511125520e73a92a4a9032ed45eb8c03174216cc71086ed067a311a521c711148551fe30285f716cd51f61fb8bc6a5232394948547b835a06a4064808ea8f30ff41fb8b92a8ef))) (q (q (ReplayFast.packedGroup 6 0x2e72513c77b04891dde81a9257099e1d04517809314da289c3bd80230eee50fc3d38c291a45289e81a8a3b1639154e122833b06d20bfc4308a2728224c2c2a94a27899e40d492b82c1148a45d434d8a2724d60062513c741145e29b4531877b00461ddc51186e70c9649823bbc0230f4e02443a0875d0eee289c4078a210fba23248f49148948b40d4160866d099e1d043bd8b1d1e4e0f9415280190b16163c348873f0eea4c747ed93d71da2224c9e295031c1228f45228cbb199e4f5258ed03524ae466c3ae877723dd28ee3b1877d23dd091658e877f29620cec9ef9035058219b458e8a3b048a54d4388836905fe133c3a08efd276622bc1f28f270a72512c47788ed150e50c4a2c856715b62c6c5a98ba117162f1c5fd8c0327ce305474e820f04621014201915327dd3bf633684cf07de1064a25945917422e2c5fd8efd18054f9ea2c93e69c0b2ffc7028c12a9631c441b4886ca8db54dca2c8e05181d4f7e58e8a3b048a0ceca9a871106d20bfc3a0862d0aa61dfc28d82a307ca108420a93df28b22e846078bc717f6300c3f78c74963b28ec3888783048a0ceca9a836905fe1d0458e9035058251b4a5888af07ca3c9c53b94310d2236cc48154b186760bfc51d87112a6a2c7481a863307c21e0c140c23b06e60a040ff546d8cda133c9df8ed1287e0fbc1f282a50032506634894b29da32a245418eb919763fc47684b1d8aa60a8c3c1823b042d091658e833b299a054ca9a871106d20bfc3a085090a0e52c434d824522ca0062122d419299a0534a368805054a0f94a4b843b06460912a4bc80511c6525aa58c2ff29612c7619d94cd02a61c4451d82ff0f062c74a585539981e38145fd553586760bfc3a09411206a495c5288ae510e9154e31686310aa6053403a4ae580860114572541382a60fb251dc76514754f269e48d7094771d7c19d8369099e138421a84fd00e61db492b82c10c5a08ac3369413147654c42c78e16aa6350c41238018947729445118023221228eaa09c69b282650c4398849eaa5f0a8c0ff4e7d8f4e39f465c4f819196232434d8f81101d4f9e60a93e717162fec5d08c0329ba3bf610790b30fde48cc77e552984ea0c12a4dd49b1719549e0488093011e517aa87ca570f3154262038cb89f8b0a8c03a4b0d8f522f021b4d4950a1221941b44a719fb64c74538870518b628fc5458a671bd62e346028c0b2a1e2f22538cfdb263a2fdc5fe8bf9170a2f049e287dd062e50a4a844245848a0c121b4c869099e2c343b2952f0e222c343b284e100e60cec43482ff1982495c3a0952929720da420983e514e202441534a7188260f94a948f2703f650c4348862c86d31db43b284cf11fa54aca38869106d2288451180231f8a29c21b4c019048e0a94a18836907c92c3638887412a4e54c45869534aa6f2fec5c2900f178154d643484cf1fb6205c9fa8c1527da54cc015887327d22d4c6078bd717e2507e3f789891c152c36388833b19821d04267886924ae549ca988b0d1fb64faca0f9533040254b2a99d3ed182a1c2443993fd181e192c5f853ed982a4fb2a98d52710d2133ca97c74129652c365868a50aa4f1c442708073067621a428382ff1982133c3a095270efe4f94a978fdb040208940fd83e507de104ca0a952b0e1228f462d8cbb151618b433688b50fde37ac602552f86763304a9492570e8218b4348952d14a2442c539552d80320914a18552ba8423042a93c33b198254a4388886909fa141c92b87832a4a546c10c880b2382549aa94c1530d2a18baa93d431047201b2a92c6930c59548e2fb8bd2aa432a2471d869e9cd739ac65c551f8fba4d32a18d43100314f9634993e499831c4421a433b86762184660551d9a662f4aa46d48d02011a8e04c86a2aa370244049808f00d954663558baeaa2f09a45cd550baa2e54161258372a81f2e3c5d2950b17953306a828cc106761dec3c087692a32502419d950509c201c421a8da905fe546c1d3940eaa370ceca82850909c201c421a85071b520bfca8b940fa81e0dd2a8cc8650675545e4449515875a42ba660c33b2a2a1da4660551590c20ceaa89cbf7170e2f0c5508b9caa2330a4382550f8fba3bd2660c2ff067645d426787412a0a138403880730ef61e0466088df10ca232c46493ab0d3a462425584af07760782660d17519824a664328af995f22ebc94c8bad17622ea4372950c95f32be4a878bfd180a2e345ec8ba30dca083ca86c5b32a19543ea7b8a8914163b7c5e88bd328ee2f5257ccaf917dd54362fa8ec8998345d4a7088651981542e3d98e0e998339eca818af90c962ff45c68bc917461b941078cc115412be65f98beb17062e6457c8bbeaa0f3f6c98e8e7b2a06541c3258b8d1792510418b87dd147e54265338826aa0f2fcc5f58b83177e319c1fb83171ccd54163ba833aa40f481c5ec55039816192c5f74e7b9cf630128bac8dd22e90cee388833aaa03330c71052cba5963412a7fcd051b0a3a22a7ec7e51d1153ee8858ba8a9f321d41c694eea9ef225ca3c8b911b862e9a9fcd47927f22e42a7ac0fd195d53ce44987a7176634145e254f186fa04c2a77d10b16fd4f8603f93e0a0bb371482e88b4a3db2fb45d691ed177d53b61568ba0a9d353a445c54eb811632bc1bc54e98fde537aa73c875070653968858bbaa9c72ecc1348b9ea91f) (ReplayFast.packedGroup 6 0x50e4032889327e616441b78a89003621d4a238eb9063e1ddc23e870526362f0277ec2450e220b0485285090a0e18dc26787411dfa4ea4a3f947527fa4f8a77ec2450abe1c443bf843509c20b04852865d00ea18d40a980210a12141c27e82ff099e1d0481a841b07ca0b1457c8efd106a1b840ef839f06e540d6a3a94592a72403e5e3840717413e066e18b9a95f32be41264f5ba9f25392797c8e51b353c4e36984ae9dfb18d40a98efd1e263d6c00d4f138b4e470277ec84906465272422c803119a21142c84d238542527251dd31b07d10b061608861147534562d98c469477348c17f82c122ea345412286270abe18dc26787410cd601bc0bf818514e21e043b48a3b07ce4a62691c2c110c229c468a82c1048a19b431b84cf0e821da40328fdb1fe250a454a4d158ef60b02660cbf3175a4b2c5df4af18cda2bc45138c1095e319b44398e49274e2fac8848bee85830914160865b182a2bc431b84cf0e8229c441b4af985f2348a578c2450582196c62886270c6e0bfc60a84cf0e821d9488f887310d25202160c24515e20b0431b84cf0e82305426d947527da4ff47044af18cda091431b84cf0e821a4c5788a7121c601948858bd522122f42578c2450abe197403a86c50d821b0c16087150c6e0bfc26787410646214c3ed8a7115e21a4c34a866d28ea019445a8a9519e6109444b83ef1df92bc6122855f0cba01d431382ff223d29c626d82c08993446454442c1a92a091612284c915e22184160862c91070eb4a4642c19a2a0914578801f05fe133c3a082c1110645d4a66869d1e5e455c037817309b61e043b48a3b10ca2be4a8394e09477237c257918911912216a798cb92a05220e1608d15048a2bc444184db0f021da443294089107132400f85070a1218cc797817310fa1b8a38ac6910d2a006a160c883058209142648633029a345457882ff0e2a136c3c084cf0e8213643b4807514e20a841f783e48e2b1e0401088850e29137626e8021044e28ea441c24515e20bfc441887d110a33044234a3b89b23b42441c78100420e9c38ac3730ed209321d9c4130766211a160c24509920b04348801b05fe2bc48ba8633029a345438a84c905821a4400d91750c66053433684cf0e82136c283888310ca28ec789950b1fe13c4ea178c1294774c7454b8a951d7233cc5928bfd17f22e6ca848bc08e2b19b4267874111ee137438a876b07720c947898a3a8e2b1374336802110ca1c52423c3e505e212aa38ac2270ed213742678741147613641f7884689bb1c5426e8ed1a636211e42380749c0b0ca42574d158ef62bc612284c9044a18b219dc3312069089612284c70992007c17f833b044a18cc1608f2f22ae05cc457871110d23454702869b117e2bc484394a89c0b133c16086331a2a19b43a08e0512063b443b6944b27c2289a768c66d0a1614243a0878321160e8ca214e058cda1d0447886912896289ca54876d28b134563a088d511de23b43bf9459280d290e5da8fbf29da2e2a112c2450e82089452184db2971290e11286930d36141c12284c90582006c19d84cf0e82525c26d8a42850b0e348ce4225848a1324319833b003e3cbc0b98d15058219b417f84cf0e82136c7c0931d277e089447e85090a0e1b8ca0c801b050a1db476893b51be24d0c5cc4285aa56289c70286011706403c5df4225803e3cbc0b9806f22ae00843a08285044a51f41cd836a850b440c47d8284a2071a4400d8325206b0e8c2544f8185fe091419d84c909b618cc00f8f2f02e601bc16091571a2a008426787411f021d943bf9035044a52bca4f5035a87a2ee27c0c7411dfa486c3bf839b28693bf647c8691095e0ca400d4d65a9d222d219dc245099218cc0a6833b0e220b0426382ff1aca1a6c00d94bb22ca1e0c26c807508420c7c45788bf0eed359612284d9048a1324319814d06761c44160866d05fe133c3a0807508420f94150801b0d2230546b2944b1c0b21cc513cbfb18121e945134d658eca091426c8245099218cc0a6833b0e2221a433684cf0e8201d421088af11de1dfca25945918062fec5c58ba10fde083c45a8d6521bd0cee12287410676136ca5c8245099218cc0a6833b0d260b0434d801b0eca136c26787411fb654cc10084d900ea0a8419182d7083621b2691c2f305ad0cee12284c90c660534160833b09b21d0426784db2832006c17f8075054221b420d83e4944f2fec6049103164923fe8858bd4908f0a84a6d433b848a1324160863306761d940a68a2707c2136c42384d90835211e3a084cf07de211c41a82ff11fe330626c931a91ff54e447f94590d22006c58ec23f0609289e17f874128960f9414984db1fb6133c3a08a27181e300c5fd8e090f521fbc51e8c710f31289e1f284d90e8201d4150946310e51dde150952905ad0cee12284c90c660b040a682ff0676136403a841b07ca0a84161836900350cee12284c90c660b0426d814d05fe133c3a084d90efe01d419d8021044e1ddc00d82a106460b5a3bbc3690aa70b0c1f243698b02163c429433b87de4c6ca364245848a33043164245848a218419d8553206a0b041f7824506d20bfc3bb8a270d36006452287110ed221f47c082d10f0208aa522c8db1db1289e122855307de1da433684cf0e82289c3ba8a3b9fb638141b788b5152e2a5475c8cf3287e5102517cba51d3a)) (q (ReplayFast.packedGroup 6 0x4c4452c840b1d724ea21a3cc030fde2fec3728b5316364fdc64c84d5152e2a5471d896f14ae37ec9d18d59068e30b27f9c4451fe51fe63fc84e90e4d50661168372991b0e543df8c8ca82b119ca08c4651089501e616859d037a1ae29fec7bd191a3a5a9f9c3951852458286dc01721b54fbe2b58726a7db1adc35a91ff126e27fc2ce84d50a8e1c126b3cd671f8e22e29f1d0ad1f8d4f864ff859ca7533a5c6265279a21650928a9c2310ff64a3a690c07503b63482746c03f007a1cb2722c31124f137b62078e8c80cb1d042678e4500c90b161628dec9fe73a648a94e9789aa1ef4382425384a62ace3a083b28ae721a460245418ae6464a129d3a90e261d0430a87ef27c2094c5598b2b0a8222d454b8e3b16aa178c4348b8c8bc722d454a8a5719e62a5c75c893f24ca38246f58c770a920aec0b785711fe6464a2a0c8690cda1fbc5c6887322b2292c5aa85df16fd094e43a88690fde094c33685410bc62d5a129c7ef116a3a7454b82531d723a5a2a0c38d0fde3f6c30a93ed14962a545aa887319324f8c51e8c5b18e215029f6ca3f19e621cca1c8e090b9a372a2a0c5770bbe4f9c1728c6b0a8212f42758529139a27b29f3c577007e066c043893b13a627bc22684bf09d625b425e83cd0f414f8e6fd82531d2f4994a1c45e3a2b23a5a25fc5770bc612fc2754347939a26741a353e18e2620fe3a0883ea7bf23e49ebc1dd1b2d4f5620c88ae9bab37541af53d1880a12229dfc60d2767067c0b981dea7531d049558ffb29dd0d1e1a3800b0a521e5c3d087ad22393a5e5258a951bf621d464c822d06fa3a5a994c20f24c9456652b8cf31b96392c63b41219bf62d5411684e306e60dec1df812122b1147654a93290a394d369ae8374a6170e341c78b5ea52f4a5c31652998d2a18c294bc51b0f2d47b652d8a98a0633594744903123d94a4e32a865312554a3637b92fea4d70fdc9a6521b81f6010a389c86b0e2547be3778726a33715b42bb8a691c762d52389c7130ee21de43a0947ca2af0ff419e83d4a2930e1c1c88b60a2131a3445e4efb887a3bea881d31b26cd1c4e387871285030a0452850d5882a0b241f2508b8a66495a79dcf3b1b8516462c893eaa06f1a6c93750359006214a805c51b0f411c4e43387131822402c4358ba4a0171d0443a83870ef22e3a6c4cd89116d1c4e43587129eb727d44d04efd9c760bfa389c7790e253b4672587969cd718c4316814d0a5e01d2725c6371c0b146c3164a2f86fa0dca467c15518be447c1f386350f2206142aa866a8e271d043b887130cda3fc454a8a5719e6233c1b78a2f1806302460786ed19721e9c1f79350945f3fc454b8e3b10ea0df41b9822d27b228bc1c3869f170d1c4e3a08771119e1c4c6f4c1531857447c72548cf919e114ca4947138e2630aa690c7910a1930ae3b882450e8230ac6018c09181e52443d384531a423814725814d00ea37a4a18822d1e4e1a7c1f78e6a9bd3167c296862d1bd24f42702c4151e4e54ba690cd211c9605540a68a5100ea14bc31684cd1bd31e442718c1517e24a5c5eb4d2180e601bc88f8ed102aa29c44224c2b848a1d044678d211c96053403a8c2b2a5a167c2968de90ac930ae4678e4b1c0a30aa725c01107cd38160aa814d012201d4297862d1bd31e44691cc1510e530ae61582a71ad134863a0824500e601bc6908ed128b1143636f850d0db93486467911f02aa30ac15183e5082a5162615c24d201629c66198092919f114ca2c4845802e43523c8c6592905088e3c88222906b115470247778fde3a8a2c8c5310125142e298801a8a0f01cc946431f85a210ea17fcb5518050916032876904890b0600d81530c69091612282c10cb6019431b84cf0e8229c43b28d20858329c412280650c6e133c3a0876528ea438c98e889315123ae48858de880cb0b04430806485831c4412282c100ca196c31b82ff099e1d0418f8c1523ea20da1d9d10b17a50c7e1228065063e196c31b84cf0e8221a460a887329010c7e3888435048a157c27082c100ca18d4628850709fa0bfc210815307661e0c405859100360c7c3bb43b38e2210d4122855f09c20b04032863502a63144210865b0a0e13f431b82ff099e1d043bf83b310d20f94161913b182a4ff4a2c84dd98062e2c5fd8e4b17410ece41a8d2307c9019638882c105fe142c03291752149019603282450abe1c44285878109c2008400f85090a0e10d416082ff214a18d432e928902ae02540cf824d0dc222241bc4065848a157c388850b0f021dec2708507086a13f4160863705fe133c3a090a50c6a19740a980751016164400d82a100ca23dc1d984dc80cb202c98e8fdb00ca50a41b790e91496299c394822d060a0c1c949882717f1142e38882450abe138400f850b0a12141c21a82c10c6e133c3a090a50c6a197477e88452512055c0cf86e111c2529c439887529e251fa422c2ff048a157c38884e10582429427e8efd086a18d431b84cf0e82054c422931d1fb651d46159414908b211447088cf00353bf6122855f0e22138416090a50cba10d431a801f0a1614242838637099e3bf49448157033e1b843a08fdb1eb61e0c81b88fd1b3251fa7adc74100ca1dfc47c8f5b293d3bf6122855f0e22138416090a50cba01d421a86350a0e13f431b82ff099e1d040a98fdb1dfa50743c1931d1016) (ReplayFast.packedGroup 6 0x3a7469293c9152e0b7475c8a0b101a07a418c907d135526a65f887a50fca2d4c58d8adb0cda18b428d8eb114b2296c52b8eb9141638ec54c8a67190620341e588b7104a0824174907d16991f4e23a8c0316362b6c12786370cbe314466982ab0656036430189030cf21f4a481c7a51d3a34949e48a9705ba0c6475c8a0b135207a48098dc68fa71e9460187e50dca2d4c33e82810fa61c1c51e8c5b1976321463888b705fe0f2c17493e68fa716dc60187e516362b6c100820905ae41e414989ed18f613ac77e8a5885031e9460187e50dca2d4c58d8adb199a175c2698a071976321453788b705fe0f2c19f834115690336a5787410e2604843c1824f107e0194604949317420914a4e8bf10f4a300c3f286e516e62d4c58d8903178e0e040cc88af07de1f4c316851b1d6229641408eb9137244145da8705019a34223e9c3810cda2bc46928a97152a26e48828e19019a19345624281884610843188c5f15aa0f841ef8280833307141c087e516a62c6c31b80d90c0638644ad8a351496299c54a8cb1022a1adc1e5882720ce066402682dd0fa538663018381147e330c6978e191906371c8468ac510ba410aa4ec7a518061f943728b1b15b6196ca4e88f1115e334c20c85a90aca2ed428d833d1d62296452d8a571d7225bc8298a9914ce320c2dc8b05116a22dc412820912162d32a4ecbc716e6036432d86a90f4a300c3728b5316362b6c447861518ab2f5ca3f85b329623334269949d0b663a749e48c9d05ba0cfc1a08c54a93b10142d9838118061f945a98adb0cda1a34316851b1d62296452f8a0b137238ec759892122fe033417f949d079552fe3728c83158a1c12684cd09158952ee2d98fdca963036437285b3199a13543f294b1142a292c53392590796209c16e831512561fe449b54b1870203646618d2f2242368432b54af80ca524c3a094b1295d52e64e68b4ca9630194a3f8dfea95f2e7471b8b6ea94f1814a5354a9973a0a5c5b754a79c922daaa4fc29716e152761749004a79f2e7c93bcb7120de2fba143cb9107122d8a032c83f0e2604843c18741009e01941db88a5279e300c60494dd050d228e62888a3065612aa143c7a51fe23a749e48a97045a0c1c75c9277050d3f767f08fdca79f04843898783107e01944529374a3f3055404948a5876e013c32d88f103ba18346cc850d0d221a549cf8cae80cb524c38981210e8247e458d8b53180630245d08bc70f4a22945f880650be64f3c5eb8a271fe216cc54b8a9b193a3ae451c834119064aae8e48ac480cb229409091f918121e94601836f0e261e0c027806529ba3492452c12123f230243d28bc718060dbc3898783009e524c41f87410cb618340328e891a4a32645da866d087a0ea495583e5262e16a4a3e88a5048a1594a258510a5570a4c53a8a7718f60a1c52c822d1c7637ea032c74100c947e6a49874123f21d0409094932556539c5cf4065952e2a6475c8e3b1d1e0192955d4930e82325695592f329c9019641285930e821b943f28065192952565e183831739524e434883e9c0b3814758544b8a5a14bc27b483f82421c4ca0e883f289552465f685fb17a54dd63a08d2295672fcc3038b74945b1aac5f7483f945a1c4c090883f283928b60908713283a2acc09094910e2650743a09438847308e49ba465780c228b432b549182421aac389941d0e8223faa46cc0117ee4abc5f651f9973a47e45e1548387062d82a40cc0b179253f45db547d8cb216a436c547597aa1aac5ec546d8e8221d2a31c38710f14e5e8099397120d04860908c1128971d048858bdaa34b24ac6268937140206f48d254478cda076c5eb84af0b6610f475a50418362410217dc2fb07cd510e19e8a6ea883146c317543d85420f92a1acc711479415e00d9056a8634c6c22a84ae82431dfc090542f87e20e0c243542997520cf45ca5411975a0cf45cc5407814a028435e53f7972237145c953e386aa1762835d06b27c54ea619883af11f20ae425551dd901a30a4524506b8f7e41aa69fc8f919b9298e5d68e751731290e1db81dd09650d1e5d88d051785094e3258a6282431c4c1298c0317f62e2c09087a3068e1fbc52188b5152e3ae472684dc94870d1c09087cb18a2342c129866d14860534318412184a60d1c0908a4390d2290a26ec869174104861298c030fde0d1c1228b8b0e261d0469f8e9d116a08c41178a9715363ae44dc8e3b14720bfc8ee8bfb1bde2e2c6018b5316362b6c40b8bc702422fc44348ba109ba083c859880d09a630546ead1c9275224ac2e98dd4a753472435a8c4d0ad6178e5009406824316bc43485e30d2a1a44a0881209a7f0d1c69f91dd91de1064457913b98a20cbc89d4d3f8cda094c1a394dd0bc7196c47685af0dbe22bc36c817d0c1a18c40a981de868f094c3898bfb0e821854607834718061fbc5a98adb0bc622d471e82fe868f1c4c5fd8c0f0f522e2c6018741068e2f1c8ee8bb51a7e2e84a5f8e4c9a7f19b460187ef073645645258a951bf634fc64c51dd8cda300c5c587ef0dca0f048ac8c0316a62c6c5258a9505fe4e8c64c857723b90d1e3898bfb181e1ea460187ef235e2ed41a38e4d185230d21a3c7130e8218541e08bd718062fec3f78c0f27e61b945a98b1b15b61a2c34685b3068e1114616899d27520a7c6ac81f51f62292a9d4c7a90f32)))) (q (q (q (ReplayFast.packedGroup 6 0x269462c84dc930b0bfc30a874104ba30245da8783049e2f1c09b80cd1142231a109cc7114c904de5fd87a518061f743728b5316362b6c607927b07ee399c5448a8b2a7239f49ba83151d723a3c52d829d1a5220942128543097215a48c989fb130a018448b800f0426110409b834127055276230846310894a76325929c9b97469c9c38dcb11a1524e8238bd6a6eb0c3c3f48e6685ff097406682ff24864dd27b7cc0128023dbc5cf548d970e1bb45bf8b790b66510a921d1830cb6235c31685892486232a286c5690536143418c546f978a4fd64e78bc0a7d72f4c3ee8bd4a7cf11bc468533988e22342702cb9b0dca2e7217fc2ff26ea3814066874110d63cbca2c5297873e0402918c58d0b121334049522d843607fa870c8e524593dbe37694429da31bbc26b4e13818e384c31a85550c6138163bc82fe988353145ca48ad8dde1bc4485900521c2179a212c6ed1edd0bfe3a09439019a097417f87830e821094456887311fe1f6c70288cb15122a2c181937d264611c475c8e8f002e4514a608c41104938ae76888929c0b366c465830326fa11c470248ad8e82160c2c687d1048a38aa212c0cd05fe231a1d9c8cb060622b217fc74128720bfc212825d0e824c744398741019a09743c188e51fb60ecc91888d1101e23fc9a18c94a4631d0443a837d0be60334472825d11fe53eca72947f0fba49ec027923115161b5452d9296a65753ac07e827ea4634694098846f195d46960d181ad0261381696c8b35228a49ea17fc741287609743e882451fb61e0c3a091a5291a1f6c98e91e705fe296454488930c6e540c70293c485ff38ec393887305fe138c2f99230a28b005c00c9145144549e66008bf71cf64caa8d2c0cd234a2342913c46108c6463a909c32b09511096066825d2426168c47287d1048a1e0c3a09439084a18b42c28e2b90e617cc918947e884b18dc3678425151238ec43988ff076651fc729804f1c55484e12e8783019a469446885890c6a4fac0bc94a2a34f4ce446851a591824ce28cac5630c593f265ec9121174509763b8825c9f7b3bf44644af19cf60d1a4d6c19f02e651ba15dc5550c69097606689ad04ba0aec5788ed31c3311ac8b24af191aa232c235846d1c310aee4d680cd04ba2bc4769846b05b21a4c3368c0f18062fec3728b530e82185415d8a35142a1ea45f88bd70dca2d4c56d8741182a16cc32592eb209a179c35b929b151202e40c58eb90efe4014932820517152bc60668af104b90aee51f8cf314ae0aea12ec9ad019a09747de91f522ca3b4a7dec9ad019a097446a8efc84bb26b4066825d1f7a47d467e8ed29f7b097422f80cc84bb26b4066825d0d26238477e91f484bb26b46018bfb019a1d0460786e5176a2f1c1fb8bf10c96225c5448eb91d2e2a3451c8e3b142e282c5418b1b15b6205c12e8bd7182a484c2d98e1b09a629bc65180b50686242c500859d23ea19b435a425d8e82303c3728bb5178e0fdc5f8864b112e2a2475c8e97151e24845468a391c762d4c58d8adb102e10f43bf8b8b072a11c42378c15108a159c9d19265234a070c12e4f81900a232277ec47108de386681b88449b9711bc42249ad819a26b49ba88e30d26366a684c8e31b3533f64718805244d31562fb8bd888ff11a423f92ec9833006400d8a2295e311a48fa42bb9b9638246f587a924ca00b42a483ef02de0aec1f2892b052627cc3cc91950f3d2b5633d91c8956b3e045e04a27a33a2f424fac46f22c926b63a0877f29f249e45e049a9900a240e23788c8915b11c48c748a5884a53849e287a924f64bac5df48a383b61b7a41fd47911291f4e0a28cfd06351c4e231869d119917965ec9207177634145d442ffa94e21ca140cbbf1a0a2eb2066c0650e8203349fa4199949e3a3c3f4928f05ba209a090cfc9209904460698ac4819b1c4c0328121182220fc3c18741019a22944348b771c6e2e92066c065180e04846068c11107e2f2c43492f3174901963a0871300ca2fec0908783107e033460c8872819b2fdc5fc8741019a2db44348e37173503364528bc110d24bcc5cd4065907e1c4c0908783049e1d04a498065295e300c6048ba116e603340888199050211d455a42818e821c4c0908783107e52bc6049493174201945b980cd02220664601824f178e2fc40e283810f4a2d4c58d8adb01b2180c4d48d2527922a5c54a831512ba386408a9023234d06665f887a518061f9458d8adb049e18dc628819905562f1c06c8603120619f433c82810b6e16e42f28a971d7238ec64182ff04123ef427545e5915a22dc21e83a31145044609094af18121e9460187e529262e843898783049e1d0430a87d308ea04445138e9d1a4a4f2426a8a97152a2a6416e8eb914ae3a3c4068eb1104a0c642b4850da32627d44d64111907e1f4c4788065295e2dcca498ba101b2196c0908c090f4a300c3f286e516361d0430a866d233614340da8bd728fe16cc66684d5022229645348a971d6231ec4138825116e464c16d94b88223300c3728eb912ba38ec4b78c8305fe0d342f281108fa70194a578b7329262e8406c883f0cb61aa4090871318121e9460186e516a62c6c56d888f0f06093c3a0861518aa2f1a066c121295e30240328b7329262e84601883f0e261e0c1278741048a52745f880cd08ea1f4c55acbf10f4a2d4c58d8adb1352) (ReplayFast.packedGroup 6 0x18440ba8bb726062f647e4833d1a2905d678882b702ea2ee45ff8bdb20c22ddc19e86e5188e44820bac135102e05d455d8b331752507c5d74175856e23d4a66833d07fa39d41988a83096232a421e83d681cb0bdc40a40c5818a05d40724281a91623d431b861529e2212c5f98b0b16862fac5d68bf5177e330414086e507ee110ca7f857b15122a0c3fd8ca929f22194a0854f987ae25bc0ca85b3128153c631b94b88b970cf4a7b947925362a2475c89b90e16172c1b050cb8e8e4992425d48b11ea141c31b8817026e21fc4328881056e4294a74884b219553a655d8b3317522ee45db93ff175e2e9c2fa8679131253dc45a8d4915121fec2238a0b142e3acc84694dba00a179a425c07f009e44cc28a85a5109613dc14894c1804208a2865d0cb0dca53046098bcb16ee2e9419e8de0a983530419e94e8a9832e545d194c11725522ea45863729b652e2a73cd5b23d544de6098bc9294244daa6dc2b710ca18dca6d94e717e62fac5e7941114c61b94a76c5b32279539ea768ba917722e9c33c8f3329cd53b619e8f3321961b94a74d03f17b24f745e4914d16e940fea7b8a8912de16cc81f8bbaa9cf45345b1548b826e0e9c432948b0662412ca6dc817299a2aec5998ba917722edc5d7941f17595336432807ea98319e496554b99762301460393db25962f0aa45d48b297219aaa45c563291552e60c2817f0965522e2ad8856a82f2ea45e78bbb1ee62d9aa05cbd1172a2eec9c28b7ea5bb1e945cd521797362de477a8b92a1972f045d78b9b17fe2fac5b684431ee5412e03f8bb09edf09a45ff4e29988e17523b7cd3316fd04de09b8861026e1dd409b87810ede4b746008bf71762502c5ce833d170e505c5e94e0f887a38a23b7c1370eea1dba4d6ccaf002e05ea3b7c9ad026e502c96e94050ede45d446e843d118e1e047b78bb717fa2e345d18bc9263a383a7b7c7db0e8237d45fc8baf170a2f04590926a9beb34843d98f6f16f62e9c6fa8b909edf29fc2d994790f661b9441f8f0315123ae471d896f1a521ca419e825116f134863728bb328022e245cf8bc515ab0cf490b476f8e821e043b78bb7163e2d5c6058bfd171a2fcc5ec8ba329362f2437285f50b660cf4550837f062e0fc44dd89b51a5e34d44ca8a4f1af62764220843f04da328c54990ca8edf1e043b78acf161e2fe45a38baf170a2e6c5f58bd1278a2f04a399479067a17d42d9837f15122a3c4b78d4f142e248406988ad9f6e412c21f88ac8edf1e043a08d210f661dbca708b7b174e2e4488c8a8915991dbe3d986e50f021d0441f8a8915162a3475c8a390ede34a43828e9709a629fc0cc8ad494ff2e5419e8a7e95ab38ec3728e8d142e16cc4b79411068a0cf41a185f516f22e4c597890b19461c5c56a8c2c9a432ecc5c49503173e2f14107837f006126b609b8781026e4b74a05940f291626b431b82b711ee182ca3e8d2105561d047b79028935b0e9c47b860b28fa34840378f070dba18c42d189ad2512116c1ba5029976e2b7c58f8b5718162ff45c68c1317b2526ca57833d0dca16cc7f0885f14de292c54a89bf147a454c3fc83fb18923f1c49588bd0d1a24da7b7c137056e4b74a05941907fa40a498e8f6f29632a0c44d5029867a40a45c2826117fd40a637286ab0f662e3c83090291c99503ea5c945d283252c4a078bfea973538c60654b18d56545aa57cc0b0fca304aa53cbf90fca2ffaa51d4a11ee53f267e48b749a2b1b9468a548ba8164b74a04544180324fea77fceff112550669f88bb8a817219409b4c19802e3062a02c8df1b354fc6a8c8bb29247248c70652dd8ef604da8acc1f90089438e2d98b7ea18f4d745944c458fde3fba548c7ef17b51e0e6558ba48e274fc45ff450d88e22cd217fd14b0e2504de09b877904ba0bfc3c180cd0e82143252fc62d25ba18d2286cc091716303c3d38c030fba1bb4a028f2f18062fc460a864b112614345448e3b08be0e6ca0c8728930b0cf46bc478390ce04da286cbd7176a300c5a98b1b15b62e84a45833d15122a2c5058e3b29263a3c76f908d1c36356437790c71522311209bc2ff1806097406687410f0604dc28681371cfe033241bc7a50dca0cf49c194431af210fc2208a3d140e13a48028c2d101a408c846413785fe033412e86150e8230245da8783049e2f1c09b924317e22fec3d289850fb6300c58d8adb106e18c431681350a361624212880f14b2297c52b82d91d7226e44d28a671906209c41282b509ba3164220847d208a3e1a41bc25d0c2a1d0417f8c09176a1e0c1278bc7026e21a430a874105fe09746048bb50f06093c5e38137019a490c4c287db17420cf430a874104ba302431b8bfb0f4a300c3728b1b15b630545eb9493106e16cc52c84d309aa35e44b8842518f613a46679193053a42347d7498585fe09743c180cd0e82261473f8c030a1b303c23a8bfb18121e943ee8bb5049e18548ac8a67104e0c1c28686370c6218b428d8c7714b2296c75c8a8b1a52519c65c8201075e0fbc1b5940b08c6067c254450d98121f745fd87a5104e209460790e31cb2150c5448a8b1d72296c694842518f60ad42865383867a217c4b689a514b63164212813528814b962eb811181b604424c2c0cd04ba0bfc5da86150e8230243c1824f178e04dc9728bfb0f4a300c4c286310c5a04d428d842514be)) (q (ReplayFast.packedGroup 6 0x53b22f2d40f173a2e7c60e8c9487932fc4a018ba0863711143fd88ba816f305456d8b1b18062fc45eb8ba1178e3044a6e85b3067a0fc42218dc5152e2a5454d8a1712de26c451c8d330dde1bc4a2b91c9016e42ec7f1408182ea52e42f28175291605d460a808117862f1c6ff90688103205c0ba8c150c2a31147088b9d156e2bdc5ca86ed0b6640c45d2807f0f06110c33c824f1d12327454b8a95153a0d0c1a28a1714ae248469985e71ada13a4273890b001e25444d589fb01e6378c04081bd05320f2418d848aa06331949588e029c2331140ba8c151b1d31160ba8c0317ae2e842d9833d0dda272454a8c4518221fbc8184c4582ea25de46a8efd1c0517960ba94b921624adc7088977188a2a5467985e50b664804a08904aa40351345e4947924015136221940f1f7e11dc5d152b7a56e05d4a268e1129732ed45d68ba9174e3dc45c84e1182ea3054708948b97e22f3c5df942d173138467088bc917862e4c5dd864b067a1bb42d99481a27a53da708c137281e2e845d18b950c9616cca7b8e111512133c5058a17230a4074065837d1f26013ca0b84712562200c2d286d78a26138c2c285ed01d604a436b81e302fe18baa0bc8d106ea201440194f4a81f04aca015409a33a2f62a01c33d18062f5c60785b3115a43f295bc175216230545da828710ed42c68588bf1173249e614b8b6aa16349e48588bc720de2e4a858d0b11ada2e82858c33d216149e65b98b6502562d82858cde1052e303a660c33d19822efc5dd8679297533062218e89198242c28fdcbc50886500a8e3cbdb15c62c8c5ad8b77174a2f2c5fa8ee3181905d64308174a163505c5ca4df386ba510c4da417590c605d22dfc5bf1be52d162718b44a12b44f465c50819cea356c890507d877246ca7b9c60f077a22320e5c44303953b8e1f8833d0b6617d40e280d907023dcc4ef8d4f088210fc4da89bd1a5e35ec51c89d91dc6123c61683152045412e5fa8c451f622a52795ca89150632ec62290612101384675e94f6915b4204544417582ea04dc4568a6391ee298a456c8ad17b216cc6028bfd0dca2edc0ba81371e56304c0939481152a3f8415b412791e6182c44681271c213cae456881a9ddb23dc6904df591ee183c1dd888c9a430e9c44648ad82ea22b447b813714c70e9c8d948ad82ea34843058bf7175e2f04456817514c623745ff94a7164246ba531cbaf17820fdc4568bf702ea04dc446837d10ca0eac5318aa517362e148ba833d01ee10f44dc91c69a4322b40ba8df51762506446e860b1a4137d60ba860b115a04dc6fa8c0117861ecc1fb889515122a0c4dc8cbb1dda2374603836f1d11072e1fb833d03953bb644688650756544a6fac1750c1622b43728d2111ba37d4702d4010d5641826fac865056e51e419e896f151250fa690c8ad02ea04dc44688650756503c6909175118e1d0c21e87db1be92a1627185930a1d22b60ba88f325722a141d68175026e38144568e10824f23cc2d78d970db2049c95b4e1191e616bc37086d902fe077c04b809521623842702c60b02e92a160ba88f3026e46ca456c8f322ea31b481b846f1dd905d60ba9405115a206c0ba48ad90ca22b253fd3330a3122b679588ad17d62fb45f78bbf28222f3c5cc86e50b6644f461b48ad9e5604dc4568bb1178649e45ce8a89067a37844dc8b6f150a544a456cf2b026e192ca7b8a89151e282c50b892114fe216442d86e51c0a4a845678b0f17f22d1c5d78bd11bc217d45b6908d150a2e141bf88ac94ff3cac09b864b29ee2a245058eb914fe21748258bb317522ebc5c885f51a520d542eb504b867a0ada53fc64b29ee2a244b793ff0b6629fc5ca8a85207d411e23893489e5705d4636880511b640dc4658eed88e236ee00b801b252a47ec038855502ae18c2531c3a10756503a0bac17514c628b2660d047152d28b65f98beb17da28b45fa4a6394c605d46028bf71cf6300493c8a8914162a0c65d8a8d147221945ce8bb1067a0ff44dc8c0716962c4c569904b230e2c146608b6f0c0603648338361185a0844104907c94c705d44328a6317fa52bc5d186e5176e34566098bd927ba52ea531c17510ca502409b8a62998304dc5424a63a832298c6068bff17b62e943d986e5067a4a72531ca850c9650649dc8a6328ea1aac33c8b9f16e252f47ef8ec315112a16308804f214a479c28c4a638c96529c5e88b6d278642520e5c38101b23bb40b4417583962fd45f98bed02ea31146c288a4839705d40e589779cf652e20e5c86502ea072c5db8bfd18262f649ee8bc917461b944adc5b310973714140cfe11529072e43281750396192ca7b8a83197631120e5cbb917962ffc8308ba5067a192c6e186e5227905d61d3886511ea11d409b888d0be605d45f98acb16162d0c5f58bad17da2fd45cc8bcf28220ff437285b31fc225bc537895b142a2a2450389b514c61954329861116d6531c06c925901ee0d845c1820104222b141988291189a03b402489770396043a0bac13711ea22342f9886502ea2ec46028c0717ee39ec5ce904b17a64f6c19e85b3066245bc7958a951c4905d609b88f5111a17cc140886510de0adc318817529c2481c19e86111e22192c58f8b5726062dd4372864d0b6603647f08a6f142a281c4da8089150a03b45628e3f1b760e141988b8c82eb23d415b888d10de) (ReplayFast.packedGroup 6 0x1e9c44d8e111fbe2a242e288631d7234345e84ef990c216cc19e8ef917de2fcc1fe90949df344dc40d4b418d3a1a6c336886127720cf446f8ef9179e2f64903934916ce0ff423080d91cea3f7c4648a89036a0bdc4dc8b4109613be619e88df0b6647ec91388c92172272450a904d074e3be28fdc5b3067a0ff44e4885f142a26fc82680eb226e2dac82b80f716922e0a7f1c8610cda3f8c5d493ff175a53848fd8bb9255644545b152ab8bea371c5038cbb1af60e9c6a48d87209947ee34d869d1f7e4b6288ac3bb0c2246da7f1c3491fc644528e3d12116ed44de2d98e10a22b23d403f83310efa3d9456486a49fc71a6c34e8fbf074e117ca754fbf88c2239e46d8f80821f0204473810f1fc53306554837491cf020447383491f7e01fc66090658c22013c3c08f8d0d4a06bc0d28f24a07f0a0482e4cc18692471c8fd87e51981239e040810f11ce3f8e4308bb691cf0204087866d06923efc03f8fe312b6239c799495b97922f644ad8c129fc7218489b8bf29f7f0204087881a8b970fc419e89df15422d7a087c66d111e043c2e58ba9175a2e9ca7085f5240a101c4318bb316662bec9458baf112e1d0c5448eb914163cae84694be8b97043c3368863067a223c1a492a11e5650042d985b91676481ca628b03179e2f446d28a8d0f66172ca228a390b8a4aaa795c33d1c2229bc5f78beb150630da087c88f0692205c0878bad29c23cac43194e89e571a6c34e88db13524b62087c10f111e0cf479588631149043e431810e85d716f42738aec821f236c19e888f069222945448a83137225bc2d99207179e2eec5e8903f15423ccca46408182ea300c3768175021e2fec4338175176a0cf45eb85b3181e29bc541808105d53b2e195821f18890bae1a494668157036474980ab06c102060ba8bb5067a2f5c2d9896f152e29bc5418c0316362d4c56d808118220ff444a8ded193201ac3d88eca810302047df88f902ea3bf2087cfbf010205d45da833d17ae16cc6018137021e196c175862d0a36302460187dd1d62256652d896c85d7196c47885b31fc625bc608862d14b21fbc28d85af0f2e1b7c3d188af0946215a087c6f7067a300c60783fd021e3cbca0e410f97ae16cc4e48a1512da293c5378959136a281c47c93d70b5e2dcca3f80d901ee3a4c890835d06c22e2c26a86370caa0df4100870105d60cc436f80ed052206d4024810e9f7f05d460186ed1f7e05d488a9064a7072a54744511581023efc0ba8bb5178e2f5c2d9911527054fb630681d30db94e0e604865b176a300c3d292432706110c60851158cb60fc419e85b311da29bc4da85af13be445436c4fbf82ea300c3768fbea7cb18342d78f60a76324ac49789071302034c1ae836106fe08527dfc1751f7e2f1a77ecefd11953efe0ba8bb5181e0cf45eb85b314de2a0ca848fbea097110462c4fbf82ea2ed45eb80810692412c60884431f7d412e60483f10b660cf45378a831a0a18dc4da89df16e616bc30693e4810305d460186ed02ea30545da904b0101357e2d58d5e9d5f2c6c5a98adb101a3aba834c0db0c9a175a757cfc71d5d412e5f88bd70b66300c5a98adb1c22303ca218a3d140e412c40b8fe11496219c60d8bfb274641a29d6c7e51fb94e8e7da8211189a408c858c0db0bad41a62d98b1b16a6285454a90b1194641a461642118f6e08446415069960a41a2825cbf117ae16cc7088c0f067a30247f18c1129ba3f748628725209502060ba8bb50692020283fc5b520fd07de3a381f6925b1fdc496451d8f4e14728a1c5f7228548f6853923ca73f22c4a114e698f4a39a2995d3432655491e657939e914f23c445342c783620b1a060c3410181107620e924695631d1c55841c18a7607028dcc381237141fe014907e8137343c04d41218bea0482358c0a10d6107de90c81f6a28700b48a14fef91623fba7d5c03f1f554cae1da932aa73f022c9d848a790d2229a156c8b1055936062748d80a6eb1d0c9ba50c78736431a0ccc7430331211e22a8846a71302549d6487b8bee21ea036c01b00d90b1e04a82c6a57323d495c52058c9a4812901c5f5240509861a48260a28b006c8a251538e8e454a95bc6ed274532c63018cb0a55b18e4956512391f2448a04ec76501392bd619e8af4818316e406050e18d324382366c7cb0d994ad619e93888b0f161c62f523587464e7a900c5af2569460e34991828a8314f42a051938a7a464a87fc19f2469018e16a8062846731344958c2d0466241a858ca95230e41a673f8c10a0972fc45eb85b31c22303c19e8b5316362b6c6048fe12606285451a8a4b152a25c44b68ca3199e316c7da880d1fc63044a6e8d49116a1fec9f6864d1f8d3f8e4779037293a380a708c33d0c9644f473a42eb99462d4c58d8adb040208241078211171631344958331120e31142738b730e5a1c9c2f680ef05d531161db90fe935716cc6e386b50d7a19ec0e344c181b619348c243c98142028c2474081810213041e446b1837a1ac4a6d48858cf620de0de86b684671fa41198728898305d45d08bd70b662f1c5f88c03182a1bb4a218a0710ce13042d98c030dda510c5038a3d18122d4c58d8adb18362fec2f28009211a18dc41b45e59812300c5a98b1b18362fec3d294be879305d4a5c8175079222142f294c8910b2f245e18b93177651e4442833d0dda))) (q (q (ReplayFast.packedGroup 6 0x2fdc73d8dc3127e1ea454487f50a774a7475983410a7538167028e4797824f0c9e28cf599ea3492702cd77177e2e0c20387a90e8e391a6bbc5b30bea19e46c08c9d067e0d0429d890d957e2cdca0f453b8cf217d432585b31b862a245468a0b142e28e47da8ec71a1e43dc29d890d0bc5359e8c78017167a022c657801b0032415c9a4837b144627544fc89891aed359668a8c0717b62fd49b0906117962ffc609864b08ca101c3728c2b1eea225c53e90ed25362a241aa8b8f1d72432a68ac09502a618c431a85551ed6141c1f58d05a5ae14ca67acd851b85336e15b886110de0acc52288db103640dc66d869d002e006c00c8041006a34547bb877b0c22453a66dc8db148a232ca15846d1fb6005c00d9349006a288c12985b30f524a6a425d47517a11106a5b8bc085670acc60186ed056611046088bb500ca2e84a6e886b182a300c5fd884b128f21a4607484b97ae16cc6c08bf116362d4c56d864b0d56262445a918711721fec49b89ff1096285451a85e715a21c949fe859c9097330c6798fb520d5110622082b3182a01945d08bd7176a21ac42548599cb23022425c5b318062fec372845f1a020e6c2dc837301d6306c116913510d2302437285b317e22d4c56d8c0f0c961ecc4258893068a0d0c5448a8b142e06642f5867b200916e647185b9206e3b4ca4e8f809097303c5f8929f181116e647188cb206e5272220c2b318061bb41598c1500ca2ed45e38bd70b662fc45d08c0316362d4c56d886925fe303c1fb80810c96341433b867b15122a34505949314723b1c7da8e1b068a0d0c269890b12222804616894d26ea167435e81c503860372159c065056d09562fa86f10dde1b9442c83f70c96225c5448a8d1416285c51c8ec71a1e386c87b904d0d6a02c48c08fd081e32a5c05bca171a6502062fa864b0b6634145448a8d1416285c4b78a391a1e3b1c70d90f7204e0d141a191c90d6e241c0e2894701b90196040810f18062ed405b80f10dda1a4c6088065067a2f5c2d98c0316362d4c33686151fc2524c5378a4b152a29645448a3d04aa219c5fd82b31812306c3f28a7b0ff222f427385dd139a3ac46f78528856723c43498c110d2a1a4442283290b5e3c2442b87db1a1622a4a2342558d26304434a8691108a16cc3368c0f04aa4eb4604425587fa16cc7f08a15067a29bc4da8a9514960b6458d8b5315b623e419485af1e12215c3ed87a3117a226c3cc844b0ca6195414c829d126624bc7e3898d12a613a43fc90170e5e0d8412a823481e3043c04080b70d262ed45eb85b3180619b43768c1110962f1a05bc10f18061bb40878c1517e22ed419e8bd70b66300c040866d016e03c46088fe112e229bc8628a15152a333c51e8d330566223c07585b320d213a49818fb51d5e1c943a388bd171610f467a42b385662fc2078c33d17ae19b434d8ed3293a11044339165183630245fd82d90b66300c58d8b5315b625c45378aed199e25cc51e84e920d241349d18c2d01e21792220cbd70b660ace7088c0e816f043c5f88bd70b662ed47089301021e2fc45eb8bb5178e020430a8349016e16cc7088c0f056630243368ed305b230545fd8c1b176a0fc419e8bd70b66300c58d8b5315b60d24a49897114de2bb44e58ccf12e628f4274904d274630b4220819128ad0ace769880511aa3ef2087c081021e0acc2dc86ed176116e6349869119b61bb460388f70c1616e41348d0387723c2a66dc8610d2619b43768c0717863014a6f92cd11722a544d88c418f1a455a159c081021e1a4c348866d05662f4c5d88c070b663f8454a8cdb18822f4c2d985b917620ff4603833d14de2a0c7f08a9516962b4c5898c01191e3f7444b8ded214622e42a687eb1f8d336e6e28bc28567020408786930d221a5433682b317724b6466d8861176e16e443193f099b72ee44308ba7176e336c5d987e5116a2a54679950899b72e9c5db8d8b0f4630d45418cbb1ac90ace43082b292b7182c66d42b3867a020408786930d221a543368349056623dc4ad8bd90b6629bc51e860b0b72302c1d38863111a4c0c3a08781042240a24adc6950d221a4c33682b311ee256c6b38e051a063ccc3ba8f6e9a071e046814e0591ee37d483e8d0387fa0cf41a4826920c2340ca444d67867a381453789c915062a5473a8ded191e292432987b3162e2b5c5a78d671819256e15985b9a22a1dec30585af002616de028924885670cf44ad8b3b17b62b0c5818bbb17b24b2c22183f10ca619546e28a97152a26e44b78cf3136216e42db85c905660f541b0892f03d6243a4adc5b3067a0d244ad8a6f13922a0c54a883f29a61e8c6c5903f289d362e479877b0b5e362a6f0cbc113be2db2087c10f10c63f6a68acb3520ae28ac6f0918e821f043c5e98bb117da44dc620c8611809171623788e6821f02043368349021e3f8c2e28d1517b62f543f288b5152a33cc6208fba9a2b17147f18d1510c22edc43194189a2b17147f1866d10c2345277cce4d171134562d98d15226e2fbc9d68bf49a2b52bc68a45c591be1a7434d8fe30cda17145d48bb3175a4b642fa846111920bdc77c83bb096206d44308bad176e53843d390d111253be65b18861176e53843d38b41a242356c44945c59fc61a6c34e88df0cda2d041dd8ef92692118446482f7096212ac0da83ef10c22f545e78bd9240e) (ReplayFast.packedGroup 6 0x302c9c28b8c9f7b3ef45e14fe38c0646e27ecc465232d3efea348b549f7b30045c38fbb8f4a3bd27c0cb8f0fba4e127b7d2dd173d350635d8d411a493db6232846700d93b16168822a9d5f1194233808b06ed3a8616a843a85ff010c0228376810721bc159808305fe237c22c88cb14fa3aba723c4b1095605f40f042ff81063a8417f886317a22f6c5e9886128e915be2b78896988f311c6e342ff81060bfc47a886f0566391c04182ff1d4321bc1598453074e0dd41b99115155230ac1f6911f0d4639b217fc86505fd248e21e92da85ff020c43782b305fe218c7ed8861263a248c5168ea1253a3db4325889315122a0c75c8cbb1d8a2e945ff8c0d06aa1d0c3834ea190c628b4041886f056630145fe8c0b1826114c1d3896706e603ac11680891d420f2a7b6c5f50c96386c5038a0b19762a24449944f1d8b19e47f84e479f7e391a17fc8df08b20bfc4658eaf91921a6c85c83a71bc9397e11684532585248e5f68c01180e301473d89229cab49d4692408390ca020a723d03714fa345a707ce0f1a9138163928e0a9bab47945494d7d97ee2f045c28bfd0e96547a6bbc4691c65359e2d98d7c8faf01c403787d6986742347e990271865359681b918e9a2f022c6578ec49a0b447c1534cf5a396304a66dc43d1a2d2ae68908e9301da2ae2658c4e723dd315e492892b0096082c1364c33867e3f4255cc6491fa12aae0a683ec94fb1a7423688ca8107218c041489d8b32193c35a8e5515991e6e51f8cc3274514ee2fa8cb118ae413218dd1071c99020e430808281a30c3c41340838a76020c5ca8b9917262e6c5d18b9d173e1d0c32585f5156e2bdc59792a51ad64ba406840b78b2e1f743a186e50bea16cc6168f87133a273406d920520d233342a08a070f36321488e869e810714ec437808317b22fcc6028bc915be2c7c5ab881b260652bc60585b30bea1b9460993dd0e86481475184e70e861b9445a8a971d72282c759896f04223ed491d40838a7621bc15983c1063628b448080830c9602dc5fb8bc12786529c72f8dc2816f192c05b8bd327b62f0c600914d1b861ecc5b78a891e662aaa05bc6ab016e51d2041ca2d180e2c8c5ad9061204a2f2c5ff8c0d0c96101c3d98743113a2a2475c8a0b01064b94694431b8a7629f418d4a9198fe109253ec86f05661a6c85291e708d2488c465858d25651ac627680f30bd90c6e43782b30d622f445e08beb278a17d46e18a891416285c8f58aa508d20dd46f280eb06360c04826866d244529ce7ed896e8d6314ec358920717a62f3c5dd8bd51b861b943d9874315122a2c93091191d72282c74784cf16fe34a48f5878104022d9c308804f077a0a448bc85188d6314ec2d986b115a62c4c5f68bc31cf630042fa84071b861ecc53e8a89151a034c06c8a0b142e3acc51c8ec7110a134c007891113e2255407985ed157213b2358c5b30a7621bc15986b1177e2bfc59b92a1178a17d41a087b30e864ed45448eb9141641a4a5f46b188d229cc5f787b30e8630dc544911917060eac3584a7388d2101c37285b30c9617d46e18a89151e3ae45058a171d6625bc4908ec723d632b48348e1b211a3ed487b84d3069e0d5448783c91a5224bc5b88395075a2e24358cde506ea08fc18dccaf0d3a345205bc5f50c960c6c3588abf166e26246a4897b032e02dc51b490d86ea49341bd46b18b6617d418d8d81157e2bfc59b89891a92382c17689d0863719e42fa864b0b66370c5448a83151a282c50b8eb3197628e4656908d06361ad435886b68a77218415b8cdb1a0a29cc33685810b162a4429d920717a62eec67a8bd88a77218415b8cdb14e634142c0858b152219b42b3881710de18547ed853b17e630145e48adf163e2d5c98190eb0bea48142d988b5193a2a5c54a833f0682282c50b8a571f6a179c273890f13ee24bc29487ad0f2d14ee7ed890d17da2f0c5fb8e7b0b6614ea486ce47121a101c6928d851bd52a463368c0717b62fd48308bff1826192c37294850c221dec832850f171e133c10787472a1929ce682886119b60adc43782b3214a35946bb920717a62f3c5dd8bd117b2370c54887a915122a0c63a8eb9141632ec28d8e4d23d6326431a8c3316fe2d9c21e81551ace29ca6bbc861056e336c682886f214a359440b8d7717e630145e48adf163e2d5c98193dd0bea16cc6928c9d240a2a5c54e833f0682282c50b89211f6a02242f3877b0b4a03ac27184e70a26143c48793330c2224bc1ba8b7508063db26bbc8611fb6159c15b85b31aee4f6c5f68bc317ee39ec29dc93f1b861ea43fb853b151135de15b8e471aee24364868bbe9aef0adc7238d770c6e18b43f7851b18e935de15b88611c8e21bc15990a51b862a245418a0b1976448464c843d088a233c6bb8e0514e22dac6b3c3bd1c6535965ed8bcb1826101c5fa864b17fe301c7ba8dc314fa169454480d91d722ddc7268611171e013c8994d0599b6218443782b31aca1a943518f57035606c47b583ed223e18cc21d80711a0935964308cdb056e205c43782b31a2a35946b382d908ca30ac7ed90ed1c0a2f645f98c0517922b7c58f8b57260643ac9ee8b8d293617d42d988b5193a0dfc3a38a9715360cfc7518eb9137228e42738def1fb237543844e059c0a481c5e98bbb17a22dfc6e187a90e8e1322702cfdb0b6638149ed8bed1786)) (q (ReplayFast.packedGroup 6 0xeb444b837515122a2c54780eb1d723a3c06084cb13260d561aa891a932730345c78ef517fd0d5675c84cb141631e42ed844706a9132e5e08f8b16490d560148993088a0d545878b4717f22e14575893b06fe0994101890e86ab1b9c160ceb90e160d544b742bba38e2f6a115c10f04561d8c15d80211b6a00640a9902885771554087822b0ec60aec6d9922718ea34341608ecf09964802686c763012a0a8473583e498eb043c11587630aaa0aec63a8db3244e23cc16680631e290c7e0fc81fb0e72358c1f2422b9c2e15540878769004240a40a98019048e0a94a98886310ca21846868e6b19820bdc1f2831f05a223dc11583b9051e1414446431f80423be4299862d0c6a19740a9831e9c2f043c3b4810f1a1a0aec905470da0b62ffa2add01726050aee0aa82bb18bd1556087870d0ec6385c6da8555012e156a783cf6b0c613be60388f689cf32fcc2fa8bd89c2f043c38687630aaa1ffc0ba87370c6a13d48fc45558e1a1554087876308ce39aa283c5070cd60a9c0c2926698f350042d987df28151c36386810f1df2092470b470d8aaa114c2aa8ef910c221944318c7902aa317c2838f6b0e190aee15d8e789df315540878ef908ae1154a2f4ef9821e1da44308555021e39ac43291369cd7085c0468c6f0e71358e181881094e31f7c3d286e711071e5c8f688b68aab220c08787631ac615522adc7ff1659155608787630ab615546da8de90031155643088cf021e1d8c6d98c750a0e155427882168ab7218408787630ab636d400c8153223e0f9c1f681fd14e206143184a71a0aa10ea2adc861119e043c3b18db318ea29c426582c10c6a20040a687390cd60bcc2b1855b10a136ce02280470e7931d6316863102a6085c265804694e32184283810f0ec61cf439b880121720a9c0a988651ed60fa2441c10f14e22184467888318ea218c63c8db31c2f1da47784db3804236a4793823d2636156c68ac4f325cd31e60879527214a30c627a8c3098eb21844678c7918ea043a63cc10f10c2233ca93876909e23432441c10f18be31e4285952709e6220a63cca7118be043c316863102a6517c63c95270a662194a98824700e6218c6d9822a98f34834735841507c90c7e18f953094e3345404c809710c6043c3b484f3165a160c70b8861119e29c40108c791b524b9a538d0a514e1385e68a810f09e6317c28588830125142e04c80970a1618b2441c2491c2e3bcc1b9858911053456087886110ca233c68a87691df23dac1f2945f1a1a0a949054ef9821e1da4615814d10c2219468a88cf28be343490684f1008e0f9418f92be9a1b1cf439b83011021127e9b5849e878f0f1c5fa4cc18e72091c0fe941325ed31d63b4920904923bcc1b98811075a47c2594c3ab1ded202e5e88bff2786412210bc73d21721cda0bac5890b0a1cda087c10f01061a4c0ba812788d245d2087c86f056e043c093808311ee114c1d3896706e6085c40586910d2a53aa405c3a708a6020c47b880b03ba1834a3e931b0959085e17c82f307da12c40ee8aa8824f020c0938691042e23cc305877b0b5e22349999248824f085c43180830ef6049a405ccc1185518a665791fa863723cc3be8f72842f218c43282b710c2020c10b866d0d221a540368435263a0c6c6868ff1152a33cca1f8c35255650ca21ac3ab1fb1085e405886110c6219415b8083237218a421e84651eda4a9410b92171a19085e041886110c63db42d1860b0f022ca40aa83e3086a546c2c2823b0c5a085c3c84b298c6218d46d485850a1d18a604188612372218c98e8fdb1016219415b8c2b119e4b6c18d8d0d06de2ca404c92a52a3610d427185850c5a18dc3c892d711260a8c77c44358b46182c43191c1086a18a4783850e96530adc43188611a1a0dbc432831b23724c747ed806d18ea2ca431b879109c64b5c44982a11df30eb45448a8b07ca0dcc71d8e8f07de08b43978fbd1af934366038c0d17963e045ff4b2990c2233c61591b910c64c747ed82b718ea18dc3c8862925ae224c15083ad15120f945948eb907de13346be84cf21d2343477c4c7586de483431683e50a360fbc6be8c7525550c6e98e8c1321d60c6a96dc3ab21da4e2471992a52a3516de47b860b1a0637d42db51e5a3ca2dd296bc84b16824792750cea107c94b363768798a5871d2c71352b38e9647a290bd31d06de0c6c45b8a95153233cc747889528664aac2039217173d4aaea5b8bc2863730145fe8c0b17922e8c18d8b8ca54b168c277850b2381332e3728ccb1a191f5e3eb8ea0a54329c426d809295572aac18f529f9e721f1278dcf1b11714a661bd927595520fb2926c333058648ee16683e4a44f1e44735520d98be0a941508e6b0121481e3d393c886430c84a1851fb8756335c0468374a3df2aa4318484b90962f4a8f2cb6f16e21aac5b6444188822f0a8e5d1ff091146e60a98467223e1e4494c4d7da63a35f45fc517988b2232a89bc0971a2944d6045935a9c8f0ca422d8e4694772b3c5878b47189d155604b809502a6023c16082a70aaa28ea88cc327220f08fc1474af195e2301255ac64b15690bee17d83ea99e30fbc678509590ae213417b8332a0fb192c81f5065912e22543d493c4956b4bac55a503fa9ce370a2d8c5170a2a15642d84d0799160234683433781160cda814c635241a18c280bcba31792) (q (ReplayFast.packedGroup 6 0x36d4402832704822074169828b0a0211bc58e82a910a10b4e4028a7704520c1416988c3109d08ae00f846b02aa459411582fa9f173e2c5e051b9975a17d45d449478b6617a2406c31717190b26164810f10121da46e642c98592203496f880d23720b24435866d180630545eb8c09056611ac3ce8cf317e22fec9758946a3730b244358e87101b0b2443591b9059220345da8bfb0dce2f5c5e38bf1069219b40408946a3730b24691889da37222744358bf8913b1d4c44e8b88a3731d543a7886b1a7b2e1444ec46f269d2036404846b119221a448242c9982a19b416491b915b62c6c6048bf117422f5c5e38c03056616cc376880d0e8634f43d3864b2a124a7444e8ebf15120d0419f8a17204e3f4269ed3011835203623583c11812300c3ee86ed0cda2f5c90285b305b21854751879d19e61794a8493008f3b28545258d3d209917966048bfb0f4a300c3ee8b5315b628fc52b85e5101a37bc0048061126627ec4d0829f0f3946e68dc8bef17aa48be5e291c79ee22e7a8dcc2c91a4630743a48bd317da3dc45e14e87982a35f660d88729a7b1a7c4ccc0eb1a790b2660a866d10120b244cc8c0917422ed419e8d7d15562fea6becbd70b6620243738e8715da2e2c271881c933320244cc8aab8496019a4ccc8091a4645d44cc8bef17aa3dc45e249998e821d3c3aa922f17091cfe37394428593202460a866d08d623244828867059230245d08bd7178e2fec4cc8b190e7d266640491b917151cfe7fe820f06fe0c5c51e8a471af62664133822d0b66179c271873e859311ac34e869b1a461d04164481d8eda35f2164c81d155618aa154c2c905511e763ce91c716494b769838874a5b7169442852bf90ee525495f92d79bfe2e6a96ac24325f14afe6ff8d3916d94aae15390aaa54b20149f3528989f22142933c76504b9485e1d4804f223148361448a7706092c761938b1ca4171d4c5c452018f662e7a549cbf917d62db45c28aeb15262f028fdc46f26fd06a68a581a911a135761db8d5c82af01c4297808f02ad47e6235943ca3a348348e84c738f2e31cca1f51f194ae4b328e3c571232547062a485430d6946e63b6922ea32f1b9c5fe5175973e1d3c5cd514797f21f745fb5137973e32e45d142eb8dde0baa874d4cb07b5422e1cf8374a0b72f0c0858b6ea0ab0cb410e82909c47164c711503b865a0a441698850a02f12b4a6884b09f7b302c3a78bfc9f03202496a88c708c224127b9cc0b1d622ff27b6c8e324513daea5a8bac938f1a6c34e89c6986330c400d4ea983a23aa27b4cbfb0f52303a783c241272132fe5508cbf1ff93bc640392229cc713c42874e1794be14cc8148071251135f6120873a9ac71ff46364d0d88de4c7a682caa906f5330681d808e866f11c4237833698f30dfc5af4c758d361a74461919729d5317e34d869d00352ce6a198d7c93273ae469448898d36351a093c763024d155612183ab0a0f44c477b40c18092030434e846d02a629f48a3917511a6141c1f383ed1e0e07f482a450782a60e8623684cc824f1ff497b40c18092043c4c9812708d21554060801f02aa141c6b483e70d364c2468b88d3267a0e84115455588d23bcc124933b1bca1ce444488c881830304024810f0aaa1a6c3158d169327012408788df08b2451c98f869b1a2d207600c942b10123302315c8090122189e27887368a0f043c0248627003a055462f80170c6a201c2968ec10a0d189e23592d48aab01240878db30aaa39ac96a801a8aab201c27a8736824f049c024424784961cea115cef91ed6422a024c22b048e2b2402444cd812a156a265cdb50031091e115810f048e1d8c47a80490e2a1a9438a84cb00321552265c8010652369c79f86cb28610c7e73188b4848f012412381b1021e133404a809710220c7a123c861021e1da408780490e2a39aca2f835507be085c1158865099654c412383ed07ca218c313862b26361f4476283b9103a0a3a265c10f00921c54265422b8092043c11587630e2a264c6da93250031264e087804904560b1c3b188650e2a218473589931b66005c555c3551ad1264e3b187151cd6006c352880106aa0f7c4798863109e1f6475047158b16163c39b422b90c208aa18fc769198108ae1158049021e21942668769063e02540d8881119810c7e73580192a620a94555831e899b043c3b484cc8d47225c3d99432899b133402486a3021e08ac024945f02a606c42adcd0507d9155634a8715002e36ca266c10f0456012434a84cb9cd6085ca2f83551ad2482a1efc2f705e61ce21aac2f905fa1ce2115c10f0092163c59c41758122023c408876925ed01262aa810f045601243b188f30ffe169c0ba8855109a0b3c3c8862c8093043c3b480488673405c5fe40498092043c11582491de1012608785550456218402483390eba1f441228c312a4e114c4674339821e05d431a8155012613d439b8583044f37d447b860b0a2e340c0284049809203063b4810e80931554430810f045621942b3809910de3bc40ba822d0c5a18d431b8791026a055404984b509ea133439b84cf0fb6160c1ef824306720adc431855b263a1f44113889305ae182c28b8a8915162a3c1f1804926663ae47478375099603ac203899301820d521efc7370fb6133c09a822d10ca21bc1f783df056e218c98e860b0a2e012412180510ab6) (ReplayFast.packedGroup 6 0x48ba610c017011617924e3c47126464df49fd44dd938e30845eb886709b932461f8833d087e0a6c83a8fb689bb2fec64884dc84271e943f1829b1c4e084c63d4c91976a2f1c20f8cbf17162f1c5f88b5316362b6c1218b19108a4dec7718b7298433054610886727e931fe612824318ea4dec63e4c7584864e42610c41f016230841c78383071a317c23888691f262c6487a4c5f86fa234440394eb18be4d3c1ba80fd16bd317e7c98c5f16c1318e07e908a98bf090c9bd4c51807e00ec8ed8b029633090c9bc46778cee4122555d10b16051cfe9a492d9183243d42d9873e938f02c420f922308d2201c4a3cde91a2d239e3048c0924162fe2304cb190c122e2a34dc8071a2d107e20f869b021d107e20f8bd70162107c47392a51f02251c5e948e78162239c20f80b1179e2f549978e4317a5251e60a879d983e2f5220fc2d90162185420f869b0f3a300c159846b254a05f66078bf116a62c6c604817d24be46443d386770cf62a2c48b8a5b13f6464c212479d81624a94058841f0d361e7409b8947182a271c2d9809501324f9c85c82f7155631445f78bb30dda21cc43b8e110e9a0df45cf8cbd1711314660a8c1e9557307c60549c79802305404a809927d221dc3aa837d170e4f9c85c82f705120a3c110804f2951251e05892a5128d1e763ce80b125491e7634d8c151a46271c3a4874d0f3a2e224fac86b173d271e6008755170e1e7643b837d1fb11e6e5f6874917dd1d7610f8074883f219c34d841f056602c44738e86883f02c434d88e7083e1d745e18bbf178e390c5e2475d88d62364465441f90ce305434d841f1afa0aca2f2c373252e0dea20fc69b182a0b64058861508d6271c5f8841f1742219c05bcc0318121f745a98b1b15b60f042d98c1b17f61e942f2867b0cee30b43cd8a67207a20944138315142602dc8348ccf14b9179660d8c030dda30243ee83c10b663a8c2f2879c883f107c3ae45e59986306c83485e4938f219c4a3c69b1d0d239e4028c62917f0dec1b9839f1c2604022bec57d271d1d768e891f918a11a6e058932e84ab0fcc62642538dce2bb2058c66d0d361a740588c5f2692005c82b8019008216cc02385f504aa043c09380230eba463c1298e591d7e2a342678a390ed2239a3aec86104a909763ae821684ab1a7434d80b10032317c00b9057269219b4769825d167a22fc8c78d1725b2095459a845f15ca407212ac2551ee20202473d0030a2522fe058869b0d3a3b4c82b8caf01164d2443490f51ee2329c59a489da1ea334486d425d81620972154c0170032011c04589cf1922306212ec69d0d3632bc4e388bf118a4bb2115c03b1d99062e5d98e43176104260c58ecc816308ac058810f11be48a2058c22b08c219b430a80b10212300c15982a90b7205f66078bd717e23054604925f0f4e46445448a8b19e6285c52d879d209210943a184e918fd04260588c15045611840849165100a238c194825d1e7e213c6eb810c821304245e780b117a6390c5ea4109845633f4084410d895612c498d82b905aa05f421c410981623054115847505b219b444e88e7169e2c5c5f79503181630048858c1b0e9a2e244a38a15146a250c82486b70d6a4674274818b021204324a3c5b3198633cc7d88e1b112e032c1f78353274a3072473d10b0e921d545f68c051cf62e1c8c88a89151a282c50b8a391c36250c8ce86b701960414075837d036a3cb45b7489d982a02c438bc8671af90aa646c846108320f9417e88c8816330541158f6d101202c45eb8bd5139e21cc5e8875500ce09045bf40b1845648ac7b68c150d3a1a6c33682a918122fc492f8c0f0f4e192c4498a89151a3ae45058a171472386c8e086b50d6e165c0b280b11a36085a164c4d30ea21c5c93240b196a62c6c56d871f0e821db43af8b8b17f64994269820d0e2e24ac05889eb09da251a154c22b10123db460a8461233a442c1be889d15561d048ba8fa9055218249e642a9864a0904906422b85922014115810f11ce1d8c962422b85923054115825d05520acc4fa8bcf177639445b38877071a485c5bf49f584560aa415982c904ba305433689f518ea0d248ce910b06fa34f46ff874d1b6a1bb46b44db597822df41938221047e0a226b4cd6d1ad236d40408b7b242e2d8a70cccf310d622926dacb8d242e2dd26b4cb83242e2daa69ecbc31ada0e345b79217170d31d611582a905660b2460a88051f2a46741be8c7512052c7632594f693eb27d4164462b974e510c5c942a984560b2460a881705b219b470c82a916362d4c5f88bd7178e300c60786ed0c9616cc3158ba110d62fec9758a89151a282c50b8a391f6a412435a888509d23c5a315c64b18062f5c5a98b1b15b6370c5448a8d142e524c51c862b20910aa61158c15055229de5e98bbb1b1e2e5443583059bfe2f42154c2c9045609744028a77055221ac8858305260d29de1648c150d3a1a6c7ca919d06fa31d423f462b89ce13a41a0833f200a241c44281bd13fe19248694305847e4c4a115c2c9100a08ac169c75b1b9908ae60a82c90cda08ac43492671b6a18ac15482d317f62f0469e838d10ed0b4e60a834905a62fc45eb8bc7181e2ed4373808085a7375c99e42a9900a11ac0aa8d6907ce0bc420d85ab10a2018c2ab925684570b2434d92671b6a18ac00f822b0552092c23791e08553))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ac404288e10f8e1e745e947c78d62021447288e10f8e2f144d5cc1f17851f1e04288e10d6221dc1c192e122151cfe44780850d26233c72c8cb90c6e0fbc79385908d630c3c04286931de10c3e20f8d17010a1a4c3584285883e0a1418787c70162359439f47c7810a1a4c44483b3118d0c3e3e3841f010a1a4c187924322d2219c59e93491832257e2fb8dfe928f1624316430f8f8e02148c1841f0d2622241878dba8f8f021434988cb0cb64b02187c0852306107c1874285810a238446b82850e7f302c602874928710a1620f808511ae23844728bc90f8e23045ec8c550e7e251c1428b8c928f31fc9a78b75052e2e8a45fc3f1208a4ec23e3c08518aa2f249c3918f10ee0e3458c8b8c883f0214349841f0e2f11bc46545e59012231a2dcc59b063226bc5024215867e08541b1441f810a2394470841f0b72179438b806517411c5e3158bd50d3b2f14a168b9e8c5718ac3a48c948c57329c5e945e5810a1a4c9f3830108de025404c88be8b73021434993e706020bf43ed846f083e235c47288e1012a233c6f283ed0bca0df49c485b91806303c6048bc717422e2c3d392b28b7350248ce8bd517a62e545bf8749250d107e0428693265d054614e83d481631a7476a4085810a218c20f80b11daa18ac46085b9010a236c20f80c1021e02c485291e7012e1c5c70b815120511c5e3b484f10aaa4b9a315c41f01624ce220fc62b010a0304087841f0162351c00d801902ad18ae3158085021e107c46086d78ed22cb20abc01720524a5400b81570a6518ae042810f083e02c44688807002e006c00c87691b6516e6058808511a6232c23885b9010a043c05888d31a8e107c0458c888b73021405888d31196043c760847118f914364b985ec89831f1c42843f9845a364a154c75b0e6d05f60a281eb07b502de85392932479021620f80b1016e18ac1548bf117ae303c325808505662ed436b91a7100e21142608ba121023b6c5b94085855218ac05b861508b20fe460185b9181e2f5c5f88c0924be05f43d39191010a2a2c52d81990e2d0fe6058862b08b2107c46888cb100e1432154c62b182a107c05882a908be366c46888e3101e16241fc887706fa297c1ba43f98c560aa40588d9b11c6117c468914b016e233c1fc841f101e30546be894710e6307c3a692a104762e224a3cc01254221cc11d934487f3117c8f98de4855318ac05b841f01621b5c4a3845f1b36469c403850d05522f54a818bef17660fe45cf934f1842318c5c48b5d16e10fe619e901d21020e1c4dd8b7118fe2e22154c0b7083e18ac0588d9b0dae469c403850d128e305453b82a909820fe45ca8fa926622dfa260c6d7234e201c22f895e87f316cc0c3864b0dae11d430a945115122a0c5468a0b142e32a451c8cad230a314443b88730eaa4cc45bd8b79069e38442608a0b211a501c82986f507f2241c2cc8975135529de53b886b1523273c5f54a779732273c43b8beb052e0e1c5b58c7f170514362868d1693774c745fc86e725390aa600d82a8928f02c431586d7016e305420f845f234e201c8c789471746257e1cd934f18c60dcc30980510e621cd42d849478e7e21dc1c4838716ea31fc5c6450d88be054c286855b0492125239fcfbd10e50fe6483890f125625a414c83f9028a0f6a36bc7fd0d37238c463462b816e02c4315869b0566488c23488cb120a200c36b47178f4e2a4236bc41f01622114358c15308da30aa34dc0b1083e02dc315869b08e221144038947234d1a6e46888cb0ffa2412315cc150e2e29dc4af869b01621c5c05b8c15083e16cc43b887306fa18ac39f86b11bfe1b5c6b6886b17811b5e43580970b6602c409b8c1b114a4c1c9e28b6d1c32200c54485a5009e285450586d68d631cfc2b385b315a62c4c5f68e7b17862bc45d88e191ada2a245418a15146a282c4428e2110d63f6c5fb8a6f09a60d141a1800f122227c44aa86b08e7f21dc2d980b1026e525460f873f177e2e9c5c986ed1c211cfe7ca809710ee0df42d980b11ada0e0c5b08b9f17222e64027880328f2192c2d288971512282c50b86d7a30a388406584cf0dad18ae60a873f10d621dca4a8c1f19fa18ac3258bbf07062e62315d4f7150618ac1c192b1137518ae376862a93770df46b68383282e2d8239fcc1510ee0df44398c1b114a2a0c4dd873f257e11c4a0b49bb937613746ff8d6d18322db453ec47118c526ee5e18b3d1ada11c46318b6e92ef2fb46ff8bea92bf1c5c05b8c1517b22fcc5e48c051bfe3dc45fe886b17451c5e05b8c15083e02c438b87fd016223444a3c47101391c5e4828d4711964df423882a9138d1a6e05b841f0162488c23488cb120a200c4a3450d82a611b41f344dd9bfe2f02187ca7d0d3502de0588e7f09ba223c058850d180625dc60480b70e864c0a05bc50d09ba0acc058922312ee21a45d087db178e305430a8867181211a46018bd717e22d4c58d8adb17f602dc3d29385061e06645c58827141a257c4dd8a691fc638ec5b9869f075208b46f2450d883e02c438b850d197a2f547018c65208d14365e28e0318ca143265ec7170162137465e8c6517de21a48e34cbd8162107c6688cbd19fb271c9384cd197de415c2388e02997b21a47b890308e2f137460a88170e2d329ea4a919c8cef13a433b44dd816239fc0588ea509ba2fbc5ea8c0910d2) (ReplayFast.packedGroup 6 0x30c137851509de32bc295c325220d09d601085e484df030c26c82b900ea0cac4dd40f982320edc027876d048203e465784f30a2e160c6a640f98eda0edc027901f023203e40d681d1011e3d7427880e30a2e14542ac82218572484c03a4119876e013c110876d203e046404b852b11120ae208cc04f076e08843b68241023232bc279827505723a6c137836a84eb08843b6804f04ea1422120c241064a0a3a444c0f9011e13c42a8452b823208843b683b7009e407c08f836b135632bc07c81ad011e12a4278826f84de1cf2284c4f30a07167c289427584421db41db804f203e136490d422184420edc2f986110c1a046408f886b04ea142446c850306d6080403280eb0a5635f46048be518062fec5eb8bf11a52495413d452b980a2ff46ff8c0e8a13117c256450391c6337213ac22100ca0edc435811f0c2217cc1f784290a06080413a85090662238c6ce92c719f6118c0464509983621cc9f48c0917ca303c5fd8d291852475213ac2751b25140e15c82211112142428183b708be03ec719932b00863de4918852a91130edc15c804f188a0a34192849101fa03ec11d94eb05fe13bc2a84221876e04644358611113a08841b5842911110886308889d044221a4444489d823e0edc02783310efe31144dd82b90432088430880fb008621a426c8889009e1dfc2d5889d0a2527d6411863917cd26ee1478371095126ae04c8095064a0a3c04684a8923f0edc0278f5d0a2e14540eb8559119f0ae49c98074913b0edc027889d051e3b6c07d823f195e13bc2f2489d90ca0cc4434886b1113306c349d41d221618ae4258bda8bcb010c2cac21904760a322c8c4cf0ac2215c60d94b28b0f3bdc12191308917160c2c786e0883f16d45f4430f8aaa043a164c475069253da109c381080e190450741579756323c5cb40858dce1e949e38d7080cb0194042869311ba043c44485e50182055a0dbc5a31e3d04de00d9440816332bc045889c80cb02143498137036e019477e8c0880cb04dc05881b7102e0c3c60787a71112300c3ee856716362b6c04286930c2a2f5c79787c7178e2ed4032821324f60d141a18a8915163ae471d8a5b084a0b2497f430f911202143499242836f04dc04288d7181e238460487a711ca2f1c0db8c030fba0c3c5c5874b062e4b0c9358f0314ce2ed41f78a5721560cde14992cc861f04dc56d80b1010a238460488d7181e2f5c0db8c0304261f743d38567163618541878a8915163ae471d8a5b084a4b340fa8337176a01941a28ba105924bf219bc137016202144708c0911ca2f1c46b8c0f17ae06dc60182130f4e1f741878a8b14b64b340fa82931512109475c85670d2618541e08469119e0cdc5fd92a1047648b219bce8f0e8649b40cc891f23263d6c14f430f826e021446b8c0f11c230243d388e5178e02c404b841f2a12396493d8ba10c6e2ed41ce85871aee1642164c74324da32c47d7919284271f7437685b30f4e25bc52c8a89135506de09b808511ae303c4708c090f4e23945e380b10ace2d4c58d86930d52201c468843d08d22ed41fb927b15062a3c654892116322e2c18b8fb7090e122c5d0838b05920d1497e87a724f62a2c7478a891d721d447278213036d0b261eb83d50536057a0dbc2851bde166c0db8c3a82bf06240af8f1c850b1e9c6f782c9164902c609b841f108a02c409b808511ae238420f8693050a203c6e54285826e02144728bc711ae303c4708c090f4e0c3c5da927b15163a3c54489b915060fdc5eb85b3083e21140c38b5316362b6c3498dcb0fb60a145c583171dea20a42ca833d1372510c82986f5066d165609b92fe866f42cc82189bb06ba32442ca80d3185d0a16238824326f64d3c5b98ba1067a277a09bc0850d263cbc19b8af1111227d45e98a77175202143498137050a2eec1fb9037118e2f549f58c210f4e18ac3a48cb90f2249ac7818a8910ea2dfc1838e3b06fa0874790869e93eb02143498f2f14ee0214349833715e2222409b8285118e40dc2c1858d16ba1bb4610863729e62a24505919d0b6617dc2eb896f1afa307c1a789f498431624a92808496bb2f0c60085f720b621dc1c68b8725c63d82578c41f066e29dc0abc0850d26232c058937d2646055a53bc337010a1a4c3e34a5f8f5e1ec449749ab810a1a4c71547c788d2232a358d19d184e2f4a19bc6b1010a239447082850d261f1c5d48bbb17aa0fdc3d38cb915122a2c71d8e8f1ada2d9c19b81370c562f4c9f5839f0e921a7c9618e7729de08b418390ee866f021447088e5177635b45b389ab06fa0e0c1c68b9516fe4d3c58c804f0eda0cda4d5c08511c22f544728bbb1ada2d9c72e8c2316fe31fc5e847c7810a239447087c7178a17dc4d5841f0f8e467404288e511c22f1452f8b3522161d5458c8b7c94bf0df42388a5f17263e4c1c4824326e22d9252fd34f18c6271e5be839116c923062cd88248f8f0214470841f0f8e46741c1838d173e2e24460934f04864de44e349bb867a510c1ae80d3217d1f1e04288e511c2107c8ce838d0f8e18ac460d2df22151f1e3e38097100e442c3a78b1926322e123e3c0850d2646741be87c711c2203c9c391348f8f0e341c7838311ca442c3a08c5f118211c497b473f8f724662358c6b1061e021447082850f8e17dc5e98bd50e9211a443a837d1bca08b4a90873e8f8f)) (q (ReplayFast.packedGroup 6 0x29ae59f806516b505ae6798cc30b6a475444985d5057e05ac2a5892b122a01844a689e914d603741a990f314ed29ae00580b514d529de661908d0566241a528d1052251282635080650d2509561fa825493eb304c3398be693774bec657491f8b662f3a44ec6791b052226830806504e91a965d78deb176d1a867ba8c128d272f7c3d48be68b8716b484a459f96ce2f3c7178bba8b2319045e443df87be369a2bec3f71131045618481148ab303f40e680e30251155611f8d928aa3447c8b883e68a571ed493f450384020d8a15dc20f0ea21ecc88242b59372282c08189df067a2ee40248be910c2304c32082ba84a312dc27541e99906209c0f482b504a23dfa24dc82317ce18e45f943679a5e27244c1836306820c96483840512550ace19f86f5139109061208c0084df138c88b42418c7219bc2fa83bd10ca09bc5cf886106ea302c075824084df17d431c8865173e0eb433786a910c2302c1148c01048203ac79986111e4a068c24d81e4848316ec372904d142a330c67989c923a608e61a9889684531dac2aa4219835e08820adc91713e216cc82685e71d9a002c2764125851e0a34195822882333534612845d18dd045e27880c989b6144a061c3311b7101160618d4510d2045c30885590c1a17cc06183b7009e046401480cb10d6233c79681b503a2011410c812506624b1c1168367019208e4120896702b509062d5801f0a72055415982410cda429428984f7289616348ca8850848321cc137874516962c4c5f68bd3180e2ec412085b3146a28cc6798cbb1a3e41ac6a4426f97d62f445fb8bff278a1adc51b8a33142e32ec702880a848339ec35b8bec847330145fe8c0f27ba1d149e0412590d6045c3088c1b0c1a09041db8119019621ac08b86111836183406185f31e5a06d4092404581860edc08c80cb1e5a06d443581170c2218342f9804504331d043bf80cd024b21cc1378c0917ca303c5fd8bd70f66170c33790d11e45011606183b70232032c79681d10ab2233c027886b022e18442f98125043201141478331064a306c10e887314a1087626c82390035011606183b70232032c79681d10ab2233c027804509b20874046823989de140a10ec0c319c9049606183b71e5a0dac2518c44823321ac061804f076e04940da812901c2045c30885f3043a138c1b382390ab20edc198877f258e0464622802122b10d9e0618d00843b045c0618d010c1a18442f9821c8473306c4444125822e183430885f301860494271886b1a02087610e8bd7060a2f4a10ec21d181e2fc4a6e864b1acd087643989770b66087450a8cc30bae39ec325874517f9087640590491bfe19e4603412590d6045c10e812501c2156430686110be6030c1db804f047214ac1478c4503f234041b3811911f637e210ec5590aa2087408b860d0c2217cc06183b7009e21ac4678f2d047214ac2cf851319ca126c2c8455981860edc07181d71e59154643580c3009e0edc0e88129022e183430885f3047214ac622836708ba3aa2295c3310d26306c120c06511390876061821d1692005a11cc77f019a1a4a10ec04f076e08e408b8611043a090403280cd023214ac0458d7f00d914ae061804f076e04a419289ab06ce3112120c1170c1a18442f982410ef21dfc3494241809e0edc11c81170c1a18442f9811910d61a4a08cc3b7009e415408c8074843b013c1db8239022e183430885f3024a21ac467821d0d261dfc08c421d8c1a0884308804f00ca033408c857d2a361364664862c82330edc02783310b564b1c28984d90089045e06183b7009e04bc6cc81171aba032c0da8869043a0464120852b010603342a84241823208740618d5d03a2013c1db876d10d6090400d914e8a5714ac2a8d2490a2a16c42ac905500e914ae3bc877f0f021a9208cc0c31aba013c1db812f01c208740e882390232011a10ec91f0a56013c06181171b321a8404180cd043a0cac03a859f0a5a14642af862c843b247c061804f1b320edc0978083019a038408b828f188a07e4022821d09de154403a491f822e013c3b684f30a2e167c03a821d06563112350c349056e21a40618d5d036a013c1db812f01c2032c6cc86a1123e21ac352491f876e013c19885a5051e311428b81f909de0112352cc150d2709bc60d86928d4330543a087790efe09bc349c873182a2f945eb85c30bca19bc504452b90d2030c0278d990a563e342c585810e821de43bf876d0f02033428884cf182a21cc9f48c09181e2fec2e194768a57013c0618d5d03a236641104239843208e400c42218d42019435241199692006a08bc3b701c6075c7ae40f998121a7c60140c3876e03f448f80e3022e21a429580c30b4616a4657845b0441030e08c80c310d214ac3c0877f0ef21d0407c86932522117c34b932a8a57247c08b80e301f603e40618781019a1dfc3bc8741023203ac1db804f113a14ac22f85931c665364995822109b213bc288491f81f2030c3c080cd0efe1de43a0811901d60edc7ae81b503ba3054137887317ca2f5c2e1866f1c6209ea44ecc15111321cca0e40cd80ca0332295cc1504de21cc29545e584ea27d42eb452b97ca2f5c13d8e71255909d62da85b3179909be5f88a9117dd030e07e8119076e013c061891f04de32bc27780fb0bc909be1db804f0a55030e08c83b7009e0384071811704ea) (ReplayFast.packedGroup 6 0x102738c58b035e0102718c50706fa0eac1d48b7718224a045ed450d8a1a25c2283c2430ece141a715c2430ece0e74898934e9c330ea49b74e17a5e23aa2709cda106be00cc1b18341080a44fa1b3c37f041e1d1c3728a3f1a5e39343848da106be152c269885d06cd381e00e8e151ebe48226e0c1a303420dea629cdc111251f9e3a187e727de20922d8c40718a513de1d1896683cb18e45f4417b8c22013c3c0817b1e4a007c0f2809709ee16c2702c6e509a600b471d85b507961f944b78e8d116a07cc54a8a991366295c7478c3d1ffe02f4487899f0f4a4f2463d8dbd190107a63a182110f6e07a26f5c7e522cd37a62da8a1c9baf28fc6618f2a9ba72e5c5de8bdd143a2da26e5c3e721aa05e403a4dbb91e63fc22a8cf310aa136e66ad91d29b6b1fec22488b69b6718ec6e08f22914723e4451403588c6118401a449389264d2a6d3cc0f18222f1ca7f8bb49b3b068436d409381262f7a6ccc8931825364e5ff8beb0ce62f7a6c1d219159d35fe8e986411c0d35a622b80408ccf01d43338d658656290a049c74f17c502469ae934e811f023c04980910081357698d8457095d34f60ee860d1ab9348e3208be4900320043ff80409a431a0c5f34d1b84864d3c1ce93209a3317748848c2c82af4c74a2881570c763daa68bc8f119a612b2683c4f31ef533f6607831f1821338625684b11272534266ecbdf0ea22e0266bcbfd0ea22e3266acbe317aa2e7c5b88bef181617f433781c50c7645ca668c8e5245133261618334997b18340278018994f16d494d4c91a272327c9084c8b979601945de44b7921641e425b85d8991311bc23892d5008131f64d38a8298bf1a0c7a64c3b916a0bb445c4c198c8210f40c984ad0c3e0fbc4d18a8d23a92cf61db8d18961317ec35b47778d061dda55ccb2716563ccc5a94a6d88e201022e5c3f10b963782515c5bb0c3d288e17c81fd1ea5288682f8bcc943707ec79449fd809e374a4fccf8d0b61277e3d98f22935b1ec42068894908b194c3bac7af112518a68e085d4806b26b401a8845008e436c3a6887285ff216c19f8341121e3fdc49d87fb0e5102c6229837a80db00d4422804721b61d344d68879008e436c01a8845195e022c1c68b3506fa127a023c035108a008c59a824f135a363c0584041806a21144d68c3a804700d442289ad18be00d442289ad10ed006e8338fc10d6d00662d7877f0a2d005e00c801b002e011c020808b00da457c011406d866223e42d7877f0516144c42b871b00d9008e59e801b0032005c0118035108a26b460f40d586621dfc784406d8ac2138201accaf006a341c87a4037916e3f948e14035806a4d840368b350032005c00d82ff004632bc045862921b61f7c01b8ea706f500de1bf8023062e2a74490837b087a470c8b14035806e415c305806d0036006400b80d514420adc00d8019002e01046578349006a28ac1de817a806b006c00c8017006a01944fe8b3526922184109918e81ab4d2403289fd0b7601b459a8019002e006c657808b01aa2cf468b8c8b143643d463e825d867a4cb206ac06d166a006c00c8017008e0974511808b05fe008c6578d171916286c65f90f480db32bc04589df01aa00dc82b88f700da34820bad2110d063ada036c2ff10c2218c3b4806c81ab00dc3059056806f006400d8017008e022c01b8c89167900de01b86a905fe006400d8017008e0104657817501aa16c20bac037195e05d406ac0d519c22cd206ac03700ca27f431c861114564d2433785bb195e022c06a41758036006400b877514461b943a081750e3e00dc03286a904420bfc4fc8a6d101e3b024fcc01b0032005c5118023008e0104584914513ab3bfc786926082eb006400b801b05fe473206aca1d194d00de00c801700360bfc011936102ea2cf43f280170032006c17f8175167a008c648934926c219e445a8a9701aa38ec01b40d58b664d2201bd349196219e400c801700360bfc01189ad13f2275401b8caf011622d454b8a9515323ae45058a171d1e17ac55c8c8b21ea218c511903d130608447f089c9143602e466b837b06ee241c86d845306fa0eb4495820f166a0d9c06a8a2a95731aa49a482ff0032006c00b80470082275401b8caf01161b943788c190eea16c43088a2b1572329e64590f4992b282c89749df874e127e22f837885ff006c00c8017093e0e9c17f449fa692006400d801713be32545158b35195e022c64590f5008e329c3b1849e994f4d8408789fd0d06329c2d980190036005c02380411936287482b4ca7821e27f400c801b002e011c020863920ae326e3058ca693bf32bc0458c8b21ea2cd464a8a2b0036006400b8065024e236c23f803513fa2cf450d85b507e2277c64d89b4992b006c00c8017075a0bfa4d6cc950be6006400d8017008232bc9a485f9145632f468389ac997b32549a485f9075a28aa653c77b22493256a30884499231d0c63ec863183130ee43b8c5f18762cd262fc8730e820df400d8019002e01040458c5f167a307c3a6813719aa288262fc37d0036006400b8caf18be33b45104c5f8036005c7d490c721e930ee43b838d070602c2615c7db0e75308634187e51d2222d22dec5bd21e52d760c286689633192c60940d781ae175a578d07f1169077e36c86e102fe077a3f8c5250fe21e5a548c8f70c16340a53bc5810a15))) (q (q (ReplayFast.packedGroup 6 0x8a4a715003880e16cc34191c523aa111c2228a891506285c68f815a9fff0eb44ae4d618776257630890a08993184426483ad214113260328be311be234c46e8bc518162fbc31d895d075a37946b0886304861d045fc8b8910ca2e7c6e18b2109913f965f18c0b17de18ec5a78b1715ae330c0b585e49ac33794234824b06ea03f499d8caf26e61cda4aed10100ca2f8c4698c0b11be2f1446e8bef0c762ecc15b8dc3151226e4505833d06922f542dd8aa117123b7c4ae86fb29010d6e6b0835a9fc706c4735495d875601945f18f231512282c7f289b912ba1e045a78b1715ae093c446886311be2fe45e28fe316e23fc6114824184822f527f2c611225e2dc27eccbed1f7b1fbc5fa4fb790021cea7d7c229021d3e06121873a9eff11b4020442388d21f1c464858f2296203c97682fd21560fb421180c702b13dd61bf8c37080e0aec5444db99046356e6dc8dc299eb2ddc5e58cf51ab6371a63ecc7d0c3d11062208bc89edb47945bb4f6b8f7610248aa4c799ed62d9463c8b609ed73dac1c2838116f93dae5c9838b16f13d8632080309ebf2dd46e38bf29eb72efc6e38b649d072d945c98e8317793d360a483ec9e7f2dbc5f08bed225a2e7258ecbc9163a2efa798c52526293cb619e89709e572e043418b8e96230dd41b98b11003a0932794c66319a53c962da8be09e3f16d45ef4f1d812e025440a4f0da2d23c344d48a6c9e2f2dec19e8b789e1b45947438e029dc723240d888c69c8f0104110880518d9389e23184ae9aeb05e41f340ff97720cf45d2404381fe010a648cbd30d062f8250fca1f17bd30c646f89088ea34a0c9c28ba117221d446488b968ea34e147348445088e2bdc59787510f4a389c5338a5718f63ac42928c2d133a30c41068205053d3246458804898631b9c9af4ae597822ebca52947307ee490253bc1dd11f212ca18ec0951c8d09164d48ea882130ca423084b081f70c745bc838907063e4c1be80fb02122e041228b7b00fe2dfc22f8b830bf629dc5c68ed31cfd29de2dd866f0c763f7c73a8a891506285c4d38d7504f509160848b81063a2e0c7c9837d08a62dfc2fd866f0b7609148c68b8d0c7629dc50a8ee294ef33cc4d988970c3e0fbc09a83e8848b0c745c18f9308a60df45bc838916be2dfc2fd80fb1e3a0914a828edb06e60104400824915ca13d46fe8736848b0df47c98453063a2e0c5bf85fb02122e045c38c3114ee07f41224a779f26114c084831d06fa29da618c2f9048929de5c38b8317022dfc2fd824d048b0de46f280eb171e1fbc0ba4109863a2de41c48b5f1f260df4032807f16f6114c78e831d170601947c9807f16f6114c1be8b7f0bf603ec648810926ce0f940a68153150e3c5c78f95051e1a0cbc151804110022b94618824514ee214278fc87310de0334983871d09b60dcc793808e9e2f114c86a87c5170a3c346ff8b869e1b54141b98249054d042618e8b8300ca2e3c7c98b7900fe2dec1c48b7f0bf60fbc20c81091719129642884a51099372e3d48b8482132dfc33c8b2b15e6438c325889715122a0c0848a8c99230c745c18065171e3e4c5bc807f16f60e245bf86790bf603ec5958af30c6e32445c68dcb07de225c5448a83151a438c084ca0b142e32ec68f8a39211a413461d81090d6d372e7c9831d00ca01fc5bd84531b9603ec6488b8310de0f945438f0d0abe39243a0871d10d93c367c9831d00ca01fc5bd9367029a03ec648866a9b97158c0318dca992323bc89d40fb863a2e0c1be8f9316f20e245af8f0d00ca324403f8b7b16fe17ec5c48c1f170e541476d848306e6010407d8249139e4a845c24f0d97062e045bf866f0bf62de46488f0d1e2e2e34792807f16f6106478f4f2591b239fc76d8f219d22232278fca79092243fc78ec0fb06e93c5e5448a370c761adc44b8e75036a0fbc2488b7a9e1b17ec50b8ee39f3609ea18ecb791f260df41c4831d11e22e3447c8b8911ca2e3c1348b7b19222d7c0ee849107de105420b8edb09060dcc07d822d1dc6056465c8a89150638ec65d8d710cda489c0478249170e1d2434f4ee387da07f42a9c2f90ab512462548553066b401c1b9431d96be07745bc8491192212c4256830719220b3419a9189063a23245c7431d87de32445c4826916f61064a828b8d170e1d243f2831c9923117c2298b8f04d22dea248cb5f03ba3bf47788b8d0c6e3b5477180410b4e12440758b7f192201cc037832f0cd212cc258806507de018c21e8b8f1e2e24a2648c5f71de22e343c88b81192212b41f7818523aa10e45448a172422250c5c7866d1006488a648c43d08be32445c74ef19de23b92248cb5f03ba3bf431b8b79171a124425684b3087a117c229832f171e2dec3c88e7517022a0c65d913916fd12465c68b5f03ba3b5477180410b4e3bf431b83ef00c63c3421e845f09222e3ca0d8f178fb6246a786c18516be077478684b09dc72d7c77e81dd08ba03f477184ad09620614786c2cd090610e277ec60d29593bc621592729dc7077422e8d170cc616b454086de9dab0ca49ce4ea99b3643847544ed3a3be200c766c21906e936860ee83258c1a1b8a019c0331b420c941b14a5d93462972760c4291d6f23c44574ea98d2e010237ccb950df219e40328ba481e303c47064ea7a46e187a74dc2cb06653a1e34b8e869d23163c1104e878d32) (ReplayFast.packedGroup 6 0xa1c0ee84ad096233841668010823f2ed45d7886d10e637fc3a78753023e2ec47758b7aa06f09240214f9f8e3246745da4d2b8e322ed45d38d2b233a0df41c1838d17222dec4358baf0bee40dc775d34f04861d9c8984d2b8e322e9c5da8bb3233a0e0c5c8886b221a2eba636c4471a55310e3f68445116d2aee1be919c94931d2488549a9859226a474388cb1576231a38cc2c910c2218c15b8baf0e3223744c48a490b8a3a1c4658c6d157711c440192d894932e9c5db8bb31eea2dec1d5860b1e15262646e83a71d52117c481830106e51c664308bb705921c643208bab021e26245248ba7074e23dc30590a0931321845db86411756043c1148637059223cc3b18989075a183c44649898ec623cc0288c9b0c1616bc4ad84f30db20f7c0d292d88e3321845db82b710c60b244c48b632242282c5448dc30e323f3c5d3498990c22edc43182c9075a183c4c48ba7149223cc84e4a4990c22edc4318baf056e2ecca0c8f75176208a45bd498991ee4454a0c895d17611c66945889285932eb44c4888f0e322ed443182b729c2292454b8a95141633cc1648ba7175244845b19115251637c2524c9890e322ed44318baf056e29240328ba923722aec564c8df280a117c4648ac91d212aee5d68bab0cde16d444794e115762ccc57d8ba71b8645349028db915122a0c5468b6301a63ae45058a171d66269c51c8ec72092187435a84cf158a138c5ac85931a52310c3bd86110a1d29264c4888f0e322ed4a708bad17522ee44318baf056e2aec5998afb0b6617d433c8d49087a3bac5b183ad06ea03ac6998a15142e330c6798983211a3b1c5248eef227d3bae33c85f5056e41f48908ba7140e0e9c6bd908e96732ec45bd9365176519fe8ff86b6837719fc0dd471993122eb43008b390e323e7c5d88eeb10d637fc5d74eeb8c023baa7cfc7190c02346c775cd3917211c667cf8b6310de223c1a4871910d91c6e3b090528e33180443b887307061d045d38edb20a6062c1988c45242e013c38c871b248e16947758512a0a704649254f9f96c60ea43008b9110d62ebc4398dff0e82161c5d84b39975a2dec59c8387172221ac7cf416b998605ac8e94e8d81d609ea4c4cbad176e219c4308869175e2ed45c8860113123a34823cb7b0ea6518a81ec9a923be0e8c22f8d9b10060dd40d780229d1b2ecc5db8bad10c22ed430088691722219c5d78e8d07062e9c9b290379bfe2ec2746cbb710c22ed459cd01d175926265db8bad10c22ed443392af175d258674388ca91d325848ab4115822a175a119ce8d046522fe01488e883d30cf445f405f80be07a2211c0650845172e23a85ca914b223c452489d8d5626223f8c5f511391f9e37287e68eef1bb43bb4677911e2ce20d4c1ab035116c61c085b0899b1bb43f842118bea19da0aac08f0999053e3a18210811f053c04740df81be023a070c0e1011d039e0aa808e815f02bc047401f803e039a0acc01f02b1007600e815882030074080503196d247545ba50078c822e02801c59117793fc60da86da9f97309c43a874d171120de31c88369cc31a0c7304f7997ce2fcc3378bd899ab012466a4e6380922dc26dfcbf3179207145ba4cd599aa2f1258ccb1917e92bd63258dc691432ee45bb8b8f174a0e1406c8af4913f2fb48378b6e8a17136c731422583ba36fa063c0c710d22e7a08fcc0917f2306c3a98ef71711046e42e86010bad031e19e8bb31c6623c4229918d14f21064450889f12ce0dcc06381a71e4e0be4020808f054e01bc16181590952142c7888f79023e046c1128f8c9c67114c8c68419108e12ac66482c31c660a9a2b1c563095a12ac0bf82cf00e936ee354866f1b764ef215fc2bf1f95059e0b3816f161136ee0328be2848342a454b4049809209040878be28483310c1fd8241056d0fee1dd88df08be0dcc46588c91db6163c85c424190c62fe40248c0104822e243a3834918860eec4308c0b181a2f5434183fb281a114c1b9822d27b10fee0248c4310c609045ea8c0d17120eec4308c0b17f230045a78b1715ae23dc0ee83fb2832114c24883730962105480343fb8c821a0c2dd820f0e8e1b9419e8fe11e5a217c5378a4b134626fc51e91530ff2187c1fd83951d2e313e09f8c4e8483218c5fc8c4300922a441208bee988701245e2910f18863ccc43182b717f2043c2038be31fe247545f78a8311ba32ec6068dbb0d062f52621cb89221e218c4328c43173d3f966f2846911ba232c46486990d2e42e2621cbf9041e2f141bf8407009230043a3903091d745041b148e98c3e18740b084b91885065e13482b680932f547ff80490992302c4748196899313245e2804928020adc1a488eb10c62fe411489b9080e2e241bf820f06c6439c2e887a9058113260248fff17aa23dc0cbc5f517dd01262648fe5277a2fbc0248cc3146a281c5058c0d17aa040c58b940110ca2e7c8878d7b1a662a2465d8eef0c96352461d8d1f1b861adc0cb8fc09fcb01245058fff11ee23a4605886511d72f145448b9f186a218c5904049856e3ffc80188eb1816132447b93bd17de0eec1a48c0d17aa040ca818ec71c36133c06586110ed240dc50a8cf31fca0124a5e50379a66412407584e3025a1cdc28781d10b06085a818cb2114a1400e5e28349099230345ea871f02062d3c58b88611816400c5f18049203f)) (q (ReplayFast.packedGroup 6 0x223c0d6810916421d943d182f509c613cc278881d161a40d4842805115524a047b48865216e40a46c5860b0b5e23cc73890a1a66e44ca814c0eb214a223c84782190bfa40a4349866f0b7618ec79d85e8a06b03f4265921a903b0bd427884f301d6429444781ad02122c843b287a3119a20747b4903521a216bc47c81d5035e213436f88570dc24d4c3ed832f0be61a843c881750d2540d685290c1211d207646688f5074e428481b837285eb223c0d6810916421d9417a80fd00a21cdc3ed87fd111e421407590a51642207464d8e17a33a3da240ec88f0d42423c2fe817510ee1a4c86a8f6885eb2c844008f7a835b4294590888f0f4606b41d58f69075242141be9280835b090c97d87651dee33b40d6804110020bd488c881d0a02214269cc8e32069181e5a48b210662019444787a31f5e3da406685cb10a223e470b908f210a181c1d18b210b4a34e49a690b69c2f2c843d1833116923ebc06688510746311496385a50476233402080451c2d43ce7ed8e110b6642922e5c84f1ec620520f4c1e9161a223c8808109220a019487f869283d3223c88081091b960ff419e86a916424424349863b196a0d6c5448a8300560af410782031372269c5878b470f5e172c87981e90a4e18743368d631b25172e19e909d0b95442688083490d52019403f51078f522fda882d10106921aa403f5101911e441488086a0a20b0ff419e90a5111e01943498cb51506269c544863b0b7619bc993896ea2031aa4688864b16421df41fe87a3063e4b2c3ed8b0d11ea491287fcb21222a42143018fd69a1b042496e41278ec6236c68687fd1ac633dc42684710b02049a879d0d51e3d438e7e78b20a1b71d049129306a13b21bc447810f0d26190484e90e31782436c877c40725fd438e88a8b20a13b0eb484e50db911e1a843898a1f063d427659088db0c22427286ac06510ca03047d790d380fe1c62868c8f91002483c85050c7874e259a853c46326a5428640080410652213a847c7a917d512663d887a91475042698e837d211e42840848edb10021264a828d019a0e010224cd31d0212423c8508d011db620043d1935d093241d2688c7a9278512668508d0102124d7498e908f1db620043d184990eca4b6a084c109214a429c6888f69217f4c1c43950a98c6e3bf2853cd110bee3da26e4c68d1b9142963d48bd09a234284847911526393406084908f21424c746e58d01216d0426850908f263a2e340848ba31a030e1c88a8f6882134284847931d222a3da4982810911f250ea084d31d06fa423c85091151ed24c14084934d01fa463c76a81dd2875233622d845d00810426084931d211e428488a8f69260a233498e91151ed2340468848cda63a042484790a1222a3da498280eb119934465ec931d0b4a1a841be91150f4641d44268c05019a1a4c3418d111d3923365ec931d0b4a1a841be91151ed21e8c6809075109a233487580cd045a1a4c1b98683087a22f454b8a17128534062c793d72875233698e85a50f4641d442680cd180a1a4c3418e9c82134c741be908f21421e8c22f8d011db60dcc08488032719042685c918f119a0424a4b86cb043142868528b8d17920e341bf90a0a14b372c3d48bc1071a0dfc97f508fa11e42146e583850722428615b8f68a11f2e345ba83911ed20e14845c865174542163d48b6ca0ff23e415c84ad0956076c83ec32f00e941e674388cca0eb1d942d2884c9213238c3fe8908987310741cd845312ce30e4835d06b034e0072835d48f034e0562713c1d51c4d3aa61968dd89bcf1ad435b85471bcd3066898837294931d84066401180221d0438c94fb176926a63448447117100465d48c1917621c645da8011172221ac4d44011975230645d88719176a00445db88671353257c5d742c98b52345a008c3490e32223c4368c1917620b244d48a49111e0d245dc8ba90e322ed47548ba711f241ac5418011233a19b49eb8286a0d730645d88ba905923aa45d38719176a17dc1a4919d10e60a1c306906a802332ec00888b89d531c64a168bb494932ea438c8a49176926a61648ba918322ec438c8bb5135229265248bb28aab23942aa8ea8a0df1b9451f8cf3139234a41a88894935323844d4506b8e322ed43a4874d17662dec47c85af0662215c3d187c51126076c31b921c9a57077447c8b3c98332ea46958719176a2ea42fb906118322dea7d4c5af11f20f7c4008b2c98331c645da8fa918322e42830c24324960e8c898505f81b236e2184c1ad0201044e2ec8309022534763458d1ca0b7349454b8a171c7617bc90a8cfe9c0b19cc31c85b50e8637ac54b8a0b1c0a175282bca070bad1c6638c8ba8a083182c95e4f9f83ba0e942584f0d91ae3c3279ac77f1dad3bae2fb8ba899f7090c1bd457b8af60b8449b4ce189ae3cd42ce4c1990d621945d78df71769109e19888e308be340459c8cfb0342109a59cc45f074612aa08fc3310b5e1dfc06a88570f861f2c6858dad1146076c011c58f002f4104257830300450046008868b210900460088d2b08ea2ccc57d811f13a1004638c8bb50bee16cc695868d233a21cc008886b175e37fc3a78753167100461be8187087a2edc1648b91050e0e1c0ee8b7b183212b42588ce1246a005c5d582cd0d22004208fc43d0e322ed42fb8d2b059230ec336868317563e7c1be811f10d6) (ReplayFast.packedGroup 6 0x1ecc93d483d91ba1ea2235c8c9118e11ac74347a9918e240c7434677a6ee3b8c481804084f3262446e827908de3a1c463827908de11c40208e8710ca2e6c34b8719067a23743058803100e160c3d48fdb0db218dc4308bfd263a4a6a13cc8dd0c16232c13c8e870b8a19dc1d58f0a8cef219433b8fd48d2f23742348fe50f8e23241d686991d0e1a5c17e86a0903b1ebc44d47a980ca3c7a350d27525d916765ce8be11fae2dba1dacb7917023f5c5af42839b9a41e213cc8dd048f4c7c4b04197832e1c620e7c8e91ce9054640180af9efe232a01ac88f015e05447b48035210a1ea484e4035806a17e48524035911e05447b480af021e1a4c3208035161a073c06c8d5a839f223c0a8859d1ed10546057888f02a234320b5c64102d505460e7908f0c0200d4586888f103a1a840328693039e423c31d8d8f216e09e484283b516421dfc41e8ceb0f460a0c0a890a5044219b474885a5109a37fc4618b0f168e0dd40b580eb142a250a0a8c035161a223c40e86a1039e423c6c790b7164202bc7ed83b5214a0544040824708d2505a141c035161a223c40e86a11b1e42dc13c8a7d210909e601a8e511619073e01a8b0d039e18346b69084839f223c40e86a116421dfc47085af1dae3a1c3d1884d100601047548ae5006a1b840e781d30346068403a81e90a3209e414183789073111c7a5481d903a17dc852481d806a2c346b69085015e2c8443988770e824c1c1be8383216e181c84784772149181e02785950b5e18349f28519098e038490d812e8bdf111c8e545bfa4b6225a0f4c0710b5a157c85741518cf219bc5044035911e00d47b48865111e00d47b481e9111e00d47b481510d4242dc0578b2111ea1aa487987191862291422c91791006391c10c8167835624320a8d0b7111e00d47b48b210ef620f444780351ed202bc087869302a22c8447a8fdb0fde16d432088b5063e2a5c505896f06a60e9c8e985f311190546590888f006a3da4057866d02a21a8408786930ce6059a0f4d0e3211d05463368b21111e00d47b488f522f21c640f48151211d167643290b683d3223c01a90e31ed1059e95c908e82a307a415b4035a14a207484785fb10e6207444780350d42344484785fb107a02bc67587af1642205c983874506622d1c3d88d2521822a6c1be8a3902a20fbc448816715a22c2462681b5140212a42ce85671199054644780af103a4c1c41e80350d42423c6888d25152a33cc59083310e821e8c44b86370c761a4c0a888511e3a3a442df8947102916fe90b91ef16910546675883d0e8a1ec43d78b47103a423c01a888f0d4234446928a9519e6225c3288c4d125618ec34980af260e430454b8a9b147226c450b837d161e1d042fd8b210f46164c2d285ab0d7606d467888390c0e233419d80eb263617ac2f7824710ba16fc27485dd02a133c619892450b960c0c2584035903a423c41e80af16421e8c447806511c61a4c31d90a50bf619bc4398877260e436c1be83310b26169435a8035146a33c42554d3991f2091269ac8f906622b9240ec0af111e20746864ae58b5e376240ecb210b5e207255ac6471e9d20f60579106903b2c8419888f91bbd1cee2d38d388e071c0c2ed46a591c23b6474388c686db075447c883d0b5a357217ac699214d091e3d48bae842f1d9c7c041ad943e190418f40af964202bc0b4c7ff1a0d02be17a90a5035a2c843b2888f015e13c439b82170fb61ff4350816910ca091c847807f1c161c6454a846719e60dd41d38ab4848f326c735805082d3223c7b4888f214a06b4084919c815f2c843b280af02d22004123804082d306b40b48051210a223c1b690b70d4a1cec81a8f688e772c8464d871903d2423a352cb210eca3854233815486db223c4328f6902d2421481490a482d32c843b28e1505ea05a4070839f06ea51ec1b6416996420bd40b490a5111e06b408486a506ea0eb470b46a5a14a06b45908765111e10f446690ff27f2423c1b684710d42352403f8a9519e61a921b6c801011a1cea0b4c1691d5e0dd20b4c7651c2a05a41bd824b02aa01020b4c36d08ce3eda057c2f5214a223c0d681091b962c843b287a3103a362c2d790a1073e0e9485b90ff1de60dec057824b0e6a0104426885111c20c1c19986a105860b340b4808f07d105a63d48b0d080e2c3c5678b47175e529457287af02d20cf48e189b91a6a27647a485bd217943fe4478b211cd63da430685af035a1d943d1910108ce43fa880c8012592010287fc43d161a42dc203888f0212372c0e981b108e21b6c350863729ee21d448d8a830ea632a45d7878922ad42864478b211b1639ac7b4860d0b5e0bd40d681091b961d943d1837506ee233439a808d255221447f181d308ce1a8418386db0c6e40b45724e6b91e63ffa6c5c2f5214a223c0d6810916421d948478d8b10ca0eb485b837503d239ac23387189b17423c44790c11ed1207627190a5111e06b40849085103a4284852908f10ca362c85b4f3b8b7618ec79d85e69b1707a438c85fd1642223c06085b30c962bd43498a07141635ec5448f471b861a844848b0c903b06b4028908516421e8c44785af103a40d47b48d8b0c1623cc0209133034a4e84270481d964206b40289085214a223c084881d21434a047b45035a14a223c814c1ad02124a0240ec5af0c1623cc85042f5a14a)))) (q (q (q (ReplayFast.packedGroup 6 0x2d6c603874717ea043c0f285fd1796107c5f486e5041e44548db8b770be60e1405680d9225e3b245ed8f910682359c5038a0d1422282c26a84d31dde13a46428d7b18b626544b1818f156117f6107837f080e370c74f835b15121efc1a0833f137223ac9194435971e2ffc4328ba5041e06b4571871f0bfa2f2c1bf88611826101c58c835b1b86521c42e8341067e2a2454180c1142e269c5f48bdb204a3e4421a45fd93aa2f6c5c78bff10ca2e9410781ad17ea2ddc1c285fd10c2304c44480ad15ea03fc50380c11af62fa41d389fd9d1a259a4c9c9931511275688a82b491030ff42b7457d83aa35720d6c57d035a1dec15a41ad8c163bb40d6457d91e60ad2270c7690c1607a42d7911510c6089c0288fa909e214646d49436835b13842c981e9026e218444080c10afa322c43082b7035a302c5e28be317aa101c406c641114106b643082b710c6203466e8cd71f16101c4ea8f75035927565bf900711431a0c18f480d91422bac4c489d5101a2f224eac7b31e023bfc203859093132f9c5de8b810f6647a2450c82b14ca32ec45a8a1f11421a0c7958be71eea2ef2450cbd91776101c733446587ca119c23280409103065c2be481f875a2232270c81f0c162234999860b0a32145c26384e0903f182c4468a7f00e2182c446855f2a2907a6305877b11e622341d681e88cf7026404a86a683d316bc479877b0c16014464d8519098e07a4270c86309c110d682483c796b2187215ac861103e21945d2843515123ae460682b5152219ec5c742b590ca2e941e38435151221945d28bcb1826101c15a8b77103e182c60687a71c76071c3c0830f009e2fa4320886317fe1b9c1148c070e86394c27189d4903f207c5c78bf510ca2e946098435151a28e45448a0b1f5e2fa48978b770c2220f65ed93d3255a133c2c989fc903f21945d28c0d086a2a2475c867b9ffa3542077c0ef01da30ba21acb09181a1e9c44788930c822fa4060886528b5071e0e3898914c6071c09b8c8b18ce10d433d87e190ca2e9233dc137111e08a41e3c8631079071e0e38c8b197e2f6a0e3c4350452071a142cc891651071e63387db1ab60a140e383c719e22efa142c7a71a05071e4c48c8b1a0610d46338d5b1b16223c3ed87e30fc222244408b2316b62f2c58c8d99204a2a245418a8d1d7e3ae45058a17134e28e42678e1b050a030440f867b126225e468a85930d7a05940e3810310ca228268ac3a725ce345427888cd2a0a0dcc1ba90370081207e1d386b50b264b9c68a84e3119a3e6c2f442859d7e2d6c59187e10fc61f6c6d78f911b664ab48e0861f0d6e149c40f80b302c206241424daf97d22ef446f89f89b171f6c5c78cf116f9356e6338475111e322c2be8cbf886a26243ed888193f23734596888108e22a044684c67886a340c4c487db10de319c678886117920adc11493030e6e1ce46e68b2d171a32fc278824908e2055438c4d0d99124d3a633cc8b161321846094a01a092540450a4285926e0a148b549f991924b14463457d90c620f415b44359916340c500881b1a06322c50087db0afa33c421a457d8fba340a21acb091a06322c500813718ce01946868be10f4e10d45b781c517a617f433785bb0d6e28d467989b30afa226430f8bb107de04d46a544359a06322c500813718ce01944c487db056e356c1de8f250c22218c0278fdb1c222ec4234843524460dd473889f89ab72e1c6818b091eea218c8a34d119fb63842686cc670c761f745f04d0399161f6c7318c0d00ca04dc5f18bef10c2302c31d8865173e33c481f8bc499e3237c6e84ceb8dda4a6a64fc5b51f61322e3ef910f04171f7c432836f203e082c1d3836f12ce114c1b9950504920dbc4c487db0ab6069c596420b8fbe398c4588865235a03643fb8b4f15ae2c5c1b790590396101c1c08bb3018241442da864123aa15bc544885b068226e42d8820b04522e22313c7db0c4d30c66368c9f24b12c864b38aa926cd2c362718f4696132f143ee8bc2931321844c44a7d81de4882504cbbd0c762f22500c7dd180d26263b4836f131204dc03287db10ca218c15b887d0936232422f84690e32222419e87691fb6520440d4989981a1f743b48c0692c352bc60249438fbe3ac2322c40d2122439a19ac76d1b6d0c2e22f83a503ba3e7c25682cd066900de1bf830b088a1fdc01b420b8406082c1bf83c1169e2b5c58b89430c8a191c85e892b0a4e266c14f8947152a2a7452b89210f423a042239268928f26a449b8e811f45250e5a78ad7162e083c5fc820b06fe0f046e18a83151e32ec4d389211352250c0df825f10ea218c60449439e62188c30e81430d0e3e72486c66f0cf2322a481c6810d0a24ea1e5cdeb1c7a0f2a057ce87015d23765f18e63225e2e7a41ecc1317962ffc6068f75171d04de43181368dbb191c4974697a5360cf42348718826f20f409b8e8710123f6c17e8805118a22c443082b71036222498e8279112a2a244b7833d0d2e1c6213cc3ef07fa0f9438c4137907a04dc46e860b1a06019443088cb21c236bc18180410b46122c36c929103b60144334855f0a2104de4818469107a240c1818137100e29b209bc2b70e320cf4458888910c2219441e8903060609e430588dd00ca206c7ed803527f229bc541889b0c6e400c36e86d9186e068c2d185af026d240e46e88ca91d3) (ReplayFast.packedGroup 6 0xff419e8349112e098400386510c8e058c7a486dd07ae03ec21e833108c62f743388c44800f33cc64783fd112e15340b682bd0056183c4d8833d122a24bc4b58981017e001412780070506186400481eb07aa0f6c22581448c3305b46798c8f057a0ff444b854d0c1e00ac86c4007800e435a05fc16d005633cc64783fd112e153415e860f122a25ac49582610c8a26c419e834911f2077436e82630e76272407d8b3d087a455c6b981eb017e18640a2807d202509866798c8f07fa225c2a6816d00561bf4307833d04c237b413194011391191637e84c90c8a527c60446458c8a292467983fd112e192c93c4a4999e6132432290fd17e119162648aa716e619141fe8d2f067a03da322c4c9154e2924447834907822e2c47c83a30c892a9e5248d2f19e60ff444783c1112e1b745538abf9e921cea553c8f906920df432280fa8e770cf4307816d005633cc1fe8897191e153413189c91a5e313a36eccf307fa225c697833d070e0d742e4873a850705b46798c8f057a0ff444b854d0056183c14186dc9493292461784c91636159c0b6802b0c1e33cc1fe8c8f112e153415e8abf17ca191c7e38aa6985f13246798c8f157e33cc1fe888f052e40c255fcc33006929262d388f902da080467983fd191e225c3d186371ec62134197858f006a228ca35871c889f00a432985c9089e24ba4b4c60d025920be0ee82b314ed191619888cd185e34d2159c5a71ec621547b28063105d05b6697833d07fa0d84014860f136233cc64788970a9a05b41598645122a25ac4e4878d07aa0f6c0c980b323aa051239dccf3191e13244d8833d13920ab4620464599e61ec4647446391f23e7a159cd2f067a0ff41b08cf30b92225a141ccf307fa225c3238c8f0a9a183c4d8833d14920a0a0f7ccf307fa01940f78cb923aa2f8a141c263139107be55080650c1e34bc67983fd067a323c44b87a303de00d41418463194a0d747a48a5f056619148ea8b068c8b0cf42e480d3089f113c4e442b38b920aca231c8e106920df41c380fb06621dcc39d884f100a01042318dce850733cc1fe889700ca132469141ef99e60ff444b80650992348c4b48cbf19e60ff444b8c8f0a9a2a84470860f136234bc19e83831bb62724652835d1e9219140f7892f1f621bcc3c6803507aa0f6c21e80b3121e2c4c3fe875b050525a665f8cf307fa225c647854d00ca183c19e8abf15fe2ef44e486f50f6225a265fccf307fa225c032888f200633cc1fe889700ca1324697833d1a460e0c627c5c906b930be25593ab02192c763728bd0955b2c6c56d8c2e88c3232446384611d0d0bd617a90d0954f132456d8b1b0c1e26c48ab8d73053604f46274aa180ca33cc5504969936240243c68968949318642e081eb256925a67c483da84c70af49ab8262899325a426480651f5e02b241fc7151fc5132667984c9107e43f484f483f99e61bdc26483fd20c9132626488f712d2043c6978cf307fa0cf441f8a49276e46cc3b1876b1cc603dc5c44a49899225a40878d2f107e218c1a491b50ec61daca8b483f87fa0cf41be83b907760d7452480d9213113264b4810f107e34bc67983fd111e0cf41a483c1163a426c9db8bc50ec623cc305888d06fa0d7455680d916fa13245b24969907e33cc4478969200639d24b4ccf312d22a82524c3fd067a0d74556901092d325a45248aa695cf33cc8ea4aa79a5e33cc5538df510c61d8c5ef93b717c52a9e1fe833d16d203dc1148b8092d325a452490e49543223c24d8e74949333cc1fe91d492d333cc1fe896923aa2f824b4c33d0dca09d44e4483f99e630d443180348dfb33cc80c460f99e639d4697864b0c822d0c59f86fd16a6043c4b480d9164e173c3078d2f19e60d242648b2b15422cdc3b48eec89931dac18d8df509921ecc41f496980f601e403b805700a601541fe833d06c2218c51d820f1f5e2caa37ec6fd0b662cea37eccbf16560cf41fe864119e6323c3d1886f167e34bc66189c912d2034c1b082010dfa2d1c5248b3b0e3a17dc8154969867a27246798c8f00ee014c4d88aa712d205143c692b4954f0cf44e48b2b15ce2a9c02a8d2f1302098c6ed8b3722261ba43778d03968e1c6c5a542638dfa098a65fccf30c8229ac647886f136234bc1fe833d070e0ab41ae91570b92437264dc065160d3246039806f0cd112ee25d861d209214f4261857109ae3fd427640e987522aa200fc0e9003e486c1ba4c8b815a2e3c1c38c1098671d6c06646718ece03322cbc5970ce21ad2584cc0d16122ffc5948c0d17ea30447248e430e821d546039053171d2ca65e58f851652304443b838326692ca66068b099f0a273c6084aeb9d161c7241bc675106d15de27585710aee1872375c6eb15630d0c5374a85a55e2ffa53fc915125e25ac48784b923512996a8294f506e929365c08b9704c22eaa520d1530ff6111452647bd8f7a290474b4a1f8c56287c64886830d562f9a4c9ca2d1b26264c33989f50d562f824eac49b04ea2a5c50585d693272f8c3398bee92c7190473048eb95b21efe6c2925c886b16a426f851883cb3b7c2fa84cf0d6a2a1482441ad953628e454b8a1714163b7c2fa8d0f240630ca056c863086a06b45ff8b8f10ca2e945848bf5021e07945f48c070e8e083c5ad8ae3164617f45e5818f181a0e9c056418f9326277a056cb2315c6)) (q (ReplayFast.packedGroup 6 0x2c9c0bd8b5b04de2d0c18d8263169d09be59d800716a60e64593810f167e05ec5ad8683061e2d5c04f8b2b014a17d49568a371416285c3c08611009e3b1c137904882f72c9c0038b530732043c59f809f16560ef459d80a5026e2d0c05d85f5255a28dc55c8a1710ca237c46d817a81472d3c59d807700f2015403d805300ae0e6475d80a3014a30820bdd08902f50f263558b4e8733027c595800704522d4a187c00710c22d4a15ec7fd13f109863b58284844b1a3c37141ef8efe16bc76b8e8701aa34d419888030082075471380630dbd02be47086a51db2200c05741818662060208fcd35023e1f246694181876e4b1a003c007057903a61b980e906f505f60ee83a30c1a1de469e804f1eba3b2c07e843500ea06040c189ab0082168c7c68224817719bc33c8a6a800f05f45a1841f000e2cdc1c18b2f013e2cac05d8b4f04c22d6c0f78b4b269e1d9c64441ef800e2cdc1c181ef165d09860038b3707062cbc0be8b4300f601e403b80570142014c0528055167619e435d8a3319760c3c1308eba861f027c5958e35269d09860be8b43014202941308b3a81772cec05d817d1686028405286790d7641dc51940bb800e2cdc1c18b2f02fa2d0c04f8b2b00f601e403b80570142014c052805514d62cec33786bb146e285c13d80eb1a8a307c75d4007800e2d3c0be8b4307923922003c17d16860c3c5978389164e001c5ab88ef083e027c595833106fa01ec03c807700ae014c02a88730e82013c90b83351d7637fc5a387c310ae172c2d58cd31671001e0be8b4307322d6c00386791675001e0be8b43061e2cbc1cc8b5b083e028405286bb02fa2d0c1c48475013e2cac03d807900ee015c0298055146e28d45198a17000e32ec59988b9116a01a42268ebb1676274c2fd895710e61c9405d441f8bf62cea1ccc09f16560cc405080a51162238c6cd8b3914d619b41f7863b2036225a187c09f16560c3c5a5809184864bec048430f82fa2d0c30081ef9bfe07ba0bec17d061e2c9c1c4838f165e2cdc20f809f165601ec03c807700ae014c02a839910e6126475d874503dd12663ff8090889f1dcc6964399813e0354595430f82fa0df41878b2f07062cdc1cc841f969e21cc1e4c09f16561d3c3a48d0287330df40be830f165e0e0c59b809f16560cc447c8d2b119a37f4417430f90e6027c59587410c0e2d3c3a781ee84c319e46a0409f813e2d4c03b807900aa01ec029805704c23aec3a68873013e05f45a942839b363a1c0ee8ed4822b1d3443a409f8506027c5a7807700f2015403d805300ae098475d8115026e0c3a08ac09f169e01dc03c805500f6014c02b82611d760454187cb5b04c71aac2e74115968622c4535863b013e2d3c03b807900aa01ec029805704c23aec3a580a510c628ec3d98eff038e027e130809f0142098c59b82b7021e2cfc2da8641222a2c9c1c280d9022a17cc1d391b684c70adc203837f079227646798475111e09841278dc303d2043c24d426184c22cbc1318b53070e0af68ce8b3a856b0f7c596426384c60a0e4308b5684c7098459d8b2f056a2d0c1318282856b098c12780a3014a13845a781c7105229a475c8ffd0b9d0a0e2fa864b1076501a131c07b00f201dc02b805310c61262130c26110ca2d4a130c17d00aa01ec02b807900a601dc4358df7147507be4358b4683d724e4835417d8bee2cea0b6cbe71e8e2f62056c3b114ed005619580748027004c30582b5002602b447980148027004c15a41639f220792009c16317ea02b443080130efa0c3c58c841f02da1f840b180ad10c22c640098bcb1826370c5468a391512282c0b180ad0efa0c3c5f48861182620f45fa416397ea184443088891632058c0b6ccf5056d058e4308c130c222ddc44485f317ea218c5ff8865174a2bd45038ccf02c608a405641639af602b41dc888917b6301c08786e51e5a2fa44fe8bb8817f34bc0f780bf02c6322c82284c903de02fc60881631a5e0ff419e8c8b06ba05b45c7820320422c8c3078cf3112e034c227416383de132405f8c110692093c0b181eb02fa535439d41eb82c6093c0f780bf02da00ac30789b119e60ff419e8bf5196a323c44b82bd0a9a24544b582630c3200240f590e882fb07bc37e80bf181a0cc42648c1111f205f41be838916ee34ac466877f105d05f60f786fd017e30340b682011a5e0ff419e835d06621dfc62280d916ed058e0f786fd017e30342648c11136234bc67983fd067a0d2444b90ad02c63d245fa83d70712535421e8d2b16ed02fe67980bf049e37b40be40bf84c233cc1fe80bf112e34bc1a48f930dba2afa0beccf3017e323c1fe88970a9a05b415e802b0c1e26c419e891512d6098c225844315fe0a0c30c800902f9098e0b689b122ae07ac30c426199e6132405f8c8f07fa225c2a6816d057a00ac30789b1067a2c6c5e3844322ae35cc0f5816312561e3413140bf8992001c58d864502da26c467983fd191e225c05f826122ae07ac3c6816d005633cc64783fd112e153415e860f12560cf4131d013139109860b6802b19e6323c1fe88970a9a0af43078645000e02fc48a89c50992040c23a8d2f067a0ab4131839906ba17244e440bf89921bf460489b11a5e0ff4447833d06920f040ae865102c63d245f883d706fa23e40ee843d202d001e322816d040213244d88d2f19e6) (ReplayFast.packedGroup 6 0x33cc52b8319112a0ac496644818e922a7c37687e5116e36247df8c2711062a5c54a8a990a7e15c471d8cf314ae3a3c6fd8873112a4b3441388250d660ac424082570b7101e637689eb0b9e066c3468fbf00f213aa54fc6ed0fca2ae454c8e950f9e0b9454f8e7695731f947478a4f104e0b746fd4821838e20824f8c04108ce156a491c03511251fa61bb8375045a248a068c7e901a104ee4f889ed029e0824030813b0ca12ab618788b895571ec43d78398954f2fc45eb94dd0cde01945f24a9faa1e299a53fca3903c9006e51b801a94d718642fd4a5f972a16ec5cb4a49963a2f4a51dc60f0731287e2e7839894334c6c2554a138c561a0c50f8be2800f001c55640398072001c53f49038072001c48141ad807206b20b5c039000e05aa077c039000e03ba4fec039000e379a4a3c039000e251a2fec007007217f24e9c00700723cc22bdc007007215ea4e8c039000e274245fc039000e22fa02fc00700bd12de01c84b684ab001c12a452b800e14aa4e2c039000e375a4d5c00700723462019c007007200ca4c0c007007242f21b3c039000e0d9a4abc0070072384a4a0c039000e2bc217fc00700720bfa0adc039000e056a49dc039000e44fa0afc039000e057a49bc039000e41ea05bc007016d24ce0038a5e8457001c11549318072001c9d84233800e08ca497c0391fa124b60038c56925700e40038a12839700e400381ca922f00e49cb4111800e00e40884657800e195a48ac007007252fa2f1c039000e178a489c00700722502488c039000e3fca487c039000e3e22486c03922b9242e01c80071d012276003889c8823001c2084907800e00e497748d38072001c7f345c18072170204dc039000e026a41ec039000e2b1241dc0070072450a3f0c039169907de003803903ed0c4e01c800706251e3600390048ed7001c81145dd8072001c2ee473b800e00e47e346fd80723f0236ec039000e40ca35cc0391f0d070601c81c08d4700e4489400f8072003a338c0391221194601c890a8c8b001c01c8fea8c3300e4487460f8072241a304c039000e30b22fdc039000e24ea2e7c007007224da2e4c039000e245a2d5c039000e24c2043c039000e021a2a2c00712291136003893280c3001c030441f800e24ba1e4c00718990e66003892a861f00e47e94309800e3fda178c007007224b215fc039000e36f2141cbbf121a2eea137c5f51c0909ae18d911503d1098e429936306650916306923882f72e2c5fd8c0f1ed2300c70090ca82170ddc184837281871dfc28740bb85e23322052c86f10f218245c4802f17f1028e2a2859a803700e461d8eef0035027e93e8bd0812346745bf8e5d17a900fe4728282807b32241b9403980722c6c01f8aef0c0a00f40858afe807b00f40518b0e807b00f458b803916361d3c555403d80722c6c01f8aef007a2bcc04f8b13052e024457b40a380722c6c01f8aef052e098a01fc03d15e600e458d809f162600fc58b8b03155646743a78b0f01461c6c57f40a380722c6c1c18262807f027c589803d15e61d9c01c8b1b009e2c0c8ce803f01862bfa01fc09f16261d9c01c8b1b07062bdc1218d45242e4beca7a403d807a00e458d8753161e00fc8ce8b0281433b6c03ec801267d00fe01c8b1b070e098a01ec03915562c6a01dc8e5048a0c2a01cc03b007e2c0c01c8d7b007a2c2c2d985f5014100f658181371646027c58980391af600ec01f85b318a217c42fc868315de2c1c43280c115ee2bec1148e6b04d100e604f8b130ed200e457f8a6300722bfc503809f16262c2c01e806510ca237c5838af7225e3584577403d82f62c2c4308007140e2c0c2d985f520d22c8c33c803914662a0c03e8a9f007e2c7c3258ec725a22bd456888970d6e150c15f403988ea2a0c04f8b13007221844328229163e2bdc0f48863186a2c5c3d98b0e80732c2c15b898f1506281c581809f162600f401c8863161e08a44308af3163e09ac3258ec70dfe2b32050c5e91a66029464d8b22813f2c0c01d803f013e2c1c2dd80a11646028c05281370be22c2c50a8cf30176234c46f8b1f15fe18ec6e1817b90ca2bda05dc09f160e16ec01d803f014602942f88a15198602845918137161602ec0bd8b0f0e8e2bcc43088651e662c7c57b8af515dd05ee43180a3813e2c1c2dd8b1b014617dc87b40a381762c6c3a28b0f0e922c5c04f8b0701422c8c0518b1f04de1bb4435817b15ed09be01f88e111c62c2c57f85fb0cde3cec131c86b15ed05ee0518b1f01422c8c01e803f142a286405f8a4f15f61cbc3ed8e728143027c58385bb007a00ec01f8683014217c205dc09f160e16ec01e803b007e2aac58d80a50be228645278f42814b1a0c3378013026e2c2a051caab0e8a41c204fc09f16360194591803d007e17dc62880a19432293c67f409f8e3e043a03dc76507bd01e63f78fbf097a220a03bc6f91731015e6908bd880ab1a8c44940538ca63eca003c00716a60e64029810f167d014e0bd830f16ae2cec0038b53014202940298b43017618ec35c8a37141644bc15b4053800e2d4c305800716a604dc5ad8053000e2d4c04f8b2b0e821df40514053800e2d4c09b8b5b061e2d5c03b807900aa01ec029805707323aec04f8b2b0756218c4468a3b11e60f220bdc30f16ae01dc03c805500f6014c02b83991d76001c5a9809f1656))) (q (q (ReplayFast.packedGroup 6 0x1adc4808f331b7d0b0618c8c13142e05b45058fc310c62ff456f800b001a134c37482c1096d04164318bfd17b20c642b48a9714160bbc7e18c1300ae041c50b816d15323a3c75c8c0b13da04143db805f09da134c37485d905830b04845405f9816304c56f94af00be0f2a177c4d50c7e3882083ca9513662a5c50586430bae058430f410593da2f6418c856918262a5c50b921101d605b454e892115322f2402b8fc31816218c5fe8adf020a1c245ba41058732282c61880ed1256182448687ed088a25bc177893b0bb2041c082848c8e133ae418c8c0b10c62ff41d6872d180a13b4114886509a61ba4a4d8cd70e111cb66058c13295e1d0c3f446938d260722395c90b07311a5e69885cf27c11a4e2d589788adb166c0308a048673218c19c447f97920c6460980c129461c6218cc81b08fe0a1443188650632237c46d8338863304dc5f9806509363de45ec831916ea21945d1914d17920e9c678845f100e3b34465431988fe3ccc431895d10ca27e41dd87fd0671059e09b8167063111fe3b4881a8673071c19c446d981e302460186ed0fba39f2041c86310ca020c336847f08da004c46f91790e3209840328c930dce208c72c8a831112510c03b447f88fe22c486a8f9088ff004c03280830cda23d4349446da78609843d988b11f2219b47d787e110ca01dc7fe8a3d18b631c454589431c96224a104c99d0c11020e23f80831f22236c13082090fc2044414181c70f4e218c6498ef50dce299c6798a5721f2224a130c48117dd0826041820910c6324a128c17720d50826130846d049e020c088847f1f22236c141888f0dca219466a80770f661d0c61b840715122a2c9ba8eb91c763a3c9368d29196615b41048697179e19d42fd89ef04a211b444181c70e551a5e71d85bb0d0a25bc44183410f1a1cb2130c08304c23e4230dc0d301b628ea041c08300ca004c060871910ca001403b40838452020a23fc8650c3611fc33686971f221a4e3e38719056e0cf4349469780ca0304869461b9f5e19b423f861b1f211a4e4318d6304ea208c01a8fdb2535186e93786078562232a23fc2830cda181c349871907ee071c3be806508fe044423686ed10c631cc15b88cb0c2e186c34b446d97da11b45e947e1970611b45bf477d8026071c34987190c0e46bc141447f8cda11fa349c0c10cda1f1c7c846078c0e1e9c5f746078f4e1202236c6790cde004c03281108633232c463846d10060c622fec4f30b4a145a147c28d05960a3a2f2c3a91eb917165c0919d070e09e64358b96837f1dfc30341578eca1ff403d9358822304447dc4151871639040a881bf1e1e10241e482ed0fc105466ea889482230adc0a881c717c6218c5ef8569026e223c2e2811117020d247fe8989147a316c6388a8b18f6055c65c829308b209e20a8c5c502222e044318bdf10c22f9c4328b9702a22ef43498e9e82a321945cb8111170244545b4838510c62f7c107886117ce15a446d85c52652291c4df8c870e32054448481668b8b218c0888cdd17c615a45c08bdf11b61d043a382bd17c115a611c8bdd022215a45f181e90ad22f8c11c8fcf17b915a640b8569002604444328a4c8afb506c2d385ad0afa01020f5c3a712ce114c0f593668ad30adc2e288630d262f9c11c8bdd02222e045ef856917c617949948c5b151617f461a8bbc8bfb218c5ef85c517ce04445c0823917ba15a45f185e5265228f464280130bfa2f8472f8dfa8bfb044427045e582222e044318bdf0e8e13845f0456990c62f7c2e28be70782004c0888b81158e33743ef8ffd23ba28f462d8a3f18e22a2c5338c7b1286396465c8e77223614fc207830d0ad20e644cd89f3053e003429445c590de405211cc013179a17d43548f9104ea218c5ef811110ca0adc4308be7093601fc38c85c5074e259c0758d33142a330c679916f047217922e2c86317be1aa40888b81158e2ef46e985fd1b8618443a08a89151a0c6e5058a1714fd044643790150221058e07580f0822326bc088849b026e004c5f3886317be1aac5f188f30efa4102088c5c516d23ccc0888be311b6218447a8bbd0efa2f9c18d8bdd0b8a2da430882b71b862a245468a0b142e28e40b18bcc822321845f3831b17ba218c5ef87b304522f84355801311be2ef415b8acd15123ae45058d2924da0444510431b90c217145b4831b17c604dc009886317be2f9c35589af84522f822e2c2b710c217145448be710c6248a2e2ca0b22422f32111ca870445054638c8a4502a2231a23fc8cb1a8e0ac20b3c4691192163c2e2847f035e059a4c5c099012a0882177c1f303ea0bba441c5fb131608d2033c80900cd20964d98a148e2f334c75b46b38f9222ba356c29b0532274a2dcc06113d113ae2348d051a9512066dd8bd48633088438b8040856311bc536416fa7ee2e92051c1bd1255000e3a4800300f31bb43f2919b116a2a5c54a8e3b14ae1c9c2b8842480071d243f28079063235c40018a5b14ae2a2c53388731126209435680a280071d2454f8481033617ec4c585c913f618243f28425259a000c5448a8b1c763a3c6fd8875104e07c412b823480072254449816f056214fc30b83c9000614a218cc749152a2a646798a571d1e21cc4498425104a14fc359859a80f312043a48a9f0fca27fc50280790b9e26bc45a88751d3a4f242238a9504ae) (ReplayFast.packedGroup 6 0xc5c3d980530d7a054441341939e46225c6e192012865059e46d816680ab015404d80130c96219443182b704721c6406081110b6a19cc1de83191782064c3b183bb140e28cc7ad8bbb0c220f2a1ddccbb134e22e41dd88b4863319cc2da864b111e370c2038a8915060c7c5058cbb134e22e461d89a90c3a187c8d0843d0aea04d477c85cf0c12447c4f18cd900ea0c640ae85db028612e429e83411f42135a0c9c0130e32030408886730b6a0adc4318bc31782064c5038a331eb62eec308877b079717d40b181e4832719cc65d89a7117230ec6d1861f032627421dec719018204442da847511ea07ac1f791d5063e2a0c65d89a711720eee61d861d0c3e064c2ba89d084730adc04d90fd150608e415b833d10c6219403f8a6f04523f6a11cc8650471015604d8865077a1c6402a82398b6a08e403f40558136192c15b83bb1512282c6e38e63077a1c641fe8a83134e004c447886510c60154582807f230e08a47d78993022222d46e290f10fd61bf442585f51cad0ef604d801310c6192c06081110ce6071a1ddc863077101563258a97152a282c67989b30992225c38c83ef0182044446e85b50ce6187c02a813526cd0c6605981610285071e0e38318828b051466c86088773192c491433981b205aa18cc8b505ff2a54177ccf3124508e67d7823882731e1445a409b90c6219404d8769021e04445f58bed10460bbc44781391459026e1778beb111e026c0878bed145a0444411886502732e642da82ef17de1d0c37287b315962f3c04182ff22422dac1fd8bbf186e101c94d926120de2a245419375067e0d042698a4b14ce3ae44d38619122a1f9c30f81390bf50bfe37287b3140e28345058a6f18b62a2469483511135026e1778bef17d61ecc04d882305fe36ac3088b6b10ca2d045cc42ff813604441778bef17d61ecc5e782ff11d6004a17fcbeb05de2fbc432828517322e0c7ba8bbf074e237c446409b85de019404d801285df1dec177810f10460bfc5fa88db10c60adc5f583190c22207a18ccbed0dca236c5e7891f16d6448466781671e5a1c6217fc2ef17da043c411886510c60adc5f586e505fe247c0418bcf16d64ee48908a07141635ec5378a89209a50446e180eb218e2efa17fc2ef17da0adc458810f1046020c88a8bbf080e3ef418f42ef81062f3c3bd83190222208c17793bb10ca44545cc8bbf080e0bfc00991c5063e10f43ed83ad1a0e2992177c77b05de2fd417fc8db05790bbe17f8bbf0632044448f8083179e21945cc905f05dd0bfe18c8111179e44544328c6123a6281c8b68d7b00263d1c17f92108633020c5e780650182004c43287191732132450a8a95063244549dc904d20920bfe07584e305fd0c666e28bbe85ff0e9c7bd837508ba2002177c407159604444118db9238a05ac18f80d3088e111450a909304564842160c345079a194445e86890c1105b6293851f053228ea044c6510bba22f202bc86100ad017e30c899e80af015c02f808904521382044c05f1f8605b4114808882db0c649ee408981122dd4308831918262fcc02b805f10ca2e8c38f877b10c62ff45ec8005176e03042b4849b0bea058c18d916718763724849815a8113022418c8bf3179221945d1847f0ad2126c4fa8de881130c6402b805f10ca2e8c4318bfd222a23d45ba80d91f8607a45f982c1171a526c1c283a705de216c19e8bb70182259c0b680eb142a0222177c35f136a465c53742c18452017a0f4ca9109c1017e02b877b00be182c776805f00ae23cc305877b111a065e1d581e880bf0c6408785690b6a015c3bd886317fa304c5f9849b13ea2f6473c81971746058c02f8e0f0111065e73c8bd9021e0c645f989f5093615a42da886317fa301437280570ef6304c1a48197171a526c3a38ec909a60b040b1805f011235241d68d8685832fcc56f8b751ebe03646238a071ace32146bd84e924b20bfa0cbce7917b2043c18c8bf313ea126c2b485b510c62ff402b877b1826058c02f80891a9203ac66d416d863215a42da8d2f1fc20d8c5db83ef03d5015e02b80c106323ebc432945c813703047d7819680bf2a6c51c8a9706361adc3088ec316e9015e18c8c1317b2302c4318bfd0ad2017c02b8a9107722fcc73c8e05013630120b1ca15142e330c54b8e210bae134c4a0409b8632304c0b18cec80af017c18c8c1300ae15a45ec8c0b10c62ff45c6886519ae2e8c0b68b750bf203641c282c1180a25841d387e901d6484450a8a3f198634bc624809a858321945d1816d16ea036402f876918ce2f642fc83191826015c45a8a6313a905b618c805f1826015c2b48bd90c220b0417787691bea2fcc24d816d06372a5c18d8a9a85df302c431831918262ff41e58c048583017c1dd831910ca08b4987945c80bf0c64609856917b2302c4318bfd15be2f241608a97152a017c75c8e3b0be617e45ba82ef180a0f2c53d822d09c60ce45c6886529362e8c86f85d106cd0ce63c08865009e0ef4146828f2982453a177c22910ca0ce2160c3190ad2304c0b6cc6722cd041604783e680bf302c18c886318262a5c54a8a1714ae05b402f87eb0ae23dca02fc86317fa2f6418c8569152e282c1778fc31826015c0838a1702da2a6c51c8a991d1e3ae45e48c0b15be04141e487b7062a017c16084ed13d627fc6338ef510522e342cd86a90c72)) (q (ReplayFast.packedGroup 6 0xeb613a84b7075a126a05bcb050b9e02da25bc11117ca0fee2fb8bcc875b0fec1d6827502222f9425b83911702130c5f188f9066208a426487410e8a215424c8be0899304444398be4898704444e78be4896f04445f284b71bee2e0225bcb6907f6011413a43fb875a09d41be811117ca2ef41c6838f17022da44358bdf07f606fc5f143ad896e2f7c1d6811117ca2e047cc8bdc896f21ac13a43ad84ea0eb424dc86b17bd0eb613a837d02222f9424d87410e8a2f849a783ad1a89126e0888be51c922f7213acb9702222f941c38b8107062ef45e685f709362f7413a8be100d22eac05f8a9510e61d049988d4d1c4a2fa224dc11117ca2f342fb838916d20e1c5c08383177a0df424d8be310e6307c04984a78e362f8224dc11117ca34ac19888f9119a493c417446b866229da13ac275179a04445f2838717020e0c5de888f17ba126c37682e715122a5c72c88971a4e2f8c1f78be90662238c59c42e7941625bc1a7918484f304442e28be484bf04445f2919d179906960888be5179a1dc442b884d05ee163c02081b1034a3a1c3fe8bdd182e2f84439874d17020cc45de8f711ca22e5c6318b68834b1dc442b884d05ee163c02081a5036219b43ed8be9063e0fbc12f8bbd080e09e212fc11117ca2aec25641959d0e24120c4c25107c9051646b846b0846232c4048e8681670fc419e89db13b226e44d8835d07aa31641738195016605840a2416587e20cf41c18a97152a2a744dc89b11242376c1ae887507aa316424491cf090e097c0b282db031202cc3e9448d852e2da223fc869172d11467018c6505610a1623488031d2208640d5828481531dc405444158946129c1b544118e8a2f7a1fdc11117ca1d3c1e5d10b17990ef64338be68777301c0328be0876f2f7c0328bfe876b200496743ad86e244c21d5d00f08d90e9e0d78d9c863b021c22841c1946e2a2454b8eef0d6a224c44b81c10a8e104218ccf211b350aee4b78644856f1f144944285858e2cc41bd426b9d4a1ff467b82170b160ac204dd30b138d0006005800101350636243818d091d009e013802b04d909a60ee839f0826114c25688f90921097628f863f0c3908ce1db8f6684530e6c2d685a7119a41fa113c6cd1dc9082e1988a4283d712a442084ac83d323e43b98331253e49120efcd25170d071e3278774832f30ec4e8418f8c3227da0b3c3151ed504de3df9138821f01cc2e140c183a603f4098405586be26d44de8a6f199e1bec2ed404990c60154305804911e61dec446818f032d012602a813710ca012438c801302ce03045cd8b9f17261ecc10591ae8183223c02a81370092059c00987190992030454a8229021e284c82e4193867a072c1c0802d224e2b0a0b3c055026e012454882b701831c64134801280930154060804911ee059a024c88f00aa04dc0c980c10222190400980490452284c0e3404980aa223c0c9886501820444320804903d231e45cf81df178907a602a813700260304088864103d2089c5ca404980aa223c0c9804903d60adc113cbd116fe3dd45dd41eb911e01540c980c10222190409b801303d31a0c0e341df9b86101c5448a0b1372077c89085b117a2083c5bf41df9cc62d7c15d8b6c83270304305826b0b5e23cc432818f03261b6437081df19224ecc0bf81a32379064e305826b11e61dec446819310ca030409b86a71eae069477c8b5d12b5064e2d7809703be3d9484b8f8c831f1dec2d781e92572089c2c585b682cf0e9c22981eb06ea0dcc20a841720d60fb417c8e6c82a304f406e8671129904ee4d38c3c824317d4824908d0986053a04dc5b909ad020e5448eef2146048202ac0550276020c1d6809b02a2230c4ae41518136020c1d6813b02a221f438a8a6482a304ec7ff8082813704ec04183ad00aa026c40381278562299204dc055013604ec9978055027611c436b409b91a20152041c8650136192c02a813b1592020c0938065022247544478cd513be218ca19412791261e8c093408380aa2b2404d864b151a28e49dc80830b3e1ad42c98055151204ec03281110b6a282c2ea84cf142e41242718769050a4b9a09dc13b10fe0544443813a82a301540a88ac900ca04442da809b0c96059c234871910ca218c15b93f9067a46fc50589b912de46ec3728de082cf08e402a41518c2204ea0a7c5f52092343c7d592ac8277059c44780551592020c03281110b6a026c325886510c60adc66a8151032609742da864b23aa2a0c4d3861f0c3a2a2471d8eb906ea0dcc075822d029e17d45248bd315862f446d28d551d2e063c25e813b0aed064e20394331786064c3d986e506a24a6a0a7c5b50c96475472b8a8915062a3475c8a0b142e38ec4d38a39195a1754846906904f6187430f8597238212e45248bd317a236940c4814f04650546431886500aa2b240b383ad0756054212ec4691a221c6211cc8cb15023c820b3c05511b6059c22f83a7207a0fec18e8b111195059e02a81670e32236c432886300ca04442da888f056e1dec446837d075a0eac9dc83b51fae1674741825d1549064e5e28bc1031e2f0a0a8c05500ca044404d8151178a2f045e18b9316fa083c0c7415198f2015403281110b6a026c325819315122a2c5468a8f14163a3c51c892111ba3cfc0a8840723d62a4c15d8b5e82a3192c5b08b79156e2e6c30181c50e96) (q (ReplayFast.packedGroup 6 0x1dfc03285af0c1a3a1c37086d90a3205fc2af8668839b1ff4445414180922b6c5da8141027a1232098c0490e822f1c3a68b7d242e013c21e860d0be62cd40988ba708d22f2c2d28bbf05062eec3a081cd09c61c9428988bb099e2a5c5058867299d07363f88bca826301244358b930e82485c3068bbf0be62f1c1e0847305ce4072097cbbb0b6618345df82830e820ea42c38bc310d62e4c04b812f087a0ac42338bcb174e1fc439287231fb904be1d48374803f013c90b886b06e20de411d84c71c3a04c409781cd003d131e07e84c686f3013c14683791c32086c263cb351e0a486a1b8d217009e469459a8e1d0b4a15fc1b88517098e0a3410d921a85cf0e0c1be8f930b8a52543a28bc100ca2efc4338bc914120b9a2e2c741007b090c01e42e780ca005c3a08383177e3e4c1be8c1f0e8a2f145e0804f242e2eec17383ef27f211a46a58d77282e06ac1ba82211ce21604064921a85cf16ec44b8a89142e4e6439182e68473117c11c45b780ca005a051c1c3014516c63cc86ad0f2d168609f83d88413082414f459f8b1e160c36d459d8b761afc2f545778ab641ac03781772555154e2a983ec8a3f061421d44e183fa011c79344c998be44e202bd51d17d901260248056896f06f42238488894f146c2678564893f1c645da401380263042246c5270a3e28ea1dec3c924c5097e35a85e70ad627f2095c23503e200346f14017802e127c5cb4111831e14a2049c3410c31005e0888be5002e2f74049812b17790466246839881270ef45f0811117ca127c5cb84b704be0e1c5c0824310e61d049258119119a4bec04943cb91de106422c8e0311923d5c74843bd82222f941de8bdf0e8a0f2a1dec5b10779129617489d0893f21a42db43cb82220f2c5f244999bba1d141be90fa891b242c45a447f82ee0072227c1ab0741104646a8cf6875b117c46c849f035e0c6200bc01704bd09d601a927a84a30ea428341578b5e23840ab41e9909e1b2442841a588ca011e12883ec802f005c5de811117ca0eb41c1847f17cd005e00b81a503d2011c2c7867b10210696023801717c607a40888be51d0e2f344048be10e92069413a8b690bfe21e213ac1e9008e3a1c17b88c511ca3e7a0d2c1e9008e3a1c17b88c511ca10445cb811117ca0df41c485c50961011e208804717d2069413a8e7f17cd06960888be5002e2f8c0d28c2717c10696023846117d1011e02381a517cd10ae1d28a64808f04445f28411172e011c0ee848c808f005c5f1811117ca011c264811117ca10445cb844f08561232227c8f1089e1c5c2d486de808f23c422788b1002e07a42088b9702222f941c3838917022da491a842b0e2e1b7c2d08047119a204c1218e18889f04445f28411172e06945f388f1089e0e1c1c48b8116d207742159176889f06945f3801702222f9443a8877012617cc6d887cc834b005c5f1811117ca06943aa87490126129c5c041a5875a138200bc1e9034a0fec00b8be687f720c441988f90f92342c669866503b612bc36f83030362163c0204017875a07a40d28831106623e40888be510ea21dc2f983fb0dc6122c3708063002d0fee0d281e902222f940ed81d50f8a20042bb41a591f207a42088b9702222f9469a8b81070e12643a68be1100207540d28ce310ed06960888be507f62f9c69a8b8109321d4c5ef844f0c6e16bc47c81a4893304445f28411172e34d47fd8b80889f16bc47c8da116d210445cb8111052e2f921fdc11117ca10445cb8d3517020e1c2d788f907f636845b48605005e219c5ef43fb82222f942088b971a6a2e041c385af11f23b9419788570e820fec43c42c991f23d5438b42798662113a112c5af0ee221320f4c59f05922f8c112849903d209e45e6449997be0b245f180d509322e02112c2c917c616bc1f784a517ce0eb41648be311f204445f2859d0f46018c3018bdf0f8a076c112460385922f8c30180d51701180e2528be7075a04445f28411172e1d4c1078a508b8b07745b4459d85922f8c2528be7075a23e40888be528da2132252c2c917c612945ef87c30ee2448a252c59f05922f8c2e888f9094a16742e286cb108612ba2cec4a505922f8c47c859f02222f9411388af1a16076c25684af0dc60df419885f3005e2e02252c2c917c623e40888be508222e5c66986630b5a1f2425288530e820cc42518b810dc60e1c2ce45d191f2174466986630b5a1f2436f84a310a5174647c85c30b8a342c4218f388b8b16b447c91230e2e212478945c391f2089c45788a31a150b2612f85b117ce23c41648411172e04445f2838707122e045b4842b1b410b2616485b797ce16c61d6825e859304445f28411172e0b245b483890992167c1d185a9002b23c46698d170956076c00a42c98b3e0e940ee82c88b3f04445f28411172e097c13a838707122f9c5c08b6911e2233421585a31b4110ae47886651dca198c21586668b3b17cc43c45698b52334a22ac4551ad11386088887517c9132672e8b80893702fca29449982222f94208902f172d104626483ad02222f9443a811117ca10445c08753093510462708be302222f94198856909322f8443584108aef2f7c3a28be08aeb0cc41d784aa8ad31d042708f0917c513860888be509920eb443a881702222f94435809288c3239466890e108c2201c02044c990d22f9a261c5a91b41) (ReplayFast.packedGroup 6 0x19c61c890482ef0124010804708d20dec1258ef30ab604d46078f69020a302412188e700ca005c1638e8700ce3a4461c8194820b01240328017015e1ff45f88f8f24463c8c3368a8317ae269c5154047809211a41ba837d06f60084032804703fa3c9c11d83ed08e60fbc1b281a9015e041496e8bfb1f1e2e2c5d0820f02f5011e024817700423f6c234837506fa0dec116855b049a13dc023931d0352065460d87db08fe062452c8a89287e0fbc73790aa8313012471d887501f105de024802108d20dd41bd82f907ca0d9443641238092303c9888bfa811f156c0fd8188808f11a40108375073a13dc1bd823b024609dc13f80af011e0b1c14280470441048e3ec8f531d41023e02484f7015e11a41ba83a9073a0dec121837d00420f0491187db100601040c381050246403c047412390ee21d458a8745292104165fe83791809023e0248065002e22c46078bfb1ed2300c5e38bf11f1e2dcc44a9311038a2a2c2df8a5b05ca133418e40678092303c5fd8b8b17e22e8479b8c292651011e2c088508043012404790ab08d2011c1bd82f914363c9c7a9837506fa00844358105015e0a9413f83a909ee1c7458084cf00ce21dc8074105809221ac04790ab08d2011c1bd8f2705f20a9c50d8f530526352c1ba837d004204140d48af9008209fc27b827d032a0eac2c685830d1e145a082c049011e352c09a8469008e0dec85582f906ea0df40108065002e22c40828041100e2224911866d1d0e208c60a861f13462a3443b8858820b11a4023837b011e42ac79382f9054e01cc0328097020a113c29a92230e6a3d62047c469008e0dec04781fd05f20f842ad408f88d2011c1ba837b0246023c0bb8ef30486092c13881f9008221ac22787d709421f1a0bbc08f024611a41f6804706ea0dec0d4870f10d61f5c27b84a1090607e4350408f8246011c047817704e311a41ba837b0e62092c73984a1032905de0248047024611a4047827f07da05dc09a837506fa0dec0108065116206a42398159049a0264180871125da14dc91184a1120a19b436186c90aca106c145408f824611a4023837506fa0dec010808f075209c438e84cf00920194458888928fe21dc0248c091a463afa047c12308d20fb409a804706ea0dec0fc808f035242e49769223094219b4234804706ea0df401088b110d60a2e444828a811f11a4023837b03f20fb4779824b0446010426d808e83f311a40328097013211cc12688070e2a488a091c46907da05dc1f7804700421f1409180af08d20dec0fc82a50602262c91141f9809202bc23483ed06f601940fc8473035647d438e84cf182a019a152c24d0ffa0aa43ad92230b160b1c97b4123809205dc3e280af07de11a41ba837b04fe0ea4138871d099e2c04033c0651162208c4448ebd112d011e234806500ce011c1f24067824611a403281fb05fa488c03386a51315019e024806508d2048c0fd82fd05f20a941f383ef1bca0df414980671e0e0ea4236947f10ed019e024837d00ce024423642a580ca11a409181fb05fa488c4c5812300ca04d423481fb05f237941be82fd1ce6488c3368021116202bc4729389155222241cf828b8122012403280171812403c6918c7d197107ee2ad82a700de41aa091c46900ca07ec152812283f74ebc239412390d60dc47438f2f24460a8c032846909c237940fd80fd023a048c1d9804083f70dc40578e871e5e29d491181fb05461254024806508d213846f283bf26764da43b084eb0516147c2808505074d12568a5810086e300840cf806508d213846f2837d03ce03ac43b804900ca005c56d8bd71f1e2a9c5f885bb1f2e285450b89b32682187c30e87b10f16272477780bd0919067e0248c14804301242348065181e00840cf922306e211cc15281fd1d0e0dec6f2944902020e941cf83a91f290dc6234849506f6154c0248469092a0dec607837123f6092c5c68c050e9a50e21b8c469092a0dd40cf8e73244600840208e870b16160426383e502ee12840ca82a90f8a0dc2263c19f24463a1c01080410b0211a424a8e731ea64c641b8449588d201942bb8049181e11a40328099034a0be46f2837d2811067e0108469033e11fc24a855b05fa0fb224ac06520d601bc0bb91f688ff0124607846906f60dd485c837d1006201c6058c271809067e010846900ca11cc0fe819f06f511ce1f2847f07d9067e010933b180a0bf40208803033d0ece2cf851f1aea00746a5419f8092303c605806508d213846f2837d184d01b61a0848c804311a40328097012a00840d781a7034a03f491183b313e20f9c50d84e11bca1254036914b22b6067c9ca8761269e0a2c3eb84ff0e39067e024819e80db0124036819f90d60efa010c46906f6008491182c703562cc2010c04908d20dd41be837b181e00840aa823b1de62e3408a8c0480430124234837506f6025404b8021089e0e841d98149033e11cc3fe87350e62309426d82231ea60f9403182d5094201d4482855d048a1b6a111c71d10d6088a239c0970042113c1d9846906ea0dec04a880f049a238c1d4806c86f30124607837506fa3b721b8c04906ea0dec12684f704fe09dc4288904832b0124464819511a10b9e1c78b7680db01246078b75179201b47288bf280db23840e68c050b5e0b9c3d48f35100601b2173c8e108e21a64465417f809e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x198400b414b8296005a0a6c14d002d054e0a980168a5f14bc00b465f8cbe005a348c695002d1a3e34880168cbb197400b465b8cb6005a32cc659002d14b629680168d0b29e4010414f8c72053a01cc0290071058e2dd8162804f009c496467b8cde3cea0c9c3f1032512461d28490805b00b44ab46778fbe1d42263c4c71015041e2da81068633117c18c46718d0a29f2050c7650141199e2dd877683f307e41b8461b8a86338212ec5b504b90916014861a81df0914287405980b203ba185c8e5061506fe1cf81be8c9f227c13b44279a72109a015c02b130119164788ef08c7f00b449d41b78c1a06da0c5c18b093d18d6016892e8c5f50e41524613a84a0a2a308d43b05490f2e22d897c815f02bc1e5442b919a10aa0a2c0af028917f63b285fc8c171db468646038eda41820f7c8e303dd17861cd934c8b8b1ffc83a4595873a16522b1c0630ac5142e3af850a823f23c408f45bf91c640f22b5c7791d950ebe1d788ce822f1d7c08b44dd8efe485a190c0730641126e55982a48927235c33b44858f360de21f0c91d06c90b76a4a8276850f0a1c24f428d98aa0a92141d4d5002508fe7c18012833b307413f41318346124a07dc0fb075504be6c68370819b2e4c1c48b65003e3e4c1be8077809e183406080768193200444540778486013c1f0401f9f260df403b838307122d9400f8bc301920196027876d00c903267c980770706007c5e1824307122d9444587fd10022eec14194d51c320674146859e811718bc00b401f982e37f47c9807707060e245b280c9047e08ec00f80fd195e486c2778c17009e03342d2851309b6137200fc0770706305c066801f00ee3e4c1c1838916ca0df404b804f1c3a305c6ff8873178204c41ba401f81923e4c11f808b00ee0e0c60b80cd1f2601dc1c1838916ca0df460b8dff10e62f04097801e851b10f4233849b174d032603b838307122d941be8f9306ee0b7490b804f051a305c07e8caf0b4a1374027821b243613bc06442dd982e033660f8bc480ef3e4c1be8b9317320e3c5b08c1700ee0b7402783e1019a52521f0c76d19da019488c89ba807b1db401e40cd819a307c5cf40779f26090c03b4335982e307a16ec2dd292a0e0c1c78b61019a390c5cf42dd87060e3c5b080fd1f260df467641a98c6a005a0cecf9306fa0e0c1c48b6501fa06746768bc2833b0e0c1c48b65182e3e4c1be84dd01fa442c097817b8efe05ec60b801f09b905ee3bf9217009e03042d793e511da05ec02040cd9f261dfc90b804f292a0df400c80cd00ee03042d793e511da43d40bdc58d0b162134800903b02e736b436c407797260064a4a83e100ed03365c985f300ef219c0d2406584860cd414791fd1ded006600c8065002e167ca4a8077172a0f84066407780ca2e4c2cf949500ee16fca6a4077802e06a4010817b142a53dc54189a717222e6400b86ed156e2e5452f807727325204469861f09ce0d0c3d787b1121d03365cc8783004205ec50a88730e4a4e6200cc06517260e3c5b08f9300321e0c0bf8d6a80cb167ca4a8065019a1614a6a4019972a2e4c2cf838f16c252547c9801714be00645d2802127f205cc5738a4a82e70e3c5b08019174a00845c8824f02e605fe3bf921711c205fa0b9c6ed183a2e7c89b92d31e021c9c4db8f031cfa2a24547856b05ba11f4242829d12de220c43983d30d0a17840ce4019a2ce2a5c50b8e3b009e18340b984e3003216165cf92d3000505ce3418f4510e22d52066cb930b3e0e3c5b094951f260df403294d50b7e2e54066804f27ca16bc30692490a321a442c2858d20761e4431786db02e601d426f85f725ad16fe5ca84771731167e5d182a507062f221b7c36f05f209dc1388d2523da31ea2c1cc0b054a307c6024049809238b22bfc04911cd15de0248aa688db0124236455380922ca229bc0491611001e02480068a6b012485a40c78092031a28fc0491b4d14160248cfc81f3012407c4501809235f227fc0491ed113de024941489d70124a4940cd80920332270c049201d131e02493ca89430124a0e44958092519a241c04928fd11fe02491e088e70124a1340a78092029a227c04921650ab602482ac87c3012457e43bf80920efa1d9c04911f90eae0248b8a86f301245f8437180922b6a1b2c049178d0c76024861285f3012460442ef809223ea163c04910d90a960248c0e851701245eb427f80922e8213ec04916e509de0248c0284e301245fd42218092306a0e2c5b30c96225c72b8a89150607140de8a0b142e32ec68f85d70bd643340fdcc3b045507e65678ad312be2b0a0d4cba30c762e620d2c8771bfe0e0c5cd41959f2e16ec05c90bb12e2268c30f4189a60e51620bdccf300ca005c9fc8cb5175a2a845cc41778efe013c3069248820b04f41cc408f8092019400b8bd70b762a9c6078f8f0c39011e3a68e3680430124010804710d9019e7438f2e808f01942348047011e011c23480650132069417c8de5020a019a047c08f09c23794082c39f06ca13aa033c049004221b2023c46906f6011c779824b00ce1ff491182c71a01019e024804708d20dec033824306ea0df401088e710e9019e024846906f6011c1218b8b00423da45fd8c0f04963bcc2ad813500ca0414604817724461f1c3ed806711ca2f1c77a8a671a460bba033c049181200844738065002e) (ReplayFast.packedGroup 6 0x2174012827106f20dc43d1863727722bd45038a0d1986282c65d8995146a2a2483381bb112e37b417883ef06960d4455588b726ce0f942e781791e220b6417482df0cd60cec50d855f07561c743a08266832f004c1a0833f067a0a943d8885d06e219cc1ed848d0c3a26cc51a8a950376419c0cb88b887b70a9442e8ab5081e2a0c9c08504842300940a3c86704e104ee42e86731d4e22d208cc13b140d00961bc87a30dee13fc35080250026084424f811910ba051c477886908320d8413f863714f2114c09a817907ca05c41d2827d1e22371c2578a070586269c03a865f0ce630f20b8c45307ca4c3c42384ab1e4e4d1a0a3c11910ba084401280130dee1a8427f87ad0f560de41b883650b561b3419f8341028e2a5c54e8a0b142e24840b88353069e036c06c84b70a8a255407983da82e30de40b8864d0c7e067c2ec4171833e175a0a3c34906ca0dc464c88b7107233bc45c85710cfa09dc3fb81bd0ce60e6466c876b0c4a036c202814702e22762366c6f708d213fa33ec8b70fee19f2365c65f00e91b260ac801d01c119f641c8cef0c1116ae009846906ca21741bc8371067e0d040cf8447088a19f40de85cf0b5618241cc896b0ed641a406d84051986282c49e8a35028e19cc8e4467d8fea19f445a8a97152a282c52b9069089a0e644d0860f053e148c63541198bea009408c801304ee15dc64e41198422127c37b802500261a8427f87ad0f561b9c1bc83710f460a2c2bb819f0b6625bc5378a37152e281c364836518da472408c46c990d20d8413f86372242028413e462586ca09fc1b888b719de15c43ed87f7037a0e6412f93d08ae320e4272c90b116d0f160a983e686c323bc9ea42118aee1bdc27f80250b02084423480130f5a1eac373837906e20d841e287f50fee0a2c0cf85b312de3cb44e58ccf12e641a482683c90e7618240c883dc878b0d843d687ab00261b9c1bc83710516067c2d9825312de3cb475a8a59199e31ac83485710e750d8600987ad0f561b9c1bc8371053a189421e8443078a0d94925828b033e0eac2d98253041e3cb442f8ccf137e41a41b0873b09ca0912312c78900261b9c2fa8eb484231bdc27f86e70f5a009400987ab0b02012413b886904fe17d47968eb5199e25cc1084621870a09f2108c37906e20a2c0cf821120d21cea2fac5b30515035e32680d68b4303ac1ed4581867a11a6434827e87b734cc14543a187b60f5409e873a83870f6c3c78624837b070c0de8a1e84bf09fc227888b075505063fa87f70f0e188409f813d143d02be3c485a1121500960cf86f709fe1a840578025051502be46a80af0cda231a057c28b06f216dc31c85b511aa1eb43d586e706e21e8c46488c71dc6262c0208581109a1d0436482770efe0eac12f86bf08d2127a012c3790b6e18e42fa86f70d421eb43d586e70aee0dc43ed88050ffa200c13b8041030e02bc50a8a4b004a3d140ca8c970756139c3a383090e5102be2db85bb06e2330c4d989c90d7e386c2ea8c3d093e02d445f813503ce0e82012c6f70d422014401804106f216dc31c85f50b7613fc3d686e70aee0dc450a8a35032a009437f8e211c52281c4d3861d187a04d40a080af07420d940f391c90919050624f8343028100963fe82770b6e0de42fa8577142a16ec2f580eb1496201440180410fb618e437388690e5209fc11682b1004a4dec1b28a1d04f9097e2db8577142a3d142738c970dce0de431c819514961eb41b892b704be1f6c7488729030e0c2212fca35142a16dc2dd857706f20dc48ef825f06c91b2646a8ea50822262c0d885c500811afe4d986a70a4e18722b9c0350ae621a45fe4573982e00d42b988728d5b139c2698a008d4f26cc4e48c3d0686243a2b9c7450ae51a8617c87a504e1091e46b82468c471e9c17c458797b24674152403d8ce2188c5cc803d173e06740e6c1cd02ad00f601e8b9b0d4219c413f85870d4b46745ca45878ec20df42c346a184fe2de40ce8f931cb900f613f8c230ce2067413f837d007a3e4a311c19d04fe1aa400f901d04fd0f4e52b89b310ba216c3cf83d30c4519c613f8b9d0ce24a9c5cd4671973a067413f86710d421a9400c819d04fe2e4c43a874d16f235b40bf8b608d4b3c34350c27f033a2e6434dc01f203919c6433819d173e09fc5ce8019184d06760ce869b173e09fc60b88770ce2067434d8d09173d06762308d39172a1a840ce887304fd1a86472827f0bfe2d840ee830b00cf48d4033469b84fe305c13f881710e61a6c3a08755033a0df42c38b788d3721dc13f467184fe007c1be845f1da519a6401869a850f0d241c48287017e2dd21dac5b5227a4752046c08d0769164619e8df28a33092460c417b904e151c41540cd9776007c7c980cd17862e4c1c48b650cd219c41be877f009e32f430685af0a3249242c684ef1eee05ec81d84cf02fe2f2c35286a107c2164450046a18c1a013c35085188d4b2d942d7860d009e1dfc28c86830d430f8434a807510e6137c3a28bc08d2b076432e86da8ce3138c65e4669819a2f0c5e2874929c9053e337814e82c71a0c0b1449188a612420dcc1b90ce109ae46a826a80071e9c0014559873e15620a2c4690289185630a86a68c671854334401d8c2a00720acc61502b1005e31980168c5b18b400b46318c62005a073c0e7002d14c629880168cc3)) (q (ReplayFast.packedGroup 6 0x229c2da833d1d6a06ce341828a830b00940988ee5065e196c2da86370156008c47c84af1bf212cc22988cd04fe0e9424f85a7036609f4370827701b217cc376944320ad058647c88571ec61b4c23141318c6e02ac01288f90f4613fc152813103661d6c0b090d1119a004c0ea84af095a0cbc1be83a50736050c13e827f0516120c34191211fae281c24f89a7233e30f20a1c6590cba01d2098c27709fe008c01288f90f4616bc3b8822527be215c194828b090604c469c881482634f7c13e87db0f4634d42d786ed054a1ebc3d8863706e2159c334858d002603bc0e184cf02ba19747108aab07921a0c5038965197635ec4d388bd243e065461e85dd028503de06c83850b2102ae011802511f21e8c05585a7030a03dc36f84ff27be04c42518cd31abe1744a3885890ac906163d18025015606140e187711e5213fa0e1c5a711f23d8c4268331065e163403a855f01dd06ce01285a711f21e8c3ff8227109a1d6c27f40ab87de008c01287a30156216c29a86ed0dce1bcc37a8277036618dc97f93030eb641841d5828b0f461ec43d790d10afa3b6c122827d070a353a0d9c75b11f212dc86840ab851616cc055827f085221ac27f40f791f21b7c2518e8481570a2c1f78023004a1e8c055849f2636106427f827907564f7c13e836901b20e1431b855f224228443b889bf0a061c72055c34905160fbc4668023004a23e43d183c1067a510c50389b5038613fc055827d03ba0e947cf8ed5065e010421c80fd127206ca055c0ab01ee1dcc1d541c387de23e466985ad0cc61b7c0ee8d3504fa03dc1d54023804a0dc43d185ab09fe09c429a8f0d0f561eb4009886904fe0a2c2d9802307de106424f833d1e5a217c4b789a3134a116c0e180411db62a0413e837d01b216420e1c66d0ace1a3c1d082bd07a2070a011c8f9115e3b9436286c1044e0cbc0114463919a12ba22dc86904fe116c194846304fa036447c83ef0832334c24f85ad093a28bc2c845ab90ce1dc43d1802511f2193415285ab0b7201041948f148c9b169c2c7884c8b7323e434c8f1d044916ae868883f012a1a440d581af19ca3bcc13f8a810afa156c76d837d0ae2127a2becedb09050fa647c84b686d3009447c87a308a60d8427f83e906d20f149b383e5029a16ac03a832f054215f4020858f0b1218b22d5c45306d20f941e288f90b5a16e4020868f0a5b14b4316427991f209e21f4c7a306c213fc01283e906d30d8401088f906d21c6c3b983310796172a24ec3290602214a1b4d31b11f20da419487711a590da698d85ad06c2008447c83690dbe075425185aa86d34c6c22988f906d212744b38b11035e18963ad90d086d316b4696885306d21d6c40a45b986520bf442943e9804a1e8c1b084ff08a64d9c1f283e9065e0ca41538f271a090fa622988f9095e076c0ea801d08a623e425781d503b616ac836809921720bf41bd83e902b2523a2d5c8f900821dc47b1454d8cb2197483e854c8b430f5c020454d91f23d8c42b84551e2514ee47c8691096f07549cd43d78b4e1a3c36f43d59dfa09f21b6cae507550bd64788419115e3b94197912310ae3d8c1b686d305e320d402042eb952a459a15ec9cb152e0f5c1ea813f027a1e2414d8399117a1a1c2e741618eb60bd2012c025000a14ea09cc5b50c3a30f429384d702c216e200dc6390b6a311a002c817027209dc3768005002616dc00d802504230de431c85b504ee0a2c2bb84eb033e08441758a3715da4ab4274861a8423067c71441bb89c20ed209cc005002616dc00d802504e20de43d1886b26064bfc0cf86230c7616d43ad87fd057a238c1b284e104be370c1ad8a890402282c5754005804a4bfc012853b004a006c25b83ab000a04e424f41798082132c1aa82f08273205c1bc8371051615dc0cf85b3037604e45038a33136a41a40bc854d061e1ad44bd821082f3205c1b887a30c6e192c152817906c234ec1b24139997604e45374005896e00122b8cfd704f912de01284b70a77188c98144b7804a09c425b871b0a7515361bc8371051615dc556453b896e0094445827110d609fc40087ff06ca0de41218c2509c6153424f84f71c320dec145857704fa03ac29d454d88861fc4145454ba1de0d922a3c7730b96213c18182fd07c9151619684c0896f09dc00d83db851615dc831420985ca08221a8c91119310cee33086ca8037067c00d42f181ce0fb2174c581093d0a16010849e8037009400d9302842330ec34b41fb8516217451b8a33142e32ec68f8dc9028d06ee2a3854d0a962b446b78ede832f235422882851ce505e60308a610f81006e2bb828b00360d940128379111e05e424f92ff080e0714010801282f3216c19e80808037009400d849f067a4bfa0a3c85d051615dc0fd85ea803705e40818475004a0de41d284530aee067c0cb85b70026051c152864b06ea168450b8a37152e19fc00d4197804a09c443383790c7205e40cf85770516040c42e885b06e20a94010801302d6285451a8a95032a413461d90671b9208aa0bcc02504e221ac10882a506f24ee43258179042209fc19e849f0042004c22982a504fa11d442e8379032e371c19e849f10b60de41b88a071986282c65d8c71146a2a240dd889705e20fbc45a83e50cda0a4c3d082df8a3618b20bcc21104fe0cf424f80210026114c152862304fa) (ReplayFast.packedGroup 6 0x2a5405f92fe83430a2c43382a50042004c02485af0ee2089436f86d910ae3c7430682f7276601042c4808b10d61384406418581ce18c20a0c8cb0f52200c15840f78046007401287a309fe23b445780f7013205042c7811c8283169c04b88ed0dbe1b64306934a81ef01543d18025003a13fc4768023115e03dc7868815023b16bc429884d059a1dfc19940f7804a13fc3d18023003a01ce47685af26c603dc5728853060201ca07bc8ed0b5e4d8c19382f300e716bc476886906f60dcc1df811d0649015600e805509fe03dc0d1821f07561d6c435827f089e0b2c03987a3004a068404a8a1b012e08040a082a5004606e4827818508ca069c31641858eb60a941b2818503d106e602a84ff01ee1d6c3d18025003a068404a8a1b02820a941b281850551069e7b0849e83471e8c02a84ff004a00741b282a502821d6c07b81a1012a286c0d181858ffa004c3ed80970dee4bfc232818483471d6c0d0809511160ccc2d78850834320044458dcd0082169c74d885081ef015427f80c300aa13fc3d182a5003a21ac270827f0eb61c741b28025012e3b3c0d093870552097c00984f901ee214424f8307088602fc4ec84868343015400e87fd00261f6c3d184ff0eb61c7404b8ecf10d609fc152836501ee061624f8161817e4e0a07bc09700aa050415280231eae18b407b828a8283015427f875b054a008c00e80250f460504435871d0866008400980c3012e02542338161030a38542ad828b01ee054a0c2c4f90e6a0dec27d83a682c31d6c44582a9249a4a220a0c05509fe030c00e805509fe0b4404a8a1b10d6050207bc64101ed050604b8433087613dc7a640c38eb601f2058c0411002421a02ac5f500461e8c01288ed115e007402a8421085e0b3424f886704fe09c429a836d01572b541b24055804a16bc3d18023004a23b402a885310ae20043988dc10dbe06c448c40558f46009400e88ed004622bc01b8055064e010405581b1035e33ea055c6df0342068c67d40558f46009400e88ed0eca425201bc0990b4e1ffc429884d059a1d9c1994023804a1e8c02a802311da171401280230cb6198c77280b10026015431b801d06ca09dc02481b30dda16d415588ed111e169c2b383710f4602ac098849f262e21a4981827f0f560d0419f8037117a10f4222844707ce001c10481350a4e31ac52e8c3c806f1bb42da82ab06e22a5c54a8a0b136600dc30e82c30a4e12344298245020e16342ed83670be6133c06183aa826316d422188bd152a26cc12e86be806f16d41b889b30d7e30f424f813507d5008e02a81690162007427f801300aa009402480230d9e1b5413b86ed0162004c02482a50f5e1ec400e84ff004a01542d385670c6e0d9435483710ee2147c0828a0b026221ac13f84e10a0a246c21e84470aa200dc22289130bca448413e40378ace02641b283710f460eac01b924d1226173c42885b31556163406d8e650a1d04c631b85670b6a25bc43582a500260d94a7f827f09c2370c1a0833f0a0a246c5458689088a296c10480070a4e1e82011c2a50026169c04c86370f46147c14587711ec604c401188a0826318dc0a18ea9249a10f4011891a820b2a2454b83508163009402a87a311c23c34401822509fd015602a8025026202c47868e870ffa0b4c27f40b1804a00741b280550cda0414098828b0b661b04361863706e21e8c00980f71dca219c15582710a6a1eac05580b1093e110c35f8a95117a1f6c7e640f7803a0d9407b82a4820b18dc0824131804a015436086c30cda18dc00e8365026204162db865b02860414009413184ee1bb414585b30cda00741b283710f4602a400986150092025478e8853109a1dc43bf84ff04e20ccc05587ab0f5a02c424f84430d7e2ba2054c0250f463c3474384ff100a089202ac0250152015400940af9562245a037c07300de18ca054c0af10ce0a9437b828b0c6e00741b2802501ee19640a180a91b864bfa054c01d06ca0a9407b81050d161a3445885b315122a0c50580a9093e147c3c29443251902a62d983710f4613dc88f815300820b6415085cf08ca2aac168841b04fe036c05485da820b0a9445892cb093e13dc88f815300820a84191846507de14143ed94c3009103de2d983710d064b2c24f84f701ee0fbc2058aab020a2a544d9919f0c3d041661d894681ef1a0c450889727022a0a057c28b0b6618dc00e8365004a0dc427f82710a6a3c3432d8ee50f561eb40098683015602c424f84430d7e0cf41a28343152a22f43c487f70fea05045128a291416269407b83d9015e041207bc5b307ea095420f863f0c12252c2ed81b901b902c63d687ab003a0d941b884f7084221a488f83e504fe04d415182a106820cfc61e8041144a05540d38a0b137212d41ba824506fa1c0c01940ab92de289430f861d026a1e1c75a843d0886447c24f405591c2181a011c6f70a950076011802511f200749cd80ab0f46009447c801d115e13fc0ea81dd06d2127c31286f725fe09dc37681dd04fa23e445782a507fa34d41d5828b0b6603da00ec0ab0046009447c87a30c6e04c432d8ee50cca16d41978161030a07540ee86d304fa170c40081c309560df41d1839b075609fc06c877104e2083c02a833d093e29e48c6801d02b20a84126948f0161070e0ea880104ee1bb478687db002610f42298497093e))) (q (q (ReplayFast.packedGroup 6 0x3ac13e84d3009a036408942fd851616cc17c836506e20194241827d1862036466684d305ee2a5c54a8a9912de3acc52b8e8f012631ec413899f19010bde38f8e951886347421e85fb19f627bc04980eb09da143216ac2f717aa2f445ca874f05a90bde34e910d173617dc0f1887685af27fc16b42f38d22010216bc52b05ad0b8e2da84d521850b5e2cd892b10590b560f1887485a7066c48942d1a4b209f2166c7db09c6085a049c33f01250b2e09f904a84d709f41358064849b10fc57041bd837a1af435d863d079209320b7cb950d0605ba161c0cd071e520a032c3a900c909ce3a0857f075214620f1c383019904a61ba837708e24a140f1827302510b062bf860b04410af61a283cd18d6149c2928a6a8547459c45a8673179d0a863a28bfe853f19bc3398bda827b14c409e428999ce44e45e7425b97960e345c742598d46263212aceb912de1c1c1a6887482170924085424d8cea1822113c85d079e187a0b6c00106e21e5c0b68798826316d4000837112da25bc75a8a5b144a112c3cc85b10c860afa02fc443117a04c454a829923e1008e02f82770eca16bc4338535044e127c77287cb0556196c31b88ed10ae213419787db06ca0dc4011828a844f017c77287cb11da198c98b82770eca16bc2e288570586119202fcee50f960aac47685af1d520eac11382e910ce09c43a387ef0dda00041b883c110d209fc19f83411c9a28f46428c7122a62d543cb92cd053e12f402f42279dca1f2c47685af1d520eac376865b0b6a00045378a3d10ce21a41388e4d04fd056619e849e801309dc120827d000216bc0ac80091a16228c336828b0b663274000824104fa0024685842d0f8609c408f83ab0fde0ba4434827f1c9a114c51e83e518e20cda004c11f075623b476088af06c2219c004827f07de127c8d8827082b309dc120811f00a20eac2d788ed0fde22c400086ed06e218dc32d8ee51e52089c33282ab065e1f2c78e85b510ae219c3a08271049a1b440ac881505b20c0c17e82d70402320c51e8cbb190a31c45378b551ab21e5c96684cd097a0b048c6849e82b309c42da87ef00021bb41b885670b1a14442678da9164a420c25a8159147a32ec6428c7122a6356496682c114f2127a126c5b50b5e00041b884af087a4d8c020848b0be60a2c2298683093e22f475a834506862a54083848d07a5090677e81dd074a1912119c45323190406229824906e60dec1d2810084631e7c3cc87f50a5108be3bf8288844b19046534083940e330c5058d7b146a020a0f4c8f103d23ca42b48da084371704625861883ff1a4431641eb8cda18b20f4c8f1148622bc1958ee483cf23c432d88ae83af22d471186b4837319041eb41a18662342c47781a08233077408c87d0831f063c8c9411991e206e43ea855d0231070e3e281d7082e07aa0dcc32b05aa290a0d3c04f0ef2168c3068f5d1f1a3d020d1c6830c82396a0d0c42d046504f6347862c823323c477286e2820b1d2c3a483aa81ef0d241c380fa81cb33cc1438893174502a617c82a50aee396a02ac28b07122d9a012c389183e2dc2000c0010d42188c98040238d0604c2005c643027a04642ea400987160e141b28ec104fd0006004800100250026004802511c202a2000c28b0b661e8c012801d00aa03dc43382a5001219b43d787b10dee09dc1b283711162012464e81ff1a4a2a546798a571d322aac49985af0ee2261c4f9800b00021b1c11288570c9a0392005c9e105161bb440b837107561d645aa8dfb0ff232c427181f3046a32f430c82e3090602e40ba8de280030a2c13b8d25152e285c3b885af0dee0d941b881a70016138c82485f90001002e1278d25152e0d9454a8cf31d3226e42d98c9d0f5e1ec437b83710a2e0144081800109ce21ac13f84e1089e0cfc122834100560d8a000cd25152a33cc74c8aab129e2a5c50b85b3193a17c400080b9088e03ca004c055004a007401180f710ce0d940d088e1002601240d182a500260eac0d3849f05161ebc3d886f704ee1bb41b885af0ee2002c27184e709d203bc08284cf09b6282c27581b919322a546798e991266252c004861906824bfa004c5b303ce002419f81850c8231a20dcc49f00260a943d787b106e2111422389110b9e2a0c5558cbb0386459c0f3818480170dc413b82a50f621ebc145801303fe16cc3768cff046208bc0dc810509d60004223800b03d106e60098371054a1ec43d781ff19fe08bc2d9868b0372327405c81e9000107fe5278e3b153201ac08241e98026111c22285b3054a1ec4376837103862aac4a285cf0c1e101c035868b1b02148c54a831f0b9a13120e1c013088e0a9432a840b1d3222842828a8b0d16296c31682092015002e2d987af0f62002c05c80b5037204142e78a0b13c62aac26b86550bb506e6035868b048100063d787b119323efc54b8a95153a282c71d8cf3124233fc74c825904b608bc55591c3090e251444880b50002176a0d3c28b04ee1bb41b883f708863a2454b8a95153a38ec679892109d63a641a283431556183c65884e719fe096412d84868347004c1528365034e068c24f41a7851621ac270880d0c62054c31681a7030a14c427b90ec834f08ec10d81ff07c603a20d1c6f70345068602a87a3004a007401180f710ce0a940d0849f034e050400941a78dee0d9402481a39d12) (ReplayFast.packedGroup 6 0x6220d9cd33209203ac2718375042e0efa0c4c05f005a2fac6b6928316d609445c1412f97d62fb408ec19f1bfd043e5e08bc30c0237fa078c8690d3503a61be8506819b0de431c819f051616cc50e816302b502160978ac280bf219c02f80cd005a154c1b2822104e209dc376800105f20de414585771a4e3a741b793c9010a2a5454d81f1062a28e407440cd90ce1c7c016855300be208400082f90a6a033454b8a95142e295c3cb879906f20dc40cf828b0aee16cc07885e7139202e40fa8b5881d30de40cf828b0aee16cc07891c9139202e431f40cd80be0be401683790aa63834145405f90ce017c01680ab844201ce0cf887280bf219c016804d982e51bc60b88731ada15fc0328b6d0e9e2dc201bc01f10ed00b6066801306ca01344768023005a17cc01b8277009201cc055849f1462017a055c04d019a004c01b8073005a17cc01188ed090616bc36c86e3064e076430a8d0b0132163c08e88ae80e70d940558073093d00de01680cd0026013401185f311da120c2d787650dc6074c0ec88011a162132016c0cd002601341b2802d093e00dc13b8049015606cc02fc5b50dda110c000837100be3ad445e864306860d1454a8a5702d902ae0248023000221a413f833d04ee1bb4221828b09d616cc4e58a591d6a31643cb866d026a146c0454037819a00b424f80ab01d203342da8013009a223c145868326060cf4009836508861b9c01b82531d6a0b341d540e9819a11a2055c0cd093e004c026802311da21a41a880cd009a219c138853510d209fc14581ff0b6602ac1d540378dce02aa016c0cd002601340168277009201cc2da886904fe219c29a888f2606008c00088ed051616bc01b88af262e0bac52b82e1094e1e5a01bc28b0d0621a413f88670a6a223c9818d0b1152057401b8a15152a484445e80eb087a0dec51183e4806f000414586830b6a0dc451f8a57193e260c1708e4d259a13341a084cf09a618fc1d58293052a19443bf846507ca18240db843d19420b42016c0cd009a21a413f88670a6a223c9818013004600044768037051603a401683ab115e113c10783ef262e043c3a08e1f142a06247a342e1947e330c4e493e30e1500b645487cb10ce00dc434827f0a6a223c981802300020d94476828b01d20eac227802d142a3d1c27181890e82385439b8ee70ffe11920c4c4e3041e16d438f83710e0e28f46388a6f06820cfc5ac917d1ef500b61078a3f1a5e1c1c3858741005a16bc0b480d907be010413e8f5727d9033643380cd274e0622141c4d30c7e18644878643120630f20c4c0cd17fe06246038869050637720c4c0cd009a38c4a1040cd90ce033208ac38d022902263a287ef0d06199c27484e71bba0df43f480eb2422167450b8343068a2a5c04440cd85c221a4066804d10d20624170834d06fa0b0c0f182dd1f2632f45ca84e30bee1a0c82d434d85c221a443a81a5066717dc192cbd10e8a2f4a17dc5b50c8642c20c4c86905c20624066cbc1178603341f08ddc83130bec026886905c206240d284830bee32f45e88ba917a6138c22187451f7d069643b81a505b90bee02680738cb623b409588af262e16b419283330d1e01cc02042e1809a0da417d886905c22f045c98ba7019a2eec1f085b50dce0cf4341802f2346094c5be80d909c60d32170c36905f61aa41b98f9305c20d9ca5243738d520dcc170844306ef46745d4437386fa01dc16142e18b6a46745ca949928522ea41f88fe1052e25bc4ec8a95139650bc2448e8919de3164170815e86db138c3ed8f7a86d321a447682fb0cb60d440ff8f9306d2289c817857886d32e6c5ca8b790ea6442a0ffc65b0ece090c445873d1002413c0ff40e9911603a4233880085f721a417d4367a05a15e2074c8ed0ece222c1218b5110021cf41bd80e91b8239c488f8ee527350bee17d836386fa0b0c7c98ced01fa032217dd19d0656222c121880108ce3864131c48310ed02c644582430fb620041bd8e1901d6120c0ba403790d223b432d83251002222c09588af08424c5c01b8ec50b5a043ca9680b104c61ccc27e847f0a5e1592095c3250cb6342c454814d05f604ac318435188621aca1a6ccbd16c90cce36c86df277e18c2195c61317a10c9e47685f30906074c66286e311563d5a192c65b0607054c3488630860346042b642fd80ca0242026c86700990bde0cd84a485a30a2c2d9848305a108d61b28381089e08d413e42d5a086331c8bf423580ca0eaa0f9c1f3046904ae3478040809b0134434812b00260a066068bff221a2f6a095c2d506ca208429a828b04fe127c74485b30501021e5e2837d071e01dc5b840798dce30fa026c6a910d2013403c938b17a901e643486a9009a00047b781e3233a0002026c3c1009a3f6c11082f706e20d9400982f9104209c4145827704fe19dc03c85b3010e2a5c54a8a991d720bf47478def14062302043c5b305f2208413b807906e2459c56e8c430c12021c2fd89cd131a0bf452580f9110604ac7598a5885fb28fc4e48b2509a6024a17bc11317762f545e992f31729044e110910a809b0f0416a836500260be441082710a6a0a2c13f867707560bf40898a97009a0194241411386ca282c4dc806504fa03641c08e930e0200b2026c3ab0b66004c17c836506e23a546218d1d15ba10f42e78ef719f6019417b892506fa)) (q (ReplayFast.packedGroup 6 0xde00283a3051616cc00a833111de1c7c3f780090aee1dfc6af8cd31b2210f422982e91d690056433804b000a005403c8012802b012c17c810f04ee1f9413886e5051616cc000814500960a2c13882f9021e09dc3f280010b6600141d186e50442093c47880151c66127c0a5865b10d2368413f833d1fc2261401b8a15149613a414e829b05a2220c07c414b85161a0c2c08130828b0de40cf826f006504ee002841902e1002600480048273075422e84b0824b115425740a5800a075432d86310592052c685404b90d2219c0258005007a049407b81390616120c0524139800a012c46c813908be23248a58e911cfd04e6002804b007a049407b8461182e0292092c005009601e62aa80051cfe236422f88c900f2452c7484079800a0e8c73f82430759012e433804b00f22fd45428c0c8097219c02540c7a0ce1ad435b869700ba1bf2025c86900962fe45cf80c7171203dc81640c7800a012c09283a5018e2fe403c8c170a022f545f78481182e1b9c5cf806904862ecc47f9401218a1d047ee84e3185504964348079279e012e434804a8233233453240a384660012025c079000a028c08c813900962ebc03f812504423922092c3a5048601cc3a0804f04e60492025cc17183e2fdc034804a82731d3c724811980f22fac60b89ce8147028c5b682971735028e03c93b9139d01e605193a700f1028e43380a300f200144788483074a21a471985f728a9028e0518078802b00141d185a30b520052088d14901f500564668014821f180c00240a38be60014051848280f3219c03c410782fa2dda079c6832422361c45e40cd867a1a0c6618d2f136226cc7f085bd05f6408412e86f506260f2448785250f2a17741ee407980f21402051c11903d101e643480cd17b622246068bff0e9e2e9400288f10dce1e9443c837d19160e24719824316ee2ee407f9443210628f45038079014618dc41d40cd800a21dc0798869009603345e88b9b0e1a0e240ba8b6d01d634f2066c86910ee273c00288f1173e033407b83891e523b946b28b7081e721a432d887706fa03cc5cd80f70712090c0518b6c81e721dc32d8869139e03361be8b9f01ee0e241218b7101470014478876d0986013c0f4828f0fa9012e2bf8872800b219c00240278c72165c02583f1067a16d41b88107004d012e41b82cb195228ca013cf7d049a034c4e986b9126e001c01381bc806f25643cc402789a2282c2a7400f8c7216d42eb86a906e215dc02f8138800b03340cf80cd006e0de41b2800f0b6e028c51a8837142a012c0028271004e09dc37286390b6a0dc4434803d051615dc0cb914d192e065413d849f04560cf41f8811105da0aea051c037001e012c0138277019a21a401e85b7032e056464f404b806e09c4013800f0b6e03341b28869007a0be4110804b146a299c1bc86390b2e20dc13b80a306e20a2c2bb920512560272051c7b509aa332c171409d80024762025c00f0b6e21a401e803704e203341bc8027044209dc31c8cc305f600044e24027801e00dc1b28869007a009c227838104d603ea013c00f019a00dc434803d004e235420887fd1dc60272013c5b706f218e4138836501e626444ec8a35051615dc902914d004e09f4032857e804f0de417c86390b2e0d9441b8371051615dc8a692ad0d6e09f42cc80a300ca0eac107826d004e099c02585cf23ae249c20183c8820f036c2028f7c81e70be438f85b706f218e42da827106ca0dc46618d2f05f60b8c897908d0baa09f441e84d300ca0eac2bf8317120e249c4a889ed00960a2c2bb826d131e265c6bd8a39106e165c07984ed0bd100de066819f10d200dc066c00f10d200f42db810f06e20d9413885b5028a3c3424980cd093e0be411087db000214d413b833d051613ac0888d792106289452c810682230cf42da837109d629bc4e58a59140e0b2c17d85b0821f003c434803d03c63c34066822110f20f842fb8bd325e62f52083cc7b0b9a177c15f40e989a618fc307831507e6063416b40cd8926091c40382b0817b0b0443940b997d61d145f6405f8c9218a2016cbbf1776349c5e1400f90ce00b40cf802d01d20de4007801304e214d402f800506ca205c05c86390b6a19cc1b8827700923c6464e813b152e2a5454d8107017a282c52b8a391f6a175426692cd106e1ad426983bd03ea0a5400340b9805a0de413886390b6a004c339836506e21c7c434827f0516058c824819501722a5c54a8eb313660f1a05cc3790ce620e445a8c3b0fea0332007c02d033e03a4009800f04ee00b405c885d07b502e60748013001e012413b82710a6a017c016800500670de41b8828b0aee0f6c72a8d271b0202e454b8a951416285c52b8fb520924b343cb84e703ea0442007c02d033e03a42fa810f01d214d402f802d000a1c7c0098271005a0de402f8817051621a413f800f142a2a546e488b5117230ec3ed87f5087a06cc081815a801f0a2c1b28379240a0dc451f8cc31a5e295c4e4898305c23ed41a084d3107a18fc049800f0d46183c328870713ee294c4c687570462113c1888295006608dc2e980d9235607ec13285e31a3e263a087c0e9005a15da078c4e70f1a186414d87f313ee378a074c02d01d203c40878bbe81e303a4016812f0c0221a40d240e980be00b40788bbf178218046fb887701d22df2078c02d01e2) (ReplayFast.packedGroup 6 0x28e48908dc91876031a14ad19d02950a3e38d802a851b067c43b428782e607c4692406f9932349417b8dfa800b001403740a9800a02a2072c00501c905fe002817e850b00143194273800a161a137c005050d09b6002859e84d700142c14019800a0062133c0050935023e002808e824700140914265800a11b2084c0050211094e0028b18848f00147b64241800a110211bc0050aa108ce002851e846300147e14217800a18aa086c0050219083e00284fe83ff00147e441fd800a0a320fdc0050c5d07c600293dc83d3001487541e7800a18420f0c005094107160028494837b001473d41b9800a52820dbc0050fb106ce0028ade835700141d941a5800a0bba0d0c0050549065e0028bc8831b00145d14189800a2dd20bac005181505ce0028c0482c700145f94159800a304a0a5c00517b105260028438828b001421d413f800a10da09dc00517f904d60028b8c826300145db412b9a4a3a7454a911d2a1d019e0ee8066807f0e9401f412589ce024a08dc43d1e71008600280208203067c080410f8c0603da080c00500260de41528577038a0a2a076c30f116a1c9439090c4819b192c1a7834b1a6e046a064c005054a433c38540a5800a0cf414240a38ca61ef203fc40f0caa036c2b7407b8c6e248a03cc637037101de2d990c5168a38a2025d443296100be47087fd0eca18342d7807b10aa213474382cf02e500ae00282c680470ea430180768037132c0734015882e0492005c8f906620e8c09c80c88013054c29d911f0285001643388690012012c138827f002a0eac17c8005003623c429a8ffd147a002c00984611112510c211849e8017012c17c801507563ff451e8c71104231ec14985f5002a0eac7fe8a3d2886028c24f4009800a006c478801500160eac13f82710a6a008c2db865b00f2004c004802b070a033413e8cd3115207742d694ab0b4100ae00d80a5093e196c00a83ab000a17d4015402384fe00541d5801b000a01fc0098023005e0e141ea407f9e1a006a017c5b5002a0eac002801b0012008c015849f06c2001420c88f11a16076c41a83fb08a629e405185d1035604047a9402b841e0cf4a2189b51c7e0f52005c005003623c400a800b005601e4087802f01f621e2017c01b001600ac05285b7002a001403f83b7005e03fc07b85c701da1e8c0f3410f8e824c1c40085af056901fe00d800b00fe00ac06680ed803601e400a8005115221e43a093071002448a066c65b000a23c40f383fb1a16076c1eb88cd095e174419482f280ff0054002837d01ee229a015c65b000a3bf4241400b80360054002800b005e03dc066802b171e118403f8b7e819b002c00d8f0d17fd01fe2fb810e8057002c00a802f01ee1d4c00d88790c0a00ac7868b76805f00f45d2400b801600ae00d82410009002e00d8015000a04440058b8516f22d7c37385b50c0a03648d18f1714f2028c6ee8b8700561d0417a835502d2342c0a480408057005471b8b5e80170054088807f003604ac00a811100a200bc5678b9b175e16d430280d9067a043c5e88683019a28547a38f9709c603b456084cf0bb2002c5038a11134e510c4df825d0de600ac1af402f802a0444302802e82570054088812b00ff01fc5b6412b802a0014478845314f2028c0958b9b0b5e38dc3a0930707be0bd47a98aa91de504ae00a811100ff120c017401b90d2219c00d403784ee012437681308037001401b88ef003610642298a79014604ec1d28aa91e220dec41a84af03fa0cbc153401b8036305c002803711de005403f845f007a33dc07b810fa60e21e203fcc17002a01fc5d790471721006e002803711de00541d5827f04e2007429a801b0026117c73f828b19ee043c13b8a3d1c99006e0958037000a0de4477828b0036127c53c8135027618e41d28d1304fa3254512401b82560a2c2dd83790ce60cf47f094431e5a285450389a30262047c31c801b1a661fdc3fa80d31a2604fc115412b806e0514095849e828b0014477841908a629e409d814d02a60e9468581e106c212bc197833a8257001401b828b0b66067c2bb80150756083c00e833d2886094c51e84e31c9a1c2c3838277099e1d040508051063a145201bc867006d047e14585bb06f2067c7f44037809600541d580050afe09c401b88d91cfe21a413f820f000214d43838a3d0516043e2db85bb0632510c0d58685093d00de434804b002609c400a83ab05f209fc23980a3052620847fe943518f500564338015000a047c01b8005002a0cc41d1814517b600dc00a800506620e8c0a2801317fe0564603874502562fd414f90251fb621a400a810f02b2004c002833111de03fc5d2859d01d621e45a483890efe2ddc0d085ca828b0014477845108be3cf418c412b802a05642db8144814b001420c812b03cd01e634880a4806f001400a811f002a056400283a3006e22c419888ef182e052c03c8bf717da2f4c9ed863902c6015c3bf8d5f01d6334c5a48d910b9610f40d08ce7063a0c6a0acd3650009052e458800526ca051203cc01502960054087803710d21c7c03c414b8e3e22c40a2c00507960e8c19888ef0efe357c2e58cd30342364425988cd1e223d946cf81a8821f00141d1841908a6364203ccc17060a3f6c45880791bfe1c4a03cc6830b7637fc5cd8fdd175d00de00a80050a6a0e8c01b850704ed)))) (q (q (q (ReplayFast.packedGroup 6 0x1600a800500120a6c015806b802609fc036827d09060364035406d8ee216bc47c827f1dfa01b422b8f1d00ee2132036d3df1dfa18343b885af051616ec009868311f209dc30a8001009219342c5850f099e01b454a88bd087a01de1d2856280db06843208cc319e6327c2ed8353113101ae0d091d3140e31c42da827706e2000402486ed1afe29bc3cb840d081e0cfc0364015802a0a6c01586a520e601aca168bd280d741cc15f8d8f090600763b885af0c1a05dc65e804f0752163421a903b00ea07640d34015800a0a6c0158015174a301c47c806b16ee38dc3a6801d171d01ae5ed815f171e1d3443d402999860ce48e940158536001400a802b03fa05cc0148cdf026900a647c801d84f234d4198931b01ea1f1200ac29b0056001400482bb0c820afc47c82791a6a0cc406a931b0f461f143ed811b1b11001614d86a9003a09fc0098277093e072c00e801500120a6c0ea88f9093e068413f83fd067a0a2c3208a0f04fa3bf49ef8005035e06c41d28969095a060c0a4401d85320a541bb801d001200a45c98641195653fa014c377003a00540c38009017e2a5443b93f90c0a01ac01486831b8a0f82035c0bf152a0cf49fc8bc329be19041da8e890f26073a014c0bf152a0cf47f6864123aa15bc5448a8d005201aa00ec6a5002a0a6c004802b06ee02342d78771003a18dc03b408d90ee17cc1fe833d03aa23e42d794370dc218dc24181af0ade032c1d2812c802b005424f800904fe06841fe833d04ee004c3208001009200dc3768a54802b005431b8009053600ac2d78771011a063403bc131067a05640a5868303fa05cc131860d0dda01da046c6a505320a6c01587710b5e005431b80090d52059443b8605011905963b888f904c64f7c33686150c9a163c3d180d511262a0c65d8d251172077c1568bb0829b1bb41da40f583b63ab2035c0bf152a36d42fd895307fa0cf407a8935076a1bc410d40158d4a01ac14d80090532098c306810300561dc42d786a9011a0054098408da7f20512035c29b003b3bf41314015867a16bc0b9819703720fc42da8015091206d436d866d193900564ed89d712de32ec43a87211d11002614d802b002a01ac00e8009012e054c27b911f02860c0a00ec06b04fe00ac00a829b029a068424f80bf13b20ff419e80130eb616bc145808d0c6e050c507827d003a0d94119844323861f6c18384c0811b1a4400981a1011a09f40c983e906c9053601580c3002902362d781a1017e2a544ec8013003a18341b284431b8a4db43368ff080d700ac00a829b00d6059400481530d22025c01585af0606196432e81430f8a06a40468051022e14ca046c75b043e3b3c38e400982ca2004004875b0b5e05340a184c106460cb49268169011905362d7817900a2045c0a6417982f22d440204179a5f61a3c09e823d030905960b281d302a61a4404b85af0c1a142c36d86590a6606a20b2c5af0c1a142c0a6c169029900260b284570011059647c875b100205940ed817882cb23e43ad880102ca05e63e2884d109e16b483e416591f2197420b83d705e1057e47c82792636082a0a6c75b011a05e2035c06b053102ce329881c80d71a9400a829b102e01ac0a68197029604c40dc83f102ca37147448c6d067a33bc059942f091215ec4ba815f250206220afc14b0d52040c0e481fd05a9053614d801500d600ac9fc826302061d6c35485af028b0ddc05f89d9152a21dc1f08443285e122474487f719de0c1c0af87db24a25192035c02b11f21d6c2d7816907be01040ea86910dbe19740a187c5219100762d788f927be3bf4348865d0286200415b401583fe0f0416381a104fe004c13b801506ca0a2c00080490dda30d45448a8b150613ac52d8cbb067e4b34636806b116e0824149843d05560f941f6814d028900561638277002609fc0ff829b0056012400a828b0b661bb400e86f70b5e1dc415a827d00a20b3450a8a4b05ae144c27182ce85af137c26d931b2206494c0a68fc501cd0b3e22982b5090617b44cc872e859b16cc3768cc314ae3ec474991210f2e0cfc1a08549097218d2164ccf314ae224c3cb863705bd0b1e14d802b057621dc15f85f3090616bc3b88177197a013c347858d086a1a542a28074857f21d48ce874d16fd05de2d78176857746745e942b591f24f7c0ee8efd0d1e1a440a183210081005613c8773002a4c6c32e87c50a9907fe0ff82b180260a668ce8bda83ff0a6c35481ff04fe09dc24f82990397068405f8a9513b20ff419e837106ca01fc0e584431d1217bc2448cef0ff61a4a14cc1a107fa0cf413b828b003a16cc37684eb0b222a2406c8899215209f20ffc29b005616bc3b881ff052a1a949fc802b06ee02fc4ec8a9510ee17cc24183e10886371474484870cda1f6c183869526a907fe354802b056206cc0c68173046204c40fe833d03d21bb4a21896d140e26d452d904510f21d3409a8d350f461f143cc87970cba0a6477e81ff0a7e195a158c02b05621a9405f8376856323e42d78a9510ee120c9ef8efd0cda19740a188b50f8a1f6c4944115974e2ec408a8b7a802b0cc413c88f92636151c3e281db07ae0052152c8f907ae2334258429b851a068414d829d86ca1384080429b851a0a5e0d083790c96004c13f881708ea0074145819f0aee37c42d98a8915062a345058a171976) (ReplayFast.packedGroup 6 0x140b9817504ce307a00ac015033a0044002801d07122dbc9dc8024803b00540ce8011113e309c002901d17dd00560028537002a16145ce4015800a14dc00a80110006193a00ac011000a49da008c011116216dc0ce8021182e001400a8173183e05d200acc17000a140400e863b0dee00144448873031602fc73a8e11142a28d45448a0b029e2f543a48bd2802300140088b9d066a2e7a008c005182e007401e801500220a340028537182e0f0437b800508ea192c0668873007e2b4c6008bd327b60c3c40c939f22f630ec8c289d106b247fc72b403f8c96305c0028c1f15ae09840768bd4807b001460b826a802b001429b8103182e005400ec48510e5005660b818b0c9602fc87e8a15146a2a545449067230e4e7c5058449211a08ac02b8d330f39004600280aa801705cc6138174800b0014008871f001609b400a827f06ca097c22783810fb61ff440083ab014e09f400080131c32119c8d7849e802b001400583630021002e00e8011000a002c07d801500534524310827e802b004400e801500550076008871f000a007400f826d06ca138412f827f06fe0e043fe88010756029c13e80010026386421e85771e350076008916d052e0014008860301420442008c005002200f400e802903c6113c1b283ab070205fc13e4029803a004401e800503de00fc07d80f70c4100760028011007a16dc40b802b003a007c16e80a50dda1bdc108401d800a0044471837d04710046002837d002200a413f801d04fa0e141c083ab06ca0cc401582790ee634d447c87c5021a076c46682b309650076014827f00220014023844f003a0eaa023c01100520a2c13b827f03423bf431b85b3008e127c1fe80010dda012a023c011005600a403582b480530044002837d00ee2e945ce802902220b0c19888f9005609e402f800506fa0b0c088833111f209e4023818d152a34d43d187c5021a03940ed8079119900a6008800500523e4c00ec01d005500a603b8b95173a0044002802901f61d348854077802200141c480f703c600a45b78b77000a03dc0f1802911f20cc41be802b04f2011c1378a9500bf326421e810d1a69011e2298a18805323e41988d2b0416077446682b30ee600aa008c0110aee0de413b801304fe0684002864b00920f6c1a5831e802300140088b9d00522e9408e8b9b02221dcc5ca8b990df2063455b801f08ea305c951831d0c9621cc0e0831b142e382c39285e680532e9408e8b99000a007c23a8c17172a1be40c68ab7000a0df440b92a31b02192c43981c10e9a282c50b8b791d8e46142f585e7204e186c06580eb0e4a2af46a14011982e00141c4801116ce2dac5bb8b6f0cf200141c48aaf0312349c54b8a95142e33cc7a889ad038e107c2d98c9d024a179a008c005182e00440ac8c0717ea094c44480cd0dda25bc5378a89140e225c1ac85d68023001400f802b01ee060411686f7182e00440f8814b02c605cc14381e904622a5c54d86ed193a282c71d8a390e5e0cfc1a7834100be139c31a85d88023001407b84dd003e060411d802b0ad60a9c116804f0ee60cc460b837d0022114c0e1806d005228d454a80471fb20a8a036c3e50ab64c6c0a9821d01cd004601586f7000a0e2400f8475182e205c0368ad317da2f4c9ed8bb1037a03341878c3b002101b60028c1700da292c54a807715962f3c5d6891f1b020ff43768c9928862a0c6f689ad01661cea03bcda300ee36d48c385fb13de1bb467f8d25097e384203bcd27175101b605f8bad29ae4ffc0668c9c8053330c0428028808f0a7c31d81d68033078c00c4011817e2a5451a8fdf23fe031a002c005007a16dc0158011008e0d9403687fd0552138c0e6828b03420de40cf867a80db00142db803d0022011c05282770dda06ec0d040478022001414681cd052a098c1468011000a00f42db802b004200749fc8115067a21dc0a695228023001401e85b7004216d400881a106e20a2c0528001093e02fc1fe8641142a283c44c827d15122a0c684803f141625bc4d3866d033e3884376908d09750046002916d000a00f4008817303fa337c2df8134802316dc010828d03de00fc24180111fae2dbc66f8b5e80232ec45b1804716f500261fe912a800b0014004829b00560234008806d090601dc05883bf00a21d6c28c85af00fa045c2338cc081631d6c6a68c251dd202c443b801280ef0a2c71c8b6680db0044002802b05361d6c2d7860d0a1601f407e84671de60552011cd4d184a0ea47748ef680230234004802300da0044061406d89060ac406c887700ed00460118483011a0ac4002800900563094271801101be098c03640df837213240a540d9837244e40a5402382060234158800500120a6c2d780230186004401580050eb6002414d86a902de09cc9fc814506ca0a2c22191c481872a5467980c3034207f47ca40c38c8253da046c02b0536001447c80150186117400580510eb616bc08b808d02aa3bcc28c8aa926ce33e4881408d853600ac00280150012120c008826300da068203bc49f00db15c413f401591f207741d28ed5002a025c21540158eb6200402087390552169c12484f5109a486c3e280df12d100160048015034209fc009800506ca138413b83710342000402486ed186a2a2c5418a5b19764b3426687971352349464c82e50a4e185c2fd809314a9)) (q (ReplayFast.packedGroup 6 0xf200ac00b001a0a2c00282f900060d9413f837103421d846a687db003e127c01184830b66006450a8a1719e62a5c0358014803f000c006836504fe05840d0400d80160014001800d1f260194161400d801a1a9200ccc750486309477484e31545003600181e30016001417e82628017002c2db800d051616ec13b8671000a029401088ad03890046372913d11d1002e0068013000a0be413b87e503c2000c1b2827f0016007c1be844f07020eac13e80190e82013c306843500222a0c65d8e89116e127c21e82370266076403a821f052229d491d4019801a0a2c00f8013000a0be413b87e500060d9400586a900322a2c5418e8f1976310c56e88b71a3a11f42e7817b222220aa00fc00d0026001417c82770fca068435581e1000613841b2827f06e2002c35481cb093e0a2c00f87410e9604140148a8915162a0c5478a0b13723a3c65d892118862b7445b8d1d002a10f42e7823712ea27fc01c853900ba194c890827d0392013c1d4860d091e04cc18381d90eba0a4201cc59b00721eec18a8828807325fc1e4904301b60852014c00d0021007e006828b0026001417c82770fca068400184e106ca09fc1b8801915122a0c4dc8e3b197632c46218add1a3a17ec04984eb06ba1bc40698618803300340d0800306ca09dc00282f90026059c14587e50d56138413f83711d321cfc035841f002a2a5c4dc8e3b1962024c27586f1126100566218add1a3a1822008c1a10006138400286231129003e67986231869003600180190d620052005c00b0342000c14e400b8006007c1464003800a000c007800d0022002c99883ab061600a2005c011001e000c015800b00521c6c1d5400b8056000c14580050022003438d847300be002a008c005000609fc0d08277002216dc0108623093e1bb41fe828b0b76012a008c003007209f413f800d001e00a41d58483000a0be400980110dee015c13b828b0b6636043f2837103420cf405f9081142a2a543298dc9116e02dc2ee8a8913ca282c2758ed11d2500e600681dd000609dc00282f900261f9400881a10c1a05f41d5810508e6124414583ef2636203400685a9000609dc00282f900261f9400781a10cb21b6c311866d1e06095c74e4011801e000c00281e1002200a41d581a104fe008424f80bf14960be413b822107f21a7a008c003034209fc006800503c2008424f83fd05f209dc3ee88e508be09c43d982211f3e0c1c781400d801e000c008802b0e3600e423a800304fe001417c802b0dee00fc2db8103033e15dc1458379034218ec1b88083001900e601483aa801b0a2c2dd83790342003405f8e11142a28d40a740118006004401c82768023000c13b8379000a0be40d080130fca1aac14585770022382a007c04700c2118402385b7000a000c17c827f03420de4015863b0dee188c0528f2315122a0c5468a0b134e28e40cf85b51d7e42342bb808f001e0974293840d0c6a081c1ad4061808e008402385b7000609dc14585bb000a09fc0d0849f07fa188c376804b8c82012a01cc5b703420de431d85b500d900360cf8577051616d40d083790c760dc4763811f20d24234006934118a6285451a853d024212e494e833f0c6900363dc87bb00c227a426b800d204e209401c406d84fe06840028623014a33aa033c021093d011e002800300260be40d0804703460a2a02fc003002600140d081a305f1015621e8d88808f015401f80470056001402f875f08a6002c028806704960d5494c406785ae114c3af8e0700da3d4c111405f800a000c38d847280ab180c023c00304fe001417c8013008e0a2c13b87e503c200fc23a805700aa0eac0828d1d116a22dc037868d13a238ec1868a690139015e00180050342188c14585b305f209dc3f286f70d5209fc1b8847502fa09f424182cd1b0228545338a9505a222dc4e887cf05ca20a413292cd081e103452c8a0b06010156002800305f209dc08283ab04fe004c023849f05161f940f086f7007e0dc40d08a97152a282c4dc8e3b19e6356465890a31bda1cfc122841f13ce024c26b835d1d260fbc13e81dd0921011e145827706e2068419e80bf07fa2a5400e8b051a3a02dc54489b909d60d7437786f101a6001a01fc00500060de400981a10c9602a2008c28b0342001400982f9002209fa01ec0051041004632581ac80130cf44404003802200140018b9f172a002407d87552215000e0018010804b112c8a84011800a0024048400b874a07744b3842b09224c3c98d82490cb204f490d4003821e000a004c28f0007000c0c6800903120e24002800a801300140018175031a011c07b80568007000c008803f173a03dc1c4802516dd000e01e805f007a00fc00880f7071201dc004800300422f6c2dd8055020e2ffa02ac7490dca1ecc12a8a89112a0d2c1ab86ae801300fc1c480f70022000c0048555020d0026008803d007e000c03b80f7000a01542dd8555177203fc5ff86e50f66002202ac0f7042e0154472806680ef00fc1c480f7002216dc001802516ed000e001803c80d7428c39f8ded0791017e3388003174900fe01e803f00af39746138b86807f00ac01e8011184e05f4a54403d800a30045cf803f000a2e7c008803d002b005443b4047805605f4008403f81ee3f2a01ec38916e200960be802a803b1a348064015800a40e2008c0150022) (ReplayFast.packedGroup 6 0x91a01fc02500160194001886b0016044c10b4025800621ac021800b0afe023c00582810086002c2bf81fb0016010c2bf88730096003c1be8119008a010c0ee800b0afe40e4775805115122a2c5418eb914b632ec01f8b0500aa16d401285f717a21ecc37594991d2a1f7c15e822480ab168c81c85f30ace026435480610db618dc2fb8e5b05a63a52028c04b001e0df408c80450b46002c81c85f30132077402885f7013d0146030807b0db5012e021800b042e15fc88540458016010c2bf80728087180c001886b0016088402e8eab048d00ae015800280170054005402b81fa0384096400b801e010c005803d0056026c02a825b00060df43b285af0c1a05a403e851914ca074c07e81b1087a04b436d80e10c6e13c439b87db02123622015c015182e003c021800b007a0154986825b00560e346fb8bc080870054005800f06fa01149b280570077042c02880030076025c22e85e120fe010c26c84f115810116005800f26ca01140508070808b00540059365001e01140059365001e015c0258079063a01440019365182e00c42fe8a890bc2285c0758df70edd015e050800a808b028409a83910311002e022800f0016015c048c5f72619002e0018045001e002c02f808f0e8a21ac046408f890621ca005c003037e002a046cb6d071e2f02044c2e71795017e5b7838f178501560cb838d026900ae5be84771705002e001800b02e6067c43987450055002e022819f10e600540058a891506285c65d80091fde00345f68bd308ee2f0a006c7450e4a131a005c00b0e8a0032022c00300aa05cc007804503120e4409a886b02761b943a2833102b204c40d9837d00be34d406a87a30fb618140a582310112021637280830d161a3403f8a4b1aae4a3c116822f04021abc6418345068628f463880f080ff28fc62e807e81071b9475184e909ce01fc50a8a4b152a17ac9478efb117901fe51f8a5713921c143cb83450686063a02fc00300aa05cc022886b02761d141338872808b0154098800f06fa000c081815902e606cc0228015026a04ec372805f03ba4f7c77e8077029607f4118866d0c6e1ab403f8a151496325c0ca921122a603ac11589690322032c7d2407f800a330c4d989c9230a30f41a2834302a1017e0018045260e079a02ac05500fe020c02f85b503ba015447c800f06fa365c00a8efd0cda4c1c31b8085180e2b8c5dc8b8f17b62ffc37285f70d5a02340478539012210041ff86a7073228540578195147a07da048c5f70dca22646bf8a8915063ae450b89a70dd60e5497a8195117d023e00181dd05720a14071896906d603ac1008f9724aa1c1a046c00f002a0422042cefd0c6e005498381dd11f2365c336800f0b6a042443988931dd62a245418cbb134e22e41138a728107003c02a837d00be01dc03fc015090642fa03ccb8507222db203bc003045223e40ee8ed500c21b7c32c814305720cbc05640618d1e0bca02ac00310d6017c02a805d00c2301c5ed895f17fd0186001886b066200d424188730e823c243ed80611bfe258c5e8406192c62f4a02ac00300be0154007837d10d62f6c03b8b770bfe018202ac003001e0df4435803511f2035469a87db00f218dc02a856280f3000c06a87db1a6a01dc47c806d0aae01e42ba88cd0d1e01ba03cc3ef112a2a0c65d81eb116901b60018019275201b434788cc80ef000c19881dd08d60a9432c82b880e32e3c1c88b7680df0064296806d80060ebc062863080bf005402f806ba60e01ca02fc003182e21ac4bb800310d6305c02f8061980e37fc5ff405f800621ac02e831d0efe017c33c83b915122a345058a171472192c0f2405f97a62f444ee8b6680bb01140014057802a42fa025cb8307222daa007c00f0529011e1cc873b09c9007e323801e807f32dc6c1400f800621ac00740399a36000a007c039008e003c43b848300ca00fa023c263002a000c01c8045007f15fc43a40398006003c1468039007e182c0ab403f84c6000c0078039007a0a342d787650c1a0e7c03e8519012a074c63180fd087a3b8409686db01c218dc278850b0e6e00d43ed88751b1208fa01ece2b000500ee3b2880121a23c240db8329065e01d402085610a1100e600780a104c500c600180a1063a1d9449180350c6e497483080510bfa178455482190c6100ae435813a8053000c022803a804f06fc00140238006238c1cd8238803f100444c4019800623e41cd807103b6197483f83d71199003e007801590d6000a007ca271dba0aea006d3c528e5002e5f6864b068d00261508c06800b0d24001c0050006002c006827f046a003400780130b6e001417c81a1000613841b2827f06e2002c0158021093e0cf405f89d9049a0a2c2dd91d50c8201fc1098a8915060024018827d137232a44d380d318fe0b2c1d583171ff2080c24780150d5207244ba85cf0c1e1a04290861c802b003413f81a1093e02fc51a89d9001e004c2db800505f2000c1b283790c46067c013400f800a00340d0800306ca09fc00a800f15290056001800d06ca068427088b1000a00ac00a810105f20eac18b828b04fe0dc46368d1d188618240358a8f1242123c0da80050006003417c827f06e206841b28c4318da3474304806b15163a3c5448a0b0b92281435488b10356006445a866d0c4620a42c9859b0dc217cc8c04019801a))) (q (q (ReplayFast.packedGroup 6 0x16ec37683f711322a245458a831d7238ec4b78fad134e1bac5928def256e0d141414027801215dc1bc827d277238ba011c0090016001413b837900320d943768021093e0a2c2bb80728033001469c80230009005e004801306f204041f7800b0c9637c46c48a8b087a296c9a84005802a0024005801304e20a2c00286830c820062002c00900160a2c00b83c1000a0d9413b82710dca004c0008049004e0eac3a393f31482028c019801912461a343458a890c1238ec02f85df16a900ce005800f0caa018422689a1006e04aa013c00904ee004c138800506ca00040248033051616cc372802704fa120c6188d8100be0174304405f8012002c2d98d81000209c437289cd00be01844918a891516282c52d80951c410186005800f0ca619541e4405f80160024000836504e21b948b0840915162a0c0918a5b19760abc3cb8d250a82032202ec00b05b21114030805c804f002413b800104e2004c02480270067002414585b30dca067c019405d99320b2454a40398016544493d40378d1a1a2c3044017801200141b2849f0012002c0098001009246ba002c00511f2005c01b802d0096114c040925326ce12ac25682c5018a024201bc02d11f2022200bc009002e004c24f803907560a2c3418009001e002c13b82710e8e16d432086e50026000401b804911a60d141a18a3d15060e54704801f0c7d00e6004800f0016005c2da8641093e001413b82710dca004c1458683006a009c06a84830fb61ab401b88d3068a0d0c5038a830c32014c44c801f07fe107a00cc0090016004c024893e802f001400b802d11f2012c0b84017801e0024005849f000a09dc13886e50026012c03b80010092005c1d587470516120c2d980830d1a1a2c03f8a4b152a454c6fd8cb113560c244e6834509d6420c52c808e802f003c004804b00ee127c13883310516120c2d980850e8234d400c806d0aae00e45a48aa9002d00e647c804b066204e403b806100de010200ccd3501aa23e40258331027201dc04380190cb2158c031807518de01c491f8da90da2143a002c0090016004c1bc80050c960bfc0168009001609dc000804912463264545843d14b60cdc1f240058016003c004849f06f211d413b82710dca004c325803907563234145819f0aee16cc44e800512de36048c38c3b1416285c1a283430dba035c0a340398012127c004800f00160de4325847504ee09c4372801300ba067c13e828b0aee16cc44e800512de22e476183c31cad003e004837080170684004c015001e0024241800b013621da005c00f001600b404c400f80720054007809700be21da007c333001d017e0078009011a1d1402f408988a6022204cc00900164d9c929804b018a0b140214097801600b4004804b164102568c987968127054c3b292fb1f6e54c427880e6811f150463b400f811e00260048093001e00542bf400f802a024c885800f0655024e049800b0042005404a80092216085a04ac009002a0882049c00f00120192001c2c10005024620a8002811315d40014005800a0702043c22900050206134800280f7182c00140799f4e000a03ac3af000501ce002808080e334fc001406ba686000a02bcd45000501569a7800280a31074001404d800a2512025c39b00050116002839680870dac001402d8826000a014c39d000500961cf80028013002c01080150012002c0069307001e21cc04892dc801b000c3b2807d08ce318a004c027001200a409d4009804e0094081819f04a207e4439816b064a285454a80090b6a0a2415186831b92424c176800d02b50096012813b004e00a60b1860104a237fc0b94025800606fc007819f007a21cc1928029004a0a841dd4025804a248a014d3c50e8a06f2012ca83197604bc23b802c801f000c43580030016003c02e802500060ec420985b719d211648c582c501760dac25480e303a21b22012c269001e017400581a500060ec42098453095602ec929400f8006002c02e80a104d201aa005c00310d6000c00580250052120c007808d0136182c6ff805e8053000c4358028807f05a4093402980060094005800f005200fc04880bc807f003c012802900160df4986910b0e824c1c03e816908e22992014c0030052002c305817f044207ec001800b005205fc305822110e6000c005802902fe182c11080250b6e0f8477592bb15122a2c5418eb91c76296c6a9803f0bee2f4201fc0031dd600941f083f70016182ca91817f207216dc2da824f0dd600443d99375068a1a7c21281f30a4e0962014c0030016305c05e80030016182c014813b02e61d140fd40298006013c007837d0efe41542ca800b0c16137460b80250b6e22944398a891416474c065803f005202e201fc003027e01d41b5812901fa087490d4029800600140058c170b6e16d43208025114a2a24505860b0ae617542678fdb2536474c05a8a8d147238ec50b804f0efe165426e824f0206003c0ae855901ba01044a485670b4a270c289839309c613bc41b9399243618245e88bd30fe61262012c00310d6002c0128029007e34e42bf808e805300540058029007f000c0058c17017a002c8b68c17217e0096001886b00060174241800b2662109c280400b802a003c0058025007e15fc0488872807f000c435800f004a00fc00580430906023402689cf010d010e0448241071e) (ReplayFast.packedGroup 5 0x13541a283431d1e269c05789210ace0a0c4e0805b008a03a200fc46f00d5006e000800b001200140f085b704ee09c437287b3044200341b283790c76277c5448a8b151a285c71d8e8f147203441458577033e009c3f3827b110a0654081822a801b005400280010016002400685b7051616ec11082770fba1bb4311802100f2127c11680f9149633cc52b8fb1003e0d141a1816c8033000400580090c4500360008009002a0782002c00100120be2000c0150032006c000800d001600241458005007a1d941b2864111262a245418a8d1416285c65d8a391c42133c01185af02ae03bc5868012804700140138033004a00fa006c0090032006c1b280050906067c017800d0025006e00480190002001400d916d0025006e00580090c82224c5418cbb1512285c02580050142120c1458f4706da03ca000c0090016003c015827d00620d9401183ab071616dc0098483051616cc6188271008e135401d800115122a0c5478a0b197624848bf88b71c8a1caa000c009001616dc009803106ca00140158483051609f42d98c31006e008c1d5838b006a127c2d78765008e133c07784f309ee13c4000889507de0f9c1e2801a8077002401880370056008c2d780050eca011c26780ef09c609c4269853500020a2c2d985b7090609f41b28013088a00ec5448a8b1506285c4b78a5b1a3e179c2f688b300b207d43cc40478012002c00785b7002600c41b2802b09060a2c13e85b31862008c1d5838b006a14d40008271008e01240268a89151e282c490917f00a639141cc404d8016003c8b08e99108a0e62024c90b116e2a5c75c8a0b12de1c2c2ec80b5040a0132023c0090a6a0004018802b00460eac1b2827d0b6e004c241828b0b6630c4138844500762a245418eb91416347c3858e210c120834030403b8012002c007843d0b6e004c0188365000a00ac241828b04fa16cc618802307560e2c01a849f000209c48b08895108a24441f7856708ca0f9c1e282c50126092c02040358012002c00780010b6609c413a8443235e2a245458a83151e1fd45058fad197624848bf8053008d00ae00580090b6e00dc0188365002600d4006c009001600143b2860d004a003428c807d093e074c0158627235d00de005800906f216dc01883650c96248c5418cbb151a28e4019c00b00120de43258013051615dc080819f08f500c6002804b006201dc9b2803a8063002c00483790c96001401880a115122a3413e93b914720a2c2bb8478804700f400240198012083a002c0150012001401188e100320a2c13880330efe16bc76b8e87028100ce00485b706ca09dc00083ab00ce002c00787470c82)) (q (ReplayFast.packedGroup 4 0x4dc145401180120004005800f000a09c40098821075615fc18b8fbb1cd2399c5338445088e10242058a5713a63ac2006c00900020014005800f00360d9429a827100262084145800d075615fc18b8e690146399c903844503361024205868b143d003600c800b000a000400380090022004c410853500360d9400b827100ae0154006843d0d1e362453886370a36022c0328aa88037006400580050012004c00d925d150632ec56c828a8037001c000804b00224c3c124845300a200b4034925326ce05c405d82c501ce06948f1923f0085004600a8009093e14d40008009000a002c00780190026208414585b30a3a347400e8e95016e2a24545896f14b60f343cc400d800e002427b8054800f0054000800b000a003c00481e10b6e0a2c2dd8007075609dc13886e50f66088400683650042127c47483f7007200445448a8b15064dd41a283431d723a3c4d383951c9e150c14140078002002c002800903c216dc13b82710dca1ecc110828b0b76006c13e84830c820894449926115122a2c2698eb91416285c71d81991906386c6ca8ca303da033c003401b8002002c0048005001e07842db801b051616ec00f86a90052093c13b82710dca1ecc110800d06ca040c010804f0c1a127c92e80c107ee00e40088a8b15062a3c020937509a6) (q (ReplayFast.packedGroup 2 0x31ec16d8a83134e14d49308eff0a860a2c0038224801f00040068003000a0064005800d0012004413885350c8249844918a891d7249946f78a83134e1f8c112828b0042001e0068007001e004400481ed093e0d1403d8283041a0eaa008c5b7001b005400c800b000e0024009801b06ca00340088055087a) (ReplayFast.packedGroup 1 0x1500020034001800d0042001400480190016004400782710c82248c5458a5b15123ae49328e8f1cee))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2476403 : (runProg 6 (evenMask 217) (s2476403,get4 s2476403 0) p2476403).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1313 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1398 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h42 h53 h58 h59 h61 h64 h91 h100 h107 h122 h188
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u36 := (R u100 Z1799 100)
  have u106 := (R u42 Z2117 42)
  have u117 := (R u53 Z2700 53)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2476403 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2839,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z845,Z3690,Z845,Z845⟩,⟨Z1491,Z4154,Z1491,Z1491⟩,(R u42 Z2235 42)⟩,⟨⟨(R u7 Z295 7),(R u122 Z3091 122),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z992,Z3868,Z992,Z992⟩,Z1598,Z2393⟩,⟨⟨(R Z522 u107 107),Z3314,(R Z522 u107 107),(R Z522 u107 107)⟩,⟨(R u71 Z1155 71),Z3954,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u100 Z1832 100),Z2557⟩,⟨⟨(R u70 Z676 70),Z3491,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1387,Z4039,Z1387,Z1387⟩,(R u71 Z1993 71),(R u100 Z2693 100)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z2869,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z886,Z3733,Z886,Z886⟩,Z1516,(R Z2300 u61 61)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u122 Z3196 122),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1032,Z3896,Z1032,Z1032⟩,Z1626,(R Z2430 u107 107)⟩,⟨⟨Z561,Z3339,Z561,Z561⟩,⟨Z1191,Z3976,Z1191,Z1191⟩,Z1863,Z2595⟩,⟨⟨(R u71 Z717 71),Z3524,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R u91 Z1405 91),Z4060,(R u91 Z1405 91),(R u91 Z1405 91)⟩,Z2039,(R (R u53 Z2726 53) u61 61)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2900,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z931,Z3778,Z931,Z931⟩,Z1537,(R u42 Z2335 42)⟩,⟨⟨Z391,Z3246,Z391,Z391⟩,⟨Z1079,Z3914,Z1079,Z1079⟩,(R u1 Z1656 1),Z2463⟩,⟨⟨Z599,Z3390,Z599,Z599⟩,⟨(R u57 Z1226 57),Z3998,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u6 Z1915 6),Z2647⟩,⟨⟨Z752,Z3581,Z752,Z752⟩,⟨Z1428,Z4095,Z1428,Z1428⟩,(R u57 Z2081 57),Z2779⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u122 (R u121 Z2973 121) 122),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z966,Z3817,Z966,Z966⟩,Z1569,Z2365⟩,⟨⟨Z450,Z3298,Z450,Z450⟩,⟨(R u7 Z1120 7),Z3936,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1744 u106 106),Z2486⟩,⟨⟨(R u6 Z638 6),Z3437,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1294 u58 58),Z4016,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u70 Z1950 70),Z2677⟩,⟨⟨Z787,Z3623,Z787,Z787⟩,⟨Z1462,Z4134,Z1462,Z1462⟩,Z2179,(R u53 Z2809 53)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2850,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z854,Z3708,Z854,Z854⟩,⟨Z1496,Z4162,Z1496,Z1496⟩,(R Z2248 u36 36)⟩,⟨⟨(R u71 Z301 71),Z3096,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z999,Z3876,Z999,Z999⟩,(R Z1610 u64 64),Z2398⟩,⟨⟨Z533,Z3318,Z533,Z533⟩,⟨Z1164,Z3962,Z1164,Z1164⟩,(R u100 Z1839 100),(R Z2565 u58 58)⟩,⟨⟨(R u7 Z688 7),Z3500,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1391,Z4044,Z1391,Z1391⟩,(R u71 Z2000 71),(R u53 Z2704 53)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z2883 u64 64),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z896,Z3741,Z896,Z896⟩,Z1520,Z2311⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u122 Z3202 122),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R (R Z1055 u69 69) u117 117),Z3900,(R (R Z1055 u69 69) u117 117),(R (R Z1055 u69 69) u117 117)⟩,Z1634,Z2435⟩,⟨⟨Z574,Z3353,Z574,Z574⟩,⟨Z1198,Z3980,Z1198,Z1198⟩,(R Z1874 u5 5),(R Z2616 u59 59)⟩,⟨⟨(R u71 Z726 71),Z3545,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R u91 Z1409 91),(R Z4080 u107 107),(R u91 Z1409 91),(R u91 Z1409 91)⟩,(R u100 Z2048 100),(R u53 Z2758 53)⟩⟩,⟨⟨⟨Z141,Z2904,Z141,Z141⟩,⟨(R u91 Z939 91),Z3784,(R u91 Z939 91),(R u91 Z939 91)⟩,Z1549,(R u42 Z2340 42)⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R (R Z3259 u123 123) u125 125),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u70 Z1093 70),Z3922,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u65 Z1673 65),Z2469⟩,⟨⟨Z609,Z3413,Z609,Z609⟩,⟨Z1269,Z4002,Z1269,Z1269⟩,(R u6 Z1923 6),Z2652⟩,⟨⟨Z761,Z3591,Z761,Z761⟩,⟨Z1433,Z4100,Z1433,Z1433⟩,(R u42 Z2124 42),Z2793⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u122 (R u121 Z2979 121) 122),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z974,Z3828,Z974,Z974⟩,(R u91 Z1573 91),(R Z2380 u106 106)⟩,⟨⟨(R Z473 u106 106),Z3302,(R Z473 u106 106),(R Z473 u106 106)⟩,⟨(R u7 Z1127 7),Z3940,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1763,(R u57 Z2496 57)⟩,⟨⟨(R u6 Z648 6),Z3445,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R u122 Z1313 122),Z4023,(R u122 Z1313 122),(R u122 Z1313 122)⟩,(R u7 Z1962 7),(R u100 Z2681 100)⟩,⟨⟨(R u1 Z795 1),Z3641,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨(R Z1478 u125 125),Z4139,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2192,Z2813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z2856 u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z863,Z3715,Z863,Z863⟩,⟨Z1502,Z4166,Z1502,Z1502⟩,(R u100 Z2269 100)⟩,⟨⟨(R u71 Z309 71),Z3178,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1003,Z3880,Z1003,Z1003⟩,Z1615,Z2410⟩,⟨⟨Z550,Z3323,Z550,Z550⟩,⟨Z1174,Z3966,Z1174,Z1174⟩,(R u100 Z1847 100),(R u122 Z2581 122)⟩,⟨⟨(R u7 Z697 7),Z3509,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1395,Z4049,Z1395,Z1395⟩,Z2005,(R u53 Z2712 53)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2888,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z905,Z3757,Z905,Z905⟩,Z1528,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u1 Z370 1),Z3211,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1065 6),Z3904,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1638,Z2444⟩,⟨⟨Z578,Z3376,Z578,Z578⟩,⟨Z1207,Z3984,Z1207,Z1207⟩,Z1889,Z2627⟩,⟨⟨(R u71 Z732 71),Z3553,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1413,Z4084,Z1413,Z1413⟩,Z2061,(R u53 Z2762 53)⟩⟩,⟨⟨⟨Z188,Z2908,Z188,Z188⟩,⟨Z952,Z3795,Z952,Z952⟩,(R Z1560 u27 27),Z2345⟩,⟨⟨(R u42 Z428 42),(R (R Z3263 u123 123) u125 125),(R u42 Z428 42),(R u42 Z428 42)⟩,⟨(R u70 Z1100 70),Z3926,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u42 Z1698 42),Z2474⟩,⟨⟨Z619,Z3424,Z619,Z619⟩,⟨Z1274,Z4008,Z1274,Z1274⟩,(R u70 Z1935 70),Z2660⟩,⟨⟨Z771,Z3610,Z771,Z771⟩,⟨Z1442,(R Z4125 u107 107),Z1442,Z1442⟩,(R u42 Z2132 42),(R Z2800 u117 117)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3072,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z979,Z3835,Z979,Z979⟩,(R u91 Z1579 91),Z2384⟩,⟨⟨Z487,Z3306,Z487,Z487⟩,⟨(R u71 Z1139 71),Z3944,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u100 Z1775 100),(R u57 Z2503 57)⟩,⟨⟨Z656,Z3456,Z656,Z656⟩,⟨(R u91 Z1365 91),Z4028,(R u91 Z1365 91),(R u91 Z1365 91)⟩,(R u7 Z1971 7),(R u100 Z2685 100)⟩,⟨⟨(R u1 Z804 1),Z3651,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1482,Z4144,Z1482,Z1482⟩,(R Z2196 u59 59),(R u53 Z2818 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2860,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z873,Z3721,Z873,Z873⟩,Z1511,Z2283⟩,⟨⟨(R u71 Z313 71),(R (R Z3182 u61 61) u64 64),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u53 Z1013 53),Z3884,(R u53 Z1013 53),(R u53 Z1013 53)⟩,Z1622,Z2418⟩,⟨⟨Z557,Z3331,Z557,Z557⟩,⟨Z1184,Z3972,Z1184,Z1184⟩,(R u100 Z1851 100),(R u122 Z2585 122)⟩,⟨⟨(R u7 Z704 7),Z3515,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R Z1400 u27 27),Z4055,(R Z1400 u27 27),(R Z1400 u27 27)⟩,Z2025,(R (R u53 Z2722 53) u61 61)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2893,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z925,Z3762,Z925,Z925⟩,Z1532,(R u42 Z2330 42)⟩,⟨⟨(R u1 Z382 1),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1073 6),Z3908,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u1 Z1647 1),(R Z2459 u64 64)⟩,⟨⟨Z584,Z3384,Z584,Z584⟩,⟨Z1214,Z3990,Z1214,Z1214⟩,Z1905,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z745,Z3566,Z745,Z745⟩,⟨Z1419,Z4089,Z1419,Z1419⟩,(R u57 (R u42 Z2074 42) 57),Z2767⟩⟩,⟨⟨⟨(R u6 Z258 6),(R u57 Z2926 57),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z958,Z3805,Z958,Z958⟩,Z1564,Z2357⟩,⟨⟨(R u42 Z437 42),Z3294,(R u42 Z437 42),(R u42 Z437 42)⟩,⟨Z1110,Z3932,Z1110,Z1110⟩,(R u100 Z1720 100),Z2482⟩,⟨⟨(R Z628 u69 69),Z3432,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1281,Z4012,Z1281,Z1281⟩,(R u70 Z1944 70),(R Z2673 u36 36)⟩,⟨⟨Z778,Z3615,Z778,Z778⟩,⟨(R Z1452 u61 61),(R Z4130 u107 107),(R Z1452 u61 61),(R Z1452 u61 61)⟩,(R (R u42 Z2141 42) u58 58),(R Z2804 u117 117)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R (R (R Z3076 u58 58) u59 59) u188 188),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z983,Z3841,Z983,Z983⟩,Z1589,Z2388⟩,⟨⟨Z501,Z3310,Z501,Z501⟩,⟨(R u71 Z1148 71),Z3948,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u100 Z1826 100),Z2544⟩,⟨⟨(R u70 Z668 70),Z3472,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R (R u91 Z1373 91) u123 123),Z4032,(R (R u91 Z1373 91) u123 123),(R (R u91 Z1373 91) u123 123)⟩,(R u7 Z1977 7),(R u100 Z2689 100)⟩,⟨⟨(R u65 Z821 65),Z3668,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1486,Z4149,Z1486,Z1486⟩,(R u42 Z2227 42),Z2823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2840,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z847,Z3691,Z847,Z847⟩,⟨Z1492,Z4155,Z1492,Z1492⟩,(R u42 Z2236 42)⟩,⟨⟨(R u7 Z296 7),(R u122 Z3092 122),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z994,Z3873,Z994,Z994⟩,Z1599,Z2394⟩,⟨⟨Z527,Z3315,Z527,Z527⟩,⟨(R u71 Z1156 71),(R Z3959 u107 107),(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u100 Z1833 100),Z2560⟩,⟨⟨(R u70 Z677 70),Z3495,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1388,Z4040,Z1388,Z1388⟩,(R u71 Z1994 71),Z2695⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2875,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z892,Z3735,Z892,Z892⟩,Z1517,(R Z2301 u61 61)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3198,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1035,Z3897,Z1035,Z1035⟩,Z1627,(R Z2431 u107 107)⟩,⟨⟨Z563,Z3341,Z563,Z563⟩,⟨Z1193,Z3977,Z1193,Z1193⟩,(R u53 Z1864 53),Z2597⟩,⟨⟨(R u71 Z720 71),Z3531,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R u91 Z1406 91),Z4061,(R u91 Z1406 91),(R u91 Z1406 91)⟩,(R u100 Z2042 100),Z2753⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2901,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u91 Z933 91),Z3780,(R u91 Z933 91),(R u91 Z933 91)⟩,Z1538,(R u42 Z2336 42)⟩,⟨⟨(R u65 Z396 65),Z3247,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1086 70),(R Z3919 u107 107),(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u1 Z1659 1),Z2464⟩,⟨⟨(R Z601 u5 5),Z3408,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u57 Z1234 57),Z3999,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u6 Z1918 6),Z2648⟩,⟨⟨Z755,Z3582,Z755,Z755⟩,⟨Z1429,Z4096,Z1429,Z1429⟩,(R u57 Z2083 57),Z2790⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u122 (R u121 Z2974 121) 122),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z969,Z3823,Z969,Z969⟩,Z1570,Z2369⟩,⟨⟨Z459,Z3299,Z459,Z459⟩,⟨(R u7 Z1122 7),Z3937,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1746,Z2487⟩,⟨⟨(R u6 Z642 6),Z3439,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1295 u58 58),Z4018,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u70 Z1951 70),Z2678⟩,⟨⟨Z789,Z3632,Z789,Z789⟩,⟨Z1468,Z4136,Z1468,Z1468⟩,Z2181,(R u53 Z2810 53)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z2853 u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z856,Z3710,Z856,Z856⟩,⟨Z1497,Z4163,Z1497,Z1497⟩,(R u100 Z2266 100)⟩,⟨⟨(R u71 Z302 71),Z3098,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1000,Z3877,Z1000,Z1000⟩,(R Z1611 u64 64),Z2399⟩,⟨⟨Z534,Z3319,Z534,Z534⟩,⟨Z1168,Z3963,Z1168,Z1168⟩,(R u100 Z1841 100),(R Z2566 u58 58)⟩,⟨⟨(R u7 Z691 7),Z3501,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1392,Z4045,Z1392,Z1392⟩,(R u71 Z2002 71),(R u53 Z2706 53)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z2884 u64 64),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z897,Z3743,Z897,Z897⟩,Z1522,Z2317⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u122 Z3203 122),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1057,Z3901,Z1057,Z1057⟩,Z1635,Z2437⟩,⟨⟨Z575,Z3372,Z575,Z575⟩,⟨Z1200,Z3981,Z1200,Z1200⟩,Z1879,Z2617⟩,⟨⟨(R u71 Z727 71),Z3546,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R u91 Z1410 91),Z4081,(R u91 Z1410 91),(R u91 Z1410 91)⟩,(R u100 Z2049 100),(R u53 Z2759 53)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z2905,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u91 Z942 91),Z3786,(R u91 Z942 91),(R u91 Z942 91)⟩,Z1550,(R u42 Z2341 42)⟩,⟨⟨Z421,(R (R Z3260 u123 123) u125 125),Z421,Z421⟩,⟨(R u70 Z1095 70),Z3923,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u65 Z1679 65),Z2470⟩,⟨⟨Z610,Z3415,Z610,Z610⟩,⟨Z1270,Z4003,Z1270,Z1270⟩,(R u6 Z1924 6),Z2654⟩,⟨⟨Z763,Z3593,Z763,Z763⟩,⟨Z1434,Z4101,Z1434,Z1434⟩,(R u42 Z2126 42),Z2794⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u122 (R u121 Z2981 121) 122),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z975,Z3829,Z975,Z975⟩,Z1575,(R Z2381 u106 106)⟩,⟨⟨Z474,Z3303,Z474,Z474⟩,⟨(R u7 Z1129 7),Z3941,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1768 u36 36),(R u57 Z2497 57)⟩,⟨⟨(R u6 Z650 6),Z3446,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1316 u89 89),Z4024,(R Z1316 u89 89),(R Z1316 u89 89)⟩,(R u7 Z1965 7),Z2682⟩,⟨⟨(R u1 Z798 1),Z3642,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨(R (R Z1479 u89 89) u125 125),Z4140,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,(R Z2193 u59 59),Z2814⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2857,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z866,Z3716,Z866,Z866⟩,⟨Z1508,Z4167,Z1508,Z1508⟩,(R (R Z2272 u106 106) u107 107)⟩,⟨⟨(R u71 Z310 71),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1004,Z3881,Z1004,Z1004⟩,Z1616,Z2411⟩,⟨⟨Z551,Z3325,Z551,Z551⟩,⟨Z1176,Z3967,Z1176,Z1176⟩,(R u100 Z1848 100),(R u122 Z2582 122)⟩,⟨⟨(R u7 Z700 7),Z3510,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R Z1396 u27 27),Z4050,(R Z1396 u27 27),(R Z1396 u27 27)⟩,Z2011,(R u53 Z2713 53)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2889,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z911,Z3758,Z911,Z911⟩,Z1529,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u1 Z373 1),Z3231,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1067 6),Z3905,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1639,Z2446⟩,⟨⟨Z579,Z3378,Z579,Z579⟩,⟨Z1210,Z3987,Z1210,Z1210⟩,(R (R Z1901 u69 69) u117 117),Z2630⟩,⟨⟨Z735,Z3555,Z735,Z735⟩,⟨Z1414,Z4086,Z1414,Z1414⟩,(R u57 (R u42 Z2067 42) 57),Z2764⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2909,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z953,Z3800,Z953,Z953⟩,(R u91 Z1561 91),(R u42 Z2346 42)⟩,⟨⟨(R u42 Z431 42),Z3291,(R u42 Z431 42),(R u42 Z431 42)⟩,⟨(R u70 Z1102 70),Z3927,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u42 Z1701 42),Z2476⟩,⟨⟨Z622,Z3425,Z622,Z622⟩,⟨Z1275,Z4009,Z1275,Z1275⟩,(R u70 Z1938 70),Z2662⟩,⟨⟨Z772,Z3611,Z772,Z772⟩,⟨Z1445,(R Z4126 u107 107),Z1445,Z1445⟩,(R u42 Z2135 42),(R Z2801 u117 117)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R (R (R Z3073 u58 58) u59 59) u64 64) u188 188),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z980,Z3837,Z980,Z980⟩,Z1584,Z2385⟩,⟨⟨(R Z495 u27 27),Z3307,(R Z495 u27 27),(R Z495 u27 27)⟩,⟨(R u71 Z1142 71),Z3945,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u100 Z1778 100),(R u57 (R u53 Z2505 53) 57)⟩,⟨⟨(R u70 Z661 70),Z3467,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R (R u91 (R Z1370 u89 89) 91) u123 123),Z4029,(R (R u91 (R Z1370 u89 89) 91) u123 123),(R (R u91 (R Z1370 u89 89) 91) u123 123)⟩,(R u7 Z1973 7),Z2686⟩,⟨⟨(R u1 Z806 1),Z3661,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1483,Z4145,Z1483,Z1483⟩,Z2223,(R u53 Z2819 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2862,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z875,Z3722,Z875,Z875⟩,Z1512,Z2287⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R (R Z3183 u58 58) u61 61),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u53 Z1019 53),Z3885,(R u53 Z1019 53),(R u53 Z1019 53)⟩,Z1623,Z2422⟩,⟨⟨Z558,Z3333,Z558,Z558⟩,⟨Z1186,Z3973,Z1186,Z1186⟩,Z1852,(R u122 Z2587 122)⟩,⟨⟨(R u7 Z706 7),Z3517,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R u91 Z1402 91),Z4056,(R u91 Z1402 91),(R u91 Z1402 91)⟩,(R Z2033 u36 36),(R u53 Z2723 53)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2894,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u91 Z926 91),Z3763,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1533,Z2332⟩,⟨⟨(R u1 Z383 1),(R (R Z3236 u59 59) u64 64),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1074 6),Z3911,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u1 Z1650 1),(R Z2460 u64 64)⟩,⟨⟨Z587,Z3385,Z587,Z587⟩,⟨Z1215,(R Z3995 u107 107),Z1215,Z1215⟩,(R u6 Z1909 6),(R Z2643 u113 113)⟩,⟨⟨Z746,Z3568,Z746,Z746⟩,⟨Z1420,(R Z4092 u107 107),Z1420,Z1420⟩,(R u57 Z2076 57),Z2768⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u57 Z2927 57),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z960,Z3806,Z960,Z960⟩,(R u91 Z1565 91),Z2358⟩,⟨⟨(R u42 Z440 42),Z3295,(R u42 Z440 42),(R u42 Z440 42)⟩,⟨(R u7 Z1113 7),Z3933,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u100 Z1722 100),Z2483⟩,⟨⟨(R Z630 u69 69),Z3433,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R Z1291 u58 58),Z4013,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u70 Z1946 70),Z2674⟩,⟨⟨Z781,Z3616,Z781,Z781⟩,⟨(R Z1453 u61 61),(R Z4131 u107 107),(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R (R u42 Z2142 42) u58 58),Z2806⟩⟩,⟨⟨⟨(R u7 Z287 7),(R (R (R Z3078 u58 58) u64 64) u188 188),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z984,Z3854,Z984,Z984⟩,Z1590,Z2389⟩,⟨⟨(R u91 Z503 91),Z3311,(R u91 Z503 91),(R u91 Z503 91)⟩,⟨(R u71 Z1150 71),Z3951,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u100 Z1827 100),Z2547⟩,⟨⟨(R u70 Z670 70),Z3473,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R (R u91 (R Z1374 u89 89) 91) u123 123),Z4034,(R (R u91 (R Z1374 u89 89) 91) u123 123),(R (R u91 (R Z1374 u89 89) 91) u123 123)⟩,(R u7 Z1978 7),(R u100 Z2690 100)⟩,⟨⟨(R u65 Z824 65),Z3670,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1487,Z4150,Z1487,Z1487⟩,Z2229,Z2824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2841,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z849,Z3696,Z849,Z849⟩,⟨Z1493,Z4156,Z1493,Z1493⟩,(R u42 Z2239 42)⟩,⟨⟨(R u7 Z297 7),(R u122 Z3093 122),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z995,Z3874,Z995,Z995⟩,Z1604,Z2395⟩,⟨⟨Z528,Z3316,Z528,Z528⟩,⟨Z1158,(R Z3960 u107 107),Z1158,Z1158⟩,(R u100 Z1834 100),(R Z2562 u58 58)⟩,⟨⟨(R u70 Z679 70),Z3496,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1389,Z4041,Z1389,Z1389⟩,(R u71 Z1997 71),(R u53 Z2701 53)⟩⟩,⟨⟨⟨Z35,(R Z2880 u64 64),Z35,Z35⟩,⟨Z894,Z3737,Z894,Z894⟩,Z1518,(R Z2302 u61 61)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3199,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1041,Z3898,Z1041,Z1041⟩,Z1628,(R Z2433 u107 107)⟩,⟨⟨Z566,Z3351,Z566,Z566⟩,⟨Z1194,Z3978,Z1194,Z1194⟩,(R u53 Z1866 53),Z2600⟩,⟨⟨(R u71 Z721 71),Z3534,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R u91 Z1407 91),Z4062,(R u91 Z1407 91),(R u91 Z1407 91)⟩,(R u100 Z2043 100),(R u53 Z2754 53)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2902,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u91 Z935 91),Z3782,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1543,Z2337⟩,⟨⟨(R u65 Z399 65),Z3257,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1089 70),(R Z3920 u107 107),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1661,Z2465⟩,⟨⟨(R Z602 u5 5),Z3410,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u57 Z1235 57),Z4000,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u6 Z1920 6),Z2649⟩,⟨⟨Z758,Z3585,Z758,Z758⟩,⟨Z1430,Z4098,Z1430,Z1430⟩,(R u42 Z2119 42),Z2791⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u122 (R u121 Z2976 121) 122),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z972,Z3826,Z972,Z972⟩,(R u91 Z1571 91),Z2371⟩,⟨⟨(R Z469 u106 106),Z3300,(R Z469 u106 106),(R Z469 u106 106)⟩,⟨(R u7 Z1124 7),Z3938,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1757,(R u57 Z2490 57)⟩,⟨⟨(R u6 Z644 6),Z3441,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R u122 Z1308 122),Z4019,(R u122 Z1308 122),(R u122 Z1308 122)⟩,Z1952,(R u100 Z2679 100)⟩,⟨⟨Z790,Z3633,Z790,Z790⟩,⟨(R (R Z1476 u89 89) u125 125),Z4137,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,Z2188,Z2811⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z2854 u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z858,Z3712,Z858,Z858⟩,⟨Z1499,Z4164,Z1499,Z1499⟩,(R u100 Z2267 100)⟩,⟨⟨(R u71 Z303 71),(R Z3103 u123 123),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1001,Z3878,Z1001,Z1001⟩,(R Z1612 u64 64),Z2401⟩,⟨⟨Z539,Z3320,Z539,Z539⟩,⟨Z1170,Z3964,Z1170,Z1170⟩,(R u100 Z1842 100),(R Z2567 u58 58)⟩,⟨⟨(R u7 Z694 7),Z3505,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1393,Z4046,Z1393,Z1393⟩,(R u71 Z2003 71),(R u53 Z2707 53)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z2885 u64 64),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z898,Z3749,Z898,Z898⟩,Z1523,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3204,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1060 6),Z3902,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1636,Z2440⟩,⟨⟨Z576,Z3373,Z576,Z576⟩,⟨Z1202,Z3982,Z1202,Z1202⟩,Z1880,(R Z2618 u59 59)⟩,⟨⟨(R u71 Z729 71),Z3550,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R u91 Z1411 91),Z4082,(R u91 Z1411 91),(R u91 Z1411 91)⟩,Z2051,(R u53 Z2760 53)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z2906,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z947,Z3787,Z947,Z947⟩,(R Z1555 u27 27),(R u42 Z2342 42)⟩,⟨⟨Z424,(R Z3261 u125 125),Z424,Z424⟩,⟨(R u70 Z1097 70),Z3924,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R (R Z1687 u105 105) u113 113),Z2471⟩,⟨⟨Z616,Z3417,Z616,Z616⟩,⟨Z1271,Z4004,Z1271,Z1271⟩,(R u6 Z1925 6),Z2656⟩,⟨⟨Z766,Z3596,Z766,Z766⟩,⟨Z1439,(R Z4123 u107 107),Z1439,Z1439⟩,(R u42 Z2128 42),Z2796⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u122 (R Z2998 u106 106) 122),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z977,Z3830,Z977,Z977⟩,Z1576,Z2382⟩,⟨⟨Z478,Z3304,Z478,Z478⟩,⟨(R u7 Z1130 7),Z3942,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1769 u36 36),(R u57 (R u53 Z2499 53) 57)⟩,⟨⟨(R u6 Z651 6),Z3452,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R u91 Z1353 91),Z4025,(R u91 Z1353 91),(R u91 Z1353 91)⟩,(R u7 Z1967 7),(R u100 Z2683 100)⟩,⟨⟨(R u1 Z800 1),Z3644,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨(R (R Z1480 u89 89) u125 125),Z4141,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,(R Z2194 u59 59),Z2815⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z2858 u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z868,Z3718,Z868,Z868⟩,Z1509,Z2276⟩,⟨⟨(R u71 Z311 71),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u53 Z1008 53),Z3882,(R u53 Z1008 53),(R u53 Z1008 53)⟩,Z1617,Z2412⟩,⟨⟨Z553,Z3327,Z553,Z553⟩,⟨Z1178,Z3968,Z1178,Z1178⟩,(R u100 Z1849 100),Z2583⟩,⟨⟨(R u7 Z701 7),Z3512,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R Z1398 u27 27),(R Z4053 u107 107),(R Z1398 u27 27),(R Z1398 u27 27)⟩,Z2014,(R u53 Z2719 53)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2890,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z919 u27 27),Z3759,(R Z919 u27 27),(R Z919 u27 27)⟩,Z1530,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u1 Z376 1),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1069 6),Z3906,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1640,(R Z2456 u64 64)⟩,⟨⟨Z580,Z3380,Z580,Z580⟩,⟨Z1212,Z3988,Z1212,Z1212⟩,(R (R Z1902 u69 69) u117 117),Z2639⟩,⟨⟨Z739,Z3563,Z739,Z739⟩,⟨Z1415,Z4087,Z1415,Z1415⟩,(R u57 (R u42 Z2070 42) 57),Z2765⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2910,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z955,Z3801,Z955,Z955⟩,Z1562,(R u42 Z2348 42)⟩,⟨⟨Z433,Z3292,Z433,Z433⟩,⟨(R u70 Z1103 70),Z3928,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u42 Z1710 42),Z2477⟩,⟨⟨Z625,Z3427,Z625,Z625⟩,⟨Z1277,Z4010,Z1277,Z1277⟩,(R u70 Z1940 70),Z2665⟩,⟨⟨Z775,Z3613,Z775,Z775⟩,⟨(R Z1450 u61 61),(R Z4128 u107 107),(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R (R u42 Z2138 42) u58 58),(R Z2802 u117 117)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z981,Z3839,Z981,Z981⟩,Z1587,Z2386⟩,⟨⟨Z496,Z3308,Z496,Z496⟩,⟨(R u71 Z1144 71),Z3946,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1784,(R u57 (R u53 Z2506 53) 57)⟩,⟨⟨(R u70 Z664 70),Z3469,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R (R u91 (R Z1371 u89 89) 91) u123 123),Z4030,(R (R u91 (R Z1371 u89 89) 91) u123 123),(R (R u91 (R Z1371 u89 89) 91) u123 123)⟩,(R u7 Z1974 7),(R u100 Z2687 100)⟩,⟨⟨(R u1 Z809 1),Z3663,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨Z1484,Z4146,Z1484,Z1484⟩,(R u42 Z2224 42),(R u53 Z2820 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2863,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z882,Z3724,Z882,Z882⟩,Z1513,(R Z2297 u61 61)⟩,⟨⟨Z315,(R (R Z3184 u58 58) u64 64),Z315,Z315⟩,⟨(R u53 Z1022 53),Z3886,(R u53 Z1022 53),(R u53 Z1022 53)⟩,Z1624,Z2424⟩,⟨⟨Z559,Z3335,Z559,Z559⟩,⟨Z1187,Z3974,Z1187,Z1187⟩,(R u53 Z1858 53),(R Z2590 u113 113)⟩,⟨⟨Z709,Z3519,Z709,Z709⟩,⟨(R u91 Z1403 91),Z4057,(R u91 Z1403 91),(R u91 Z1403 91)⟩,(R Z2034 u36 36),(R (R u53 Z2724 53) u61 61)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2895,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z928,Z3775,Z928,Z928⟩,Z1534,Z2333⟩,⟨⟨(R u1 Z385 1),(R (R Z3237 u59 59) u61 61),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1076 6),Z3912,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u1 Z1653 1),(R Z2461 u64 64)⟩,⟨⟨Z590,Z3386,Z590,Z590⟩,⟨(R u57 Z1223 57),(R Z3996 u107 107),(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u6 Z1912 6),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z749,Z3569,Z749,Z749⟩,⟨Z1421,Z4093,Z1421,Z1421⟩,(R u57 Z2078 57),Z2770⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u57 Z2928 57),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z962,Z3808,Z962,Z962⟩,(R u91 Z1566 91),Z2359⟩,⟨⟨Z442,Z3296,Z442,Z442⟩,⟨(R u7 Z1116 7),Z3934,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1725,Z2484⟩,⟨⟨Z633,Z3434,Z633,Z633⟩,⟨(R Z1292 u58 58),Z4014,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u70 Z1947 70),Z2675⟩,⟨⟨Z784,Z3619,Z784,Z784⟩,⟨(R Z1454 u61 61),Z4132,(R Z1454 u61 61),(R Z1454 u61 61)⟩,(R (R u42 Z2143 42) u58 58),(R u53 Z2807 53)⟩⟩,⟨⟨⟨(R u7 Z292 7),(R u122 Z3089 122),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z985,Z3861,Z985,Z985⟩,Z1592,Z2390⟩,⟨⟨(R u91 Z506 91),Z3312,(R u91 Z506 91),(R u91 Z506 91)⟩,⟨(R u71 Z1152 71),Z3952,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u100 Z1828 100),Z2548⟩,⟨⟨(R u70 Z673 70),Z3488,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1375,Z4035,Z1375,Z1375⟩,(R u71 Z1988 71),Z2691⟩,⟨⟨(R u65 Z830 65),Z3674,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1488,Z4151,Z1488,Z1488⟩,Z2230,Z2837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2849,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z850,Z3707,Z850,Z850⟩,⟨Z1494,Z4157,Z1494,Z1494⟩,Z2242⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u122 Z3094 122),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z998,Z3875,Z998,Z998⟩,(R Z1609 u64 64),Z2396⟩,⟨⟨Z530,Z3317,Z530,Z530⟩,⟨Z1163,Z3961,Z1163,Z1163⟩,(R u100 Z1837 100),(R Z2563 u58 58)⟩,⟨⟨Z686,Z3498,Z686,Z686⟩,⟨Z1390,Z4042,Z1390,Z1390⟩,(R u71 Z1999 71),(R u53 Z2703 53)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z2881 u64 64),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z895,Z3739,Z895,Z895⟩,Z1519,Z2306⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u122 Z3201 122),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R (R Z1053 u69 69) u117 117),Z3899,(R (R Z1053 u69 69) u117 117),(R (R Z1053 u69 69) u117 117)⟩,Z1630,(R Z2434 u107 107)⟩,⟨⟨Z570,Z3352,Z570,Z570⟩,⟨Z1196,Z3979,Z1196,Z1196⟩,(R u53 Z1869 53),(R Z2615 u59 59)⟩,⟨⟨(R u71 Z723 71),Z3540,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R u91 Z1408 91),Z4077,(R u91 Z1408 91),(R u91 Z1408 91)⟩,Z2045,(R u53 Z2755 53)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2903,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z937,Z3783,Z937,Z937⟩,Z1544,Z2339⟩,⟨⟨(R u65 Z405 65),(R (R Z3258 u123 123) u125 125),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1091 70),Z3921,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u65 Z1670 65),Z2467⟩,⟨⟨(R Z606 u5 5),Z3412,(R Z606 u5 5),(R Z606 u5 5)⟩,⟨(R Z1237 u27 27),Z4001,(R Z1237 u27 27),(R Z1237 u27 27)⟩,(R u6 Z1921 6),Z2651⟩,⟨⟨Z760,Z3589,Z760,Z760⟩,⟨Z1431,Z4099,Z1431,Z1431⟩,(R u42 Z2121 42),Z2792⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u122 (R u121 Z2977 121) 122),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z973,Z3827,Z973,Z973⟩,(R u91 Z1572 91),(R Z2377 u106 106)⟩,⟨⟨(R Z472 u106 106),Z3301,(R Z472 u106 106),(R Z472 u106 106)⟩,⟨(R u7 Z1126 7),Z3939,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1760,(R u57 (R u53 Z2493 53) 57)⟩,⟨⟨(R u6 Z647 6),Z3443,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1312,(R Z4022 u107 107),Z1312,Z1312⟩,Z1958,Z2680⟩,⟨⟨Z792,Z3635,Z792,Z792⟩,⟨(R (R Z1477 u89 89) u125 125),Z4138,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,(R Z2191 u59 59),Z2812⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z2855 u117 117),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z860,Z3713,Z860,Z860⟩,⟨Z1500,Z4165,Z1500,Z1500⟩,Z2268⟩,⟨⟨(R u71 Z308 71),Z3158,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1002,Z3879,Z1002,Z1002⟩,(R Z1613 u64 64),Z2404⟩,⟨⟨Z549,Z3321,Z549,Z549⟩,⟨Z1172,Z3965,Z1172,Z1172⟩,(R u100 Z1846 100),(R u122 Z2578 122)⟩,⟨⟨(R u7 Z695 7),Z3508,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1394,Z4047,Z1394,Z1394⟩,(R u71 Z2004 71),(R u53 Z2710 53)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2887,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z902,Z3756,Z902,Z902⟩,Z1525,(R Z2324 u105 105)⟩,⟨⟨Z368,(R Z3208 u125 125),Z368,Z368⟩,⟨(R u6 Z1063 6),Z3903,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1637,Z2442⟩,⟨⟨Z577,Z3375,Z577,Z577⟩,⟨Z1204,Z3983,Z1204,Z1204⟩,Z1883,(R Z2620 u59 59)⟩,⟨⟨(R u71 Z730 71),Z3551,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1412,Z4083,Z1412,Z1412⟩,(R u100 Z2054 100),(R u53 Z2761 53)⟩⟩,⟨⟨⟨(R u100 Z187 100),Z2907,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z951,Z3789,Z951,Z951⟩,(R Z1559 u27 27),Z2343⟩,⟨⟨(R u42 Z425 42),(R Z3262 u123 123),(R u42 Z425 42),(R u42 Z425 42)⟩,⟨(R u70 Z1099 70),Z3925,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1693,Z2473⟩,⟨⟨Z618,Z3422,Z618,Z618⟩,⟨Z1272,Z4007,Z1272,Z1272⟩,Z1926,Z2658⟩,⟨⟨Z769,Z3602,Z769,Z769⟩,⟨Z1440,(R Z4124 u107 107),Z1440,Z1440⟩,(R u42 Z2130 42),Z2797⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3052,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z978,Z3833,Z978,Z978⟩,(R u91 Z1578 91),Z2383⟩,⟨⟨Z481,Z3305,Z481,Z481⟩,⟨Z1132,Z3943,Z1132,Z1132⟩,(R u100 Z1773 100),(R u57 Z2502 57)⟩,⟨⟨(R u6 Z653 6),Z3454,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R u91 Z1354 91),Z4026,(R u91 Z1354 91),(R u91 Z1354 91)⟩,(R u7 Z1968 7),Z2684⟩,⟨⟨(R u1 Z802 1),Z3645,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1481,Z4143,Z1481,Z1481⟩,(R Z2195 u59 59),(R u53 Z2817 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2859,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z872,Z3719,Z872,Z872⟩,Z1510,Z2278⟩,⟨⟨(R u71 Z312 71),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1009,Z3883,Z1009,Z1009⟩,Z1619,Z2416⟩,⟨⟨Z554,Z3328,Z554,Z554⟩,⟨Z1181,Z3971,Z1181,Z1181⟩,(R u100 Z1850 100),(R u122 Z2584 122)⟩,⟨⟨(R u7 Z703 7),Z3514,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R Z1399 u27 27),Z4054,(R Z1399 u27 27),(R Z1399 u27 27)⟩,Z2019,(R (R u53 Z2721 53) u61 61)⟩⟩,⟨⟨⟨Z88,Z2892,Z88,Z88⟩,⟨(R Z924 u27 27),Z3760,(R Z924 u27 27),(R Z924 u27 27)⟩,Z1531,Z2329⟩,⟨⟨(R u1 Z379 1),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1071 6),Z3907,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u1 Z1644 1),(R Z2458 u64 64)⟩,⟨⟨Z583,Z3382,Z583,Z583⟩,⟨Z1213,Z3989,Z1213,Z1213⟩,(R (R Z1904 u69 69) u117 117),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z742,Z3564,Z742,Z742⟩,⟨Z1418,Z4088,Z1418,Z1418⟩,(R u57 (R u42 Z2072 42) 57),Z2766⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2911,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z956,Z3803,Z956,Z956⟩,Z1563,Z2353⟩,⟨⟨(R u42 Z434 42),Z3293,(R u42 Z434 42),(R u42 Z434 42)⟩,⟨Z1105,Z3931,Z1105,Z1105⟩,(R Z1716 u36 36),Z2480⟩,⟨⟨(R Z627 u69 69),Z3428,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1280,Z4011,Z1280,Z1280⟩,(R u70 Z1941 70),(R Z2672 u36 36)⟩,⟨⟨Z777,Z3614,Z777,Z777⟩,⟨(R Z1451 u61 61),(R Z4129 u107 107),(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R (R u42 Z2140 42) u58 58),(R Z2803 u117 117)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R (R (R Z3075 u58 58) u59 59) u64 64) u188 188),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z982,Z3840,Z982,Z982⟩,Z1588,Z2387⟩,⟨⟨(R Z500 u27 27),Z3309,(R Z500 u27 27),(R Z500 u27 27)⟩,⟨(R u71 Z1146 71),Z3947,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1798 u107 107),Z2541⟩,⟨⟨(R u70 Z667 70),Z3470,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R (R u91 (R Z1372 u89 89) 91) u123 123),Z4031,(R (R u91 (R Z1372 u89 89) 91) u123 123),(R (R u91 (R Z1372 u89 89) 91) u123 123)⟩,(R u7 Z1976 7),Z2688⟩,⟨⟨(R u1 Z811 1),Z3665,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1485,Z4147,Z1485,Z1485⟩,(R u42 Z2226 42),(R u53 Z2821 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2865,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z884,Z3725,Z884,Z884⟩,Z1514,(R Z2299 u61 61)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u122 Z3195 122),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1025 u5 5),Z3895,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1625,(R Z2429 u107 107)⟩,⟨⟨Z560,Z3337,Z560,Z560⟩,⟨Z1190,Z3975,Z1190,Z1190⟩,(R u53 Z1860 53),Z2594⟩,⟨⟨(R u71 Z714 71),Z3521,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R u91 Z1404 91),Z4059,(R u91 Z1404 91),(R u91 Z1404 91)⟩,(R u100 Z2038 100),(R (R u53 Z2725 53) u61 61)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2896,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u91 Z929 91),Z3776,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1536,(R u42 Z2334 42)⟩,⟨⟨(R u1 Z386 1),Z3245,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1077 6),Z3913,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u1 Z1655 1),Z2462⟩,⟨⟨Z596,Z3388,Z596,Z596⟩,⟨(R u57 Z1225 57),Z3997,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u6 Z1914 6),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z751,Z3570,Z751,Z751⟩,⟨Z1427,Z4094,Z1427,Z1427⟩,(R u57 Z2080 57),Z2771⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z964,Z3809,Z964,Z964⟩,(R u91 Z1567 91),Z2363⟩,⟨⟨Z448,Z3297,Z448,Z448⟩,⟨(R u7 Z1118 7),Z3935,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u100 Z1731 100),Z2485⟩,⟨⟨(R u6 Z635 6),Z3436,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1293 u58 58),Z4015,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u70 Z1949 70),(R u100 Z2676 100)⟩,⟨⟨Z786,Z3620,Z786,Z786⟩,⟨Z1457,Z4133,Z1457,Z1457⟩,Z2175,(R u53 Z2808 53)⟩⟩,⟨⟨⟨(R u7 Z294 7),(R u122 Z3090 122),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z986,Z3866,Z986,Z986⟩,Z1593,Z2392⟩,⟨⟨(R u91 Z512 91),Z3313,(R u91 Z512 91),(R u91 Z512 91)⟩,⟨(R u71 Z1153 71),Z3953,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u100 Z1829 100),Z2553⟩,⟨⟨(R u70 Z674 70),Z3489,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1386,(R Z4038 u107 107),Z1386,Z1386⟩,(R u71 Z1991 71),(R u100 Z2692 100)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3689,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1490,Z4152,Z1490,Z1490⟩,Z2233,Z2838⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2476403 ok2476403)
